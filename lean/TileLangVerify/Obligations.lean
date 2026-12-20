import TileLangVerify.Exec

namespace TileLangVerify

inductive BindTy where
  | int | rat | memR | memI
  deriving Repr, BEq, Inhabited

structure Binding where
  name : String
  ty : BindTy
  deriving Repr, BEq, Inhabited

structure Oblig where
  id : String
  kind : String
  bindings : List Binding
  assumptions : List ExprB
  goal : ExprB
  deriving Repr, Inhabited

def indexedList {α : Type} (xs : List α) : List (Nat × α) :=
  let rec go (i : Nat) : List α → List (Nat × α)
    | [] => []
    | x :: rest => (i, x) :: go (i + 1) rest
  go 0 xs

def conjList : List ExprB → ExprB
  | [] => .tt
  | [x] => x
  | x :: xs => ExprB.andC x (conjList xs)

def boundExpr (v : ExprI) (upper : ExprI) : ExprB :=
  ExprB.andC (ExprB.leIC (.const 0) v) (ExprB.ltIC v upper)

def globalBindings (spec : SpecMeta) : List Binding :=
  spec.symbols.map (fun s => { name := globalVarId s, ty := .int }) ++
  spec.scalars.map (fun s => { name := s.leanId, ty := if s.isFloat then .rat else .int })

def memBindings (spec : SpecMeta) : List Binding :=
  spec.tensors.map (fun t =>
    { name := memIdent t.name, ty := if t.dtype.isFloat then .memR else .memI })

def threadBindingName (n : String) (suffix : String) : String :=
  threadVarId n ++ suffix

def threadBindings (suffix : String := "") : List Binding :=
  threadVarNames.map (fun n => { name := threadBindingName n suffix, ty := .int })

def threadBounds (spec : SpecMeta) (suffix : String := "") : List ExprB :=
  let v (n : String) : ExprI := .var (threadBindingName n suffix)
  [ boundExpr (v "tid_x") (.const spec.launch.blockX)
  , boundExpr (v "tid_y") (.const spec.launch.blockY)
  , boundExpr (v "tid_z") (.const spec.launch.blockZ)
  , boundExpr (v "ctaid_x") spec.launch.gridX
  , boundExpr (v "ctaid_y") spec.launch.gridY
  , boundExpr (v "ctaid_z") spec.launch.gridZ ]

def threadRename (suffix : String) : List (String × ExprI) :=
  threadVarNames.map (fun n => (threadVarId n, ExprI.var (threadBindingName n suffix)))

def renameThreadsI (e : ExprI) (suffix : String) : ExprI :=
  substI (threadRename suffix) e

def renameThreadsB (e : ExprB) (suffix : String) : ExprB :=
  substRB (threadRename suffix) [] e

def threadsEqualExpr (suffix : String) : ExprB :=
  conjList (threadVarNames.map (fun n =>
    ExprB.eqIC (.var (threadBindingName n "")) (.var (threadBindingName n suffix))))

def coordBindings (o : OutputSpec) : List Binding :=
  o.coordVars.map (fun c => { name := c, ty := .int })

def coordBounds (td : TensorMeta) (o : OutputSpec) : List ExprB :=
  (o.coordVars.zip td.dims).map (fun (c, d) => boundExpr (.var c) d)

def witnessSubst (o : OutputSpec) : List (String × ExprI) :=
  threadVarNames.map (fun n =>
    let e := match o.witness.find? (fun p => p.1 == n) with
      | some p => p.2
      | none => .const 0
    (threadVarId n, e))

/-- Build all verification obligations for a kernel. -/
def buildObligations (spec : SpecMeta) (prog : PTX.Program) (paths : List PathResult) :
    Except String (List Oblig) := do
  let _ := prog
  let baseBinds := globalBindings spec ++ memBindings spec
  let allThreadBinds := baseBinds ++ threadBindings ""
  let indexedPaths := indexedList paths

  -- 1. Memory safety, alignment, and write-permission obligations.
  let mut safety : List Oblig := []
  for (pi, path) in indexedPaths do
    let assm := spec.requires ++ threadBounds spec ++ [path.pc]
    for (ai, acc) in indexedList path.accesses do
      let td ← match spec.tensor? acc.buffer with
        | some t => pure t
        | none => throw s!"internal error: access to undeclared buffer '{acc.buffer}'"
      -- permission
      if acc.isWrite && !td.writable then
        safety := safety ++
          [{ id := s!"perm_p{pi}_a{ai}", kind := "permission",
             bindings := allThreadBinds, assumptions := assm, goal := .ff }]
      -- bounds and alignment
      let boundsGoal := ExprB.andC (ExprB.leIC (.const 0) acc.index)
        (ExprB.ltIC acc.index td.sizeExpr)
      let alignGoal := match acc.alignCond with | some c => c | none => .tt
      let goal := ExprB.andC boundsGoal alignGoal
      let kind := if acc.isWrite then "bounds_write" else "bounds_read"
      safety := safety ++
        [{ id := s!"bounds_p{pi}_a{ai}", kind := kind,
           bindings := allThreadBinds, assumptions := assm, goal := goal }]

  -- 2. Race-freedom obligations (unordered pairs of accesses, at least one write).
  let tagged : List (Nat × Nat × PathResult × Access) :=
    indexedPaths.flatMap (fun (pi, p) =>
      (indexedList p.accesses).map (fun (ai, a) => (pi, ai, p, a)))
  let rec pairsFrom {α : Type} : List α → List (α × α)
    | [] => []
    | x :: xs => (x, x) :: (xs.map (fun y => (x, y)) ++ pairsFrom xs)
  let allPairs := pairsFrom tagged
  let mut races : List Oblig := []
  for ((pi1, ai1, p1, a1), (pi2, ai2, p2, a2)) in allPairs do
    if a1.buffer == a2.buffer && (a1.isWrite || a2.isWrite) then
      let binds := baseBinds ++ threadBindings "" ++ threadBindings "_2"
      let assm := spec.requires ++ threadBounds spec ++ threadBounds spec "_2" ++
                  [p1.pc, renameThreadsB p2.pc "_2"]
      let goal := ExprB.orC (threadsEqualExpr "_2")
        (ExprB.neI a1.index (renameThreadsI a2.index "_2"))
      let id := s!"race_{pi1}_{ai1}_{pi2}_{ai2}"
      races := races ++ [{ id := id, kind := "race",
                           bindings := binds, assumptions := assm, goal := goal }]

  -- 3. Functional correctness + coverage obligations per output tensor.
  let mut functional : List Oblig := []
  for o in spec.outputs do
    let td ← match spec.tensor? o.tensor with
      | some t => pure t
      | none => throw s!"output tensor '{o.tensor}' is not declared"
    let sites : List (Nat × Nat × PathResult × Access) :=
      tagged.filter (fun (_, _, _, a) => a.isWrite && a.buffer == o.tensor)
    let safeName := sanitizeIdent o.tensor
    let cBinds := coordBindings o
    let cBounds := coordBounds td o
    let flatCoord ← td.flatten (o.coords.map (fun c => ExprI.var (coordVarId c)))
    match sites with
    | [] =>
      functional := functional ++
        [{ id := s!"cover_{safeName}_missing", kind := "coverage_missing",
           bindings := globalBindings spec ++ memBindings spec ++ cBinds,
           assumptions := spec.requires ++ cBounds, goal := .ff }]
    | [(pi, ai, path, acc)] =>
      let mI := witnessSubst o
      let pcSub := substRB mI [] path.pc
      let idxSub := substI mI acc.index
      let wBoundsSub := (threadBounds spec).map (fun b => substRB mI [] b)
      let guardGoal := conjList (wBoundsSub ++ [pcSub, ExprB.eqIC idxSub flatCoord])
      functional := functional ++
        [{ id := s!"cover_{safeName}_guard", kind := "coverage_guard",
           bindings := globalBindings spec ++ cBinds,
           assumptions := spec.requires ++ cBounds,
           goal := guardGoal }]
      match acc.writeVal with
      | some (.vr writeExpr) =>
        let writeSub := substR mI [] writeExpr
        let goal :=
          if o.atol == 0 && o.rtol == 0 then
            ExprB.eqR writeSub o.math
          else
            let diff := ExprR.subC writeSub o.math
            let tol := ExprR.addC (.const o.atol)
              (ExprR.mulC (.const o.rtol) (.abs o.math))
            ExprB.leR (.abs diff) tol
        let valueAssm := spec.requires ++ cBounds ++ wBoundsSub ++
          [pcSub, ExprB.eqIC idxSub flatCoord]
        functional := functional ++
          [{ id := s!"value_{safeName}_p{pi}_a{ai}", kind := "value",
             bindings := globalBindings spec ++ memBindings spec ++ cBinds,
             assumptions := valueAssm, goal := goal }]
      | _ =>
        throw s!"output '{o.tensor}' is written by a non-floating-point value; only float outputs are supported in this MVP"
    | _ =>
      throw s!"output tensor '{o.tensor}' has {sites.length} write sites across paths; multiple write sites are not supported in this MVP"
  .ok (safety ++ races ++ functional)

------------------------------------------------------------------------
-- Printing obligations as standalone Lean 4 theorems
------------------------------------------------------------------------

def BindTy.toLean : BindTy → String
  | .int => "Int"
  | .rat => "Rat"
  | .memR => "(Int → Rat)"
  | .memI => "(Int → Int)"

def Oblig.theoremName (o : Oblig) : String :=
  "obl_" ++ sanitizeIdent o.id

def indexed {α : Type} (xs : List α) : List (Nat × α) := indexedList xs

def Oblig.declBinders (o : Oblig) : List String :=
  o.bindings.map (fun b => s!"({b.name} : {b.ty.toLean})") ++
  (indexed o.assumptions).map (fun (i, h) => s!"(h{i + 1} : {ExprB.toLean h})")

def Oblig.toLeanType (o : Oblig) : String :=
  let bs := o.declBinders
  if bs.isEmpty then ExprB.toLean o.goal
  else String.intercalate " " bs ++ " : " ++ ExprB.toLean o.goal

def Oblig.tacticScript (o : Oblig) : String :=
  match o.kind, o.goal with
  | "value", .leR (.abs (.sub w m)) _ =>
    s!"  have hEq : ({ExprR.toLean w} = {ExprR.toLean m}) := by grind\n" ++
    "  rw [hEq, Rat.sub_self, Rat.abs_zero]\n" ++
    "  exact Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) Rat.abs_nonneg)"
  | _, _ => "  first | omega | grind | simp_all | decide"

def proofHeader : String :=
  "-- Generated by tilelang-verify. This file is standalone (only Lean core is used).\n" ++
  "set_option autoImplicit false\n" ++
  "set_option linter.unusedVariables false\n" ++
  "set_option maxHeartbeats 1000000\n\n"

def Oblig.toLeanProof (o : Oblig) : String :=
  let bs := o.declBinders
  let sig := if bs.isEmpty then "" else " " ++ String.intercalate " " bs
  s!"-- TL_OBLIGATION_BEGIN {o.id} {o.kind}\n" ++
  s!"theorem {o.theoremName}{sig} : {ExprB.toLean o.goal} := by\n" ++
  s!"{o.tacticScript}\n" ++
  s!"-- TL_OBLIGATION_END {o.id}\n\n"

end TileLangVerify
