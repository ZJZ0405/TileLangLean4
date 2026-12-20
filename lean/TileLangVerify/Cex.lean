import TileLangVerify.Obligations

namespace TileLangVerify

inductive MemModel where
  | linear | quadratic | constOne
  deriving Repr, BEq, Inhabited

def MemModel.name : MemModel → String
  | .linear => "linear"
  | .quadratic => "quadratic"
  | .constOne => "const_one"

def memRFun : MemModel → Int → Rat
  | .linear => fun i => (i : Rat)
  | .quadratic => fun i => (i : Rat) * (i : Rat)
  | .constOne => fun _ => (1 : Rat)

def memIFun : MemModel → Int → Int
  | .linear => fun i => i
  | .quadratic => fun i => i * i
  | .constOne => fun _ => 1

structure ConcEnv where
  ints : List (String × Int)
  rats : List (String × Rat)
  memR : List (String × (Int → Rat))
  memI : List (String × (Int → Int))

def lookupIntEnv (l : List (String × Int)) (n : String) : Option Int :=
  match l.find? (fun p => p.1 == n) with | some p => some p.2 | none => none

def lookupRatEnv (l : List (String × Rat)) (n : String) : Option Rat :=
  match l.find? (fun p => p.1 == n) with | some p => some p.2 | none => none

def lookupMemR (l : List (String × (Int → Rat))) (n : String) : Option (Int → Rat) :=
  match l.find? (fun p => p.1 == n) with | some p => some p.2 | none => none

def lookupMemI (l : List (String × (Int → Int))) (n : String) : Option (Int → Int) :=
  match l.find? (fun p => p.1 == n) with | some p => some p.2 | none => none

mutual
partial def evalI? (env : ConcEnv) : ExprI → Option Int
  | .const n => some n
  | .var v => lookupIntEnv env.ints v
  | .add a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x + y)
  | .sub a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x - y)
  | .mul a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x * y)
  | .neg a => do
    let x ← evalI? env a
    some (-x)
  | .ediv a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    if y == 0 then none else some (x / y)
  | .emod a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    if y == 0 then none else some (x % y)
  | .ite c a b => do
    let cv ← evalB? env c
    if cv then evalI? env a else evalI? env b
  | .loadI buf idx => do
    let f ← lookupMemI env.memI (memIdent buf)
    let i ← evalI? env idx
    some (f i)

partial def evalR? (env : ConcEnv) : ExprR → Option Rat
  | .const r => some r
  | .var v => lookupRatEnv env.rats v
  | .ofInt e => do
    let x ← evalI? env e
    some (x : Rat)
  | .add a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x + y)
  | .sub a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x - y)
  | .mul a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x * y)
  | .div a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    if y == 0 then none else some (x / y)
  | .neg a => do
    let x ← evalR? env a
    some (-x)
  | .abs a => do
    let x ← evalR? env a
    some (if x ≥ 0 then x else -x)
  | .max a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (if x ≤ y then y else x)
  | .min a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (if x ≤ y then x else y)
  | .ite c a b => do
    let cv ← evalB? env c
    if cv then evalR? env a else evalR? env b
  | .loadR buf idx => do
    let f ← lookupMemR env.memR (memIdent buf)
    let i ← evalI? env idx
    some (f i)

partial def evalB? (env : ConcEnv) : ExprB → Option Bool
  | .tt => some true
  | .ff => some false
  | .eqI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x == y)
  | .neI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x != y)
  | .ltI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x < y)
  | .leI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x ≤ y)
  | .gtI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x > y)
  | .geI a b => do
    let x ← evalI? env a
    let y ← evalI? env b
    some (x ≥ y)
  | .eqR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x == y)
  | .neR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x != y)
  | .ltR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x < y)
  | .leR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x ≤ y)
  | .gtR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x > y)
  | .geR a b => do
    let x ← evalR? env a
    let y ← evalR? env b
    some (x ≥ y)
  | .and a b => do
    let x ← evalB? env a
    let y ← evalB? env b
    some (x && y)
  | .or a b => do
    let x ← evalB? env a
    let y ← evalB? env b
    some (x || y)
  | .not a => do
    let x ← evalB? env a
    some (!x)
end

structure CexFound where
  model : MemModel
  intEnv : List (String × Int)
  ratEnv : List (String × Rat)
  deriving Repr, Inhabited

def buildConcEnv (o : Oblig) (model : MemModel)
    (intEnv : List (String × Int)) (ratEnv : List (String × Rat)) : ConcEnv :=
  let memR := (o.bindings.filter (fun b => b.ty == .memR)).map
    (fun b => (b.name, memRFun model))
  let memI := (o.bindings.filter (fun b => b.ty == .memI)).map
    (fun b => (b.name, memIFun model))
  { ints := intEnv, rats := ratEnv, memR := memR, memI := memI }

def assumptionsHold (env : ConcEnv) (assms : List ExprB) : Bool :=
  assms.all (fun a =>
    match evalB? env a with
    | some true => true
    | _ => false)

def goalViolated (env : ConcEnv) (g : ExprB) : Bool :=
  match evalB? env g with
  | some false => true
  | _ => false

def intCandidatesTier : Nat → List Int
  | 0 => [0, 1]
  | _ => [0, 1, 2]

def ratCandidatesTier : Nat → List Rat
  | 0 => [0, 1]
  | _ => [-1, 0, 1, 2, (1 / 2 : Rat)]

def modelsForTier : Nat → List MemModel
  | 0 => [.linear, .quadratic]
  | _ => [.linear, .quadratic, .constOne]

partial def enumRats (names : List String) (cands : List Rat) :
    List (List (String × Rat)) :=
  match names with
  | [] => [[]]
  | n :: ns =>
    (enumRats ns cands).flatMap (fun rest => cands.map (fun v => (n, v) :: rest))

partial def searchIntsB (o : Oblig) (names : List String) (cands : List Int)
    (cur : List (String × Int)) (model : MemModel) (ratEnv : List (String × Rat))
    (budget : Nat) : Option CexFound × Nat :=
  if budget == 0 then (none, 0)
  else
    let budget := budget - 1
    let envPartial := buildConcEnv o model cur ratEnv
    let pruned := o.assumptions.any (fun a =>
      match evalB? envPartial a with
      | some false => true
      | _ => false)
    if pruned then (none, budget)
    else
      match names with
      | [] =>
        if assumptionsHold envPartial o.assumptions && goalViolated envPartial o.goal then
          (some { model := model, intEnv := cur, ratEnv := ratEnv }, budget)
        else (none, budget)
      | n :: ns =>
        let rec go : List Int → Nat → Option CexFound × Nat
          | [], b => (none, b)
          | v :: vs, b =>
            let (res, b') := searchIntsB o ns cands ((n, v) :: cur) model ratEnv b
            match res with
            | some _ => (res, b')
            | none =>
              if b' == 0 then (none, 0)
              else go vs b'
        go cands budget

def listProduct (xs : List Nat) : Nat := xs.foldl (fun a b => a * b) 1

partial def findCexTier (o : Oblig) (intNames ratNames : List String) : Nat → Option CexFound
  | tier =>
    if tier > 2 then none
    else
      let ic := intCandidatesTier tier
      let rc := ratCandidatesTier tier
      let ms := modelsForTier tier
      let result := ms.findSome? (fun m =>
        (enumRats ratNames rc).findSome? (fun re =>
          let (res, _) := searchIntsB o intNames ic [] m re 200_000
          res))
      match result with
      | some found => some found
      | none => findCexTier o intNames ratNames (tier + 1)

def findCounterexample (o : Oblig) : Option CexFound :=
  let intNames := (o.bindings.filter (fun b => b.ty == .int)).map (fun b => b.name)
  let ratNames := (o.bindings.filter (fun b => b.ty == .rat)).map (fun b => b.name)
  findCexTier o intNames ratNames 0

def intArgToString (v : Int) : String :=
  if v < 0 then s!"(({v} : Int))" else s!"({v} : Int)"

def memRArgToString (model : MemModel) : String :=
  match model with
  | .linear => "(fun (i : Int) => (i : Rat))"
  | .quadratic => "(fun (i : Int) => ((i : Rat) * (i : Rat)))"
  | .constOne => "(fun (_ : Int) => (1 : Rat))"

def memIArgToString (model : MemModel) : String :=
  match model with
  | .linear => "(fun (i : Int) => i)"
  | .quadratic => "(fun (i : Int) => i * i)"
  | .constOne => "(fun (_ : Int) => 1)"

def bindingArgToString (o : Oblig) (found : CexFound) (b : Binding) : String :=
  match b.ty with
  | .int =>
    match lookupIntEnv found.intEnv b.name with
    | some v => intArgToString v
    | none => "0"
  | .rat =>
    match lookupRatEnv found.ratEnv b.name with
    | some r => ratLit r
    | none => "(0 : Rat)"
  | .memR => memRArgToString found.model
  | .memI => memIArgToString found.model

/- Substitute the concrete model into the obligation formulas and turn all
memory loads into concrete rational/integer constants. -/
mutual
partial def closeLoadsI (env : ConcEnv) (model : MemModel) : ExprI → ExprI
  | .const n => .const n
  | .var v => .var v
  | .add a b => .add (closeLoadsI env model a) (closeLoadsI env model b)
  | .sub a b => .sub (closeLoadsI env model a) (closeLoadsI env model b)
  | .mul a b => .mul (closeLoadsI env model a) (closeLoadsI env model b)
  | .neg a => .neg (closeLoadsI env model a)
  | .ediv a b => .ediv (closeLoadsI env model a) (closeLoadsI env model b)
  | .emod a b => .emod (closeLoadsI env model a) (closeLoadsI env model b)
  | .ite c a b => .ite (closeLoadsB env model c) (closeLoadsI env model a) (closeLoadsI env model b)
  | .loadI buf idx =>
    let idx' := closeLoadsI env model idx
    match evalI? env idx' with
    | some n => .const (memIFun model n)
    | none => .loadI buf idx'

partial def closeLoadsR (env : ConcEnv) (model : MemModel) : ExprR → ExprR
  | .const r => .const r
  | .var v => .var v
  | .ofInt e =>
    let e' := closeLoadsI env model e
    match e' with
    | .const n => .const (n : Rat)
    | _ => .ofInt e'
  | .add a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => .const (x + y)
    | _, _ => .add a' b'
  | .sub a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => .const (x - y)
    | _, _ => .sub a' b'
  | .mul a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => .const (x * y)
    | _, _ => .mul a' b'
  | .div a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => if y == 0 then .div a' b' else .const (x / y)
    | _, _ => .div a' b'
  | .neg a =>
    let a' := closeLoadsR env model a
    match a' with
    | .const x => .const (-x)
    | _ => .neg a'
  | .abs a =>
    let a' := closeLoadsR env model a
    match a' with
    | .const x => .const (if x ≥ 0 then x else -x)
    | _ => .abs a'
  | .max a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => .const (if x ≤ y then y else x)
    | _, _ => .max a' b'
  | .min a b =>
    let a' := closeLoadsR env model a
    let b' := closeLoadsR env model b
    match a', b' with
    | .const x, .const y => .const (if x ≤ y then x else y)
    | _, _ => .min a' b'
  | .ite c a b => .ite (closeLoadsB env model c) (closeLoadsR env model a) (closeLoadsR env model b)
  | .loadR buf idx =>
    let idx' := closeLoadsI env model idx
    match evalI? env idx' with
    | some n => .const (memRFun model n)
    | none => .loadR buf idx'

partial def closeLoadsB (env : ConcEnv) (model : MemModel) : ExprB → ExprB
  | .tt => .tt
  | .ff => .ff
  | .eqI a b => .eqI (closeLoadsI env model a) (closeLoadsI env model b)
  | .neI a b => .neI (closeLoadsI env model a) (closeLoadsI env model b)
  | .ltI a b => .ltI (closeLoadsI env model a) (closeLoadsI env model b)
  | .leI a b => .leI (closeLoadsI env model a) (closeLoadsI env model b)
  | .gtI a b => .gtI (closeLoadsI env model a) (closeLoadsI env model b)
  | .geI a b => .geI (closeLoadsI env model a) (closeLoadsI env model b)
  | .eqR a b => .eqR (closeLoadsR env model a) (closeLoadsR env model b)
  | .neR a b => .neR (closeLoadsR env model a) (closeLoadsR env model b)
  | .ltR a b => .ltR (closeLoadsR env model a) (closeLoadsR env model b)
  | .leR a b => .leR (closeLoadsR env model a) (closeLoadsR env model b)
  | .gtR a b => .gtR (closeLoadsR env model a) (closeLoadsR env model b)
  | .geR a b => .geR (closeLoadsR env model a) (closeLoadsR env model b)
  | .and a b => .and (closeLoadsB env model a) (closeLoadsB env model b)
  | .or a b => .or (closeLoadsB env model a) (closeLoadsB env model b)
  | .not a => .not (closeLoadsB env model a)
end

def Oblig.bindingSubst (o : Oblig) (found : CexFound) :
    List (String × ExprI) × List (String × ExprR) :=
  o.bindings.foldl (fun (acc : List (String × ExprI) × List (String × ExprR)) b =>
    match b.ty with
    | .int =>
      match lookupIntEnv found.intEnv b.name with
      | some v => (acc.1 ++ [(b.name, .const v)], acc.2)
      | none => acc
    | .rat =>
      match lookupRatEnv found.ratEnv b.name with
      | some r => (acc.1, acc.2 ++ [(b.name, .const r)])
      | none => acc
    | _ => acc) ([], [])

def Oblig.toCexLeanProof (o : Oblig) (found : CexFound) : String :=
  let env := buildConcEnv o found.model found.intEnv found.ratEnv
  let (mI, mR) := o.bindingSubst found
  let close (e : ExprB) : ExprB := closeLoadsB env found.model (substRB mI mR e)
  let assm := o.assumptions.map close
  let goal := close o.goal
  let parts := assm.map (fun a => "(" ++ ExprB.toLean a ++ ")") ++
               ["¬ (" ++ ExprB.toLean goal ++ ")"]
  let body := "(" ++ String.intercalate " ∧ " parts ++ ")"
  proofHeader ++
  s!"-- TL_COUNTEREXAMPLE {o.id} {o.kind} model={found.model.name}\n" ++
  s!"-- witness ints: {found.intEnv}; rats: {found.ratEnv}\n" ++
  s!"-- This certifies an instantiation where all assumptions hold and the goal is false.\n" ++
  s!"theorem cex_{sanitizeIdent o.id} : {body} := by\n" ++
  "  decide\n"

end TileLangVerify
