import TileLangVerify.Spec
import TileLangVerify.PTX.Parser

namespace TileLangVerify

open PTX

/-- Symbolic value of a PTX virtual register. -/
inductive Val where
  | vi : ExprI → Val
  | vr : ExprR → Val
  | vp : ExprB → Val
  | vptr : String → ExprI → Val   -- buffer name + byte offset
  | vuninit : Val
  deriving Repr, Inhabited

/-- A symbolic global memory access. -/
structure Access where
  buffer : String
  index : ExprI           -- flattened element index
  dtype : DType
  isWrite : Bool
  writeVal : Option Val
  alignCond : Option ExprB
  deriving Repr, Inhabited

structure PathResult where
  pc : ExprB
  accesses : List Access  -- all reads and writes in execution order
  deriving Repr, Inhabited

structure SymState where
  regs : List (String × Val)
  pc : ExprB
  accesses : List Access
  deriving Repr, Inhabited

def lookupReg (regs : List (String × Val)) (name : String) : Option Val :=
  match regs.find? (fun p => p.1 == name) with
  | some p => some p.2
  | none => none

def setReg (regs : List (String × Val)) (name : String) (v : Val) : List (String × Val) :=
  (name, v) :: regs.filter (fun p => p.1 != name)

def asInt (v : Val) (what : String) : Except String ExprI :=
  match v with
  | .vi e => .ok e
  | .vuninit => .error s!"{what}: use of uninitialized register"
  | _ => .error s!"{what}: expected integer value"

def asRatCoerce (v : Val) (what : String) : Except String ExprR :=
  match v with
  | .vr e => .ok e
  | .vi (.const n) => .ok (.const (n : Rat))
  | .vuninit => .error s!"{what}: use of uninitialized register"
  | _ => .error s!"{what}: expected floating-point value"

def asPred (v : Val) (what : String) : Except String ExprB :=
  match v with
  | .vp e => .ok e
  | .vuninit => .error s!"{what}: use of uninitialized predicate register"
  | _ => .error s!"{what}: expected predicate value"

def specialRegVal (spec : SpecMeta) (name : String) : Except String Val :=
  match name with
  | "%tid.x" => .ok (.vi (.var (threadVarId "tid_x")))
  | "%tid.y" => .ok (.vi (.var (threadVarId "tid_y")))
  | "%tid.z" => .ok (.vi (.var (threadVarId "tid_z")))
  | "%ctaid.x" => .ok (.vi (.var (threadVarId "ctaid_x")))
  | "%ctaid.y" => .ok (.vi (.var (threadVarId "ctaid_y")))
  | "%ctaid.z" => .ok (.vi (.var (threadVarId "ctaid_z")))
  | "%ntid.x" => .ok (.vi (.const spec.launch.blockX))
  | "%ntid.y" => .ok (.vi (.const spec.launch.blockY))
  | "%ntid.z" => .ok (.vi (.const spec.launch.blockZ))
  | "%nctaid.x" => .ok (.vi spec.launch.gridX)
  | "%nctaid.y" => .ok (.vi spec.launch.gridY)
  | "%nctaid.z" => .ok (.vi spec.launch.gridZ)
  | _ => .error s!"unsupported special register '{name}'"

def evalOperand (spec : SpecMeta) (regs : List (String × Val)) (o : PTX.Operand) :
    Except String Val :=
  match o with
  | .reg name =>
    match lookupReg regs name with
    | some v => .ok v
    | none =>
      if name.startsWith "%" then specialRegVal spec name
      else .error s!"use of undeclared register '{name}'"
  | .immI n => .ok (.vi (.const n))
  | .immR r => .ok (.vr (.const r))
  | .ident n => .error s!"unexpected identifier operand '{n}'"
  | .memReg _ _ => .error "memory operand where value expected"
  | .memSym _ => .error "memory symbol operand where value expected"

def findParamIndex (prog : PTX.Program) (pname : String) : Option Nat :=
  let rec go (ps : List PTX.Param) (i : Nat) : Option Nat :=
    match ps with
    | [] => none
    | p :: rest => if p.name == pname then some i else go rest (i + 1)
  go prog.params 0

def describePty (ty : PTy) : String :=
  match ty with
  | .pred => "pred"
  | .b8 => "b8" | .b16 => "b16" | .b32 => "b32" | .b64 => "b64"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
  | .s8 => "s8" | .s16 => "s16" | .s32 => "s32" | .s64 => "s64"
  | .f16 => "f16" | .f32 => "f32" | .f64 => "f64"

def resolveParam (spec : SpecMeta) (prog : PTX.Program) (ty : PTy) (pname : String) :
    Except String Val := do
  let idx ← match findParamIndex prog pname with
    | some i => pure i
    | none => throw s!"ld.param: unknown parameter '{pname}'"
  let ref ← match spec.ptxParams[idx]? with
    | some r => pure r
    | none => throw s!"ld.param: no metadata binding for parameter index {idx} ('{pname}')"
  match spec.tensor? ref with
  | some td =>
    if ty.bytes != 8 then
      .error s!"ld.param '{pname}': expected 64-bit pointer load, got {describePty ty}"
    else .ok (.vptr td.name (.const 0))
  | none =>
    match spec.scalar? ref with
    | some sc =>
      let isF := ty.isFloat
      if sc.isFloat != isF then
        .error s!"ld.param '{pname}': scalar '{ref}' float={sc.isFloat} does not match load type {describePty ty}"
      else if sc.isFloat then .ok (.vr (.var sc.leanId))
      else .ok (.vi (.var sc.leanId))
    | none =>
      if spec.symbol? ref then
        -- A dynamic-shape / integer kernel parameter.
        .ok (.vi (.var (globalVarId ref)))
      else
        .error s!"ld.param: metadata reference '{ref}' is neither a tensor, scalar, nor symbol"

/-- Resolve a pointer address operand to (buffer name, byte offset). -/
def evalAddress (spec : SpecMeta) (regs : List (String × Val)) (addr : Address) :
    Except String (String × ExprI) := do
  match addr with
  | .regOff reg off =>
    let v ← match lookupReg regs reg with
      | some v => pure v
      | none =>
        if reg.startsWith "%" then
          match specialRegVal spec reg with
          | .ok v => pure v
          | .error _ => throw s!"memory address register '{reg}' is not defined"
        else throw s!"memory address register '{reg}' is not defined"
    match v with
    | .vptr base byteOff => pure (base, ExprI.addC byteOff (.const off))
    | .vuninit => throw s!"memory address register '{reg}' is uninitialized"
    | _ => throw s!"memory address register '{reg}' does not hold a pointer"

/-- Convert a byte offset to an element index, returning an optional alignment condition. -/
def indexFromByteOffset (width : Nat) (byteOff : ExprI) :
    ExprI × Option ExprB :=
  let w : Int := (width : Int)
  match asMultipleOf w byteOff with
  | some idx => (idx, none)
  | none =>
    let idx := ExprI.edivC byteOff (.const w)
    let align := ExprB.eqIC (ExprI.emodC byteOff (.const w)) (.const 0)
    (idx, some align)

def makeMemAccess (spec : SpecMeta) (base : String) (ty : PTy) (byteOff : ExprI)
    (isWrite : Bool) (writeVal : Option Val) : Except String (Access × ExprI) := do
  let td ← match spec.tensor? base with
    | some t => pure t
    | none => throw s!"memory access through unknown buffer pointer (base '{base}')"
  if ty.bytes != td.dtype.bytes then
    throw s!"access width mismatch for buffer '{base}': PTX type {describePty ty} is {ty.bytes} bytes, tensor dtype is {td.dtype.bytes} bytes"
  let (idx, alignCond) := indexFromByteOffset td.dtype.bytes byteOff
  match writeVal with
  | some v =>
    if td.dtype.isFloat then
      match v with
      | .vr _ => pure ({ buffer := base, index := idx, dtype := td.dtype,
                          isWrite := isWrite, writeVal := writeVal, alignCond := alignCond }, idx)
      | _ => throw s!"store to floating tensor '{base}' has non-floating value"
    else
      match v with
      | .vi _ => pure ({ buffer := base, index := idx, dtype := td.dtype,
                         isWrite := isWrite, writeVal := writeVal, alignCond := alignCond }, idx)
      | _ => throw s!"store to integer tensor '{base}' has non-integer value"
  | none =>
    if isWrite then throw s!"internal: write access without value"
    else pure ({ buffer := base, index := idx, dtype := td.dtype,
                 isWrite := false, writeVal := none, alignCond := alignCond }, idx)

def isFloatTy (ty : PTy) : Bool := ty.isFloat

def loadValueFor (spec : SpecMeta) (base : String) (ty : PTy) (idx : ExprI) :
    Except String Val := do
  -- The tensor's dtype decides the value domain (helpers/types must agree in width).
  let td ← match spec.tensor? base with
    | some t => pure t
    | none => throw s!"load from unknown buffer '{base}'"
  if ty.bytes != td.dtype.bytes then
    throw s!"load width mismatch for buffer '{base}'"
  if td.dtype.isFloat then .ok (.vr (.loadR base idx))
  else .ok (.vi (.loadI base idx))

/-- Symbolic semantics of a single non-control-flow PTX instruction. -/
def applyInstr (spec : SpecMeta) (prog : PTX.Program) (st : SymState) (instr : PTX.Instr) :
    Except String SymState := do
  match instr with
  | .mov ty dst src =>
    let v ← evalOperand spec st.regs src
    let v' ← if ty.isFloat then
        match v with
        | .vr _ => pure v
        | .vi (.const n) => pure (.vr (.const (n : Rat)))
        | .vi _ => throw "mov to float register from non-constant integer value"
        | .vp _ => throw "mov to float register from predicate"
        | _ => pure v
      else pure v
    pure { st with regs := setReg st.regs dst v' }
  | .ldParam ty dst pname =>
    let v ← resolveParam spec prog ty pname
    pure { st with regs := setReg st.regs dst v }
  | .ldGlobal ty dst addr =>
    let (base, byteOff) ← evalAddress spec st.regs addr
    let (acc, _) ← makeMemAccess spec base ty byteOff false none
    let v ← loadValueFor spec base ty acc.index
    pure { st with regs := setReg st.regs dst v, accesses := acc :: st.accesses }
  | .stGlobal ty addr src =>
    let (base, byteOff) ← evalAddress spec st.regs addr
    let v ← evalOperand spec st.regs src
    let v' ← match v with
      | .vi (.const n) => pure (.vr (.const (n : Rat)))  -- only used if buffer float; checked below
      | _ => pure v
    -- Try float buffer first; makeMemAccess validates typed values.
    let td := spec.tensor? base
    match td with
    | some t =>
      let vfinal := if t.dtype.isFloat then v' else v
      let (acc, _) ← makeMemAccess spec base ty byteOff true (some vfinal)
      pure { st with accesses := acc :: st.accesses }
    | none => throw s!"store through unknown buffer pointer (base '{base}')"
  | .add ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "add.f"
        let y ← asRatCoerce vb "add.f"
        pure (.vr (ExprR.addC x y))
      else
        match va, vb with
        | .vi x, .vi y => pure (.vi (ExprI.addC x y))
        | .vptr base off, .vi y => pure (.vptr base (ExprI.addC off y))
        | .vi x, .vptr base off => pure (.vptr base (ExprI.addC off x))
        | _, _ => throw "add: unsupported operand combination"
    pure { st with regs := setReg st.regs dst v }
  | .sub ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "sub.f"
        let y ← asRatCoerce vb "sub.f"
        pure (.vr (ExprR.subC x y))
      else
        match va, vb with
        | .vi x, .vi y => pure (.vi (ExprI.subC x y))
        | .vptr base off, .vi y => pure (.vptr base (ExprI.subC off y))
        | _, _ => throw "sub: unsupported operand combination"
    pure { st with regs := setReg st.regs dst v }
  | .mulLo ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "mul.f"
        let y ← asRatCoerce vb "mul.f"
        pure (.vr (ExprR.mulC x y))
      else
        let x ← asInt va "mul"
        let y ← asInt vb "mul"
        pure (.vi (ExprI.mulC x y))
    pure { st with regs := setReg st.regs dst v }
  | .mulWide ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let x ← asInt va "mul.wide"
    let y ← asInt vb "mul.wide"
    pure { st with regs := setReg st.regs dst (.vi (ExprI.mulC x y)) }
  | .madLo ty dst a b c =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let vc ← evalOperand spec st.regs c
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "mad.f"
        let y ← asRatCoerce vb "mad.f"
        let z ← asRatCoerce vc "mad.f"
        pure (.vr (ExprR.addC (ExprR.mulC x y) z))
      else
        let x ← asInt va "mad"
        let y ← asInt vb "mad"
        match vc with
        | .vi z => pure (.vi (ExprI.addC (ExprI.mulC x y) z))
        | .vptr base off => pure (.vptr base (ExprI.addC off (ExprI.mulC x y)))
        | _ => throw "mad.lo: unsupported third operand"
    pure { st with regs := setReg st.regs dst v }
  | .madWide ty dst a b c =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let vc ← evalOperand spec st.regs c
    let x ← asInt va "mad.wide"
    let y ← asInt vb "mad.wide"
    let prod := ExprI.mulC x y
    let v ← match vc with
        | .vi z => pure (.vi (ExprI.addC prod z))
        | .vptr base off => pure (.vptr base (ExprI.addC off prod))
        | _ => throw "mad.wide: unsupported third operand"
    pure { st with regs := setReg st.regs dst v }
  | .fma ty dst a b c =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let vc ← evalOperand spec st.regs c
    let x ← asRatCoerce va "fma"
    let y ← asRatCoerce vb "fma"
    let z ← asRatCoerce vc "fma"
    pure { st with regs := setReg st.regs dst (.vr (ExprR.addC (ExprR.mulC x y) z)) }
  | .fmax ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "max"
        let y ← asRatCoerce vb "max"
        pure (.vr (.max x y))
      else
        let x ← asInt va "max"
        let y ← asInt vb "max"
        pure (.vi (.ite (.leI x y) y x))
    pure { st with regs := setReg st.regs dst v }
  | .fmin ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "min"
        let y ← asRatCoerce vb "min"
        pure (.vr (.min x y))
      else
        let x ← asInt va "min"
        let y ← asInt vb "min"
        pure (.vi (.ite (.leI x y) x y))
    pure { st with regs := setReg st.regs dst v }
  | .neg ty dst a =>
    let va ← evalOperand spec st.regs a
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "neg"
        pure (.vr (ExprR.negC x))
      else
        let x ← asInt va "neg"
        pure (.vi (ExprI.negC x))
    pure { st with regs := setReg st.regs dst v }
  | .fabs ty dst a =>
    let va ← evalOperand spec st.regs a
    let x ← asRatCoerce va "abs"
    pure { st with regs := setReg st.regs dst (.vr (.abs x)) }
  | .setp ty cmp dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let cond ← if ty.isFloat then
        let x ← asRatCoerce va "setp.f"
        let y ← asRatCoerce vb "setp.f"
        match cmp with
        | .eq => pure (.eqR x y)
        | .ne => pure (.neR x y)
        | .lt => pure (.ltR x y)
        | .le => pure (.leR x y)
        | .gt => pure (.gtR x y)
        | .ge => pure (.geR x y)
      else
        let x ← asInt va "setp"
        let y ← asInt vb "setp"
        match cmp with
        | .eq => pure (.eqI x y)
        | .ne => pure (.neI x y)
        | .lt => pure (.ltI x y)
        | .le => pure (.leI x y)
        | .gt => pure (.gtI x y)
        | .ge => pure (.geI x y)
    pure { st with regs := setReg st.regs dst (.vp cond) }
  | .selp ty dst a b p =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let predVal ←
      if p.startsWith "!" then
        let base := dropStr p 1
        match lookupReg st.regs base with
        | some v =>
          match v with
          | .vp c => pure (.vp (ExprB.notC c))
          | _ => throw s!"selp: register '{base}' is not a predicate"
        | none => throw s!"selp: undefined predicate register '{base}'"
      else
        match lookupReg st.regs p with
        | some v =>
          match v with
          | .vp c => pure (.vp c)
          | _ => throw s!"selp: register '{p}' is not a predicate"
        | none =>
          if p.startsWith "%" then
            -- predicate immediate operands are not supported; special regs aren't predicates
            throw s!"selp: undefined predicate register '{p}'"
          else throw s!"selp: undefined predicate register '{p}'"
    let cond ← asPred predVal "selp"
    let v ← if ty.isFloat then
        let x ← asRatCoerce va "selp.f"
        let y ← asRatCoerce vb "selp.f"
        pure (.vr (.ite cond x y))
      else
        let x ← asInt va "selp"
        let y ← asInt vb "selp"
        pure (.vi (.ite cond x y))
    pure { st with regs := setReg st.regs dst v }
  | .shl ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let x ← asInt va "shl"
    let n ← asInt vb "shl"
    match n with
    | .const k =>
      if k < 0 || k ≥ 64 then throw "shl: shift amount out of range"
      else pure { st with regs := setReg st.regs dst (.vi (ExprI.mulC x (.const ((2 : Int) ^ k.toNat)))) }
    | _ => throw "shl: only constant shift amounts are supported"
  | .shr ty dst a b =>
    let va ← evalOperand spec st.regs a
    let vb ← evalOperand spec st.regs b
    let x ← asInt va "shr"
    let n ← asInt vb "shr"
    match n with
    | .const k =>
      if k < 0 || k ≥ 64 then throw "shr: shift amount out of range"
      else
        let p : Int := (2 : Int) ^ k.toNat
        pure { st with regs := setReg st.regs dst (.vi (ExprI.edivC x (.const p))) }
    | _ => throw "shr: only constant shift amounts are supported"
  | .cvt ty dst src =>
    let v ← evalOperand spec st.regs src
    let v' ← if ty.isFloat then
        let r ← asRatCoerce v "cvt"
        pure (.vr r)
      else
        let i ← asInt v "cvt"
        pure (.vi i)
    pure { st with regs := setReg st.regs dst v' }
  | .cvtSat ty dst src =>
    if !ty.isFloat then throw "cvt.sat: only floating-point saturation is supported"
    else
      let v ← evalOperand spec st.regs src
      let x ← asRatCoerce v "cvt.sat"
      let clamped := (.min (.max x (.const 0)) (.const 1))
      pure { st with regs := setReg st.regs dst (.vr clamped) }
  | .cvta ty dst src =>
    let v ← evalOperand spec st.regs src
    let v' ← match v with
      | .vptr base off => pure (.vptr base off)
      | .vi e => pure (.vi e)
      | _ => throw "cvta: unsupported operand value"
    pure { st with regs := setReg st.regs dst v' }
  | .bra _ => .error "internal: branch passed to applyInstr"
  | .ret => .error "internal: ret passed to applyInstr"
  | .nop => pure st

def findLabelIndex (stmts : List PTX.Stmt) (label : String) : Option Nat :=
  let rec go (ss : List PTX.Stmt) (i : Nat) : Option Nat :=
    match ss with
    | [] => none
    | .label n :: rest => if n == label then some i else go rest (i + 1)
    | _ :: rest => go rest (i + 1)
  go stmts 0

def predGuardCond (st : SymState) (g : Guard) : Except String ExprB := do
  match lookupReg st.regs g.pred with
  | some (.vp c) => pure (if g.negated then ExprB.notC c else c)
  | some _ => throw s!"guard register '{g.pred}' is not a predicate"
  | none => throw s!"guard predicate '{g.pred}' is undefined"

mutual
partial def execFrom (spec : SpecMeta) (prog : PTX.Program) (stmts : List PTX.Stmt)
    (idx : Nat) (fuel : Nat) (st : SymState) : Except String (List PathResult) :=
  match fuel with
  | 0 => .error "symbolic execution fuel exhausted (loop or excessive control flow)"
  | fuel + 1 =>
    match stmts[idx]? with
    | none => .ok [{ pc := st.pc, accesses := st.accesses.reverse }]
    | some (.label _) => execFrom spec prog stmts (idx + 1) fuel st
    | some (.instr gi) =>
      match gi.guard with
      | none => execInstr spec prog stmts idx fuel st gi.instr
      | some g =>
        match predGuardCond st g with
        | .error e => .error e
        | .ok cond =>
          let stT := { st with pc := ExprB.andC st.pc cond }
          let stF := { st with pc := ExprB.andC st.pc (ExprB.notC cond) }
          match execInstr spec prog stmts idx fuel stT gi.instr with
          | .error e => .error e
          | .ok pathsT =>
            match execFrom spec prog stmts (idx + 1) fuel stF with
            | .error e => .error e
            | .ok pathsF => .ok (pathsT ++ pathsF)

partial def execInstr (spec : SpecMeta) (prog : PTX.Program) (stmts : List PTX.Stmt)
    (idx : Nat) (fuel : Nat) (st : SymState) (instr : PTX.Instr) :
    Except String (List PathResult) :=
  match instr with
  | .bra label =>
    match findLabelIndex stmts label with
    | none => .error s!"branch to unknown label '{label}'"
    | some target =>
      if target <= idx then
        .error s!"backward branch to label '{label}' is not supported (loops require invariants)"
      else execFrom spec prog stmts target fuel st
  | .ret => .ok [{ pc := st.pc, accesses := st.accesses.reverse }]
  | _ =>
    match applyInstr spec prog st instr with
    | .error e => .error e
    | .ok st' => execFrom spec prog stmts (idx + 1) fuel st'
end

/-- Check that the metadata lines up with the parsed PTX entry. -/
def validateBinding (spec : SpecMeta) (prog : PTX.Program) : Except String Unit := do
  if prog.entry.isEmpty then throw "PTX has no entry"
  if prog.params.length != spec.ptxParams.length then
    throw s!"metadata ptx_params has {spec.ptxParams.length} entries but PTX entry '{prog.entry}' declares {prog.params.length} parameters"
  let rec checkParams (ps : List String) (i : Nat) : Except String Unit :=
    match ps with
    | [] => .ok ()
    | ref :: rest =>
      if (spec.tensor? ref).isNone && (spec.scalar? ref).isNone && (!spec.symbol? ref) then
        .error s!"ptx_params[{i}] references unknown name '{ref}'"
      else checkParams rest (i + 1)
  checkParams spec.ptxParams 0

/-- Execute a kernel symbolically for one arbitrary thread.
Returns the list of terminating paths with accumulated accesses. -/
def runKernel (spec : SpecMeta) (prog : PTX.Program) : Except String (List PathResult) := do
  validateBinding spec prog
  let paths ← execFrom spec prog prog.stmts 0 5000
    { regs := [], pc := .tt, accesses := [] }
  if paths.length > 512 then
    throw s!"symbolic execution produced {paths.length} paths (path explosion limit exceeded)"
  -- Drop paths whose condition simplified to false.
  let paths := paths.filter (fun p => p.pc != .ff)
  .ok paths

end TileLangVerify
