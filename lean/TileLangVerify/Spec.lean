import Lean.Data.Json
import TileLangVerify.Expr

namespace TileLangVerify

open Lean

def globalVarId (n : String) : String := "g_" ++ sanitizeIdent n
def scalarVarId (n : String) : String := "s_" ++ sanitizeIdent n
def coordVarId (n : String) : String := "c_" ++ sanitizeIdent n
def threadVarId (n : String) : String := "t_" ++ sanitizeIdent n

def threadVarNames : List String :=
  ["tid_x", "tid_y", "tid_z", "ctaid_x", "ctaid_y", "ctaid_z"]

structure TensorMeta where
  name : String
  dtype : DType
  dims : List ExprI
  readable : Bool
  writable : Bool
  deriving Repr, BEq, Inhabited

structure ScalarMeta where
  name : String
  isFloat : Bool
  leanId : String
  deriving Repr, BEq, Inhabited

structure LaunchMeta where
  blockX : Int
  blockY : Int
  blockZ : Int
  gridX : ExprI
  gridY : ExprI
  gridZ : ExprI
  deriving Repr, BEq, Inhabited

structure OutputSpec where
  tensor : String
  coords : List String          -- logical coordinate names
  coordVars : List String       -- Lean variable ids ("c_...")
  math : ExprR
  atol : Rat
  rtol : Rat
  witness : List (String × ExprI)  -- logical thread var -> witness expr
  deriving Repr, Inhabited

structure SpecMeta where
  name : String
  symbols : List String
  scalars : List ScalarMeta
  tensors : List TensorMeta
  ptxParams : List String
  launch : LaunchMeta
  requires : List ExprB
  outputs : List OutputSpec
  deriving Repr, Inhabited

def SpecMeta.tensor? (sp : SpecMeta) (name : String) : Option TensorMeta :=
  sp.tensors.find? (fun t => t.name == name)

def SpecMeta.scalar? (sp : SpecMeta) (name : String) : Option ScalarMeta :=
  sp.scalars.find? (fun s => s.name == name)

def SpecMeta.symbol? (sp : SpecMeta) (name : String) : Bool :=
  sp.symbols.contains name

def TensorMeta.sizeExpr (t : TensorMeta) : ExprI :=
  match t.dims with
  | [] => .const 1
  | d :: ds => ds.foldl (fun acc d' => ExprI.mulC acc d') d

/-- Flatten row-major tensor indices into a linear element index. -/
def TensorMeta.flatten (t : TensorMeta) (idx : List ExprI) : Except String ExprI :=
  if idx.length != t.dims.length then
    .error s!"tensor '{t.name}': expected {t.dims.length} indices, got {idx.length}"
  else
    match idx, t.dims with
    | [], [] => .ok (.const 0)
    | i :: is, _ :: ds =>
      -- Horner: column-major? Row-major: ((i0 * d1 + i1) * d2 + ...)
      let rec go (acc : ExprI) (is : List ExprI) (ds : List ExprI) : ExprI :=
        match is, ds with
        | [], _ => acc
        | i' :: is', d' :: ds' => go (ExprI.addC (ExprI.mulC acc d') i') is' ds'
        | i' :: is', [] => go (ExprI.addC acc i') is' []
      let restDims := t.dims.drop 1
      .ok (go i is restDims)
    | _, _ => .error s!"tensor '{t.name}': rank mismatch"

------------------------------------------------------------------------
-- JSON helpers
------------------------------------------------------------------------

def jsonStr (j : Json) (what : String) : Except String String :=
  match j.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"expected string for {what}"

def jsonInt (j : Json) (what : String) : Except String Int :=
  match j.getInt? with
  | .ok n => .ok n
  | .error _ => .error s!"expected integer for {what}"

def jsonArr (j : Json) (what : String) : Except String (List Json) :=
  match j.getArr? with
  | .ok a => .ok a.toList
  | .error _ => .error s!"expected array for {what}"

def jsonField (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing JSON field '{k}'"

def jsonOptField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => some v
  | .error _ => none

def jsonObjFields (j : Json) : Except String (List (String × Json)) :=
  match j.getObj? with
  | .ok o => .ok o.toList
  | .error _ => .error "expected JSON object"

def parseRatJson (j : Json) (what : String) : Except String Rat :=
  match j.getInt? with
  | .ok n => .ok (n : Rat)
  | .error _ =>
    match j.getObjVal? "n", j.getObjVal? "d" with
    | .ok nj, .ok dj =>
      match nj.getInt?, dj.getInt? with
      | .ok n, .ok d =>
        if d == 0 then .error s!"zero denominator for {what}"
        else .ok ((n : Rat) / (d : Rat))
      | _, _ => .error s!"bad rational for {what}"
    | _, _ =>
      match j.getStr? with
      | .ok s =>
        -- decimal / fraction strings such as "0", "1/100", "0.01"
        match s.splitOn "/" with
        | [a, b] =>
          match a.toInt?, b.toInt? with
          | some x, some y => if y == 0 then .error s!"zero denominator for {what}"
                             else .ok ((x : Rat) / (y : Rat))
          | _, _ => .error s!"bad rational string '{s}' for {what}"
        | _ => .error s!"unsupported rational string '{s}' for {what}"
      | .error _ => .error s!"bad rational JSON for {what}"

------------------------------------------------------------------------
-- Spec expression JSON parsing
------------------------------------------------------------------------

structure Scope where
  intVars : List (String × String) -- logical name -> Lean identifier
  ratVars : List (String × String)
  tensors : List TensorMeta

inductive SVal where
  | i : ExprI → SVal
  | r : ExprR → SVal
  | b : ExprB → SVal
  deriving Repr, Inhabited

def lookupName (l : List (String × String)) (n : String) : Option String :=
  match l.find? (fun p => p.1 == n) with
  | some p => some p.2
  | none => none

mutual
partial def parseIntJson (scope : Scope) (j : Json) : Except String ExprI :=
  match j.getObjVal? "op" with
  | .error _ => .error "expression JSON missing 'op'"
  | .ok opj =>
    match opj.getStr? with
    | .error _ => .error "expression 'op' must be a string"
    | .ok op =>
      match op with
      | "int" =>
        match jsonField j "v" with
        | .error e => .error e
        | .ok vj => do
          let v ← jsonInt vj "int literal"
          .ok (.const v)
      | "var" =>
        match jsonField j "name" with
        | .error e => .error e
        | .ok nj =>
          match jsonStr nj "var.name" with
          | .error e => .error e
          | .ok n =>
            match lookupName scope.intVars n with
            | some id => .ok (.var id)
            | none =>
              match lookupName scope.ratVars n with
              | some _ => .error s!"variable '{n}' is floating-point, expected integer"
              | none => .error s!"unknown integer variable '{n}'"
      | "load" =>
        match parseLoadJson scope j with
        | .error e => .error e
        | .ok (.i e) => .ok e
        | .ok _ => .error "load of non-integer tensor in integer context"
      | "neg" => do
        let e ← parseUnaryInt scope j
        .ok (ExprI.negC e)
      | "add" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y => .ok (ExprI.addC x y)
        | _, _ => .error "add expects integer operands"
      | "sub" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y => .ok (ExprI.subC x y)
        | _, _ => .error "sub expects integer operands"
      | "mul" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y => .ok (ExprI.mulC x y)
        | _, _ => .error "mul expects integer operands"
      | "div" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y => .ok (ExprI.edivC x y)
        | _, _ => .error "div expects integer operands"
      | "mod" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y => .ok (ExprI.emodC x y)
        | _, _ => .error "mod expects integer operands"
      | "ite" => do
        let c ← parseCondJson scope j
        let (a, b) ← parseBinaryJsonAt scope j 1 2
        match a, b with
        | .i x, .i y => .ok (.ite c x y)
        | _, _ => .error "ite branches must both be integer"
      | _ => .error s!"unsupported integer expression op '{op}'"

partial def parseRatJsonExpr (scope : Scope) (j : Json) : Except String ExprR :=
  match j.getObjVal? "op" with
  | .error _ => .error "expression JSON missing 'op'"
  | .ok opj =>
    match opj.getStr? with
    | .error _ => .error "expression 'op' must be a string"
    | .ok op =>
      match op with
      | "rat" => do
        let n ← jsonField j "n" >>= (fun v => jsonInt v "rat.n")
        let d ← jsonField j "d" >>= (fun v => jsonInt v "rat.d")
        if d == 0 then .error "zero denominator in rational literal"
        else .ok (.const ((n : Rat) / (d : Rat)))
      | "int" => do
        let v ← jsonField j "v" >>= (fun v => jsonInt v "int literal")
        .ok (.const (v : Rat))
      | "var" => do
        let n ← jsonField j "name" >>= (fun v => jsonStr v "var.name")
        match lookupName scope.ratVars n with
        | some id => .ok (.var id)
        | none =>
          match lookupName scope.intVars n with
          | some id => .ok (.ofInt (.var id))
          | none => .error s!"unknown floating-point variable '{n}'"
      | "load" => do
        let v ← parseLoadJson scope j
        match v with
        | .r e => .ok e
        | .i e => .ok (.ofInt e)
        | .b _ => .error "load produced a predicate"
      | "neg" => do
        let e ← parseRatJsonExpr scope (← jsonUnaryArg j)
        .ok (ExprR.negC e)
      | "abs" => do
        let e ← parseRatJsonExpr scope (← jsonUnaryArg j)
        .ok (.abs e)
      | "add" | "sub" | "mul" | "div" | "max" | "min" => do
        let (a, b) ← parseBinaryRat scope j
        match op with
        | "add" => .ok (ExprR.addC a b)
        | "sub" => .ok (ExprR.subC a b)
        | "mul" => .ok (ExprR.mulC a b)
        | "div" => .ok (.div a b)
        | "max" => .ok (.max a b)
        | _ => .ok (.min a b)
      | "ite" => do
        let c ← parseCondJson scope j
        let a ← parseRatJsonExpr scope (← jsonArgAt j 1)
        let b ← parseRatJsonExpr scope (← jsonArgAt j 2)
        .ok (.ite c a b)
      | _ => .error s!"unsupported floating-point expression op '{op}'"

partial def parseBoolJson (scope : Scope) (j : Json) : Except String ExprB :=
  match j.getObjVal? "op" with
  | .error _ => .error "expression JSON missing 'op'"
  | .ok opj =>
    match opj.getStr? with
    | .error _ => .error "expression 'op' must be a string"
    | .ok op =>
      match op with
      | "true" => .ok .tt
      | "false" => .ok .ff
      | "and" | "or" => do
        let (a, b) ← parseBinaryBoolScope scope j
        if op == "and" then .ok (ExprB.andC a b) else .ok (ExprB.orC a b)
      | "not" => do
        let a ← parseBoolJson scope (← jsonUnaryArg j)
        .ok (ExprB.notC a)
      | "ite" => do
        let c ← parseBoolJson scope (← jsonArgAt j 0)
        let a ← parseBoolJson scope (← jsonArgAt j 1)
        let b ← parseBoolJson scope (← jsonArgAt j 2)
        .ok (ExprB.andC (ExprB.orC (ExprB.andC c a) (ExprB.andC (ExprB.notC c) b)) .tt)
      | "eq" | "ne" | "lt" | "le" | "gt" | "ge" => do
        let a ← parseAnyJson scope (← jsonArgAt j 0)
        let b ← parseAnyJson scope (← jsonArgAt j 1)
        match a, b with
        | .i x, .i y =>
          match op with
          | "eq" => .ok (ExprB.eqIC x y)
          | "ne" => .ok (.neI x y)
          | "lt" => .ok (ExprB.ltIC x y)
          | "le" => .ok (ExprB.leIC x y)
          | "gt" => .ok (.gtI x y)
          | _ => .ok (.geI x y)
        | .r x, .r y =>
          match op with
          | "eq" => .ok (.eqR x y)
          | "ne" => .ok (.neR x y)
          | "lt" => .ok (.ltR x y)
          | "le" => .ok (.leR x y)
          | "gt" => .ok (.gtR x y)
          | _ => .ok (.geR x y)
        | _, _ => .error s!"comparison '{op}' expects operands of matching numeric types"
      | "int" | "rat" | "var" | "load" | "add" | "sub" | "mul" | "div" | "mod" |
        "neg" | "abs" | "max" | "min" =>
        -- allow numeric expression in boolean context? reject for clarity
        .error s!"expected boolean expression, found numeric op '{op}'"
      | _ => .error s!"unsupported boolean expression op '{op}'"

partial def parseAnyJson (scope : Scope) (j : Json) : Except String SVal :=
  match j.getObjVal? "op" with
  | .error _ => .error "expression JSON missing 'op'"
  | .ok opj =>
    match opj.getStr? with
    | .error _ => .error "expression 'op' must be a string"
    | .ok op =>
      match op with
      | "int" | "mod" => do
        let e ← parseIntJson scope j
        .ok (.i e)
      | "rat" => do
        let e ← parseRatJsonExpr scope j
        .ok (.r e)
      | "var" =>
        let n := (match jsonOptField j "name" >>= fun v => v.getStr?.toOption with
                  | some s => s | none => "")
        match lookupName scope.intVars n with
        | some id => .ok (.i (.var id))
        | none =>
          match lookupName scope.ratVars n with
          | some id => .ok (.r (.var id))
          | none => .error s!"unknown variable '{n}'"
      | "load" => parseLoadJson scope j
      | "add" | "sub" | "mul" | "div" | "max" | "min" => do
        let (a, b) ← parseBinaryJson scope j
        match a, b with
        | .i x, .i y =>
          match op with
          | "add" => .ok (.i (ExprI.addC x y))
          | "sub" => .ok (.i (ExprI.subC x y))
          | "mul" => .ok (.i (ExprI.mulC x y))
          | "div" => .ok (.i (ExprI.edivC x y))
          | "max" => .ok (.i (.ite (.leI x y) y x))
          | _ => .ok (.i (.ite (.leI x y) x y))
        | .r x, .r y =>
          match op with
          | "add" => .ok (.r (ExprR.addC x y))
          | "sub" => .ok (.r (ExprR.subC x y))
          | "mul" => .ok (.r (ExprR.mulC x y))
          | "div" => .ok (.r (.div x y))
          | "max" => .ok (.r (.max x y))
          | _ => .ok (.r (.min x y))
        | _, _ => .error s!"'{op}' expects operands of matching numeric types"
      | "neg" => do
        let a ← parseAnyJson scope (← jsonUnaryArg j)
        match a with
        | .i x => .ok (.i (ExprI.negC x))
        | .r x => .ok (.r (ExprR.negC x))
        | .b _ => .error "neg expects numeric operand"
      | "abs" => do
        let a ← parseAnyJson scope (← jsonUnaryArg j)
        match a with
        | .r x => .ok (.r (.abs x))
        | .i x => .ok (.i (.ite (.ltI x (.const 0)) (ExprI.negC x) x))
        | .b _ => .error "abs expects numeric operand"
      | "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "and" | "or" | "not" => do
        let b ← parseBoolJson scope j
        .ok (.b b)
      | "ite" => do
        let c ← parseBoolJson scope j
        let a ← parseAnyJson scope (← jsonArgAt j 1)
        let b ← parseAnyJson scope (← jsonArgAt j 2)
        match a, b with
        | .i x, .i y => .ok (.i (.ite c x y))
        | .r x, .r y => .ok (.r (.ite c x y))
        | .b x, .b y =>
          .ok (.b (ExprB.andC (ExprB.orC (ExprB.andC c x) (ExprB.andC (ExprB.notC c) y)) .tt))
        | _, _ => .error "ite branches have mismatched types"
      | _ => .error s!"unsupported expression op '{op}'"

partial def parseLoadJson (scope : Scope) (j : Json) : Except String SVal := do
  let name ← jsonField j "tensor" >>= (fun v => jsonStr v "load.tensor")
  let idxJson ← jsonField j "indices" >>= (fun v => jsonArr v "load.indices")
  let td ← match scope.tensors.find? (fun t => t.name == name) with
    | some t => .ok t
    | none => .error s!"load from unknown tensor '{name}'"
  let idx ← idxJson.mapM (parseIntJson scope)
  let flat ← td.flatten idx
  match td.dtype with
  | .f16 | .bf16 | .f32 | .f64 => .ok (.r (.loadR name flat))
  | .bool => .error "boolean tensors are not supported"
  | _ => .ok (.i (.loadI name flat))

partial def jsonArgAt (j : Json) (i : Nat) : Except String Json := do
  let arr ← jsonField j "args" >>= (fun v => jsonArr v "args")
  match arr[i]? with
  | some x => .ok x
  | none => .error s!"expression missing argument {i}"

partial def jsonUnaryArg (j : Json) : Except String Json := do
  let arr ← jsonField j "args" >>= (fun v => jsonArr v "args")
  match arr with
  | [x] => .ok x
  | _ => .error "expected exactly one argument"

partial def parseBinaryJsonAt (scope : Scope) (j : Json) (i1 i2 : Nat) :
    Except String (SVal × SVal) := do
  let a ← parseAnyJson scope (← jsonArgAt j i1)
  let b ← parseAnyJson scope (← jsonArgAt j i2)
  .ok (a, b)

partial def parseBinaryJson (scope : Scope) (j : Json) : Except String (SVal × SVal) :=
  parseBinaryJsonAt scope j 0 1

partial def parseUnaryInt (scope : Scope) (j : Json) : Except String ExprI := do
  let v ← parseAnyJson scope (← jsonUnaryArg j)
  match v with
  | .i e => .ok e
  | _ => .error "expected integer operand"

partial def parseCondJson (scope : Scope) (j : Json) : Except String ExprB := do
  let c ← parseBoolJson scope (← jsonArgAt j 0)
  .ok c

partial def parseBinaryRat (scope : Scope) (j : Json) : Except String (ExprR × ExprR) := do
  let a ← parseRatJsonExpr scope (← jsonArgAt j 0)
  let b ← parseRatJsonExpr scope (← jsonArgAt j 1)
  .ok (a, b)

partial def parseBinaryBoolScope (scope : Scope) (j : Json) : Except String (ExprB × ExprB) := do
  let a ← parseBoolJson scope (← jsonArgAt j 0)
  let b ← parseBoolJson scope (← jsonArgAt j 1)
  .ok (a, b)

end

------------------------------------------------------------------------
-- Top-level metadata parsing
------------------------------------------------------------------------

def parseAccessFlags (s : String) : Except String (Bool × Bool) :=
  match s with
  | "r" | "read" => .ok (true, false)
  | "w" | "write" => .ok (false, true)
  | "rw" | "readwrite" => .ok (true, true)
  | _ => .error s!"bad tensor access '{s}' (expected r, w, or rw)"

partial def parseSpecJson (j : Json) : Except String SpecMeta := do
  let name := match jsonOptField j "name" with
    | some nj => (match nj.getStr? with | .ok s => s | .error _ => "kernel")
    | none => "kernel"
  -- symbols
  let symJson ← match jsonOptField j "symbols" with
    | some sj => jsonArr sj "symbols"
    | none => pure []
  let symbols ← symJson.mapM (fun v => jsonStr v "symbols[]")
  let baseIntVars : List (String × String) :=
    symbols.map (fun n => (n, globalVarId n))
  -- scalars
  let scalarJson ← match jsonOptField j "scalars" with
    | some sj => jsonArr sj "scalars"
    | none => pure []
  let mut scalars : List ScalarMeta := []
  let mut intVars := baseIntVars
  let mut ratVars : List (String × String) := []
  for sj in scalarJson do
    let n ← jsonField sj "name" >>= (fun v => jsonStr v "scalar.name")
    let dt ← match jsonOptField sj "dtype" with
      | some _ => jsonField sj "dtype" >>= (fun v => jsonStr v "scalar.dtype")
      | none => pure "f32"
    let dtype ← match DType.parse? dt with
      | some d => pure d
      | none => throw s!"unknown scalar dtype '{dt}'"
    let id := scalarVarId n
    if dtype.isFloat then ratVars := ratVars ++ [(n, id)]
    else intVars := intVars ++ [(n, id)]
    scalars := scalars ++ [{ name := n, isFloat := dtype.isFloat, leanId := id }]
  -- tensors (shape dims may reference globals/scalars)
  let tensorJson ← match jsonOptField j "tensors" with
    | some tj => jsonArr tj "tensors"
    | none => pure []
  let dimScope : Scope := { intVars := intVars, ratVars := ratVars, tensors := [] }
  let mut tensors : List TensorMeta := []
  for tj in tensorJson do
    let tn ← jsonField tj "name" >>= (fun v => jsonStr v "tensor.name")
    let dt ← jsonField tj "dtype" >>= (fun v => jsonStr v "tensor.dtype")
    let dtype ← match DType.parse? dt with
      | some d => pure d
      | none => throw s!"unknown tensor dtype '{dt}'"
    let shapeJson ← match jsonOptField tj "shape" with
      | some shj => jsonArr shj "tensor.shape"
      | none => pure []
    let dims ← shapeJson.mapM (fun dj => parseIntJson dimScope dj)
    let accessStr := match jsonOptField tj "access" with
      | some aj => (match aj.getStr? with | .ok s => s | .error _ => "rw")
      | none => "rw"
    let (rd, wr) ← parseAccessFlags accessStr
    tensors := tensors ++ [{ name := tn, dtype := dtype, dims := dims, readable := rd, writable := wr }]
  let fullScope : Scope := { intVars := intVars, ratVars := ratVars, tensors := tensors }
  -- launch
  let launchJ := match jsonOptField j "launch" with
    | some lj => lj
    | none => Json.mkObj []
  let blockJ ← match jsonOptField launchJ "blockDim" with
    | some bj => jsonArr bj "launch.blockDim"
    | none => pure []
  let blockAt (i : Nat) : Except String Int :=
    match blockJ[i]? with
    | some v => jsonInt v s!"launch.blockDim[{i}]"
    | none => .ok 1
  let blockX ← blockAt 0
  let blockY ← blockAt 1
  let blockZ ← blockAt 2
  let gridJ ← match jsonOptField launchJ "gridDim" with
    | some gj => jsonArr gj "launch.gridDim"
    | none => pure []
  let gridAt (i : Nat) : Except String ExprI :=
    match gridJ[i]? with
    | some v => parseIntJson fullScope v
    | none => .ok (.const 1)
  let gridX ← gridAt 0
  let gridY ← gridAt 1
  let gridZ ← gridAt 2
  let launch : LaunchMeta := { blockX, blockY, blockZ, gridX, gridY, gridZ }
  -- ptx params
  let ptxPJson ← match jsonOptField j "ptx_params" with
    | some pj => jsonArr pj "ptx_params"
    | none => pure []
  let ptxParams ← ptxPJson.mapM (fun v => jsonStr v "ptx_params[]")
  -- requires
  let reqJson ← match jsonOptField j "requires" with
    | some rj => jsonArr rj "requires"
    | none => pure []
  let requires ← reqJson.mapM (parseBoolJson fullScope)
  -- outputs
  let outJson ← match jsonOptField j "outputs" with
    | some oj => jsonArr oj "outputs"
    | none => pure []
  let mut outputs : List OutputSpec := []
  for oj in outJson do
    let tn ← jsonField oj "tensor" >>= (fun v => jsonStr v "output.tensor")
    let td ← match tensors.find? (fun t => t.name == tn) with
      | some t => pure t
      | none => throw s!"output tensor '{tn}' is not declared in tensors"
    let coordsJson ← jsonField oj "coords" >>= (fun v => jsonArr v "output.coords")
    let coords ← coordsJson.mapM (fun v => jsonStr v "coord")
    if coords.length != td.dims.length then
      throw s!"output '{tn}': coords {coords.length} != tensor rank {td.dims.length}"
    let coordIds := coords.map coordVarId
    let outScope : Scope :=
      { intVars := intVars ++ coords.zip coordIds
        ratVars := ratVars
        tensors := tensors }
    let mathJ ← jsonField oj "math"
    let math ← parseRatJsonExpr outScope mathJ
    let atol ← match jsonOptField oj "atol" with
      | some aj => parseRatJson aj "atol"
      | none => pure 0
    let rtol ← match jsonOptField oj "rtol" with
      | some rj => parseRatJson rj "rtol"
      | none => pure 0
    let mut witness : List (String × ExprI) := []
    match jsonOptField oj "witness" with
    | some wj =>
      let fields ← jsonObjFields wj
      for (k, v) in fields do
        if !threadVarNames.contains k then
          throw s!"witness references unknown thread variable '{k}'"
        let e ← parseIntJson outScope v
        witness := witness ++ [(k, e)]
    | none => pure ()
    outputs := outputs ++
      [{ tensor := tn, coords := coords, coordVars := coordIds,
         math := math, atol := atol, rtol := rtol, witness := witness }]
  .ok { name := name, symbols := symbols, scalars := scalars, tensors := tensors,
        ptxParams := ptxParams, launch := launch, requires := requires, outputs := outputs }

def parseSpec (src : String) : Except String SpecMeta := do
  let j ← match Json.parse src with
    | .ok j => pure j
    | .error e => throw s!"JSON parse error: {e}"
  parseSpecJson j

end TileLangVerify
