namespace TileLangVerify

/-- Element data types understood by the verifier.

For the MVP, floating point types (`f16`, `bf16`, `f32`, `f64`) are modelled
over exact rationals (`Rat`) and integer types over unbounded mathematical
integers (`Int`).  See README.md for the trusted-computing-base discussion. -/
inductive DType where
  | f16 | bf16 | f32 | f64
  | i8 | u8 | i32 | u32 | i64 | u64
  | bool
  deriving Repr, BEq, Inhabited

def DType.bytes : DType → Nat
  | f16 | bf16 => 2
  | f32 | i32 | u32 => 4
  | f64 | i64 | u64 => 8
  | i8 | u8 | bool => 1

def DType.isFloat : DType → Bool
  | f16 | bf16 | f32 | f64 => true
  | _ => false

def DType.parse? (s : String) : Option DType :=
  match s with
  | "f16" | "float16" | "fp16" => some .f16
  | "bf16" | "bfloat16" => some .bf16
  | "f32" | "float32" | "fp32" => some .f32
  | "f64" | "float64" | "fp64" => some .f64
  | "i8" | "int8" => some .i8
  | "u8" | "uint8" => some .u8
  | "i32" | "int32" => some .i32
  | "u32" | "uint32" => some .u32
  | "i64" | "int64" => some .i64
  | "u64" | "uint64" => some .u64
  | "bool" => some .bool
  | _ => none

mutual
/-- Integer-indexed symbolic expression (64-bit / index arithmetic). -/
inductive ExprI where
  | const : Int → ExprI
  | var : String → ExprI
  | add : ExprI → ExprI → ExprI
  | sub : ExprI → ExprI → ExprI
  | mul : ExprI → ExprI → ExprI
  | neg : ExprI → ExprI
  | ediv : ExprI → ExprI → ExprI
  | emod : ExprI → ExprI → ExprI
  | ite : ExprB → ExprI → ExprI → ExprI
  | loadI : String → ExprI → ExprI
  deriving Repr, BEq, Inhabited

/-- Rational (floating-point value) symbolic expression. -/
inductive ExprR where
  | const : Rat → ExprR
  | var : String → ExprR
  | ofInt : ExprI → ExprR
  | add : ExprR → ExprR → ExprR
  | sub : ExprR → ExprR → ExprR
  | mul : ExprR → ExprR → ExprR
  | div : ExprR → ExprR → ExprR
  | neg : ExprR → ExprR
  | abs : ExprR → ExprR
  | max : ExprR → ExprR → ExprR
  | min : ExprR → ExprR → ExprR
  | ite : ExprB → ExprR → ExprR → ExprR
  | loadR : String → ExprI → ExprR
  deriving Repr, BEq, Inhabited

/-- Predicate / verification-condition formula. -/
inductive ExprB where
  | tt | ff
  | eqI : ExprI → ExprI → ExprB
  | neI : ExprI → ExprI → ExprB
  | ltI : ExprI → ExprI → ExprB
  | leI : ExprI → ExprI → ExprB
  | gtI : ExprI → ExprI → ExprB
  | geI : ExprI → ExprI → ExprB
  | eqR : ExprR → ExprR → ExprB
  | neR : ExprR → ExprR → ExprB
  | ltR : ExprR → ExprR → ExprB
  | leR : ExprR → ExprR → ExprB
  | gtR : ExprR → ExprR → ExprB
  | geR : ExprR → ExprR → ExprB
  | and : ExprB → ExprB → ExprB
  | or : ExprB → ExprB → ExprB
  | not : ExprB → ExprB
  deriving Repr, BEq, Inhabited
end

------------------------------------------------------------------------
-- Smart constructors with light-weight constant folding / normalisation
------------------------------------------------------------------------

namespace ExprI

def addC (a b : ExprI) : ExprI :=
  match a, b with
  | .const x, .const y => .const (x + y)
  | .const x, e =>
    if x == 0 then e
    else match e with
      | .add (.const y) e2 => .add (.const (x + y)) e2
      | _ => .add (.const x) e
  | e, .const y =>
    if y == 0 then e
    else match e with
      | .add (.const x) e2 => .add (.const (x + y)) e2
      | _ => .add e (.const y)
  | _, _ => .add a b

def negC (a : ExprI) : ExprI :=
  match a with
  | .const x => .const (-x)
  | .neg e => e
  | _ => .neg a

def subC (a b : ExprI) : ExprI :=
  match a, b with
  | .const x, .const y => .const (x - y)
  | e, .const y => if y == 0 then e else .sub e (.const y)
  | .const 0, e => .neg e
  | _, _ => .sub a b

def mulC (a b : ExprI) : ExprI :=
  match a, b with
  | .const x, .const y => .const (x * y)
  | .const 0, _ => .const 0
  | _, .const 0 => .const 0
  | .const 1, e => e
  | e, .const 1 => e
  | .const x, .mul (.const y) e => mulC (.const (x * y)) e
  | .const x, e => .mul (.const x) e
  | e, .const y => .mul (.const y) e
  | .mul (.const x) e1, .mul (.const y) e2 => .mul (.const (x * y)) (.mul e1 e2)
  | _, _ => .mul a b

def edivC (a b : ExprI) : ExprI :=
  match a, b with
  | .const x, .const y => if y == 0 then .ediv a b else .const (x / y)
  | e, .const 1 => e
  | .mul (.const c) e, .const w =>
    if w != 0 && c % w == 0 then mulC (.const (c / w)) e
    else .ediv a b
  | _, _ => .ediv a b

def emodC (a b : ExprI) : ExprI :=
  match a, b with
  | .const x, .const y => if y == 0 then .emod a b else .const (x % y)
  | .mul (.const c) _, .const w => if w != 0 && c % w == 0 then .const 0 else .emod a b
  | _, .const 1 => .const 0
  | _, _ => .emod a b

end ExprI

namespace ExprR

def constOfInt (n : Int) : ExprR := .const (n : Rat)

def addC (a b : ExprR) : ExprR :=
  match a, b with
  | .const x, .const y => .const (x + y)
  | .const x, e => if x == 0 then e else .add a b
  | e, .const y => if y == 0 then e else .add a b
  | _, _ => .add a b

def subC (a b : ExprR) : ExprR :=
  match a, b with
  | .const x, .const y => .const (x - y)
  | e, .const y => if y == 0 then e else .sub e (.const y)
  | _, _ => .sub a b

def mulC (a b : ExprR) : ExprR :=
  match a, b with
  | .const x, .const y => .const (x * y)
  | .const x, e => if x == 0 then .const 0 else if x == 1 then e else .mul a b
  | e, .const y => if y == 0 then .const 0 else if y == 1 then e else .mul a b
  | _, _ => .mul a b

def negC (a : ExprR) : ExprR :=
  match a with
  | .const x => .const (-x)
  | .neg e => e
  | _ => .neg a

end ExprR

namespace ExprB

def andC (a b : ExprB) : ExprB :=
  match a, b with
  | .tt, e => e
  | e, .tt => e
  | .ff, _ => .ff
  | _, .ff => .ff
  | _, _ => .and a b

def orC (a b : ExprB) : ExprB :=
  match a, b with
  | .ff, e => e
  | e, .ff => e
  | .tt, _ => .tt
  | _, .tt => .tt
  | _, _ => .or a b

def notC (a : ExprB) : ExprB :=
  match a with
  | .tt => .ff
  | .ff => .tt
  | .not e => e
  | .eqI x y => .neI x y
  | .neI x y => .eqI x y
  | .ltI x y => .geI x y
  | .geI x y => .ltI x y
  | .leI x y => .gtI x y
  | .gtI x y => .leI x y
  | .eqR x y => .neR x y
  | .neR x y => .eqR x y
  | .ltR x y => .geR x y
  | .geR x y => .ltR x y
  | .leR x y => .gtR x y
  | .gtR x y => .leR x y
  | _ => .not a

def leIC (a b : ExprI) : ExprB :=
  match a, b with
  | .const x, .const y => if x ≤ y then .tt else .ff
  | _, _ => .leI a b

def ltIC (a b : ExprI) : ExprB :=
  match a, b with
  | .const x, .const y => if x < y then .tt else .ff
  | _, _ => .ltI a b

def eqIC (a b : ExprI) : ExprB :=
  match a, b with
  | .const x, .const y => if x == y then .tt else .ff
  | _, _ => .eqI a b

end ExprB

------------------------------------------------------------------------
-- Byte-offset divisibility analysis
------------------------------------------------------------------------

/-- If `e` is syntactically of the form `w * q`, return `q`.
This is used to turn byte offsets of typed loads/stores (`4 * idx`, etc.)
into element indices without introducing division. -/
partial def asMultipleOf (w : Int) (e : ExprI) : Option ExprI :=
  if w ≤ 0 then none else
  match e with
  | .const c =>
    if c % w == 0 then some (.const (c / w)) else none
  | .mul (.const c) f =>
    if c % w == 0 then some (ExprI.mulC (.const (c / w)) f)
    else if (c * 1) % w == 0 then none else none
  | .add a b =>
    match asMultipleOf w a, asMultipleOf w b with
    | some x, some y => some (ExprI.addC x y)
    | _, _ => none
  | .sub a b =>
    match asMultipleOf w a, asMultipleOf w b with
    | some x, some y => some (ExprI.subC x y)
    | _, _ => none
  | .neg a => (asMultipleOf w a).map ExprI.negC
  | .ite c a b =>
    match asMultipleOf w a, asMultipleOf w b with
    | some x, some y => some (.ite c x y)
    | _, _ => none
  | _ => none

------------------------------------------------------------------------
-- Substitution (renaming / witness instantiation)
------------------------------------------------------------------------

def lookupSubst (m : List (String × ExprI)) (v : String) : ExprI :=
  match m with
  | [] => .var v
  | (k, e) :: rest => if k == v then e else lookupSubst rest v

def lookupSubstR (m : List (String × ExprR)) (v : String) : ExprR :=
  match m with
  | [] => .var v
  | (k, e) :: rest => if k == v then e else lookupSubstR rest v

mutual
partial def substI (m : List (String × ExprI)) : ExprI → ExprI
  | .const c => .const c
  | .var v => lookupSubst m v
  | .add a b => ExprI.addC (substI m a) (substI m b)
  | .sub a b => ExprI.subC (substI m a) (substI m b)
  | .mul a b => ExprI.mulC (substI m a) (substI m b)
  | .neg a => ExprI.negC (substI m a)
  | .ediv a b => ExprI.edivC (substI m a) (substI m b)
  | .emod a b => ExprI.emodC (substI m a) (substI m b)
  | .ite c a b => .ite (substB m c) (substI m a) (substI m b)
  | .loadI buf idx => .loadI buf (substI m idx)

partial def substR (m : List (String × ExprI)) (mR : List (String × ExprR)) : ExprR → ExprR
  | .const c => .const c
  | .var v => lookupSubstR mR v
  | .ofInt e => .ofInt (substI m e)
  | .add a b => ExprR.addC (substR m mR a) (substR m mR b)
  | .sub a b => ExprR.subC (substR m mR a) (substR m mR b)
  | .mul a b => ExprR.mulC (substR m mR a) (substR m mR b)
  | .div a b => .div (substR m mR a) (substR m mR b)
  | .neg a => ExprR.negC (substR m mR a)
  | .abs a => .abs (substR m mR a)
  | .max a b => .max (substR m mR a) (substR m mR b)
  | .min a b => .min (substR m mR a) (substR m mR b)
  | .ite c a b => .ite (substB m c) (substR m mR a) (substR m mR b)
  | .loadR buf idx => .loadR buf (substI m idx)

partial def substB (m : List (String × ExprI)) : ExprB → ExprB
  | .tt => .tt
  | .ff => .ff
  | .eqI a b => ExprB.eqIC (substI m a) (substI m b)
  | .neI a b => .neI (substI m a) (substI m b)
  | .ltI a b => ExprB.ltIC (substI m a) (substI m b)
  | .leI a b => ExprB.leIC (substI m a) (substI m b)
  | .gtI a b => .gtI (substI m a) (substI m b)
  | .geI a b => .geI (substI m a) (substI m b)
  | .eqR a b => .eqR (substR m [] a) (substR m [] b)
  | .neR a b => .neR (substR m [] a) (substR m [] b)
  | .ltR a b => .ltR (substR m [] a) (substR m [] b)
  | .leR a b => .leR (substR m [] a) (substR m [] b)
  | .gtR a b => .gtR (substR m [] a) (substR m [] b)
  | .geR a b => .geR (substR m [] a) (substR m [] b)
  | .and a b => .and (substB m a) (substB m b)
  | .or a b => .or (substB m a) (substB m b)
  | .not a => .not (substB m a)
end

def substRB (mI : List (String × ExprI)) (mR : List (String × ExprR)) (e : ExprB) : ExprB :=
  match e with
  | .tt => .tt
  | .ff => .ff
  | .eqI a b => ExprB.eqIC (substI mI a) (substI mI b)
  | .neI a b => .neI (substI mI a) (substI mI b)
  | .ltI a b => ExprB.ltIC (substI mI a) (substI mI b)
  | .leI a b => ExprB.leIC (substI mI a) (substI mI b)
  | .gtI a b => .gtI (substI mI a) (substI mI b)
  | .geI a b => .geI (substI mI a) (substI mI b)
  | .eqR a b => .eqR (substR mI mR a) (substR mI mR b)
  | .neR a b => .neR (substR mI mR a) (substR mI mR b)
  | .ltR a b => .ltR (substR mI mR a) (substR mI mR b)
  | .leR a b => .leR (substR mI mR a) (substR mI mR b)
  | .gtR a b => .gtR (substR mI mR a) (substR mI mR b)
  | .geR a b => .geR (substR mI mR a) (substR mI mR b)
  | .and a b => .and (substRB mI mR a) (substRB mI mR b)
  | .or a b => .or (substRB mI mR a) (substRB mI mR b)
  | .not a => .not (substRB mI mR a)

------------------------------------------------------------------------
-- Printing to Lean 4 syntax
------------------------------------------------------------------------

def sanitizeIdent (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_')

def memIdent (buf : String) : String := "mem_" ++ sanitizeIdent buf

mutual
partial def ExprI.toLean : ExprI → String
  | .const n => if n < 0 then s! "({n})" else s! "({n} : Int)"
  | .var v => v
  | .add a b => s! "({ExprI.toLean a} + {ExprI.toLean b})"
  | .sub a b => s! "({ExprI.toLean a} - {ExprI.toLean b})"
  | .mul a b => s! "({ExprI.toLean a} * {ExprI.toLean b})"
  | .neg a => s! "(-({ExprI.toLean a}))"
  | .ediv a b => s! "({ExprI.toLean a} / {ExprI.toLean b})"
  | .emod a b => s! "({ExprI.toLean a} % {ExprI.toLean b})"
  | .ite c a b => s! "(if {ExprB.toLean c} then {ExprI.toLean a} else {ExprI.toLean b})"
  | .loadI buf idx => s! "({memIdent buf} {ExprI.toLean idx})"

partial def ratLit (r : Rat) : String :=
  if r.den == 1 then s! "({r.num} : Rat)"
  else s! "(Rat.mk' ({r.num}) ({r.den}) (by decide) (by decide))"

partial def ExprR.toLean : ExprR → String
  | .const r => ratLit r
  | .var v => v
  | .ofInt e => s! "(({ExprI.toLean e} : Int) : Rat)"
  | .add a b => s! "({ExprR.toLean a} + {ExprR.toLean b})"
  | .sub a b => s! "({ExprR.toLean a} - {ExprR.toLean b})"
  | .mul a b => s! "({ExprR.toLean a} * {ExprR.toLean b})"
  | .div a b => s! "({ExprR.toLean a} / {ExprR.toLean b})"
  | .neg a => s! "(-({ExprR.toLean a}))"
  | .abs a => s! "(Rat.abs {ExprR.toLean a})"
  | .max a b => s! "(if {ExprR.toLean a} ≤ {ExprR.toLean b} then {ExprR.toLean b} else {ExprR.toLean a})"
  | .min a b => s! "(if {ExprR.toLean a} ≤ {ExprR.toLean b} then {ExprR.toLean a} else {ExprR.toLean b})"
  | .ite c a b => s! "(if {ExprB.toLean c} then {ExprR.toLean a} else {ExprR.toLean b})"
  | .loadR buf idx => s! "({memIdent buf} {ExprI.toLean idx})"

partial def ExprB.toLean : ExprB → String
  | .tt => "True"
  | .ff => "False"
  | .eqI a b => s! "({ExprI.toLean a} = {ExprI.toLean b})"
  | .neI a b => s! "({ExprI.toLean a} ≠ {ExprI.toLean b})"
  | .ltI a b => s! "({ExprI.toLean a} < {ExprI.toLean b})"
  | .leI a b => s! "({ExprI.toLean a} ≤ {ExprI.toLean b})"
  | .gtI a b => s! "({ExprI.toLean a} > {ExprI.toLean b})"
  | .geI a b => s! "({ExprI.toLean a} ≥ {ExprI.toLean b})"
  | .eqR a b => s! "({ExprR.toLean a} = {ExprR.toLean b})"
  | .neR a b => s! "({ExprR.toLean a} ≠ {ExprR.toLean b})"
  | .ltR a b => s! "({ExprR.toLean a} < {ExprR.toLean b})"
  | .leR a b => s! "({ExprR.toLean a} ≤ {ExprR.toLean b})"
  | .gtR a b => s! "({ExprR.toLean a} > {ExprR.toLean b})"
  | .geR a b => s! "({ExprR.toLean a} ≥ {ExprR.toLean b})"
  | .and a b => s! "({ExprB.toLean a} ∧ {ExprB.toLean b})"
  | .or a b => s! "({ExprB.toLean a} ∨ {ExprB.toLean b})"
  | .not a => s! "(¬ {ExprB.toLean a})"
end

end TileLangVerify
