namespace TileLangVerify.PTX

/-- PTX scalar types supported by the verifier subset. -/
inductive PTy where
  | pred
  | b8 | b16 | b32 | b64
  | u8 | u16 | u32 | u64
  | s8 | s16 | s32 | s64
  | f16 | f32 | f64
  deriving Repr, BEq, Inhabited

def PTy.parse? (s : String) : Option PTy :=
  match s with
  | "pred" => some .pred
  | "b8" => some .b8
  | "b16" => some .b16
  | "b32" => some .b32
  | "b64" => some .b64
  | "u8" => some .u8
  | "u16" => some .u16
  | "u32" => some .u32
  | "u64" => some .u64
  | "s8" => some .s8
  | "s16" => some .s16
  | "s32" => some .s32
  | "s64" => some .s64
  | "f16" => some .f16
  | "f32" => some .f32
  | "f64" => some .f64
  | _ => none

def PTy.bytes : PTy → Nat
  | .pred => 1
  | .b8 | .u8 | .s8 => 1
  | .b16 | .u16 | .s16 | .f16 => 2
  | .b32 | .u32 | .s32 | .f32 => 4
  | .b64 | .u64 | .s64 | .f64 => 8

def PTy.isFloat : PTy → Bool
  | .f16 | .f32 | .f64 => true
  | _ => false

def PTy.isInt : PTy → Bool
  | .u8 | .u16 | .u32 | .u64 | .s8 | .s16 | .s32 | .s64 | .b8 | .b16 | .b32 | .b64 => true
  | _ => false

inductive Operand where
  | reg (name : String)
  | immI (v : Int)
  | immR (v : Rat)
  | ident (name : String)
  | memReg (reg : String) (offset : Int)
  | memSym (name : String)
  deriving Repr, BEq, Inhabited

inductive Address where
  | regOff (reg : String) (offset : Int)
  deriving Repr, BEq, Inhabited

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, Inhabited

inductive Instr where
  | mov (ty : PTy) (dst : String) (src : Operand)
  | ldParam (ty : PTy) (dst : String) (param : String)
  | ldGlobal (ty : PTy) (dst : String) (addr : Address)
  | stGlobal (ty : PTy) (addr : Address) (src : Operand)
  | add (ty : PTy) (dst : String) (a b : Operand)
  | sub (ty : PTy) (dst : String) (a b : Operand)
  | mulLo (ty : PTy) (dst : String) (a b : Operand)
  | mulWide (ty : PTy) (dst : String) (a b : Operand)
  | madLo (ty : PTy) (dst : String) (a b c : Operand)
  | madWide (ty : PTy) (dst : String) (a b c : Operand)
  | fma (ty : PTy) (dst : String) (a b c : Operand)
  | fmax (ty : PTy) (dst : String) (a b : Operand)
  | fmin (ty : PTy) (dst : String) (a b : Operand)
  | neg (ty : PTy) (dst : String) (a : Operand)
  | fabs (ty : PTy) (dst : String) (a : Operand)
  | setp (ty : PTy) (cmp : CmpOp) (dst : String) (a b : Operand)
  | selp (ty : PTy) (dst : String) (a b : Operand) (pred : String)
  | shl (ty : PTy) (dst : String) (a b : Operand)
  | shr (ty : PTy) (dst : String) (a b : Operand)
  | cvt (ty : PTy) (dst : String) (src : Operand)
  | cvtSat (ty : PTy) (dst : String) (src : Operand)
  | cvta (ty : PTy) (dst : String) (src : Operand)
  | bra (label : String)
  | ret
  | nop
  deriving Repr, BEq, Inhabited

/-- Optional instruction predicate `@%p` / `@!%p`. -/
structure Guard where
  pred : String
  negated : Bool
  deriving Repr, BEq, Inhabited

structure GInstr where
  guard : Option Guard
  instr : Instr
  deriving Repr, BEq, Inhabited

inductive Stmt where
  | label (name : String)
  | instr (gi : GInstr)
  deriving Repr, BEq, Inhabited

structure Param where
  ty : PTy
  name : String
  deriving Repr, BEq, Inhabited

structure Program where
  version : String := ""
  target : String := ""
  addressSize : Nat := 64
  entry : String := ""
  params : List Param := []
  stmts : List Stmt := []
  regs : List (PTy × String × Nat) := []
  deriving Repr, Inhabited

end TileLangVerify.PTX
