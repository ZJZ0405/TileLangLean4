import TileLangVerify.PTX.Syntax

namespace TileLangVerify.PTX

open TileLangVerify

def dropStr (s : String) (n : Nat) : String := (s.drop n).toString

/-- A lexer token with source line for diagnostics. -/
structure Token where
  text : String
  line : Nat
  deriving Repr, BEq, Inhabited

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '%' || c == '$'

def isPunctChar (c : Char) : Bool :=
  c == '{' || c == '}' || c == '(' || c == ')' || c == '[' || c == ']' ||
  c == '<' || c == '>' || c == ',' || c == ';' || c == ':' || c == '+' ||
  c == '-' || c == '@' || c == '!' || c == '=' || c == '*' || c == '/' ||
  c == '|' || c == '&' || c == '~'

partial def skipLineComment : List Char → List Char
  | [] => []
  | c :: cs => if c == '\n' then c :: cs else skipLineComment cs

partial def skipBlockComment (fuel : Nat) (cs : List Char) (line : Nat) :
    Except String (List Char × Nat) :=
  match fuel, cs with
  | 0, _ => .error s!"line {line}: unterminated block comment"
  | _, [] => .error s!"line {line}: unterminated block comment"
  | fuel + 1, '*' :: '/' :: rest => .ok (rest, line)
  | fuel + 1, c :: rest =>
    skipBlockComment fuel rest (if c == '\n' then line + 1 else line)

partial def skipStringLit (fuel : Nat) (cs : List Char) (line : Nat) :
    Except String (List Char) :=
  match fuel, cs with
  | 0, _ => .error s!"line {line}: unterminated string literal"
  | _, [] => .error s!"line {line}: unterminated string literal"
  | fuel + 1, '"' :: rest => .ok rest
  | fuel + 1, '\\' :: _ :: rest => skipStringLit fuel rest line
  | fuel + 1, c :: rest => skipStringLit fuel rest (if c == '\n' then line + 1 else line)

partial def lexLoop (fuel : Nat) (cs : List Char) (line : Nat) (acc : List Token) :
    Except String (List Token) :=
  match fuel, cs with
  | 0, _ => .error s!"line {line}: lexer fuel exhausted"
  | _, [] => .ok acc.reverse
  | fuel + 1, c :: rest =>
    if c == '\n' then
      lexLoop fuel rest (line + 1) acc
    else if c.isWhitespace then
      lexLoop fuel rest line acc
    else if c == '/' then
      match rest with
      | '/' :: r => lexLoop fuel (skipLineComment r) line acc
      | '*' :: r =>
        match skipBlockComment fuel r line with
        | .ok (rest', line') => lexLoop fuel rest' line' acc
        | .error e => .error e
      | _ => .error s!"line {line}: unexpected '/'"
    else if c == '"' then
      match skipStringLit fuel rest line with
      | .ok rest' => lexLoop fuel rest' line acc
      | .error e => .error e
    else if isWordChar c then
      let all := c :: rest
      let span := all.takeWhile isWordChar
      let drop := all.dropWhile isWordChar
      let tok : Token := { text := String.ofList span, line := line }
      lexLoop fuel drop line (tok :: acc)
    else if isPunctChar c then
      let tok : Token := { text := String.singleton c, line := line }
      lexLoop fuel rest line (tok :: acc)
    else
      .error s!"line {line}: unexpected character '{c}'"

def lexPTX (s : String) : Except String (List Token) :=
  lexLoop 10_000_000 s.toList 1 []

------------------------------------------------------------------------
-- Parser monad
------------------------------------------------------------------------

abbrev P (α : Type) := List Token → Except String (α × List Token)

instance : Monad P where
  pure a := fun ts => .ok (a, ts)
  bind p f := fun ts =>
    match p ts with
    | .ok (a, ts') => f a ts'
    | .error e => .error e

def failP {α : Type} (msg : String) : P α := fun _ => .error msg

def peek? : P (Option Token) := fun ts => .ok (ts.head?, ts)

def peek2? : P (Option (Token × Token)) := fun ts =>
  match ts with
  | a :: b :: _ => .ok (some (a, b), ts)
  | _ => .ok (none, ts)

def next? : P (Option Token) := fun ts =>
  match ts with
  | [] => .ok (none, [])
  | t :: rest => .ok (some t, rest)

def advance : P Unit := fun ts =>
  match ts with
  | [] => .error "unexpected end of file"
  | _ :: rest => .ok ((), rest)

def expect (s : String) : P Unit := do
  match ← next? with
  | some t =>
    if t.text == s then pure ()
    else failP s!"line {t.line}: expected '{s}', found '{t.text}'"
  | none => failP s!"unexpected end of file: expected '{s}'"

def expectWord (what : String) : P Token := do
  match ← next? with
  | some t => pure t
  | none => failP s!"unexpected end of file: expected {what}"

def runP {α : Type} (p : P α) (ts : List Token) : Except String (α × List Token) :=
  p ts

------------------------------------------------------------------------
-- Literal decoding helpers
------------------------------------------------------------------------

def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def parseHexNat (s : String) : Option Nat :=
  s.toList.foldl
    (fun acc c =>
      match acc, hexDigitVal c with
      | some n, some d => some (n * 16 + d)
      | _, _ => none)
    (some 0)

def parseDecNat (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.toList.foldl
    (fun acc c =>
      if c.isDigit then acc.bind (fun n => some (n * 10 + (c.toNat - '0'.toNat)))
      else none)
    (some 0)

def pow2Rat (e : Int) : Rat :=
  if e ≥ 0 then (((2 : Nat) ^ e.toNat : Nat) : Rat)
  else (1 : Rat) / (((2 : Nat) ^ (-e).toNat : Nat) : Rat)

/-- Decode a PTX `0fXXXXXXXX` single-precision hexadecimal literal exactly. -/
def decodeF32 (hexBody : String) : Option Rat :=
  match parseHexNat hexBody with
  | none => none
  | some bits =>
    let sign : Nat := bits / (2 ^ 31 : Nat)
    let expBits : Nat := (bits / (2 ^ 23 : Nat)) % (256 : Nat)
    let mant : Nat := bits % (2 ^ 23 : Nat)
    if expBits == 255 then none
    else if expBits == 0 then
      let v : Rat := (mant : Rat) * pow2Rat (-149 : Int)
      some (if sign == 1 then -v else v)
    else
      let sigNat : Nat := (2 ^ 23 : Nat) + mant
      let sigVal : Rat := (sigNat : Rat)
      let v : Rat := sigVal * pow2Rat ((expBits : Int) - 127 - 23)
      some (if sign == 1 then -v else v)

def parseImmWord (w : String) : Option Operand :=
  if w.startsWith "0f" || w.startsWith "0F" then
    if w.length == 10 then
      match decodeF32 (dropStr w 2) with
      | some r => some (.immR r)
      | none => none
    else none
  else if w.startsWith "0x" || w.startsWith "0X" then
    (parseHexNat (dropStr w 2)).map (fun n => .immI (n : Int))
  else
    (parseDecNat w).map (fun n => .immI (n : Int))

def parseOperandTokens (toks : List Token) : Except String Operand :=
  match toks with
  | [] => .error "empty operand"
  | [{ text := "[", line := _ }] => .error "empty memory operand"
  | { text := "[", line := _ } :: rest =>
    -- memory operand: [ %reg ] | [ %reg + imm ] | [ symbol ]
    match rest with
    | { text := "]", line := _ } :: _ => .error "empty memory operand"
    | { text := w, line := line } :: tail =>
      let tail := match tail with | [] => [] | xs => xs
      if w.startsWith "%" then
        match tail with
        | [{ text := "]", line := _ }] => .ok (.memReg w 0)
        | [{ text := "+", line := _ }, { text := n, line := ln }, { text := "]", line := _ }] =>
          match parseImmWord n with
          | some (.immI v) => .ok (.memReg w v)
          | _ => .error s!"line {ln}: bad offset '{n}'"
        | [{ text := "-", line := _ }, { text := n, line := ln }, { text := "]", line := _ }] =>
          match parseImmWord n with
          | some (.immI v) => .ok (.memReg w (-v))
          | _ => .error s!"line {ln}: bad offset '{n}'"
        | _ => .error s!"line {line}: unsupported memory operand syntax near '{w}'"
      else
        match tail with
        | [{ text := "]", line := _ }] => .ok (.memSym w)
        | _ => .error s!"line {line}: unsupported memory operand syntax near '{w}'"
    | _ => .error "malformed memory operand"
  | [{ text := w, line := _ }] =>
    if w.startsWith "%" then .ok (.reg w)
    else match parseImmWord w with
      | some o => .ok o
      | none => .ok (.ident w)
  | [{ text := "-", line := _ }, { text := w, line := ln }] =>
    match parseImmWord w with
    | some (.immI v) => .ok (.immI (-v))
    | some (.immR r) => .ok (.immR (-r))
    | _ => .error s!"line {ln}: bad negative literal '{w}'"
  | [{ text := "!", line := _ }, { text := w, line := _ }] =>
    if w.startsWith "%" then .ok (.reg ("!" ++ w)) else .error s!"bad predicate '!{w}'"
  | ts =>
    let first := (ts.head?.map (fun t => t.text)).getD "?"
    .error s!"unsupported operand starting with '{first}'"

def expectRegName (o : Operand) (what : String) : Except String String :=
  match o with
  | .reg r => if r.startsWith "%" then .ok r else .error s!"{what}: expected register, got '{r}'"
  | _ => .error s!"{what}: expected register"

def expectAddr (o : Operand) (what : String) : Except String Address :=
  match o with
  | .memReg r off => .ok (.regOff r off)
  | _ => .error s!"{what}: expected memory address operand"

def expectParamAddr (o : Operand) (what : String) : Except String String :=
  match o with
  | .memSym n => .ok n
  | .ident n => .ok n
  | _ => .error s!"{what}: expected parameter symbol"

def splitOpcode (s : String) : List String :=
  s.splitOn "."

def parsePTyWord (t : Token) : Except String PTy :=
  let raw := if t.text.startsWith "." then dropStr t.text 1 else t.text
  match PTy.parse? raw with
  | some ty => .ok ty
  | none => .error s!"line {t.line}: unsupported PTX type '{t.text}'"

def parsePTyAt (t : Token) : Except String PTy := parsePTyWord t

def parseCmp (s : String) : Option CmpOp :=
  match s with
  | "eq" => some .eq
  | "ne" => some .ne
  | "lt" => some .lt
  | "le" => some .le
  | "gt" => some .gt
  | "ge" => some .ge
  | _ => none

/-- Parse the token list of a single statement (without trailing `;`). -/
def parseStmtCore (toks : List Token) : Except String (Option Stmt) :=
  -- returns none for ignorable directives (e.g. .loc)
  match toks with
  | [] => .ok none
  | first :: _ =>
    if first.text == ".loc" || first.text == ".file" then .ok none
    else
      -- optional guard: @ [!] %p
      let (guard, rest) :=
        match toks with
        | { text := "@", line := _ } :: { text := "!", line := _ } :: p :: r =>
          (some (Guard.mk p.text true), r)
        | { text := "@", line := _ } :: p :: r =>
          (some (Guard.mk p.text false), r)
        | _ => (none, toks)
      match rest with
      | [] => .error "empty instruction"
      | opTok :: opToks =>
        let line := opTok.line
        let parts := splitOpcode opTok.text
        let parseOperandsStrict (expected : Nat) : Except String (List Operand) :=
          if opToks.isEmpty then
            if expected == 0 then .ok []
            else .error s!"line {line}: '{opTok.text}' expects {expected} operands, got 0"
          else
            let rec splitCommsAux (acc : List Token) : List Token → List (List Token)
              | [] => [acc.reverse]
              | t :: rest =>
                if t.text == "," then acc.reverse :: splitCommsAux [] rest
                else splitCommsAux (t :: acc) rest
            let chunks := splitCommsAux [] opToks
            if chunks.any (fun c => c.isEmpty) then
              .error s!"line {line}: empty operand in '{opTok.text}'"
            else
              let rec go : List (List Token) → Except String (List Operand)
                | [] => .ok []
                | c :: cs =>
                  match parseOperandTokens c, go cs with
                  | .ok o, .ok os => .ok (o :: os)
                  | .error e, _ => .error e
                  | _, .error e => .error e
              match go chunks with
              | .error e => .error e
              | .ok os =>
                if os.length != expected then
                  .error s!"line {line}: '{opTok.text}' expects {expected} operands, got {os.length}"
                else .ok os
        let wrap (gi : GInstr) : Except String (Option Stmt) := .ok (some (Stmt.instr gi))
        match parts with
        | ["mov", tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, s] ← parseOperandsStrict 2 | .error s!"line {line}: bad mov operands"
            let d ← expectRegName d "mov dest"
            wrap { guard := guard, instr := .mov ty d s }
        | ["ld", "param", tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad ld.param operands"
            let d ← expectRegName d "ld.param dest"
            let p ← match a with | .memSym n => .ok n | .ident n => .ok n | _ => .error s!"line {line}: bad ld.param address"
            wrap { guard := guard, instr := .ldParam ty d p }
        | "ld" :: "global" :: rest =>
          if rest.any (fun p => p == "v2" || p == "v4") then
            .error s!"line {line}: unsupported vector load '{opTok.text}'"
          else
            match rest.getLast? with
            | none => .error s!"line {line}: malformed load"
            | some tyS =>
              match parsePTyWord { text := tyS, line := line } with
              | .error e => .error e
              | .ok ty => do
                let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad ld.global operands"
                let d ← expectRegName d "ld.global dest"
                let addr ← expectAddr a "ld.global"
                wrap { guard := guard, instr := .ldGlobal ty d addr }
        | "st" :: "global" :: rest =>
          if rest.any (fun p => p == "v2" || p == "v4") then
            .error s!"line {line}: unsupported vector store '{opTok.text}'"
          else
            match rest.getLast? with
            | none => .error s!"line {line}: malformed store"
            | some tyS =>
              match parsePTyWord { text := tyS, line := line } with
              | .error e => .error e
              | .ok ty => do
                let [a, s] ← parseOperandsStrict 2 | .error s!"line {line}: bad st.global operands"
                let addr ← expectAddr a "st.global"
                wrap { guard := guard, instr := .stGlobal ty addr s }
        | "add" :: parts' =>
          parseArith2 line guard opTok.text parts' Instr.add parseOperandsStrict
        | "sub" :: parts' =>
          parseArith2 line guard opTok.text parts' Instr.sub parseOperandsStrict
        | "mul" :: parts' =>
          match parts' with
          | ["wide", tyS] =>
            do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .mulWide ty d a b)
          | ["lo", tyS] =>
            do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .mulLo ty d a b)
          | [tyS] =>
            do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .mulLo ty d a b)
          | ["rn", tyS] | ["rz", tyS] | ["rm", tyS] | ["rp", tyS] =>
            do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .mulLo ty d a b)
          | _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
        | "mad" :: parts' =>
          match parts' with
          | ["lo", tyS] =>
            do3Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b c => .madLo ty d a b c)
          | ["wide", tyS] =>
            do3Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b c => .madWide ty d a b c)
          | _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
        | "fma" :: parts' =>
          match parts' with
          | [tyS] => do3Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b c => .fma ty d a b c)
          | [_round, tyS] => do3Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b c => .fma ty d a b c)
          | _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
        | "max" :: [tyS] =>
          do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .fmax ty d a b)
        | "min" :: [tyS] =>
          do2Arith line guard opTok.text tyS parseOperandsStrict (fun ty d a b => .fmin ty d a b)
        | "neg" :: [tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad neg operands"
            let d ← expectRegName d "neg dest"
            wrap { guard := guard, instr := .neg ty d a }
        | "abs" :: [tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad abs operands"
            let d ← expectRegName d "abs dest"
            wrap { guard := guard, instr := .fabs ty d a }
        | ["setp", cmpS, tyS] =>
          match parseCmp cmpS, parsePTyWord { text := tyS, line := line } with
          | some cmp, .ok ty => do
            let [d, a, b] ← parseOperandsStrict 3 | .error s!"line {line}: bad setp operands"
            let d ← expectRegName d "setp dest"
            wrap { guard := guard, instr := .setp ty cmp d a b }
          | _, _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
        | ["selp", tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a, b, p] ← parseOperandsStrict 4 | .error s!"line {line}: bad selp operands"
            let d ← expectRegName d "selp dest"
            let pn ← match p with
              | .reg r => .ok r
              | .ident r => .ok r
              | _ => .error s!"line {line}: bad selp predicate"
            wrap { guard := guard, instr := .selp ty d a b pn }
        | "shl" :: [tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a, b] ← parseOperandsStrict 3 | .error s!"line {line}: bad shl operands"
            let d ← expectRegName d "shl dest"
            wrap { guard := guard, instr := .shl ty d a b }
        | "shr" :: [tyS] =>
          match parsePTyWord { text := tyS, line := line } with
          | .error e => .error e
          | .ok ty => do
            let [d, a, b] ← parseOperandsStrict 3 | .error s!"line {line}: bad shr operands"
            let d ← expectRegName d "shr dest"
            wrap { guard := guard, instr := .shr ty d a b }
        | "cvt" :: rest =>
          let types := rest.filter (fun x => (PTy.parse? x).isSome)
          let mods := rest.filter (fun x => !(PTy.parse? x).isSome)
          let modsOk := mods.all (fun m => m == "rn" || m == "rz" || m == "rm" || m == "rp" || m == "sat")
          if !modsOk then
            .error s!"line {line}: unsupported cvt modifier in '{opTok.text}'"
          else
            match types with
            | [dstTyS, _srcTyS] =>
              match parsePTyWord { text := dstTyS, line := line } with
              | .error e => .error e
              | .ok ty => do
                let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad cvt operands"
                let d ← expectRegName d "cvt dest"
                if rest.contains "sat" then
                  wrap { guard := guard, instr := .cvtSat ty d a }
                else
                  wrap { guard := guard, instr := .cvt ty d a }
            | _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
        | "cvta" :: rest =>
          match rest.getLast? with
          | none => .error s!"line {line}: malformed cvta"
          | some tyS =>
            match parsePTyWord { text := tyS, line := line } with
            | .error e => .error e
            | .ok ty => do
              let [d, a] ← parseOperandsStrict 2 | .error s!"line {line}: bad cvta operands"
              let d ← expectRegName d "cvta dest"
              wrap { guard := guard, instr := .cvta ty d a }
        | ["bra"] | ["bra", "uni"] =>
          do
            let [l] ← parseOperandsStrict 1 | .error s!"line {line}: bad bra operands"
            match l with
            | .ident name => wrap { guard := guard, instr := .bra name }
            | _ => .error s!"line {line}: bad bra target"
        | ["ret"] | ["ret", "uni"] =>
          do
            let [] ← parseOperandsStrict 0 | .error s!"line {line}: bad ret operands"
            wrap { guard := guard, instr := .ret }
        | ["nop"] =>
          wrap { guard := guard, instr := .nop }
        | _ => .error s!"line {line}: unsupported PTX instruction '{opTok.text}'"
where
  parseArith2 (line : Nat) (guard : Option Guard) (opText : String) (parts' : List String)
      (mk : PTy → String → Operand → Operand → Instr)
      (parseOperandsStrict : Nat → Except String (List Operand)) : Except String (Option Stmt) :=
    match parts' with
    | [tyS] => do2Arith line guard opText tyS parseOperandsStrict mk
    | ["rn", tyS] | ["rz", tyS] | ["rm", tyS] | ["rp", tyS] =>
      do2Arith line guard opText tyS parseOperandsStrict mk
    | ["lo", tyS] => do2Arith line guard opText tyS parseOperandsStrict mk
    | _ => .error s!"line {line}: unsupported PTX instruction '{opText}'"
  do2Arith (line : Nat) (guard : Option Guard) (opText : String) (tyS : String)
      (parseOperandsStrict : Nat → Except String (List Operand))
      (mk : PTy → String → Operand → Operand → Instr) : Except String (Option Stmt) :=
    match parsePTyWord { text := tyS, line := line } with
    | .error e => .error e
    | .ok ty => do
      let [d, a, b] ← parseOperandsStrict 3 | .error s!"line {line}: bad {opText} operands"
      let d ← expectRegName d (opText ++ " dest")
      .ok (some (Stmt.instr { guard := guard, instr := mk ty d a b }))
  do3Arith (line : Nat) (guard : Option Guard) (opText : String) (tyS : String)
      (parseOperandsStrict : Nat → Except String (List Operand))
      (mk : PTy → String → Operand → Operand → Operand → Instr) : Except String (Option Stmt) :=
    match parsePTyWord { text := tyS, line := line } with
    | .error e => .error e
    | .ok ty => do
      let [d, a, b, c] ← parseOperandsStrict 4 | .error s!"line {line}: bad {opText} operands"
      let d ← expectRegName d (opText ++ " dest")
      .ok (some (Stmt.instr { guard := guard, instr := mk ty d a b c }))

/-- Consume tokens until `;` and return them (excluding `;`). -/
def takeStmtTokens : P (List Token) :=
  go 100000 []
where
  go (fuel : Nat) (acc : List Token) : P (List Token) :=
    match fuel with
    | 0 => failP "statement too long"
    | fuel + 1 => do
      match ← next? with
      | none => failP "unexpected end of file inside statement"
      | some t =>
        if t.text == ";" then pure acc.reverse
        else go fuel (t :: acc)

def parseParamList : P (List Param) :=
  do
    expect "("
    go 1000 []
where
  go (fuel : Nat) (acc : List Param) : P (List Param) :=
    match fuel with
    | 0 => failP "parameter list too long"
    | fuel + 1 => do
      match ← peek? with
      | none => failP "unexpected end of file in parameter list"
      | some t =>
        if t.text == ")" then do
          advance
          pure acc.reverse
        else if t.text == "," then do
          advance
          go fuel acc
        else if t.text == ".param" then do
          advance
          match ← next? with
          | none => failP "unexpected end of file in .param"
          | some tyTok =>
            let raw := if tyTok.text.startsWith "." then dropStr tyTok.text 1 else tyTok.text
            if raw == "align" || raw == "v2" || raw == "v4" then
              failP s!"line {tyTok.line}: unsupported .param syntax '{tyTok.text}'; vector/aligned params not supported"
            else
              match PTy.parse? raw with
              | none => failP s!"line {tyTok.line}: unsupported parameter type '{tyTok.text}'"
              | some ty => do
                match ← next? with
                | none => failP "unexpected end of file in .param name"
                | some nameTok =>
                  if nameTok.text == "[" then failP s!"line {nameTok.line}: parameter arrays not supported"
                  else go fuel ({ ty := ty, name := nameTok.text } :: acc)
        else
          failP s!"line {t.line}: expected .param or ')', got '{t.text}'"

def parseBody : P (List Stmt × List (PTy × String × Nat)) :=
  go 100000 [] 0
where
  go (fuel : Nat) (regs : List (PTy × String × Nat)) (depth : Nat) :
      P (List Stmt × List (PTy × String × Nat)) :=
    match fuel with
    | 0 => failP "body too long"
    | fuel + 1 => do
      match ← peek? with
      | none => failP "unexpected end of file in entry body"
      | some t =>
        if t.text == "}" && depth == 0 then do
          advance
          pure ([], regs.reverse)
        else if t.text == "{" then do
          -- inline-asm wrapper block: parse its statements until matching '}'
          advance
          let (stmts, regs') ← go fuel regs (depth + 1)
          pure (stmts, regs')
        else if t.text == "}" then do
          advance
          let (stmts, regs') ← go fuel regs (depth - 1)
          pure (stmts, regs')
        else if t.text == ".reg" then do
          advance
          match ← next? with
          | none => failP "unexpected end of file after .reg"
          | some tyTok =>
            match parsePTyWord tyTok with
            | .error e => failP e
            | .ok ty => do
              match ← next? with
              | none => failP "unexpected end of file in .reg"
              | some baseTok =>
                let base := baseTok.text
                match ← peek? with
                | some lt =>
                  if lt.text == "<" then do
                    advance
                    match ← next? with
                    | none => failP "unexpected end of file in .reg count"
                    | some cntTok =>
                      match parseDecNat cntTok.text with
                      | none => failP s!"line {cntTok.line}: bad register count '{cntTok.text}'"
                      | some cnt => do
                        expect ">"
                        expect ";"
                        let (stmts, regs') ← go fuel ((ty, base, cnt) :: regs) depth
                        pure (stmts, regs')
                  else if lt.text == ";" then do
                    advance
                    let (stmts, regs') ← go fuel ((ty, base, 1) :: regs) depth
                    pure (stmts, regs')
                  else
                    failP s!"line {lt.line}: expected '<' or ';' after register name, got '{lt.text}'"
                | none => failP "unexpected end of file in .reg"
        else if t.text == ".shared" || t.text == ".local" then do
          failP s!"line {t.line}: unsupported declaration '{t.text}' (shared/local memory not supported yet)"
        else do
          match ← peek2? with
          | some (a, b) =>
            if b.text == ":" then do
              -- label
              advance
              advance
              let (stmts, regs') ← go fuel regs depth
              pure (Stmt.label a.text :: stmts, regs')
            else do
              let toks ← takeStmtTokens
              match parseStmtCore toks with
              | .error e => failP e
              | .ok none => do
                let (stmts, regs') ← go fuel regs depth
                pure (stmts, regs')
              | .ok (some st) => do
                let (stmts, regs') ← go fuel regs depth
                pure (st :: stmts, regs')
          | none => failP "unexpected end of file"

def skipToBrace : P Unit :=
  go 1000
where
  go (fuel : Nat) : P Unit :=
    match fuel with
    | 0 => failP "too many tokens before entry body '{'"
    | fuel + 1 => do
      match ← next? with
      | none => failP "unexpected end of file before entry body '{'"
      | some t =>
        if t.text == "{" then pure ()
        else go fuel

def parseProgramFromTokens (tokens : List Token) : Except String Program := do
  let (prog, rest) ← parseTop tokens 100000
    { version := "", target := "", addressSize := 64, entry := "", params := [],
      stmts := [], regs := [] }
  if rest.isEmpty then .ok prog
  else .error s!"line {(rest.head?.map (fun t => t.line)).getD 0}: trailing tokens after entry are not supported"

where
  parseTop (ts : List Token) (fuel : Nat) (prog : Program) :
      Except String (Program × List Token) :=
    match fuel with
    | 0 => .error "top-level parser fuel exhausted"
    | fuel + 1 =>
      match ts with
      | [] => .ok (prog, [])
      | t :: rest =>
        match t.text with
        | ".version" =>
          match rest with
          | v :: r2 => parseTop r2 fuel { prog with version := v.text }
          | [] => .error "unexpected end of file after .version"
        | ".target" =>
          match rest with
          | v :: r2 => parseTop r2 fuel { prog with target := v.text }
          | [] => .error "unexpected end of file after .target"
        | ".address_size" =>
          match rest with
          | v :: r2 =>
            match parseDecNat v.text with
            | some n => parseTop r2 fuel { prog with addressSize := n }
            | none => .error s!"line {v.line}: bad .address_size '{v.text}'"
          | [] => .error "unexpected end of file after .address_size"
        | ".file" =>
          -- .file <num> [ "name" ] ; strings are stripped by the lexer.
          match rest with
          | v :: r2 =>
            if (parseDecNat v.text).isSome then parseTop r2 fuel prog
            else parseTop rest fuel prog
          | [] => .error "unexpected end of file after .file"
        | ".visible" | ".weak" =>
          match rest with
          | e :: r2 =>
            if e.text == ".entry" then parseEntry r2 fuel prog
            else if e.text == ".func" then .error s!"line {e.line}: .func entries are not supported"
            else .error s!"line {e.line}: unsupported directive after visibility qualifier '{e.text}'"
          | [] => .error "unexpected end of file after visibility qualifier"
        | ".entry" => parseEntry rest fuel prog
        | ".func" => .error s!"line {t.line}: .func entries are not supported"
        | ".extern" | ".global" | ".const" | ".shared" | ".local" =>
          .error s!"line {t.line}: module-level '{t.text}' declarations are not supported"
        | _ => .error s!"line {t.line}: unsupported top-level token '{t.text}'"

  parseEntry (ts : List Token) (fuel : Nat) (prog : Program) :
      Except String (Program × List Token) :=
    let (nameRes, rest) :=
      match ts with
      | nameTok :: r => (Except.ok nameTok.text, r)
      | [] => (Except.error "unexpected end of file after .entry", [])
    match nameRes with
    | .error e => .error e
    | .ok entryName =>
      match runP parseParamList rest with
      | .error e => .error e
      | .ok (params, rest2) =>
        match runP skipToBrace rest2 with
        | .error e => .error e
        | .ok ((), rest3) =>
          match runP parseBody rest3 with
          | .error e => .error e
          | .ok ((stmts, regs), rest4) =>
            parseTop rest4 fuel { prog with
              entry := entryName
              params := params
              stmts := stmts
              regs := regs }

/-- Parse PTX source text into the supported subset AST. -/
def parsePTX (src : String) : Except String Program := do
  let toks ← lexPTX src
  parseProgramFromTokens toks

end TileLangVerify.PTX
