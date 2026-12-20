import TileLangVerify

open TileLangVerify

def jsonEscape (s : String) : String :=
  String.intercalate "" (s.toList.map fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => if c.toNat < 32 then "?" else String.singleton c)

def getArg (args : List String) (flag : String) : Option String :=
  match args with
  | [] => none
  | a :: rest =>
    if a == flag then rest.head?
    else getArg rest flag

def printError (stage reason : String) : IO Unit :=
  IO.println ("{\"status\":\"error\",\"stage\":\"" ++ jsonEscape stage ++
              "\",\"reason\":\"" ++ jsonEscape reason ++ "\"}")

def countLines (s : String) : Nat :=
  (s.toList.filter (fun c => c == '\n')).length

def parseInputs (ptxPath specPath : String) :
    IO (Option (SpecMeta × PTX.Program × List PathResult × List Oblig) × Option String) := do
  let ptxSrc ← IO.FS.readFile ptxPath
  let specSrc ← IO.FS.readFile specPath
  match PTX.parsePTX ptxSrc with
  | .error e => pure (none, some s!"ptx_parse: {e}")
  | .ok prog =>
    match parseSpec specSrc with
    | .error e => pure (none, some s!"spec_parse: {e}")
    | .ok spec =>
      match runKernel spec prog with
      | .error e => pure (none, some s!"exec: {e}")
      | .ok paths =>
        match buildObligations spec prog paths with
        | .error e => pure (none, some s!"vcs: {e}")
        | .ok obls => pure (some (spec, prog, paths, obls), none)

def runEmit (args : List String) : IO UInt32 := do
  match getArg args "--ptx", getArg args "--spec", getArg args "--proof" with
  | some ptxPath, some specPath, some proofPath =>
    let (res, err) ← parseInputs ptxPath specPath
    match res with
    | none =>
      printError "emit" (err.getD "unknown error")
      return 0
    | some (spec, _, paths, obls) =>
      let mut out := proofHeader
      let mut entries : List String := []
      for o in obls do
        let markerLine := countLines out + 1
        out := out ++ o.toLeanProof
        entries := entries ++
          ["{\"id\":\"" ++ jsonEscape o.id ++ "\",\"kind\":\"" ++ jsonEscape o.kind ++
           "\",\"theorem\":\"" ++ o.theoremName ++ "\",\"line\":" ++ toString markerLine ++ "}"]
      IO.FS.writeFile proofPath out
      IO.println ("{\"status\":\"ok\",\"kernel\":\"" ++ jsonEscape spec.name ++
                  "\",\"paths\":" ++ toString paths.length ++
                  ",\"obligations\":[" ++ String.intercalate "," entries ++ "]}")
      return 0
  | _, _, _ =>
    printError "emit" "usage: tilelang-verify emit --ptx FILE --spec FILE --proof FILE"
    return 1

def runCex (args : List String) : IO UInt32 := do
  match getArg args "--ptx", getArg args "--spec", getArg args "--oblig", getArg args "--proof" with
  | some ptxPath, some specPath, some obligId, some proofPath =>
    let (res, err) ← parseInputs ptxPath specPath
    match res with
    | none =>
      printError "cex" (err.getD "unknown error")
      return 0
    | some (_, _, _, obls) =>
      match obls.find? (fun o => o.id == obligId) with
      | none =>
        printError "cex" s!"obligation '{obligId}' not found"
        return 0
      | some o =>
        match findCounterexample o with
        | none =>
          IO.println ("{\"status\":\"ok\",\"found\":false,\"id\":\"" ++ jsonEscape o.id ++ "\"}")
          return 0
        | some found =>
          IO.FS.writeFile proofPath (o.toCexLeanProof found)
          let intPairs := found.intEnv.map (fun p => "\"" ++ jsonEscape p.1 ++ "\":" ++ toString p.2)
          let ratPairs := found.ratEnv.map (fun p =>
            "\"" ++ jsonEscape p.1 ++ "\":\"" ++ toString p.2.num ++ "/" ++ toString p.2.den ++ "\"")
          IO.println ("{\"status\":\"ok\",\"found\":true,\"id\":\"" ++ jsonEscape o.id ++
            "\",\"kind\":\"" ++ jsonEscape o.kind ++
            "\",\"model\":\"" ++ found.model.name ++
            "\",\"ints\":{" ++ String.intercalate "," intPairs ++
            "},\"rats\":{" ++ String.intercalate "," ratPairs ++
            "},\"theorem\":\"cex_" ++ sanitizeIdent o.id ++ "\"}")
          return 0
  | _, _, _, _ =>
    printError "cex" "usage: tilelang-verify cex --ptx FILE --spec FILE --oblig ID --proof FILE"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "emit" :: rest => runEmit rest
  | "cex" :: rest => runCex rest
  | _ =>
    IO.println "tilelang-verify: Lean-side symbolic verifier for TileLang PTX kernels"
    IO.println "usage: tilelang-verify (emit|cex) [options]"
    return 1
