module
public import Lean.Environment
public import Lean.Util.Path
public section
open Lean System

def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "expected input output")
  initSearchPath (← findSysroot)
  IO.FS.withFile output .write fun h => do
    let mut n := 0
    for line in (← IO.FS.readFile input).splitOn "\n" do
      let mod := line.trimAscii.toString
      unless mod.isEmpty do
        let file ← findOLean mod.toName
        let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
        let some last := parts.back? | throw (IO.userError "missing private part")
        h.putStrLn (String.intercalate "\t" (mod :: (last.1.imports.toList.map (fun i => i.module.toString))))
        n := n+1
    IO.println s!"HEADERS_PASS {n}"
