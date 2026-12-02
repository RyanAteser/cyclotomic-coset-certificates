module
public import Lean.Environment
public import Lean.Util.Path
public section

open Lean

def main (args : List String) : IO Unit := do
  let [mod, decl] := args | throw (IO.userError "expected module and declaration")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (loadExts := false) (level := .exported)
  let some info := env.find? decl.toName | throw (IO.userError "declaration absent")
  IO.println s!"EXACT_DECLARATION_LOADED {info.name}"
  let value := mkConst info.name (info.levelParams.map Level.param)
  let thm : Declaration := .thmDecl {
    name := `LoaderDiagnostic.replay
    levelParams := info.levelParams
    type := info.type
    value := value
  }
  match env.addDeclCore 200000 1000 thm none with
  | .ok env' =>
    unless (env'.find? `LoaderDiagnostic.replay).isSome do
      throw (IO.userError "checked declaration missing")
    IO.println "NATIVE_KERNEL_REPLAY_PASS"
  | .error _ => throw (IO.userError "native kernel rejected diagnostic")
