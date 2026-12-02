module
public import Lean.Environment
public import Lean.Util.Path
public section

open Lean System

def readExact (mod : Name) : IO (Array (ModuleData × CompactedRegion)) := do
  let file ← findOLean mod
  readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]

def lookupPrivate (parts : Array (ModuleData × CompactedRegion)) (n : Name) : IO ConstantInfo := do
  let some last := parts.back? | throw (IO.userError "missing private part")
  let some c := last.1.constants.find? (fun c => c.name == n) |
    throw (IO.userError s!"missing exact declaration {n}")
  return c

partial def exprDeps (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .proj n _ b => exprDeps b (acc.insert n)
  | .app f a => exprDeps a (exprDeps f acc)
  | .lam _ t b _ | .forallE _ t b _ => exprDeps b (exprDeps t acc)
  | .letE _ t v b _ => exprDeps b (exprDeps v (exprDeps t acc))
  | .mdata _ b => exprDeps b acc
  | _ => acc

def dependencies (c : ConstantInfo) : NameSet :=
  let s := exprDeps c.type
  let s := match c.value? true with | some v => exprDeps v s | none => s
  match c with
  | .inductInfo v => v.ctors.foldl (fun a n => a.insert n) (v.all.foldl (fun a n => a.insert n) s)
  | .ctorInfo v => s.insert v.induct
  | .recInfo v => v.rules.foldl (fun a r => exprDeps r.rhs (a.insert r.ctor)) (v.all.foldl (fun a n => a.insert n) s)
  | _ => s

partial def audit (env : Environment) (todo : List Name) (seen axs : NameSet) : IO NameSet := do
  match todo with
  | [] => return axs
  | n :: rest =>
    if seen.contains n then return ← audit env rest seen axs
    let some c := env.find? n | throw (IO.userError s!"audit missing constant {n}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe dependency {n}")
    let axs := match c with | .axiomInfo _ => axs.insert n | _ => axs
    audit env ((dependencies c).toArray.toList ++ rest) (seen.insert n) axs

def checked (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 2000000 1000 d none (doCheck := true) with
  | .ok next => return next
  | .error _ => throw (IO.userError "kernel rejected declaration")

def inspect (mod n : Name) : IO Unit := do
  let parts ← readExact mod
  let c ← lookupPrivate parts n
  let some _ := c.value? true | throw (IO.userError "missing original value")
  let some last := parts.back? | throw (IO.userError "missing private part")
  IO.println s!"EXACT_PRIVATE {c.name} parts={parts.size} declarations={last.1.constants.size}"
  IO.println s!"DIRECT_DEPENDENCIES {(dependencies c).toArray.size}"
  for dep in (dependencies c).toArray do IO.println s!"DEP {dep}"

def replay (mod n : Name) : IO Unit := do
  let parts ← readExact mod
  let c ← lookupPrivate parts n
  let .thmInfo original := c | throw (IO.userError "expected theorem")
  let env ← importModules #[{module := `Init}] {} (loadExts := false) (level := .private)
  if (env.find? n).isSome then throw (IO.userError "target already loaded")
  for dep in (dependencies c).toArray do
    unless (env.find? dep).isSome do throw (IO.userError s!"missing dependency {dep}")
  -- Deliberately malformed theorem: the real proof cannot establish False.
  let forged : Declaration := .thmDecl { original with name := `ReplayControl.bad, type := mkConst `False, all := [`ReplayControl.bad] }
  match env.addDeclCore 2000000 1000 forged none (doCheck := true) with
  | .ok _ => throw (IO.userError "forged proof accepted")
  | .error _ => IO.println "FORGED_PROOF_REJECTED"
  let missing : Declaration := .thmDecl { original with name := `ReplayControl.missing, value := mkConst `ReplayControl.absent, all := [`ReplayControl.missing] }
  match env.addDeclCore 2000000 1000 missing none (doCheck := true) with
  | .ok _ => throw (IO.userError "missing dependency accepted")
  | .error _ => IO.println "MISSING_DEPENDENCY_REJECTED"
  let env ← checked env (.thmDecl original)
  let some (.thmInfo actual) := env.find? n | throw (IO.userError "checked theorem absent")
  unless actual == original do throw (IO.userError "declaration changed")
  let axs ← audit env [n] {} {}
  let allowed : NameSet := ({} : NameSet).insert `propext |>.insert `Classical.choice |>.insert `Quot.sound
  for ax in axs.toArray do
    unless allowed.contains ax do throw (IO.userError s!"unexpected axiom {ax}")
  IO.println s!"AXIOMS {axs.toArray}"
  IO.println s!"EXACT_NATIVE_REPLAY_PASS {n}"

def main (args : List String) : IO Unit := do
  let [mode, mod, decl] := args | throw (IO.userError "expected mode module declaration")
  initSearchPath (← findSysroot)
  if mode == "inspect" then inspect mod.toName decl.toName
  else if mode == "replay" then replay mod.toName decl.toName
  else throw (IO.userError "invalid mode")
