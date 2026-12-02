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


def nameKey : Name → String
  | .anonymous => "A"
  | .str p s => nameKey p ++ "S" ++ reprStr s
  | .num p n => nameKey p ++ "N" ++ toString n ++ ";"

def indexBatch (input output : FilePath) : IO Unit := do
  let mods := (← IO.FS.readFile input).splitOn "\n"
  IO.FS.withFile output .write fun h => do
    let mut count := 0
    let mut modCount := 0
    for mod in mods do
      let mod := mod.trimAscii.toString
      unless mod.isEmpty do
        let parts ← readExact mod.toName
        let some last := parts.back? | throw (IO.userError "missing private part")
        unless last.1.constNames.size == last.1.constants.size do
          throw (IO.userError "constant array mismatch")
        for i in [:last.1.constants.size] do
          let c := last.1.constants[i]!
          unless c.name == last.1.constNames[i]! do
            throw (IO.userError "constant identity mismatch")
          h.putStrLn s!"{mod}\t{nameKey c.name}\t{c.name}"
        count := count + last.1.constants.size
        modCount := modCount + 1
    IO.println s!"INDEX_PASS {modCount} {count}"

def rootDeps (mod n : Name) (output : FilePath) : IO Unit := do
  let parts ← readExact mod
  let c ← lookupPrivate parts n
  let ds := (dependencies c).toArray
  IO.FS.withFile output .write fun h => do
    for dep in ds do h.putStrLn s!"{nameKey dep}\t{dep}"
  IO.println s!"ROOT_DEPS_PASS {n} {ds.size}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["index", input, output] => indexBatch input output
  | ["deps", mod, name, output] => rootDeps mod.toName name.toName output
  | _ => throw (IO.userError "expected index or deps mode")
