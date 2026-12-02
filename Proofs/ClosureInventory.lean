module
public import Lean.Environment
public import Lean.Util.Path
public section

open Lean System

def nameKey : Name → String
  | .anonymous => "A"
  | .str p s => nameKey p ++ "S" ++ reprStr s
  | .num p n => nameKey p ++ "N" ++ toString n ++ ";"

def readExact (mod : Name) : IO (Array (ModuleData × CompactedRegion)) := do
  let file ← findOLean mod
  readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]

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
  let s := c.all.foldl (fun a n => a.insert n) s
  match c with
  | .inductInfo v => v.ctors.foldl (fun a n => a.insert n) s
  | .ctorInfo v => s.insert v.induct
  | .recInfo v => v.rules.foldl (fun a r => exprDeps r.rhs (a.insert r.ctor)) (v.all.foldl (fun a n => a.insert n) s)
  | _ => s

def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def loadOwners (path : FilePath) : IO (Std.HashMap String (Array String)) := do
  let mut result := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      let [key, mod, _] := line.trimAscii.toString.splitOn "\t" |
        throw (IO.userError "bad owner row")
      result := result.insert key ((result[key]?.getD #[]).push mod)
  return result

structure ScanState where
  modules : Std.HashMap String (Array (ModuleData × CompactedRegion)) := {}
  seen : NameSet := {}
  pending : List Name := []
  coreCount : Nat := 0
  outsideCount : Nat := 0
  ambiguousCount : Nat := 0
  missingCount : Nat := 0
  axioms : NameSet := {}
  unsafeCount : Nat := 0

def emit (out : IO.FS.Handle) (n : Name) (owner : String) (c : ConstantInfo) : IO (Array Name) := do
  let deps := (dependencies c).toArray.filter (· != n)
  out.putStrLn s!"NODE\t{nameKey n}\t{n}\t{owner}\t{kind c}\t{c.isUnsafe || c.isPartial}"
  for d in deps do
    out.putStrLn s!"EDGE\t{nameKey n}\t{owner}\t{nameKey d}\t{d}"
  return deps

partial def scan (base : Environment) (owners : Std.HashMap String (Array String))
    (out : IO.FS.Handle) (s : ScanState) : IO ScanState := do
  match s.pending with
  | [] => return s
  | n :: rest =>
    if s.seen.contains n then
      return ← scan base owners out {s with pending := rest}
    let mut s := {s with pending := rest, seen := s.seen.insert n}
    let key := nameKey n
    let candidates := owners[key]?.getD #[]
    if candidates.size > 1 || (candidates.size > 0 && (base.find? n).isSome) then
      s := {s with ambiguousCount := s.ambiguousCount + 1}
    if let some c := base.find? n then
      s := {s with coreCount := s.coreCount + 1}
      let ds ← emit out n "CORE.Init" c
      s := {s with pending := ds.toList ++ s.pending}
      if c.isUnsafe || c.isPartial then s := {s with unsafeCount := s.unsafeCount + 1}
      if (match c with | .axiomInfo _ => true | _ => false) then s := {s with axioms := s.axioms.insert n}
    if candidates.isEmpty && (base.find? n).isNone then
      out.putStrLn s!"MISSING\t{key}\t{n}"
      s := {s with missingCount := s.missingCount + 1}
    else if !candidates.isEmpty then
      s := {s with outsideCount := s.outsideCount + 1}
      for mod in candidates do
        let parts ← match s.modules[mod]? with
          | some p => pure p
          | none => readExact mod.toName
        s := {s with modules := s.modules.insert mod parts}
        let some last := parts.back? | throw (IO.userError "missing module part")
        let some c := last.1.constants.find? (fun c => c.name == n) |
          throw (IO.userError s!"indexed name absent {n} in {mod}")
        let ds ← emit out n mod c
        s := {s with pending := ds.toList ++ s.pending}
        if c.isUnsafe || c.isPartial then s := {s with unsafeCount := s.unsafeCount + 1}
        if (match c with | .axiomInfo _ => true | _ => false) then s := {s with axioms := s.axioms.insert n}
    scan base owners out s

def main (args : List String) : IO Unit := do
  let [index, target, output] := args | throw (IO.userError "expected index target output")
  initSearchPath (← findSysroot)
  let owners ← loadOwners index
  let base ← importModules #[{module := "Init".toName}] {} (loadExts := false) (level := .private)
  IO.FS.withFile output .write fun out => do
    let s ← scan base owners out {pending := [target.toName]}
    for a in s.axioms.toArray do out.putStrLn s!"AXIOM\t{nameKey a}\t{a}"
    IO.println s!"CANDIDATE_GRAPH_COMPLETE target={target} nodes={s.seen.toArray.size} core={s.coreCount} external={s.outsideCount} modules={s.modules.size} ambiguous={s.ambiguousCount} missing={s.missingCount} unsafe={s.unsafeCount} axioms={s.axioms.toArray}"
