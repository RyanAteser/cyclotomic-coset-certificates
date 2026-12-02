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


def sameInfo (a b : ConstantInfo) : Bool :=
  match a,b with
  | .defnInfo x,.defnInfo y => x==y
  | .thmInfo x,.thmInfo y => x==y
  | .opaqueInfo x,.opaqueInfo y => x==y
  | .axiomInfo x,.axiomInfo y => x==y
  | .inductInfo x,.inductInfo y =>
    x.name==y.name && x.levelParams==y.levelParams && x.type==y.type &&
    x.numParams==y.numParams && x.numIndices==y.numIndices && x.all==y.all &&
    x.ctors==y.ctors && x.numNested==y.numNested && x.isRec==y.isRec &&
    x.isUnsafe==y.isUnsafe && x.isReflexive==y.isReflexive
  | .ctorInfo x,.ctorInfo y => x==y
  | .recInfo x,.recInfo y => x==y
  | _,_ => false

structure ReplayState where
  env : Environment
  regions : Std.HashMap String (Array (ModuleData × CompactedRegion)) := {}
  chosen : NameMap (ConstantInfo × String) := {}
  busy : NameSet := {}
  count : Nat := 0
  families : Nat := 0
  duplicates : Nat := 0

structure ReplayConfig where
  core : Environment
  owners : Std.HashMap String (Array String)
  ranks : Std.HashMap String Nat

def exactFrom (ref : IO.Ref ReplayState) (owner : String) (n : Name) : IO ConstantInfo := do
  let s ← ref.get
  let parts ← match s.regions[owner]? with
    | some p => pure p
    | none =>
      let p ← readExact owner.toName
      ref.modify fun t => {t with regions := t.regions.insert owner p}
      pure p
  let some last := parts.back? | throw (IO.userError "missing private artifact")
  let some c := last.1.constants.find? (fun c => c.name == n) |
    throw (IO.userError s!"owner does not contain {n}: {owner}")
  return c

def resolve (cfg : ReplayConfig) (ref : IO.Ref ReplayState) (n : Name) : IO (ConstantInfo × String) := do
  let s ← ref.get
  if let some v := s.chosen.find? n then return v
  let cs := cfg.owners[nameKey n]?.getD #[]
  let reachable := cs.filter (fun m => cfg.ranks.contains m)
  if let some c := cfg.core.find? n then
    unless reachable.isEmpty do throw (IO.userError s!"core collision {n}")
    return (c,"CORE.Init")
  let sorted := reachable.toList.mergeSort (fun a b => cfg.ranks[a]! ≤ cfg.ranks[b]!)
  let mut chosen : Option (ConstantInfo × String) := none
  for owner in sorted do
    let c ← exactFrom ref owner n
    if let some (prev, priorOwner) := chosen then
      -- Exact theorem/theorem branch of pinned subsumesInfo. Reject every other collision.
      match c,prev with
      | .thmInfo x,.thmInfo y =>
        unless x.name==y.name && x.type==y.type && x.levelParams==y.levelParams && x.all==y.all do
          throw (IO.userError s!"duplicate metadata mismatch {n}")
        IO.println s!"DUPLICATE_SUBSUMPTION {n} {priorOwner} -> {owner}"
      | _,_ => throw (IO.userError s!"unsupported duplicate kind {n}")
    chosen := some (c,owner)
  let some selected := chosen | throw (IO.userError s!"no reachable owner {n}")
  if cs.size>1 then
    IO.println s!"DUPLICATE_OWNER_SELECTION {n} candidates={cs} reachable={sorted} chosen={selected.2}"
    ref.modify fun s => {s with duplicates := s.duplicates+1}
  ref.modify fun s => {s with chosen := s.chosen.insert n selected}
  return selected

def errorKind : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknownConstant {n}"
  | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
  | .declTypeMismatch _ _ _ => "declTypeMismatch"
  | .declHasMVars _ n _ => s!"declHasMVars {n}"
  | .declHasFVars _ n _ => s!"declHasFVars {n}"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other msg => "other " ++ msg
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

def checked (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 2000000 1000 d none (doCheck := true) with
  | .ok next => return next
  | .error e => throw (IO.userError s!"native kernel rejected {d.getNames}: {errorKind e}")

def typeValueDeps (c : ConstantInfo) : NameSet :=
  let s := exprDeps c.type
  match c.value? true with | some v => exprDeps v s | none => s

partial def replayOne (cfg : ReplayConfig) (ref : IO.Ref ReplayState) (n : Name) : IO Unit := do
  if (cfg.core.find? n).isSome then return
  let (c, owner) ← resolve cfg ref n
  let s ← ref.get
  if let some v := s.env.find? n then
    unless sameInfo v c do throw (IO.userError s!"existing declaration mismatch {n}")
    return
  if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe or partial declaration {n}")
  if s.busy.contains n then throw (IO.userError s!"unexpected dependency cycle {n}")
  ref.modify fun s => {s with busy := s.busy.insert n}
  match c with
  | .ctorInfo v => replayOne cfg ref v.induct
  | .recInfo v =>
    let some root := v.all.head? | throw (IO.userError s!"empty recursor family {n}")
    replayOne cfg ref root
  | .inductInfo v =>
    unless v.numNested == 0 do throw (IO.userError s!"nested inductive not yet supported {n}")
    let mut types : List InductiveType := []
    let mut members : NameSet := {}
    let mut deps : NameSet := {}
    for name in v.all do
      let (info, m) ← resolve cfg ref name
      let .inductInfo iv := info | throw (IO.userError s!"not an inductive member {name}")
      unless m == owner && iv.all == v.all && iv.levelParams==v.levelParams && iv.numParams==v.numParams && !iv.isUnsafe && iv.numNested==0 do
        throw (IO.userError s!"inductive family metadata mismatch {name}")
      members := members.insert name
      members := members.insert (name.str "rec")
      deps := exprDeps iv.type deps
      let mut ctors : List Constructor := []
      for cn in iv.ctors do
        let (ci, cm) ← resolve cfg ref cn
        let .ctorInfo cv := ci | throw (IO.userError s!"constructor info missing {cn}")
        unless cm==owner && cv.induct==name && !cv.isUnsafe do throw (IO.userError s!"constructor owner mismatch {cn}")
        members := members.insert cn
        deps := exprDeps cv.type deps
        ctors := ctors ++ [{name:=cn,type:=cv.type}]
      types := types ++ [{name:=name,type:=iv.type,ctors:=ctors}]
    for dep in deps.toArray do
      unless members.contains dep do replayOne cfg ref dep
    let d := Declaration.inductDecl v.levelParams v.numParams types false
    let env ← checked (← ref.get).env d
    for gen in d.getNames do
      let original ← exactFrom ref owner gen
      let some actual := env.find? gen | throw (IO.userError s!"kernel generated member absent {gen}")
      unless sameInfo original actual do throw (IO.userError s!"kernel generated member differs {gen}")
    ref.modify fun s => {s with env:=env, families:=s.families+1, count:=s.count+d.getNames.length}
    IO.println s!"FAMILY_CHECKED {v.all} generated={d.getNames.length}"
  | .axiomInfo _ => throw (IO.userError s!"non-core axiom {n}")
  | .quotInfo _ => throw (IO.userError s!"unexpected non-core quotient {n}")
  | _ =>
    for dep in (typeValueDeps c).toArray do replayOne cfg ref dep
    let d ← match c with
      | .defnInfo v => pure (Declaration.defnDecl v)
      | .thmInfo v => pure (Declaration.thmDecl v)
      | .opaqueInfo v => pure (Declaration.opaqueDecl v)
      | _ => throw (IO.userError "unsupported declaration kind")
    let env ← checked (← ref.get).env d
    let some actual := env.find? n | throw (IO.userError s!"checked declaration absent {n}")
    unless sameInfo actual c do throw (IO.userError s!"checked declaration differs {n}")
    ref.modify fun s => {s with env:=env,count:=s.count+1}
  let s ← ref.get
  let some actual := s.env.find? n | throw (IO.userError s!"replay missing {n}")
  unless sameInfo actual c do throw (IO.userError s!"replay identity mismatch {n}")
  ref.modify fun s => {s with busy := s.busy.erase n}
  for other in c.all do
    unless other == n do replayOne cfg ref other

partial def auditExact (env : Environment) (todo : List Name) (seen axs : NameSet) : IO (NameSet × NameSet) := do
  match todo with
  | [] => return (seen,axs)
  | n::rest =>
    if seen.contains n then return ← auditExact env rest seen axs
    let some c := env.find? n | throw (IO.userError s!"audit missing {n}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"audit unsafe {n}")
    let axs := match c with | .axiomInfo _ => axs.insert n | _ => axs
    auditExact env ((dependencies c).toArray.toList++rest) (seen.insert n) axs


def runHeartbeatControl (charged : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := "Init".toName}] {} (loadExts := false) (level := .private)
  let name := "HeartbeatControl.valid".toName
  let good : Declaration := .thmDecl {
    name, levelParams := [], type := mkConst "True".toName,
    value := mkConst "True.intro".toName, all := [name] }
  let badName := "HeartbeatControl.invalid".toName
  let bad : Declaration := .thmDecl {
    name := badName, levelParams := [], type := mkConst "False".toName,
    value := mkConst "True.intro".toName, all := [badName] }
  if charged then IO.addHeartbeats 2100000
  let before ← IO.getNumHeartbeats
  match base.addDeclCore 2000000 1000 good none (doCheck := true) with
  | .ok env =>
    let after ← IO.getNumHeartbeats
    unless (env.find? name).isSome do throw (IO.userError "positive absent")
    IO.println s!"CONTROL_VALID_ACCEPTED charged={charged} before={before} after={after}"
  | .error e =>
    let after ← IO.getNumHeartbeats
    IO.println s!"CONTROL_VALID_REJECTED charged={charged} before={before} after={after} error={errorKind e}"
  let before ← IO.getNumHeartbeats
  match base.addDeclCore 2000000 1000 bad none (doCheck := true) with
  | .ok _ => throw (IO.userError "INVALID PROOF ACCEPTED")
  | .error e =>
    let after ← IO.getNumHeartbeats
    IO.println s!"CONTROL_INVALID_REJECTED charged={charged} before={before} after={after} error={errorKind e}"

def main (args : List String) : IO Unit := do
  match args with
  | ["normal"] => runHeartbeatControl false
  | ["charged"] => runHeartbeatControl true
  | _ => throw (IO.userError "expected normal or charged")
