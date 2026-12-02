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
  if ["TaskUniformFiberSliceV2","QuotientFiberSliceV2","StratumCardinalitySlice","ZModUnitV3","ZModStrataV2","ZModQuotientV2"].contains mod.toString then
    return #[← readModuleData file]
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

/-- Each declaration gets one ordinary Lean task, awaited immediately.
The pinned task runtime starts each task with a fresh kernel counter.
No allocation-counter reset, unchecked insertion, or changed kernel limit. -/
def scopedCheckedCall (env : Environment) (d : Declaration) (cap : Nat := 2000000) :
    IO (Except Kernel.Exception Environment × Nat) := do
  let task ← BaseIO.asTask (do
    let before ← IO.getNumHeartbeats
    match env.addDeclCore cap.toUSize 1000 d none (doCheck := true) with
    | .ok next =>
      let after ← IO.getNumHeartbeats
      return (.ok next, after-before)
    | .error e =>
      let after ← IO.getNumHeartbeats
      return (.error e, after-before))
  let (result,cost) ← IO.wait task
  IO.addHeartbeats cost
  if cost > 2000000 then throw (IO.userError s!"allocation cap exceeded {d.getNames}: {cost}")
  return (result,cost)

def checked (env : Environment) (d : Declaration) : IO Environment := do
  -- The negative timeout control uses exactly the same original proof and environment.
  if d.getNames.contains "MulAction.orbitRel_apply".toName then
    let (bad,cost) ← scopedCheckedCall env d 1
    match bad with
    | .error .deterministicTimeout => IO.println s!"LOW_CAP_TIMEOUT_CONTROL_PASS cost={cost}"
    | .error e => throw (IO.userError s!"unexpected low-cap exception {errorKind e}")
    | .ok _ => throw (IO.userError "low-cap control unexpectedly accepted")
  let before ← IO.getNumHeartbeats
  let (result,cost) ← scopedCheckedCall env d
  let after ← IO.getNumHeartbeats
  unless after >= before + cost do throw (IO.userError "cumulative charge lost")
  match result with
  | .ok next =>
    if d.getNames.contains "MulAction.orbitRel_apply".toName then
      IO.println s!"EXACT_PREVIOUS_TIMEOUT_ACCEPTED cost={cost} cumulativeBefore={before} cumulativeAfter={after}"
    return next
  | .error e => throw (IO.userError s!"native kernel rejected {d.getNames}: {errorKind e} localCost={cost}")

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

def main (args : List String) : IO Unit := do
  let [index, order, target, output] := args | throw (IO.userError "expected index order target")
  initSearchPath (← findSysroot)
  let mut owners ← loadOwners index
  let projectMods := ["Clamp","ReducedTables","PrimePowerLiftV2","PrimePowerPeriodsV3","SpecificPeriodsV2",
    "ResidueStratum","StratumCoordinatesV2","ArithmeticWeights","SpecificWeights","StratumCardinalitySlice",
    "ZModUnitV3","ZModStrataV2","ZModQuotientV2"]
  for mod in projectMods do
    let parts ← readExact mod.toName
    let some last := parts.back? | throw (IO.userError "project private part missing")
    unless last.1.constNames.size == last.1.constants.size do throw (IO.userError "project constants mismatch")
    for i in [:last.1.constants.size] do
      let c := last.1.constants[i]!
      unless c.name == last.1.constNames[i]! do throw (IO.userError "project name mismatch")
      let key := nameKey c.name
      let arr := owners[key]?.getD #[]
      unless arr.contains mod do owners := owners.insert key (arr.push mod)
    IO.println s!"EXACT_PROJECT_INDEX {mod} {last.1.constants.size}"
  let mut ranks : Std.HashMap String Nat := {}
  for line in (← IO.FS.readFile order).splitOn "\n" do
    let m := line.trimAscii.toString
    unless m.isEmpty do
      if ranks.contains m then throw (IO.userError "duplicate order row")
      ranks := ranks.insert m ranks.size
  let base ← importModules #[{module := "Init".toName}] {} (loadExts := false) (level := .private)
  let positive := "ReplayControl.Positive".toName
  let negative := "ReplayControl.Negative".toName
  let good : Declaration := .inductDecl [] 0 [{name:=positive,type:=mkSort (.succ .zero),ctors:=[{name:=positive.str "mk",type:=mkConst positive}]}] false
  let goodEnv ← checked base good
  for g in good.getNames do
    unless (goodEnv.find? g).isSome do throw (IO.userError "positive family control incomplete")
  IO.println "POSITIVE_INDUCTIVE_CONTROL_PASS"
  let negTy := Expr.forallE "x".toName (mkConst negative) (mkConst "Nat".toName) .default
  let badTy := Expr.forallE "f".toName negTy (mkConst negative) .default
  let bad : Declaration := .inductDecl [] 0 [{name:=negative,type:=mkSort (.succ .zero),ctors:=[{name:=negative.str "mk",type:=badTy}]}] false
  let (badResult, _) ← scopedCheckedCall base bad
  match badResult with
  | .ok _ => throw (IO.userError "negative inductive accepted")
  | .error e =>
    if errorKind e == "deterministicTimeout" then throw (IO.userError "invalid inductive control timed out")
    IO.println s!"NEGATIVE_INDUCTIVE_REJECTED {errorKind e}"
  let cfg : ReplayConfig := {core:=base,owners,ranks}
  let ref ← IO.mkRef ({env:=base}:ReplayState)
  let n := target.toName
  if (base.find? n).isSome then throw (IO.userError "target already imported")
  replayOne cfg ref n
  for name in ["Function.isPeriodicPt_iff_minimalPeriod_dvd", "MulAction.pow_smul_eq_iff_minimalPeriod_dvd", "Equiv.sigmaFiberEquiv", "Equiv.sigmaEquivProdOfEquiv", "Nat.card_congr", "Nat.card_prod", "Nat.card_fin", "Nat.equivFinOfCardPos", "MulAction.orbitRel.Quotient", "MulAction.orbitRel_apply", "Equiv.subtypeEquivRight", "Nat.card_eq_fintype_card"] do
    IO.println s!"EXTRA_ROOT {name}"
    replayOne cfg ref name.toName
  let s ← ref.get
  let some (.thmInfo original) := s.env.find? n | throw (IO.userError "target missing")
  let (seen,axs) ← auditExact s.env [n] {} {}
  let allowed : NameSet := ({} : NameSet).insert "propext".toName |>.insert "Classical.choice".toName |>.insert "Quot.sound".toName
  for a in axs.toArray do unless allowed.contains a do throw (IO.userError s!"unexpected axiom {a}")
  let bad := "ReplayControl.bad".toName
  let absent := "ReplayControl.absent".toName
  let forged : Declaration := .thmDecl {original with name:=bad,type:=mkConst "False".toName,all:=[bad]}
  let (forgedResult, _) ← scopedCheckedCall s.env forged
  match forgedResult with
  | .ok _ => throw (IO.userError "forged proof accepted")
  | .error e =>
    unless errorKind e == "declTypeMismatch" do throw (IO.userError s!"wrong forged proof exception {errorKind e}")
    IO.println "FORGED_PROOF_REJECTED declTypeMismatch"
  let missing : Declaration := .thmDecl {original with name:=bad,value:=mkConst absent,all:=[bad]}
  let (missingResult, _) ← scopedCheckedCall s.env missing
  match missingResult with
  | .ok _ => throw (IO.userError "missing dependency accepted")
  | .error e =>
    unless (errorKind e).startsWith "unknownConstant" do throw (IO.userError s!"wrong missing dependency exception {errorKind e}")
    IO.println "MISSING_DEPENDENCY_REJECTED unknownConstant"
  IO.println s!"AXIOMS {axs.toArray}"
  IO.println s!"EXACT_FULL_REPLAY_PASS {n} declarations={s.count} families={s.families} audited={seen.toArray.size} duplicateResolutions={s.duplicates}"


  for name in n :: (["Function.isPeriodicPt_iff_minimalPeriod_dvd", "MulAction.pow_smul_eq_iff_minimalPeriod_dvd", "Equiv.sigmaFiberEquiv", "Equiv.sigmaEquivProdOfEquiv", "Nat.card_congr", "Nat.card_prod", "Nat.card_fin", "Nat.equivFinOfCardPos", "MulAction.orbitRel.Quotient", "MulAction.orbitRel_apply", "Equiv.subtypeEquivRight", "Nat.card_eq_fintype_card"]).map String.toName do
    let (_, ax) ← auditExact s.env [name] {} {}
    for a in ax.toArray do
      unless allowed.contains a do throw (IO.userError s!"unexpected base axiom {a}")
  let projects := ["uniform_fibers_equiv", "uniform_fibers_card", "minimalPeriod_of_exact_divisibility",
    "quotient_fiber_card", "orbit_quotient_fiber_card", "uniform_orbit_quotient_card"]
  for name in projects do
    let p := ("CyclotomicCosets." ++ name).toName
    unless (base.find? p).isNone do throw (IO.userError "project theorem already loaded")
    replayOne cfg ref p
    let state ← ref.get
    let (ds, ax) ← auditExact state.env [p] {} {}
    for a in ax.toArray do
      unless allowed.contains a do throw (IO.userError s!"unexpected project axiom {a}")
    IO.println s!"PROJECT_EXACT_REPLAY_PASS {p} audited={ds.toArray.size} axioms={ax.toArray}"
  IO.println "SIX_PROJECT_REPLAYS_PASS"
  let extras := ["ZMod.unitOfCoprime", "ZMod.coe_unitOfCoprime", "ZMod.val_mul", "ZMod.val_natCast",
    "ZMod.natCast_zmod_val", "ZMod.val_injective", "ZMod.val_lt", "Units.smul_def",
    "Nat.cast_pow", "Nat.card_zmod", "Fintype.ofFinite", "ZMod.addOrderOf_coe",
    "Units.instGroup", "Units.instMulAction", "Monoid.toMulAction", "Subgroup.instMulAction",
    "Subgroup.toGroup", "Subgroup.instSetLike", "Subgroup.zpowers", "Units.val_pow_eq_pow_val",
    "MulAction.orbitZPowersEquiv", "Subgroup.smul_def"]
  for name in extras do
    IO.println s!"EXTRA_ROOT {name}"
    replayOne cfg ref name.toName
    let (_, ax) ← auditExact (← ref.get).env [name.toName] {} {}
    for a in ax.toArray do
      unless allowed.contains a do throw (IO.userError s!"unexpected export axiom {a}")
  let newProjects := ["zmod_residue_fixed_iff","zmod_additive_order","zmod_unit_power_fixed_iff",
    "zmod_unit_exact_period","zmod_unit_exact_orbit_card","zmod_scalar_zero_iff","zmod_unit_order_invariant",
    "zmod_orbit_order_invariant","zmod_order_dvd_modulus","zmod_order_partition","zmod_stratum_coordinate_card",
    "zmod_quotient_order_partition","zmod_stratum_quotient_fiber_card","zmod_stratum_quotient_card",
    "zmod_stratum_orbit_card_3","zmod_stratum_orbit_card_7","zmod_stratum_orbit_card_9",
    "zmod_stratum_orbit_card_11","zmod_stratum_orbit_card_13"]
  for name in newProjects do
    let p := ("CyclotomicCosets." ++ name).toName
    replayOne cfg ref p
    let (ds, ax) ← auditExact (← ref.get).env [p] {} {}
    for a in ax.toArray do unless allowed.contains a do throw (IO.userError s!"unexpected project axiom {a}")
    IO.println s!"NEW_PROJECT_EXACT_REPLAY_PASS {p} audited={ds.toArray.size} axioms={ax.toArray}"
  let finalRoots := ["Nat.totient_eq_card_lt_and_coprime","Nat.totient_mul","Nat.totient_prime_pow_succ",
    "Nat.totient_one","Nat.prime_two","Nat.prime_five","Nat.card_sigma","Fin.fintype","instFintypeProd",
    "ZMod.fintype","Finite.of_fintype","Finite.of_surjective","Finite.of_injective","Finset.sum_congr",
    "Fintype.sum_prod_type","Fin.sum_univ_eq_sum_range","Finset.sum_fin_eq_sum_range","Nat.cast_sum",
    "Int.instAddCommMonoid","Int.instCommRing","Nat.instAddCommMonoid",
    "CyclotomicCosets.stratum_cardinality","CyclotomicCosets.divisor_ten_power_iff",
    "CyclotomicCosets.weight_times_period","CyclotomicCosets.weight_eq_quotient","CyclotomicCosets.weight_stable",
    "CyclotomicCosets.weight_grid_3","CyclotomicCosets.weight_grid_7","CyclotomicCosets.weight_grid_9",
    "CyclotomicCosets.weight_grid_11","CyclotomicCosets.weight_grid_13",
    "CyclotomicCosets.weight_table_3","CyclotomicCosets.weight_table_7","CyclotomicCosets.weight_table_9",
    "CyclotomicCosets.weight_table_11","CyclotomicCosets.weight_table_13",
    "CyclotomicCosets.table3","CyclotomicCosets.table7","CyclotomicCosets.table9",
    "CyclotomicCosets.table11","CyclotomicCosets.table13"]
  for name in finalRoots do
    IO.println s!"FINAL_EXTRA_ROOT {name}"
    replayOne cfg ref name.toName
    let (_, ax) ← auditExact (← ref.get).env [name.toName] {} {}
    for a in ax.toArray do unless allowed.contains a do throw (IO.userError s!"unexpected final root axiom {a}")
  IO.println "FINAL_ROOTS_REPLAY_PASS"
  let state ← ref.get
  let exportEnv := state.env.setMainModule "CheckedFinalSlice".toName
  unless !(exportEnv.header.isModule) do throw (IO.userError "unexpected export module mode")
  Lean.writeModule exportEnv output (writeIR := false)
  IO.println s!"RESIDUE_SLICE_EXPORTED declarations={state.count} families={state.families}"
