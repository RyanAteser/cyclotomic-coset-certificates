import CheckedResidueSlice
import SpecificWeights
open Lean in
run_cmd do
  let env ← getEnv
  for n in ["ZMod.commRing","ZMod.unitOfCoprime","ZMod.coe_unitOfCoprime","ZMod.val_mul","ZMod.val_natCast","ZMod.val_injective","ZMod.val_lt","Nat.cast_pow","Units.instGroup","Units.instMulAction","Units.val_pow_eq_pow_val","Monoid.toMulAction","Subgroup.toGroup","Subgroup.instMulAction","Subgroup.zpowers","MulAction.pow_smul_eq_iff_minimalPeriod_dvd","MulAction.minimalPeriod_eq_card","CommRing.toRing","CommRing.toCommMonoid","Ring.toSemiring","Semiring.toMonoidWithZero","MonoidWithZero.toMonoid","Monoid.toNPow","NPow.toPow","Monoid.toSemigroup","Semigroup.toMul","Monoid.toMulOneClass","MulOneClass.toMul","Semiring.toNonAssocSemiring","NonAssocSemiring.toAddMonoidWithOne","AddMonoidWithOne.toNatCast","MulAction.toSemigroupAction","SemigroupAction.toSMul","DivInvMonoid.toMonoid","Group.toDivInvMonoid","Units.val","Fintype.ofFinite","ZMod.fintype","ZMod.addOrderOf_coe","Nat.card_zmod"] do
    match env.find? n.toName with
    | none => logInfo m!"ABSENT {n}"
    | some c => logInfo m!"PRESENT {n} : {c.type}"
