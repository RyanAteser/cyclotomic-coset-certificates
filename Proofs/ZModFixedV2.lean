import CheckedResidueSlice
import ResidueStratum

namespace CyclotomicCosets

-- Explicit projections from the original checked commutative ring.
-- Abbreviations are not registered as instances and require no executable code.
noncomputable abbrev residueMul (N : Nat) :=
  @Mul.mul (ZMod N) (ZMod.commRing N).toRing.toSemiring.toMonoidWithZero.toMonoid.toSemigroup.toMul
noncomputable abbrev residueCast (N : Nat) :=
  @NatCast.natCast (ZMod N) (ZMod.commRing N).toRing.toAddGroupWithOne.toAddMonoidWithOne.toNatCast
noncomputable abbrev residueAddOrder (N : Nat) :=
  @addOrderOf (ZMod N) (ZMod.commRing N).toRing.toSemiring.toAddCommMonoid.toAddMonoid

theorem zmod_residue_fixed_iff (N q m : Nat) (hN : 0 < N) (hq : 0 < q)
    (x : ZMod N) :
    residueMul N (residueCast N (q^m)) x = x ↔ N / Nat.gcd N x.val ∣ q^m - 1 := by
  have hn : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hx : x.val < N := @ZMod.val_lt N hn x
  have hv : (residueMul N (residueCast N (q^m)) x).val = (q^m*x.val)%N := by
    calc
      _ = ((residueCast N (q^m)).val * x.val) % N := ZMod.val_mul _ _
      _ = _ := by
        rw [show (residueCast N (q^m)).val = q^m % N from ZMod.val_natCast N (q^m)]
        have hm := Nat.mul_mod (q^m) x.val N
        rw [Nat.mod_eq_of_lt hx] at hm
        exact hm.symm
  rw [← residue_fixed_iff N q x.val m hN hq, Nat.mod_eq_of_lt hx]
  constructor
  · intro h
    exact hv.symm.trans (congrArg ZMod.val h)
  · intro h
    exact @ZMod.val_injective N hn _ _ (hv.trans h)

theorem zmod_additive_order (N : Nat) (hN : 0 < N) (x : ZMod N) :
    residueAddOrder N x = N / Nat.gcd N x.val := by
  have hn : NeZero N := ⟨Nat.ne_of_gt hN⟩
  calc
    _ = residueAddOrder N (residueCast N x.val) :=
      congrArg (residueAddOrder N) (@ZMod.natCast_zmod_val N hn x).symm
    _ = _ := ZMod.addOrderOf_coe x.val (Nat.ne_of_gt hN)

#print axioms zmod_residue_fixed_iff
#print axioms zmod_additive_order
end CyclotomicCosets
