import CheckedResidueSlice
import ResidueStratum

namespace CyclotomicCosets

local instance zmodMul (N : Nat) : Mul (ZMod N) :=
  (ZMod.commRing N).toRing.toSemiring.toMonoidWithZero.toMonoid.toSemigroup.toMul
local instance zmodNatCast (N : Nat) : NatCast (ZMod N) :=
  (ZMod.commRing N).toRing.toAddGroupWithOne.toAddMonoidWithOne.toNatCast

theorem zmod_residue_fixed_iff (N q m : Nat) (hN : 0 < N) (hq : 0 < q)
    (x : ZMod N) :
    ((q^m : Nat) : ZMod N) * x = x ↔ N / Nat.gcd N x.val ∣ q^m - 1 := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hx : x.val < N := ZMod.val_lt x
  have hv : (((q^m : Nat) : ZMod N) * x).val = (q^m*x.val)%N := by
    rw [ZMod.val_mul, ZMod.val_natCast]
    have hm := Nat.mul_mod (q^m) x.val N
    rw [Nat.mod_eq_of_lt hx] at hm
    exact hm.symm
  rw [← residue_fixed_iff N q x.val m hN hq, Nat.mod_eq_of_lt hx]
  constructor
  · intro h
    exact hv.symm.trans (congrArg ZMod.val h)
  · intro h
    exact ZMod.val_injective N (hv.trans h)

theorem zmod_additive_order (N : Nat) (hN : 0 < N) (x : ZMod N) :
    @addOrderOf (ZMod N) (ZMod.commRing N).toRing.toAddCommGroup.toAddGroup.toSubNegMonoid.toAddMonoid x = N / Nat.gcd N x.val := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  calc
    _ = @addOrderOf (ZMod N) (ZMod.commRing N).toRing.toAddCommGroup.toAddGroup.toSubNegMonoid.toAddMonoid (x.val : ZMod N) := congrArg (@addOrderOf (ZMod N) (ZMod.commRing N).toRing.toAddCommGroup.toAddGroup.toSubNegMonoid.toAddMonoid) (ZMod.natCast_zmod_val x).symm
    _ = _ := ZMod.addOrderOf_coe x.val (Nat.ne_of_gt hN)

#print axioms zmod_residue_fixed_iff
#print axioms zmod_additive_order
end CyclotomicCosets
