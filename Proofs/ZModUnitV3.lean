import CheckedUnitSlice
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



namespace CyclotomicCosets

noncomputable abbrev residueMonoid (N : Nat) :=
  (ZMod.commRing N).toRing.toSemiring.toMonoidWithZero.toMonoid

noncomputable abbrev residueUnits (N : Nat) :=
  @Units (ZMod N) (residueMonoid N)

noncomputable abbrev residueGroup (N : Nat) :=
  @Units.instGroup (ZMod N) (residueMonoid N)

noncomputable abbrev residueAction (N : Nat) :=
  @Units.instMulAction (ZMod N) (ZMod N) (residueMonoid N)
    (@Monoid.toMulAction (ZMod N) (residueMonoid N))

noncomputable abbrev residueUnitSmul (N : Nat) :=
  @SMul.smul (residueUnits N) (ZMod N) (residueAction N).toSemigroupAction.toSMul

noncomputable abbrev residueUnitPow (N : Nat) :=
  @Pow.pow (residueUnits N) Nat
    (residueGroup N).toDivInvMonoid.toMonoid.toNPow.toPow

noncomputable abbrev residuePow (N : Nat) :=
  @Pow.pow (ZMod N) Nat (residueMonoid N).toNPow.toPow

theorem zmod_unit_power_fixed_iff (N q m : Nat) (hN : 0 < N) (hq : 0 < q)
    (hc : Nat.Coprime q N) (x : ZMod N) :
    residueUnitSmul N (residueUnitPow N (ZMod.unitOfCoprime q hc) m) x = x ↔
      residueAddOrder N x ∣ q^m-1 := by
  have hcast : @Units.val (ZMod N) (residueMonoid N)
      (residueUnitPow N (ZMod.unitOfCoprime q hc) m) = residueCast N (q^m) := by
    calc
      _ = residuePow N (residueCast N q) m := rfl
      _ = _ := (@Nat.cast_pow (ZMod N) (ZMod.commRing N).toRing.toSemiring q m).symm
  change residueMul N (@Units.val (ZMod N) (residueMonoid N)
      (residueUnitPow N (ZMod.unitOfCoprime q hc) m)) x = x ↔ _
  rw [hcast, zmod_additive_order N hN x]
  exact zmod_residue_fixed_iff N q m hN hq x

theorem zmod_unit_exact_period (N q r : Nat) (hN : 0 < N) (hq : 0 < q)
    (hc : Nat.Coprime q N) (x : ZMod N)
    (hp : ∀ m : Nat, residueAddOrder N x ∣ q^m-1 ↔ r ∣ m) :
    Function.minimalPeriod (residueUnitSmul N (ZMod.unitOfCoprime q hc)) x = r := by
  have hd (m : Nat) :
      Function.minimalPeriod (residueUnitSmul N (ZMod.unitOfCoprime q hc)) x ∣ m ↔ r ∣ m :=
    (@MulAction.pow_smul_eq_iff_minimalPeriod_dvd (ZMod N) (residueUnits N)
      (residueGroup N) (residueAction N) (ZMod.unitOfCoprime q hc) x m).symm.trans
      ((zmod_unit_power_fixed_iff N q m hN hq hc x).trans (hp m))
  exact Nat.dvd_antisymm ((hd r).mpr (Nat.dvd_refl r)) ((hd _).mp (Nat.dvd_refl _))

noncomputable abbrev residueCyclic (N : Nat) (u : residueUnits N) :=
  @Subgroup.zpowers (residueUnits N) (residueGroup N) u

noncomputable abbrev residueCyclicType (N : Nat) (u : residueUnits N) :=
  {v : residueUnits N // @SetLike.coe _ _ (@Subgroup.instSetLike (residueUnits N) (residueGroup N))
      (residueCyclic N u) v}

noncomputable abbrev residueCyclicAction (N : Nat) (u : residueUnits N) :=
  @Subgroup.instMulAction (residueUnits N) (ZMod N) (residueGroup N)
    (residueAction N) (residueCyclic N u)

noncomputable abbrev residueOrbit (N : Nat) (u : residueUnits N) (x : ZMod N) :=
  @MulAction.orbit (residueCyclicType N u) (ZMod N)
    (residueCyclicAction N u).toSemigroupAction.toSMul x

theorem zmod_unit_exact_orbit_card (N q r : Nat) (hN : 0 < N) (hq : 0 < q)
    (hc : Nat.Coprime q N) (x : ZMod N)
    (hp : ∀ m : Nat, residueAddOrder N x ∣ q^m-1 ↔ r ∣ m) :
    Nat.card {y : ZMod N // residueOrbit N (ZMod.unitOfCoprime q hc) x y} = r := by
  calc
    _ = Nat.card (ZMod (Function.minimalPeriod (residueUnitSmul N (ZMod.unitOfCoprime q hc)) x)) :=
      Nat.card_congr (@MulAction.orbitZPowersEquiv (residueUnits N) (ZMod N)
        (residueGroup N) (ZMod.unitOfCoprime q hc) (residueAction N) x)
    _ = _ := (Nat.card_zmod _).trans (zmod_unit_exact_period N q r hN hq hc x hp)

#print axioms zmod_unit_power_fixed_iff
#print axioms zmod_unit_exact_period
#print axioms zmod_unit_exact_orbit_card
end CyclotomicCosets
