import CheckedOrbitSlice
import StratumCoordinatesV2
#check @MulAction.minimalPeriod_eq_card
#check @MulAction.pow_smul_eq_iff_minimalPeriod_dvd
#check @MulAction.orbit
#check @Subgroup.zpowers
#check @Nat.card_eq_fintype_card
#check @Group.toDivInvMonoid
#check @Group.toMonoid
#check @Fintype.ofFinite
#check @MulAction.selfEquivSigmaOrbits
#check @Nat.card_sigma
#check @ZMod.unitOfCoprime
#check @ZMod.val_natCast
#check @Units.smul_def
#check @Function.isPeriodicPt_iff_minimalPeriod_dvd

namespace CyclotomicCosets

theorem minimalPeriod_of_exact_divisibility {X : Type} (f : X → X) (x : X) (r : Nat)
    (h : ∀ m : Nat, Function.IsPeriodicPt f m x ↔ r ∣ m) :
    Function.minimalPeriod f x = r := by
  have hd (m : Nat) : Function.minimalPeriod f x ∣ m ↔ r ∣ m :=
    (Function.isPeriodicPt_iff_minimalPeriod_dvd).symm.trans (h m)
  exact Nat.dvd_antisymm ((hd r).mpr (Nat.dvd_refl r)) ((hd _).mp (Nat.dvd_refl _))

#print axioms minimalPeriod_of_exact_divisibility

end CyclotomicCosets
