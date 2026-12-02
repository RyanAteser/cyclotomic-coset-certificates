import CheckedTaskFiberSlice
import TaskUniformFiberSliceV2

namespace CyclotomicCosets

#check @MulAction.orbitRel
#check @MulAction.orbitRel.Quotient
#check @MulAction.orbitRel_apply
#check @MulAction.orbit
#check @MulAction.minimalPeriod_eq_card
#check @MulAction.pow_smul_eq_iff_minimalPeriod_dvd
#check @Group.toDivInvMonoid
#check @Group.toMonoid
#check @MulAction.toSMul
#check @Quotient.exact
#check @Quotient.sound

theorem quotient_fiber_card {X : Type} (s : Setoid X) (x : X) :
    Nat.card {y : X // Quotient.mk s y = Quotient.mk s x} =
      Nat.card {y : X // s.r y x} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y =>
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩)

#print axioms quotient_fiber_card
end CyclotomicCosets
