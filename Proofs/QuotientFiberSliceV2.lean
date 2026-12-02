import CheckedTaskFiberSlice
import TaskUniformFiberSliceV2

namespace CyclotomicCosets

theorem quotient_fiber_card {X : Type} (s : Setoid X) (x : X) :
    Nat.card {y : X // Quotient.mk s y = Quotient.mk s x} =
      Nat.card {y : X // s.r y x} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y =>
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩)

theorem orbit_quotient_fiber_card {G X : Type} (g : Group G)
    (a : @MulAction G X g.toDivInvMonoid.toMonoid) (x : X) :
    Nat.card {y : X // Quotient.mk (@MulAction.orbitRel G X g a) y =
      Quotient.mk (@MulAction.orbitRel G X g a) x} =
    Nat.card {y : X // (@MulAction.orbit G X a.toSemigroupAction.toSMul x) y} := by
  exact quotient_fiber_card (@MulAction.orbitRel G X g a) x

theorem uniform_orbit_quotient_card {G X : Type} (g : Group G)
    (a : @MulAction G X g.toDivInvMonoid.toMonoid) (r : Nat) (hr : r ≠ 0)
    (h : ∀ x : X, Nat.card {y : X // (@MulAction.orbit G X a.toSemigroupAction.toSMul x) y} = r) :
    Nat.card X = Nat.card (@MulAction.orbitRel.Quotient G X g a) * r := by
  apply uniform_fibers_card (Quotient.mk (@MulAction.orbitRel G X g a)) r hr
  intro i
  refine Quotient.inductionOn i ?_
  intro x
  exact (orbit_quotient_fiber_card g a x).trans (h x)

#print axioms quotient_fiber_card
#print axioms orbit_quotient_fiber_card
#print axioms uniform_orbit_quotient_card
end CyclotomicCosets
