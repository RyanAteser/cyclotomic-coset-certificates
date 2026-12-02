module
public import Mathlib.Data.Nat.Totient
public import StratumCoordinatesV2
public section

namespace CyclotomicCosets

theorem stratum_cardinality (g d : Nat) (hg : 0 < g) :
    Nat.card {x : Nat // x < g*d ∧ Nat.gcd (g*d) x = g} = Nat.totient d := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  symm
  let f : {u : Nat // u < d ∧ Nat.Coprime d u} →
      {x : Nat // x < g*d ∧ Nat.gcd (g*d) x = g} :=
    fun u => ⟨g*u.val, (stratum_coordinates g d (g*u.val) hg).mpr
      ⟨u.val, u.property.1, u.property.2, rfl⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro u v huv
    apply Subtype.ext
    exact (stratum_coordinate_unique g u.val v.val hg).mp
      (congrArg Subtype.val huv)
  · intro x
    obtain ⟨u, hu, hc, he⟩ := (stratum_coordinates g d x.val hg).mp x.property
    exact ⟨⟨u, hu, hc⟩, Subtype.ext he.symm⟩

#print axioms stratum_cardinality

end CyclotomicCosets
