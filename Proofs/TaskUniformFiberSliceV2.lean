import CheckedTaskFiberSlice
import StratumCoordinatesV2
namespace CyclotomicCosets

theorem uniform_fibers_equiv {X I : Type} (f : X → I) (r : Nat)
    (e : ∀ i : I, Equiv {x : X // f x = i} (Fin r)) :
    Nat.card X = Nat.card I * r := by
  calc
    Nat.card X = Nat.card (Sigma fun i : I => {x : X // f x = i}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = Nat.card (I × Fin r) := Nat.card_congr (Equiv.sigmaEquivProdOfEquiv e)
    _ = Nat.card I * r := by rw [Nat.card_prod, Nat.card_fin]

theorem uniform_fibers_card {X I : Type} (f : X → I) (r : Nat)
    (hr : r ≠ 0) (h : ∀ i : I, Nat.card {x : X // f x = i} = r) :
    Nat.card X = Nat.card I * r := by
  apply uniform_fibers_equiv f r
  intro i
  have hpos : Nat.card {x : X // f x = i} ≠ 0 := by rw [h i]; exact hr
  exact Eq.ndrec (motive := fun n => Equiv {x : X // f x = i} (Fin n)) (Nat.equivFinOfCardPos hpos) (h i)

theorem minimalPeriod_of_exact_divisibility {X : Type} (f : X → X) (x : X) (r : Nat)
    (h : ∀ m : Nat, Function.IsPeriodicPt f m x ↔ r ∣ m) :
    Function.minimalPeriod f x = r := by
  have hd (m : Nat) : Function.minimalPeriod f x ∣ m ↔ r ∣ m :=
    (Function.isPeriodicPt_iff_minimalPeriod_dvd).symm.trans (h m)
  exact Nat.dvd_antisymm ((hd r).mpr (Nat.dvd_refl r)) ((hd _).mp (Nat.dvd_refl _))

#print axioms uniform_fibers_equiv
#print axioms uniform_fibers_card
#print axioms minimalPeriod_of_exact_divisibility
end CyclotomicCosets
