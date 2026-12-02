import FinalCountV3
namespace CyclotomicCosets

noncomputable abbrev intSum {α : Type} (s : Finset α) (f : α → Int) :=
  @Finset.sum α Int Int.instAddCommMonoid s f
noncomputable abbrev finUniv (n : Nat) := @Finset.univ (Fin n) (Fin.fintype n)

theorem int_sum_rect (n A B : Nat) (w : Nat → Nat → Int) :
    intSum (indexUniv n) (fun i => w (min i.1.val A) (min i.2.val B)) = rect w A B n := by
  let f : Nat → Nat → Int := fun a b => w (min a A) (min b B)
  calc
    _ = intSum (finUniv (n+1)) (fun a => intSum (finUniv (n+1)) (fun b => f a.val b.val)) :=
      @Fintype.sum_prod_type Int (Fin (n+1)) (Fin (n+1)) (Fin.fintype _) (Fin.fintype _) Int.instAddCommMonoid (fun i => f i.1.val i.2.val)
    _ = intSum (finUniv (n+1)) (fun a => intSum (Finset.range (n+1)) (f a.val)) := by
      apply congrArg (intSum (finUniv (n+1)))
      funext a
      exact @Fin.sum_univ_eq_sum_range Int Int.instAddCommMonoid (f a.val) (n+1)
    _ = rect w A B n :=
      @Fin.sum_univ_eq_sum_range Int Int.instAddCommMonoid (fun a => intSum (Finset.range (n+1)) (f a)) (n+1)

theorem weighted_rect (n o f r c A B : Nat) (u : residueUnits (10^n))
    (w : Nat → Nat → Int)
    (ho : 2 ≤ o) (hf : f ≤ 1) (hr : r ≤ 2) (hc : 1 ≤ c)
    (h : ∀ a b (x : residueStratum (10^n) (2^a*5^b)),
      Nat.card {y : ZMod (10^n) // residueOrbit (10^n) u x.val y} = periodProduct o f r c a b)
    (hw : ∀ a b : Nat, (weight o f r c a b : Int) = w (min a A) (min b B)) :
    (Nat.card (residueQuotient (10^n) u) : Int) = rect w A B n := by
  rw [quotient_weight_sum n o f r c u ho hf hr hc h]
  calc
    _ = intSum (indexUniv n) (fun i => (weight o f r c i.1.val i.2.val : Int)) :=
      @Nat.cast_sum _ _ Int.instCommRing.toRing.toSemiring.toNonAssocSemiring.toAddCommMonoidWithOne (indexUniv n) (fun i => weight o f r c i.1.val i.2.val)
    _ = intSum (indexUniv n) (fun i => w (min i.1.val A) (min i.2.val B)) := by
      apply congrArg (intSum (indexUniv n))
      funext i
      exact hw _ _
    _ = rect w A B n := int_sum_rect n A B w

theorem tenCoprime (q n : Nat) (h : Nat.Coprime q 10) : Nat.Coprime q (10^n) :=
  h.pow_right n

#print axioms int_sum_rect
#print axioms weighted_rect
#print axioms tenCoprime
end CyclotomicCosets
