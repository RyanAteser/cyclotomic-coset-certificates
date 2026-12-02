module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs

public section

open scoped BigOperators
namespace CyclotomicCosets

theorem sum_clamp_add (f : ℕ → ℤ) (A k : ℕ) :
    (∑ i ∈ Finset.range (A+k), f (min i A)) =
    (∑ i ∈ Finset.range A, f i) + (k : ℤ) * f A := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hi))]
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, ih,
      min_eq_right (show A ≤ A+k by omega), Nat.cast_succ,
      add_mul, one_mul, add_assoc]

theorem sum_clamp (f : ℕ → ℤ) (A m : ℕ) (h : A ≤ m) :
    (∑ i ∈ Finset.range m, f (min i A)) =
    (∑ i ∈ Finset.range A, f i) + ((m-A : ℕ) : ℤ) * f A := by
  have he : A + (m-A) = m := by omega
  have hh := sum_clamp_add f A (m-A)
  rw [he] at hh
  exact hh

theorem mul_range_sum (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    c * (∑ i ∈ Finset.range n, f i) =
    ∑ i ∈ Finset.range n, c * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]

def rect (w : ℕ → ℕ → ℤ) (A B n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
    w (min a A) (min b B)

theorem rect_formula (w : ℕ → ℕ → ℤ) (A B n : ℕ)
    (ha : A ≤ n+1) (hb : B ≤ n+1) :
    rect w A B n =
      (∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, w a b) +
      (((n+1-B : ℕ) : ℤ) * (∑ a ∈ Finset.range A, w a B)) +
      (((n+1-A : ℕ) : ℤ) * (∑ b ∈ Finset.range B, w A b)) +
      (((n+1-A : ℕ) : ℤ) * ((n+1-B : ℕ) : ℤ) * w A B) := by
  unfold rect
  rw [sum_clamp (fun a => ∑ b ∈ Finset.range (n+1), w a (min b B)) A (n+1) ha]
  have hrow (a : ℕ) := sum_clamp (w a) B (n+1) hb
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← mul_range_sum, mul_add, ← mul_assoc, ← add_assoc]

#print axioms sum_clamp_add
#print axioms sum_clamp
#print axioms mul_range_sum
#print axioms rect_formula

end CyclotomicCosets
