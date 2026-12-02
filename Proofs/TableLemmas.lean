import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Intermediate table identities only. No claim of an orbit-count certificate. -/
open scoped BigOperators
namespace CyclotomicCosets
def w3 (a b : ℕ) : ℤ :=
  if b = 0 then (if a < 3 then 1 else 2)
  else if a < 2 then 1 else if a = 2 then 2 else if a = 3 then 4 else 8
def w7 (a b : ℕ) : ℤ :=
  if b = 0 then (if a < 3 then 1 else if a = 3 then 2 else 4)
  else if b = 1 then (if a < 2 then 1 else if a = 2 then 2 else
    if a = 3 then 4 else if a = 4 then 8 else 16)
  else if a < 2 then 5 else if a = 2 then 10 else if a = 3 then 20 else
    if a = 4 then 40 else 80
def w9 (a b : ℕ) : ℤ :=
  if b = 0 then (if a < 2 then 1 else if a = 2 then 2 else 4)
  else if a < 2 then 2 else if a = 2 then 4 else if a = 3 then 8 else 16
def w11 (a b : ℕ) : ℤ :=
  if b = 0 then (if a < 3 then 1 else 2)
  else if a < 3 then 4 else 8
def w13 (a b : ℕ) : ℤ :=
  if b = 0 then (if a < 2 then 1 else 2)
  else if a < 2 then 1 else if a = 2 then 2 else if a = 3 then 4 else 8
def rect (w : ℕ → ℕ → ℤ) (A B n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
    w (min a A) (min b B)

private theorem sum_clamp_add (f : ℕ → ℤ) (A k : ℕ) :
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
      min_eq_right (show A ≤ A+k by omega), Nat.cast_succ]
    ring

private theorem sum_clamp (f : ℕ → ℤ) (A m : ℕ) (h : A ≤ m) :
    (∑ i ∈ Finset.range m, f (min i A)) =
    (∑ i ∈ Finset.range A, f i) + ((m-A : ℕ) : ℤ) * f A := by
  have he : A + (m-A) = m := by omega
  have hh := sum_clamp_add f A (m-A)
  rw [he] at hh
  exact hh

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
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
theorem table3 (n : ℕ) (hn : 3 ≤ n) :
    rect w3 4 1 n = 8*(n:ℤ)^2 - 14*(n:ℤ) - 1 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ) := by omega
  rw [ha, hb]
  norm_num [w3, Finset.sum_range_succ] <;> ring
theorem table7 (n : ℕ) (hn : 4 ≤ n) :
    rect w7 5 2 n = 5*(16*(n:ℤ)^2 - 60*(n:ℤ) + 37) := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have ha : ((n+1-5 : ℕ) : ℤ) = (n:ℤ)-4 := by omega
  have hb : ((n+1-2 : ℕ) : ℤ) = (n:ℤ)-1 := by omega
  rw [ha, hb]
  norm_num [w7, Finset.sum_range_succ] <;> ring
theorem table9 (n : ℕ) (hn : 3 ≤ n) :
    rect w9 4 1 n = 4*(4*(n:ℤ)^2 - 7*(n:ℤ) - 1) := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ) := by omega
  rw [ha, hb]
  norm_num [w9, Finset.sum_range_succ] <;> ring
theorem table11 (n : ℕ) (hn : 2 ≤ n) :
    rect w11 3 1 n = 8*(n:ℤ)^2 - 2*(n:ℤ) - 1 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have ha : ((n+1-3 : ℕ) : ℤ) = (n:ℤ)-2 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ) := by omega
  rw [ha, hb]
  norm_num [w11, Finset.sum_range_succ] <;> ring
theorem table13 (n : ℕ) (hn : 3 ≤ n) :
    rect w13 4 1 n = 2*(n:ℤ)*(4*(n:ℤ)-7) := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ) := by omega
  rw [ha, hb]
  norm_num [w13, Finset.sum_range_succ] <;> ring
#print axioms rect_formula
#print axioms table3
#print axioms table7
#print axioms table9
#print axioms table11
#print axioms table13
end CyclotomicCosets
