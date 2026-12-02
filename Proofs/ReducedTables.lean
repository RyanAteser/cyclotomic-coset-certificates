module

public import Clamp

public section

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

theorem table3 (n : ℕ) (hn : 3 ≤ n) :
    rect w3 4 1 n = 8*(n:ℤ)^2 - 14*(n:ℤ) - 1 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have hp : (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 1, w3 a b) = 5 := by decide
  have hq : (∑ a ∈ Finset.range 4, w3 a 1) = 8 := by decide
  have hr : (∑ b ∈ Finset.range 1, w3 4 b) = 2 := by decide
  have hk : w3 4 1 = 8 := by decide
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ)-0 := by omega
  rw [hp, hq, hr, hk, ha, hb]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

#print axioms table3

theorem table7 (n : ℕ) (hn : 4 ≤ n) :
    rect w7 5 2 n = 80*(n:ℤ)^2 - 300*(n:ℤ) + 185 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have hp : (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 2, w7 a b) = 25 := by decide
  have hq : (∑ a ∈ Finset.range 5, w7 a 2) = 80 := by decide
  have hr : (∑ b ∈ Finset.range 2, w7 5 b) = 20 := by decide
  have hk : w7 5 2 = 80 := by decide
  have ha : ((n+1-5 : ℕ) : ℤ) = (n:ℤ)-4 := by omega
  have hb : ((n+1-2 : ℕ) : ℤ) = (n:ℤ)-1 := by omega
  rw [hp, hq, hr, hk, ha, hb]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

#print axioms table7

theorem table9 (n : ℕ) (hn : 3 ≤ n) :
    rect w9 4 1 n = 16*(n:ℤ)^2 - 28*(n:ℤ) - 4 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have hp : (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 1, w9 a b) = 8 := by decide
  have hq : (∑ a ∈ Finset.range 4, w9 a 1) = 16 := by decide
  have hr : (∑ b ∈ Finset.range 1, w9 4 b) = 4 := by decide
  have hk : w9 4 1 = 16 := by decide
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ)-0 := by omega
  rw [hp, hq, hr, hk, ha, hb]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

#print axioms table9

theorem table11 (n : ℕ) (hn : 2 ≤ n) :
    rect w11 3 1 n = 8*(n:ℤ)^2 - 2*(n:ℤ) - 1 := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have hp : (∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 1, w11 a b) = 3 := by decide
  have hq : (∑ a ∈ Finset.range 3, w11 a 1) = 12 := by decide
  have hr : (∑ b ∈ Finset.range 1, w11 3 b) = 2 := by decide
  have hk : w11 3 1 = 8 := by decide
  have ha : ((n+1-3 : ℕ) : ℤ) = (n:ℤ)-2 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ)-0 := by omega
  rw [hp, hq, hr, hk, ha, hb]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

#print axioms table11

theorem table13 (n : ℕ) (hn : 3 ≤ n) :
    rect w13 4 1 n = 8*(n:ℤ)^2 - 14*(n:ℤ) := by
  rw [rect_formula _ _ _ _ (by omega) (by omega)]
  have hp : (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 1, w13 a b) = 6 := by decide
  have hq : (∑ a ∈ Finset.range 4, w13 a 1) = 8 := by decide
  have hr : (∑ b ∈ Finset.range 1, w13 4 b) = 2 := by decide
  have hk : w13 4 1 = 8 := by decide
  have ha : ((n+1-4 : ℕ) : ℤ) = (n:ℤ)-3 := by omega
  have hb : ((n+1-1 : ℕ) : ℤ) = (n:ℤ)-0 := by omega
  rw [hp, hq, hr, hk, ha, hb]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

#print axioms table13

end CyclotomicCosets
