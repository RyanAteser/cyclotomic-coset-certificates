module
public import ArithmeticWeights
public section
namespace CyclotomicCosets

theorem binary_period_all (q offset floor a m : Nat) (hq : q%2=1)
    (h : ∀ a m : Nat, 2≤a → (2^a ∣ q^m-1 ↔ 2^floor*2^(a-offset) ∣ m)) :
    2^a ∣ q^m-1 ↔ 2^(binaryExponent offset floor a) ∣ m := by
  by_cases ha : a≤1
  · have hh : a=0 ∨ a=1 := by omega
    rcases hh with h0 | h1
    · subst a; simp [binaryExponent]
    · subst a
      simp only [binaryExponent, if_pos (by decide : 1≤1), Nat.pow_zero, Nat.one_dvd, iff_true, Nat.pow_one]
      exact odd_mod_two_period q m hq
  · rw [binaryExponent, if_neg ha, Nat.pow_add]
    exact h a m (by omega)

theorem five_period_all (q r c b m : Nat) (hc : 1≤c)
    (h : ∀ b m : Nat, 1≤b → (5^b ∣ q^m-1 ↔ 2^r*5^(b-c) ∣ m)) :
    5^b ∣ q^m-1 ↔ 2^(fiveBinaryExponent r b)*5^(fiveExponent c b) ∣ m := by
  by_cases hb : b=0
  · subst b; simp [fiveBinaryExponent, fiveExponent]
  · simp only [fiveBinaryExponent, if_neg hb, fiveExponent]
    exact h b m (by omega)

theorem all_period_product (q offset floor r c a b m : Nat)
    (hq : q%2=1) (hc : 1≤c)
    (h2 : ∀ a m : Nat, 2≤a → (2^a ∣ q^m-1 ↔ 2^floor*2^(a-offset) ∣ m))
    (h5 : ∀ b m : Nat, 1≤b → (5^b ∣ q^m-1 ↔ 2^r*5^(b-c) ∣ m)) :
    2^a*5^b ∣ q^m-1 ↔ periodProduct offset floor r c a b ∣ m := by
  rw [two_five_combine q a b _ _ m
    (fun n => binary_period_all q offset floor a n hq h2)
    (fun n => five_period_all q r c b n hc h5)]
  rw [lcm_two_five]
  rfl

#print axioms binary_period_all
#print axioms five_period_all
#print axioms all_period_product

theorem period_product_3 (a b m : Nat) :
    2^a*5^b ∣ 3^m-1 ↔ periodProduct 3 1 2 1 a b ∣ m := by
  exact all_period_product 3 3 1 2 1 a b m (by decide) (by decide)
    (fun a m h => order_2_3 a m h) (fun b m h => order_5_3 b m h)

theorem weight_grid_3 : ∀ a : Fin 5, ∀ b : Fin 2,
    weight 3 1 2 1 a.val b.val = (([[1,1],[1,1],[1,2],[2,4],[2,8]] : List (List Nat)).getD a.val []).getD b.val 0 := by decide

theorem weight_table_3 (a b : Nat) :
    weight 3 1 2 1 a b =
      (([[1,1],[1,1],[1,2],[2,4],[2,8]] : List (List Nat)).getD (min a 4) []).getD (min b 1) 0 := by
  rw [weight_stable 3 1 2 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact weight_grid_3 ⟨min a 4, by omega⟩ ⟨min b 1, by omega⟩

#print axioms period_product_3
#print axioms weight_grid_3
#print axioms weight_table_3

theorem period_product_7 (a b m : Nat) :
    2^a*5^b ∣ 7^m-1 ↔ periodProduct 4 1 2 2 a b ∣ m := by
  exact all_period_product 7 4 1 2 2 a b m (by decide) (by decide)
    (fun a m h => order_2_7 a m h) (fun b m h => order_5_7 b m h)

theorem weight_grid_7 : ∀ a : Fin 6, ∀ b : Fin 3,
    weight 4 1 2 2 a.val b.val = (([[1,1,5],[1,1,5],[1,2,10],[2,4,20],[4,8,40],[4,16,80]] : List (List Nat)).getD a.val []).getD b.val 0 := by decide

theorem weight_table_7 (a b : Nat) :
    weight 4 1 2 2 a b =
      (([[1,1,5],[1,1,5],[1,2,10],[2,4,20],[4,8,40],[4,16,80]] : List (List Nat)).getD (min a 5) []).getD (min b 2) 0 := by
  rw [weight_stable 4 1 2 2 5 2 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact weight_grid_7 ⟨min a 5, by omega⟩ ⟨min b 2, by omega⟩

#print axioms period_product_7
#print axioms weight_grid_7
#print axioms weight_table_7

theorem period_product_9 (a b m : Nat) :
    2^a*5^b ∣ 9^m-1 ↔ periodProduct 3 0 1 1 a b ∣ m := by
  exact all_period_product 9 3 0 1 1 a b m (by decide) (by decide)
    (fun a m h => order_2_9 a m h) (fun b m h => order_5_9 b m h)

theorem weight_grid_9 : ∀ a : Fin 5, ∀ b : Fin 2,
    weight 3 0 1 1 a.val b.val = (([[1,2],[1,2],[2,4],[4,8],[4,16]] : List (List Nat)).getD a.val []).getD b.val 0 := by decide

theorem weight_table_9 (a b : Nat) :
    weight 3 0 1 1 a b =
      (([[1,2],[1,2],[2,4],[4,8],[4,16]] : List (List Nat)).getD (min a 4) []).getD (min b 1) 0 := by
  rw [weight_stable 3 0 1 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact weight_grid_9 ⟨min a 4, by omega⟩ ⟨min b 1, by omega⟩

#print axioms period_product_9
#print axioms weight_grid_9
#print axioms weight_table_9

theorem period_product_11 (a b m : Nat) :
    2^a*5^b ∣ 11^m-1 ↔ periodProduct 3 1 0 1 a b ∣ m := by
  exact all_period_product 11 3 1 0 1 a b m (by decide) (by decide)
    (fun a m h => order_2_11 a m h) (fun b m h => order_5_11 b m h)

theorem weight_grid_11 : ∀ a : Fin 4, ∀ b : Fin 2,
    weight 3 1 0 1 a.val b.val = (([[1,4],[1,4],[1,4],[2,8]] : List (List Nat)).getD a.val []).getD b.val 0 := by decide

theorem weight_table_11 (a b : Nat) :
    weight 3 1 0 1 a b =
      (([[1,4],[1,4],[1,4],[2,8]] : List (List Nat)).getD (min a 3) []).getD (min b 1) 0 := by
  rw [weight_stable 3 1 0 1 3 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact weight_grid_11 ⟨min a 3, by omega⟩ ⟨min b 1, by omega⟩

#print axioms period_product_11
#print axioms weight_grid_11
#print axioms weight_table_11

theorem period_product_13 (a b m : Nat) :
    2^a*5^b ∣ 13^m-1 ↔ periodProduct 2 0 2 1 a b ∣ m := by
  exact all_period_product 13 2 0 2 1 a b m (by decide) (by decide)
    (fun a m h => order_2_13 a m h) (fun b m h => order_5_13 b m h)

theorem weight_grid_13 : ∀ a : Fin 5, ∀ b : Fin 2,
    weight 2 0 2 1 a.val b.val = (([[1,1],[1,1],[2,2],[2,4],[2,8]] : List (List Nat)).getD a.val []).getD b.val 0 := by decide

theorem weight_table_13 (a b : Nat) :
    weight 2 0 2 1 a b =
      (([[1,1],[1,1],[2,2],[2,4],[2,8]] : List (List Nat)).getD (min a 4) []).getD (min b 1) 0 := by
  rw [weight_stable 2 0 2 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact weight_grid_13 ⟨min a 4, by omega⟩ ⟨min b 1, by omega⟩

#print axioms period_product_13
#print axioms weight_grid_13
#print axioms weight_table_13

end CyclotomicCosets
