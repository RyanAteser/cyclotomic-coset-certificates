import FinalRectV3
namespace CyclotomicCosets
set_option maxHeartbeats 100000

theorem grid_table_cast_7 (a b : Nat) (ha : a ≤ 5) (hb : b ≤ 2) :
    Int.ofNat (([[1,1,5],[1,1,5],[1,2,10],[2,4,20],[4,8,40],[4,16,80]] : List (List Nat)).getD a [] |>.getD b 0) = w7 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have eb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases eb with rfl | rfl | rfl <;> rfl

theorem weight_cast_7_v3 (a b : Nat) :
    Int.ofNat (weight 4 1 2 2 a b) = w7 (min a 5) (min b 2) :=
  (congrArg Int.ofNat (weight_table_7 a b)).trans
    (grid_table_cast_7 (min a 5) (min b 2) (Nat.min_le_right _ _) (Nat.min_le_right _ _))

theorem orbit_count_7 (n : Nat) (hn : 4 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 7 (tenCoprime 7 n (by decide)))) : Int) =
      80*(n:Int)^2-300*(n:Int)+185 := by
  exact (weighted_rect n 4 1 2 2 5 2 (ZMod.unitOfCoprime 7 (tenCoprime 7 n (by decide))) w7
    (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_7 n a b (tenCoprime 7 n (by decide)) x) weight_cast_7_v3).trans (table7 n hn)

theorem grid_table_cast_9 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    Int.ofNat (([[1,2],[1,2],[2,4],[4,8],[4,16]] : List (List Nat)).getD a [] |>.getD b 0) = w9 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;> rcases eb with rfl | rfl <;> rfl

theorem weight_cast_9_v3 (a b : Nat) :
    Int.ofNat (weight 3 0 1 1 a b) = w9 (min a 4) (min b 1) :=
  (congrArg Int.ofNat (weight_table_9 a b)).trans
    (grid_table_cast_9 (min a 4) (min b 1) (Nat.min_le_right _ _) (Nat.min_le_right _ _))

theorem orbit_count_9 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 9 (tenCoprime 9 n (by decide)))) : Int) =
      16*(n:Int)^2-28*(n:Int)-4 := by
  exact (weighted_rect n 3 0 1 1 4 1 (ZMod.unitOfCoprime 9 (tenCoprime 9 n (by decide))) w9
    (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_9 n a b (tenCoprime 9 n (by decide)) x) weight_cast_9_v3).trans (table9 n hn)

theorem grid_table_cast_11 (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 1) :
    Int.ofNat (([[1,4],[1,4],[1,4],[2,8]] : List (List Nat)).getD a [] |>.getD b 0) = w11 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl <;> rcases eb with rfl | rfl <;> rfl

theorem weight_cast_11_v3 (a b : Nat) :
    Int.ofNat (weight 3 1 0 1 a b) = w11 (min a 3) (min b 1) :=
  (congrArg Int.ofNat (weight_table_11 a b)).trans
    (grid_table_cast_11 (min a 3) (min b 1) (Nat.min_le_right _ _) (Nat.min_le_right _ _))

theorem orbit_count_11 (n : Nat) (hn : 2 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 11 (tenCoprime 11 n (by decide)))) : Int) =
      8*(n:Int)^2-2*(n:Int)-1 := by
  exact (weighted_rect n 3 1 0 1 3 1 (ZMod.unitOfCoprime 11 (tenCoprime 11 n (by decide))) w11
    (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_11 n a b (tenCoprime 11 n (by decide)) x) weight_cast_11_v3).trans (table11 n hn)

theorem grid_table_cast_13 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    Int.ofNat (([[1,1],[1,1],[2,2],[2,4],[2,8]] : List (List Nat)).getD a [] |>.getD b 0) = w13 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;> rcases eb with rfl | rfl <;> rfl

theorem weight_cast_13_v3 (a b : Nat) :
    Int.ofNat (weight 2 0 2 1 a b) = w13 (min a 4) (min b 1) :=
  (congrArg Int.ofNat (weight_table_13 a b)).trans
    (grid_table_cast_13 (min a 4) (min b 1) (Nat.min_le_right _ _) (Nat.min_le_right _ _))

theorem orbit_count_13 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 13 (tenCoprime 13 n (by decide)))) : Int) =
      8*(n:Int)^2-14*(n:Int) := by
  exact (weighted_rect n 2 0 2 1 4 1 (ZMod.unitOfCoprime 13 (tenCoprime 13 n (by decide))) w13
    (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_13 n a b (tenCoprime 13 n (by decide)) x) weight_cast_13_v3).trans (table13 n hn)

#print axioms grid_table_cast_7
#print axioms weight_cast_7_v3
#print axioms orbit_count_7
#print axioms grid_table_cast_9
#print axioms weight_cast_9_v3
#print axioms orbit_count_9
#print axioms grid_table_cast_11
#print axioms weight_cast_11_v3
#print axioms orbit_count_11
#print axioms grid_table_cast_13
#print axioms weight_cast_13_v3
#print axioms orbit_count_13
end CyclotomicCosets
