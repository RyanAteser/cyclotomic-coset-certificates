import FinalRectV3
namespace CyclotomicCosets
set_option maxHeartbeats 100000

theorem grid_table_cast_3 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    Int.ofNat ((([[1,1],[1,1],[1,2],[2,4],[2,8]] : List (List Nat)).getD a []).getD b 0) = w3 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;> rcases eb with rfl | rfl <;> rfl

#print axioms grid_table_cast_3

theorem weight_cast_3_v3 (a b : Nat) :
    Int.ofNat (weight 3 1 2 1 a b) = w3 (min a 4) (min b 1) :=
  (congrArg Int.ofNat (weight_table_3 a b)).trans
    (grid_table_cast_3 (min a 4) (min b 1) (Nat.min_le_right _ _) (Nat.min_le_right _ _))

#print axioms weight_cast_3_v3

theorem orbit_count_3 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 3 (tenCoprime 3 n (by decide)))) : Int) =
      8*(n:Int)^2-14*(n:Int)-1 := by
  exact (weighted_rect n 3 1 2 1 4 1 (ZMod.unitOfCoprime 3 (tenCoprime 3 n (by decide))) w3
    (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_3 n a b (tenCoprime 3 n (by decide)) x) weight_cast_3_v3).trans (table3 n hn)

#print axioms orbit_count_3
end CyclotomicCosets
