import FinalRectV3
namespace CyclotomicCosets

theorem grid_cast_3 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    (weight 3 1 2 1 a b : Int) = w3 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;>
    rcases eb with rfl | rfl <;> rfl

theorem weight_cast_3 (a b : Nat) :
    (weight 3 1 2 1 a b : Int) = w3 (min a 4) (min b 1) := by
  rw [weight_stable 3 1 2 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact grid_cast_3 _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem orbit_count_3 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 3 (tenCoprime 3 n (by decide)))) : Int) =
      8*(n:Int)^2-14*(n:Int)-1 := by
  exact (weighted_rect n 3 1 2 1 4 1 _ w3 (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_3 n a b (tenCoprime 3 n (by decide)) x) weight_cast_3).trans (table3 n hn)

theorem grid_cast_7 (a b : Nat) (ha : a ≤ 5) (hb : b ≤ 2) :
    (weight 4 1 2 2 a b : Int) = w7 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have eb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases eb with rfl | rfl | rfl <;> rfl

theorem weight_cast_7 (a b : Nat) :
    (weight 4 1 2 2 a b : Int) = w7 (min a 5) (min b 2) := by
  rw [weight_stable 4 1 2 2 5 2 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact grid_cast_7 _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem orbit_count_7 (n : Nat) (hn : 4 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 7 (tenCoprime 7 n (by decide)))) : Int) =
      80*(n:Int)^2-300*(n:Int)+185 := by
  exact (weighted_rect n 4 1 2 2 5 2 _ w7 (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_7 n a b (tenCoprime 7 n (by decide)) x) weight_cast_7).trans (table7 n hn)

theorem grid_cast_9 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    (weight 3 0 1 1 a b : Int) = w9 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;>
    rcases eb with rfl | rfl <;> rfl

theorem weight_cast_9 (a b : Nat) :
    (weight 3 0 1 1 a b : Int) = w9 (min a 4) (min b 1) := by
  rw [weight_stable 3 0 1 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact grid_cast_9 _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem orbit_count_9 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 9 (tenCoprime 9 n (by decide)))) : Int) =
      16*(n:Int)^2-28*(n:Int)-4 := by
  exact (weighted_rect n 3 0 1 1 4 1 _ w9 (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_9 n a b (tenCoprime 9 n (by decide)) x) weight_cast_9).trans (table9 n hn)

theorem grid_cast_11 (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 1) :
    (weight 3 1 0 1 a b : Int) = w11 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl <;>
    rcases eb with rfl | rfl <;> rfl

theorem weight_cast_11 (a b : Nat) :
    (weight 3 1 0 1 a b : Int) = w11 (min a 3) (min b 1) := by
  rw [weight_stable 3 1 0 1 3 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact grid_cast_11 _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem orbit_count_11 (n : Nat) (hn : 2 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 11 (tenCoprime 11 n (by decide)))) : Int) =
      8*(n:Int)^2-2*(n:Int)-1 := by
  exact (weighted_rect n 3 1 0 1 3 1 _ w11 (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_11 n a b (tenCoprime 11 n (by decide)) x) weight_cast_11).trans (table11 n hn)

theorem grid_cast_13 (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 1) :
    (weight 2 0 2 1 a b : Int) = w13 a b := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl | rfl | rfl | rfl | rfl <;>
    rcases eb with rfl | rfl <;> rfl

theorem weight_cast_13 (a b : Nat) :
    (weight 2 0 2 1 a b : Int) = w13 (min a 4) (min b 1) := by
  rw [weight_stable 2 0 2 1 4 1 a b (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact grid_cast_13 _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem orbit_count_13 (n : Nat) (hn : 3 ≤ n) :
    (Nat.card (residueQuotient (10^n) (ZMod.unitOfCoprime 13 (tenCoprime 13 n (by decide)))) : Int) =
      8*(n:Int)^2-14*(n:Int) := by
  exact (weighted_rect n 2 0 2 1 4 1 _ w13 (by decide) (by decide) (by decide) (by decide)
    (fun a b x => zmod_stratum_orbit_card_13 n a b (tenCoprime 13 n (by decide)) x) weight_cast_13).trans (table13 n hn)

#print axioms grid_cast_3
#print axioms weight_cast_3
#print axioms orbit_count_3
#print axioms grid_cast_7
#print axioms weight_cast_7
#print axioms orbit_count_7
#print axioms grid_cast_9
#print axioms weight_cast_9
#print axioms orbit_count_9
#print axioms grid_cast_11
#print axioms weight_cast_11
#print axioms orbit_count_11
#print axioms grid_cast_13
#print axioms weight_cast_13
#print axioms orbit_count_13
end CyclotomicCosets
