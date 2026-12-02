module
public import StratumCoordinatesV2
public section

namespace CyclotomicCosets

@[expose] def binaryExponent (offset floor a : Nat) : Nat :=
  if a ≤ 1 then 0 else floor+(a-offset)

@[expose] def fiveBinaryExponent (r b : Nat) : Nat :=
  if b=0 then 0 else r

@[expose] def fiveExponent (c b : Nat) : Nat := b-c

@[expose] def phiTwo (a : Nat) : Nat := 2^(a-1)
@[expose] def phiFive (b : Nat) : Nat :=
  2^(if b=0 then 0 else 2)*5^(b-1)

@[expose] def periodProduct (offset floor r c a b : Nat) : Nat :=
  2^(max (binaryExponent offset floor a) (fiveBinaryExponent r b)) *
    5^(fiveExponent c b)

@[expose] def weight (offset floor r c a b : Nat) : Nat :=
  2^(a-1+(if b=0 then 0 else 2) -
       max (binaryExponent offset floor a) (fiveBinaryExponent r b)) *
    5^(b-1-fiveExponent c b)

theorem lcm_two_five (i j k : Nat) :
    Nat.lcm (2^i) (2^j*5^k) = 2^(max i j)*5^k := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_max_left i j)) (Nat.dvd_mul_right _ _)
    · exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.le_max_right i j)) (Nat.dvd_refl _)
  · have hi := Nat.dvd_lcm_left (2^i) (2^j*5^k)
    have hj := Nat.dvd_trans (Nat.dvd_mul_right (2^j) (5^k)) (Nat.dvd_lcm_right (2^i) (2^j*5^k))
    have hk := Nat.dvd_trans (Nat.dvd_mul_left (5^k) (2^j)) (Nat.dvd_lcm_right (2^i) (2^j*5^k))
    have hmax : 2^(max i j) ∣ Nat.lcm (2^i) (2^j*5^k) := by
      by_cases h : i ≤ j
      · rwa [Nat.max_eq_right h]
      · rwa [Nat.max_eq_left (by omega : j ≤ i)]
    exact (two_five_coprime (max i j) k).mul_dvd_of_dvd_of_dvd hmax hk

theorem weight_times_period (offset floor r c a b : Nat)
    (ho : 2 ≤ offset) (hf : floor ≤ 1) (hr : r ≤ 2) (hc : 1 ≤ c) :
    weight offset floor r c a b * periodProduct offset floor r c a b =
      phiTwo a * phiFive b := by
  have h₂ : max (binaryExponent offset floor a) (fiveBinaryExponent r b) ≤
      a-1+(if b=0 then 0 else 2) := by
    unfold binaryExponent fiveBinaryExponent
    split <;> split <;> omega
  have h₅ : fiveExponent c b ≤ b-1 := by
    unfold fiveExponent
    omega
  unfold weight periodProduct phiTwo phiFive
  rw [show
    2^(a-1+(if b=0 then 0 else 2)-max (binaryExponent offset floor a) (fiveBinaryExponent r b)) *
        5^(b-1-fiveExponent c b) *
        (2^(max (binaryExponent offset floor a) (fiveBinaryExponent r b))*5^(fiveExponent c b)) =
    (2^(a-1+(if b=0 then 0 else 2)-max (binaryExponent offset floor a) (fiveBinaryExponent r b)) *
      2^(max (binaryExponent offset floor a) (fiveBinaryExponent r b))) *
    (5^(b-1-fiveExponent c b)*5^(fiveExponent c b)) by grind]
  rw [← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel h₂, Nat.sub_add_cancel h₅, Nat.pow_add]
  grind

theorem weight_eq_quotient (offset floor r c a b : Nat)
    (ho : 2 ≤ offset) (hf : floor ≤ 1) (hr : r ≤ 2) (hc : 1 ≤ c) :
    phiTwo a * phiFive b / periodProduct offset floor r c a b =
      weight offset floor r c a b := by
  rw [← weight_times_period offset floor r c a b ho hf hr hc]
  apply Nat.mul_div_cancel
  unfold periodProduct
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem weight_stable (offset floor r c A B a b : Nat)
    (ho : 2 ≤ offset) (hA : offset ≤ A) (hAr : r ≤ floor+(A-offset))
    (hB : c ≤ B) (hc : 1 ≤ c) :
    weight offset floor r c a b =
      weight offset floor r c (min a A) (min b B) := by
  have hb0 : (if b=0 then 0 else 2 : Nat) = (if min b B=0 then 0 else 2) := by
    by_cases h : b=0 <;> simp [h, show 0<B by omega] <;> omega
  have hb1 : fiveBinaryExponent r b = fiveBinaryExponent r (min b B) := by
    unfold fiveBinaryExponent
    by_cases h : b=0 <;> simp [h, show 0<B by omega] <;> omega
  have hb2 : b-1-fiveExponent c b = min b B-1-fiveExponent c (min b B) := by
    unfold fiveExponent
    omega
  unfold weight
  rw [← hb0, ← hb1, ← hb2]
  congr 2
  unfold binaryExponent
  by_cases ha : a ≤ A
  · simp [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega : A ≤ a)]
    have h2 : ¬ a ≤ 1 := by omega
    have h3 : ¬ A ≤ 1 := by omega
    simp only [h2,h3,if_false]
    have hrb : fiveBinaryExponent r b ≤ r := by
      unfold fiveBinaryExponent
      split <;> omega
    rw [Nat.max_eq_left (by omega : fiveBinaryExponent r b ≤ floor+(a-offset)),
        Nat.max_eq_left (by omega : fiveBinaryExponent r b ≤ floor+(A-offset))]
    omega

#print axioms lcm_two_five
#print axioms weight_times_period
#print axioms weight_eq_quotient
#print axioms weight_stable

end CyclotomicCosets
