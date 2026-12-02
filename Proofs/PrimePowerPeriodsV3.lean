module
public import PrimePowerLiftV2
import all PrimePowerLiftV2
public section

namespace CyclotomicCosets

theorem power_expansion (p a c m : Nat) :
    ∃ d : Nat, (1+(p*a)*c)^m = 1+(p*a)*(m*c+p*d) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d+a*(m*c+p*d)*c, ?_⟩
    rw [Nat.pow_succ, hd]
    grind

theorem exact_base_period (p k x m : Nat) (hk : 0 < k) (h : ExactPower p k x) :
    p^k ∣ x^m-1 := by
  obtain ⟨c, hc, _⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_comm (p^j) p] at hc ⊢
  obtain ⟨d, hd⟩ := power_expansion p (p^j) c m
  rw [hc, hd]
  simp
  exact Nat.dvd_mul_right _ _

theorem first_period (p k x m : Nat) (hp : 1 < p) (hk : 0 < k)
    (hcpr : ∀ c : Nat, c % p ≠ 0 → Nat.Coprime p c)
    (h : ExactPower p k x) :
    p^(k+1) ∣ x^m-1 ↔ p ∣ m := by
  obtain ⟨c, hc, hn⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hpow : p^(j+1) = p*p^j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hc
  obtain ⟨d, hd⟩ := power_expansion p (p^j) c m
  rw [hc, hd, Nat.pow_succ, hpow]
  have he : 1+(p*p^j)*(m*c+p*d)-1 = (p*p^j)*(m*c+p*d) := by omega
  rw [he, Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by omega : 0<p) (Nat.pow_pos (by omega : 0<p)))]
  rw [Nat.dvd_add_left (Nat.dvd_mul_right p d)]
  exact ⟨(hcpr c hn).dvd_of_dvd_mul_right, fun hm => Nat.dvd_mul_right_of_dvd hm c⟩

theorem coprime_two_of_mod (c : Nat) (h : c%2 ≠ 0) : Nat.Coprime 2 c := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rw [show c%2 = 1 by omega]
  decide

theorem coprime_five_of_mod (c : Nat) (h : c%5 ≠ 0) : Nat.Coprime 5 c := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  have hh : c%5=1 ∨ c%5=2 ∨ c%5=3 ∨ c%5=4 := by omega
  rcases hh with h | h | h | h
  all_goals rw [h]; decide

theorem period_of_exact (p b : Nat) (hp : 1 < p) (hb : 0 < b)
    (hcpr : ∀ c : Nat, c%p ≠ 0 → Nat.Coprime p c)
    (hlift : ∀ s x : Nat, ExactPower p (s+b) x → ExactPower p (s+1+b) (x^p))
    (e s x m : Nat) (hx : ExactPower p (s+b) x) :
    p^(s+b+e) ∣ x^m-1 ↔ p^e ∣ m := by
  induction e generalizing s x m with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_dvd, iff_true]
    exact exact_base_period p (s+b) x m (by omega) hx
  | succ e ih =>
    by_cases hm : p ∣ m
    · obtain ⟨v, hv⟩ := hm
      rw [hv, Nat.pow_mul, Nat.pow_succ p e, Nat.mul_comm (p^e) p,
        Nat.mul_dvd_mul_iff_left (by omega : 0<p)]
      rw [show s+b+(e+1) = (s+1)+b+e by omega]
      exact ih (s+1) (x^p) v (hlift s x hx)
    · constructor
      · intro hd
        have hh := Nat.dvd_trans (Nat.pow_dvd_pow p (show s+b+1 ≤ s+b+(e+1) by omega)) hd
        exact False.elim (hm ((first_period p (s+b) x m hp (by omega) hcpr hx).mp hh))
      · intro hd
        exact False.elim (hm (Nat.dvd_trans (show p ∣ p^(e+1) from
          Nat.dvd_trans (show p ∣ p^1 by simp) (Nat.pow_dvd_pow p (by omega))) hd))

theorem period_two (e s x m : Nat) (h : ExactPower 2 (s+2) x) :
    2^(s+2+e) ∣ x^m-1 ↔ 2^e ∣ m := by
  apply period_of_exact 2 2 (by decide) (by decide) coprime_two_of_mod
  · intro s x hx
    exact lift_two s x hx
  · exact h

theorem period_five (e s x m : Nat) (h : ExactPower 5 (s+1) x) :
    5^(s+1+e) ∣ x^m-1 ↔ 5^e ∣ m := by
  apply period_of_exact 5 1 (by decide) (by decide) coprime_five_of_mod
  · intro s x hx
    exact lift_five s x hx
  · exact h

theorem combine_periods (q a b r s : Nat) (hc : Nat.Coprime a b)
    (ha : ∀ m : Nat, a ∣ q^m-1 ↔ r ∣ m)
    (hb : ∀ m : Nat, b ∣ q^m-1 ↔ s ∣ m) (m : Nat) :
    a*b ∣ q^m-1 ↔ Nat.lcm r s ∣ m := by
  rw [Nat.lcm_dvd_iff, ← ha, ← hb]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right a b) h,
    Nat.dvd_trans (Nat.dvd_mul_left b a) h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

#print axioms power_expansion
#print axioms exact_base_period
#print axioms first_period
#print axioms coprime_two_of_mod
#print axioms coprime_five_of_mod
#print axioms period_of_exact
#print axioms period_two
#print axioms period_five
#print axioms combine_periods

end CyclotomicCosets
