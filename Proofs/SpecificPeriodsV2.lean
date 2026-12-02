module
public import PrimePowerPeriodsV3
import all PrimePowerLiftV2
public section

namespace CyclotomicCosets

theorem dvd_sub_one_iff_mod_one (x M : Nat) (hx : 0 < x) (hM : 1 < M) :
    M ∣ x-1 ↔ x%M=1 := by
  constructor
  · intro h
    have hm := Nat.dvd_iff_mod_eq_zero.mp h
    calc
      x%M = ((x-1)+1)%M := by rw [show x-1+1=x by omega]
      _ = 1 := by rw [Nat.add_mod, hm, Nat.mod_eq_of_lt hM]; simp [Nat.mod_eq_of_lt hM]
  · intro h
    exact Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq (h.trans (Nat.mod_eq_of_lt hM).symm))

theorem period_mod_seed (q M r m : Nat) (hq : 0 < q) (hM : 1 < M) (hr : 0 < r)
    (hpow : q^r % M = 1)
    (hsmall : ∀ j : Fin r, q^j.val % M = 1 ↔ j.val = 0) :
    M ∣ q^m-1 ↔ r ∣ m := by
  have he : q^m%M = q^(m%r)%M := by
    calc
      q^m%M = (q^(m%r+r*(m/r)))%M := by rw [Nat.mod_add_div]
      _ = (q^(m%r)*(q^r)^(m/r))%M := by rw [Nat.pow_add, Nat.pow_mul]
      _ = q^(m%r)%M := by
        rw [Nat.mul_mod, Nat.pow_mod (q^r) (m/r) M, hpow]
        simp [Nat.mod_eq_of_lt hM]
  rw [dvd_sub_one_iff_mod_one _ _ (Nat.pow_pos hq) hM, he,
    Nat.dvd_iff_mod_eq_zero]
  exact hsmall ⟨m%r, Nat.mod_lt m hr⟩

theorem seed_order (p b k q r a m : Nat) (hr : 0 < r) (ha : b ≤ a)
    (hbase : ∀ n : Nat, p^b ∣ q^n-1 ↔ r ∣ n)
    (hseed : ∀ e n : Nat, p^(k+e) ∣ (q^r)^n-1 ↔ p^e ∣ n) :
    p^a ∣ q^m-1 ↔ r*p^(a-k) ∣ m := by
  constructor
  · intro hd
    have hm := (hbase m).mp (Nat.dvd_trans (Nat.pow_dvd_pow p ha) hd)
    obtain ⟨v,hv⟩ := hm
    rw [hv, Nat.mul_dvd_mul_iff_left hr]
    by_cases hak : a ≤ k
    · simp [show a-k=0 by omega]
    · have hh := hseed (a-k) v
      rw [show k+(a-k)=a by omega] at hh
      apply hh.mp
      rw [← Nat.pow_mul, ← hv]
      exact hd
  · intro hd
    obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.dvd_mul_right r (p^(a-k))) hd
    rw [hv, Nat.mul_dvd_mul_iff_left hr] at hd
    rw [hv, Nat.pow_mul]
    by_cases hak : a ≤ k
    · apply Nat.dvd_trans (Nat.pow_dvd_pow p hak)
      have hh := (hseed 0 v).mpr (by simp)
      simpa using hh
    · have hh := (hseed (a-k) v).mpr hd
      rwa [show k+(a-k)=a by omega] at hh

#print axioms dvd_sub_one_iff_mod_one
#print axioms period_mod_seed
#print axioms seed_order

theorem order_2_3 (a m : Nat) (ha : 2 ≤ a) :
    2^a ∣ 3^m-1 ↔ 2*2^(a-3) ∣ m := by
  apply seed_order 2 2 3 3 2 a m (by decide) ha
  · intro n
    exact period_mod_seed 3 (2^2) 2 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 2 3 (3^2) := by
      unfold ExactPower
      exact ⟨1, by decide, by decide⟩
    exact period_two e 1 (3^2) n h

#print axioms order_2_3

theorem order_2_7 (a m : Nat) (ha : 2 ≤ a) :
    2^a ∣ 7^m-1 ↔ 2*2^(a-4) ∣ m := by
  apply seed_order 2 2 4 7 2 a m (by decide) ha
  · intro n
    exact period_mod_seed 7 (2^2) 2 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 2 4 (7^2) := by
      unfold ExactPower
      exact ⟨3, by decide, by decide⟩
    exact period_two e 2 (7^2) n h

#print axioms order_2_7

theorem order_2_9 (a m : Nat) (ha : 2 ≤ a) :
    2^a ∣ 9^m-1 ↔ 1*2^(a-3) ∣ m := by
  apply seed_order 2 2 3 9 1 a m (by decide) ha
  · intro n
    exact period_mod_seed 9 (2^2) 1 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 2 3 (9^1) := by
      unfold ExactPower
      exact ⟨1, by decide, by decide⟩
    exact period_two e 1 (9^1) n h

#print axioms order_2_9

theorem order_2_11 (a m : Nat) (ha : 2 ≤ a) :
    2^a ∣ 11^m-1 ↔ 2*2^(a-3) ∣ m := by
  apply seed_order 2 2 3 11 2 a m (by decide) ha
  · intro n
    exact period_mod_seed 11 (2^2) 2 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 2 3 (11^2) := by
      unfold ExactPower
      exact ⟨15, by decide, by decide⟩
    exact period_two e 1 (11^2) n h

#print axioms order_2_11

theorem order_2_13 (a m : Nat) (ha : 2 ≤ a) :
    2^a ∣ 13^m-1 ↔ 1*2^(a-2) ∣ m := by
  apply seed_order 2 2 2 13 1 a m (by decide) ha
  · intro n
    exact period_mod_seed 13 (2^2) 1 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 2 2 (13^1) := by
      unfold ExactPower
      exact ⟨3, by decide, by decide⟩
    exact period_two e 0 (13^1) n h

#print axioms order_2_13

theorem order_5_3 (a m : Nat) (ha : 1 ≤ a) :
    5^a ∣ 3^m-1 ↔ 4*5^(a-1) ∣ m := by
  apply seed_order 5 1 1 3 4 a m (by decide) ha
  · intro n
    exact period_mod_seed 3 (5^1) 4 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 5 1 (3^4) := by
      unfold ExactPower
      exact ⟨16, by decide, by decide⟩
    exact period_five e 0 (3^4) n h

#print axioms order_5_3

theorem order_5_7 (a m : Nat) (ha : 1 ≤ a) :
    5^a ∣ 7^m-1 ↔ 4*5^(a-2) ∣ m := by
  apply seed_order 5 1 2 7 4 a m (by decide) ha
  · intro n
    exact period_mod_seed 7 (5^1) 4 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 5 2 (7^4) := by
      unfold ExactPower
      exact ⟨96, by decide, by decide⟩
    exact period_five e 1 (7^4) n h

#print axioms order_5_7

theorem order_5_9 (a m : Nat) (ha : 1 ≤ a) :
    5^a ∣ 9^m-1 ↔ 2*5^(a-1) ∣ m := by
  apply seed_order 5 1 1 9 2 a m (by decide) ha
  · intro n
    exact period_mod_seed 9 (5^1) 2 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 5 1 (9^2) := by
      unfold ExactPower
      exact ⟨16, by decide, by decide⟩
    exact period_five e 0 (9^2) n h

#print axioms order_5_9

theorem order_5_11 (a m : Nat) (ha : 1 ≤ a) :
    5^a ∣ 11^m-1 ↔ 1*5^(a-1) ∣ m := by
  apply seed_order 5 1 1 11 1 a m (by decide) ha
  · intro n
    exact period_mod_seed 11 (5^1) 1 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 5 1 (11^1) := by
      unfold ExactPower
      exact ⟨2, by decide, by decide⟩
    exact period_five e 0 (11^1) n h

#print axioms order_5_11

theorem order_5_13 (a m : Nat) (ha : 1 ≤ a) :
    5^a ∣ 13^m-1 ↔ 4*5^(a-1) ∣ m := by
  apply seed_order 5 1 1 13 4 a m (by decide) ha
  · intro n
    exact period_mod_seed 13 (5^1) 4 n (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e n
    have h : ExactPower 5 1 (13^4) := by
      unfold ExactPower
      exact ⟨5712, by decide, by decide⟩
    exact period_five e 0 (13^4) n h

#print axioms order_5_13

end CyclotomicCosets
