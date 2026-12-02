module
public import SpecificPeriodsV2
public section

namespace CyclotomicCosets

theorem additive_stratum (N x t : Nat) (hN : 0 < N) :
    (t*x)%N=0 ↔ N/(Nat.gcd N x) ∣ t := by
  rw [← Nat.dvd_iff_mod_eq_zero,
    Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left N x) (Nat.gcd_pos_of_pos_left x hN),
    Nat.mul_comm (Nat.gcd N x) t]
  exact Nat.dvd_mul_gcd_iff_dvd_mul.symm

theorem residue_fixed_iff (N q x m : Nat) (hN : 0 < N) (hq : 0 < q) :
    (q^m*x)%N = x%N ↔ N/(Nat.gcd N x) ∣ q^m-1 := by
  have hpos : 0 < q^m := Nat.pow_pos hq
  have hh : q^m-1+1=q^m := by omega
  have hsum : q^m*x = (q^m-1)*x+x := by
    calc
      q^m*x = (q^m-1+1)*x := congrArg (fun y : Nat => y*x) hh.symm
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rw [← additive_stratum N x (q^m-1) hN]
  constructor
  · intro h
    have hs := Nat.sub_mod_eq_zero_of_mod_eq h
    have he : q^m*x-x = (q^m-1)*x := by omega
    rwa [he] at hs
  · intro h
    rw [hsum, Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]

theorem odd_mod_two_period (q m : Nat) (h : q%2=1) :
    2 ∣ q^m-1 := by
  have hq : 0 < q := by omega
  apply (dvd_sub_one_iff_mod_one _ _ (Nat.pow_pos hq) (by decide)).mpr
  rw [Nat.pow_mod, h]
  simp

theorem two_five_coprime (a b : Nat) :
    Nat.Coprime (2^a) (5^b) := by
  exact Nat.Coprime.pow a b (by decide : Nat.Coprime 2 5)

theorem two_five_combine (q a b r s m : Nat)
    (ha : ∀ n : Nat, 2^a ∣ q^n-1 ↔ r ∣ n)
    (hb : ∀ n : Nat, 5^b ∣ q^n-1 ↔ s ∣ n) :
    2^a*5^b ∣ q^m-1 ↔ Nat.lcm r s ∣ m :=
  combine_periods q (2^a) (5^b) r s (two_five_coprime a b) ha hb m

theorem fixed_point_on_stratum (N q x a b r s m : Nat)
    (hN : 0 < N) (hq : 0 < q)
    (hstratum : N/(Nat.gcd N x) = 2^a*5^b)
    (ha : ∀ n : Nat, 2^a ∣ q^n-1 ↔ r ∣ n)
    (hb : ∀ n : Nat, 5^b ∣ q^n-1 ↔ s ∣ n) :
    (q^m*x)%N = x%N ↔ Nat.lcm r s ∣ m := by
  rw [residue_fixed_iff N q x m hN hq, hstratum]
  exact two_five_combine q a b r s m ha hb

#print axioms additive_stratum
#print axioms residue_fixed_iff
#print axioms odd_mod_two_period
#print axioms two_five_coprime
#print axioms two_five_combine
#print axioms fixed_point_on_stratum

end CyclotomicCosets
