module
public import ResidueStratum
public section

namespace CyclotomicCosets

theorem stratum_coordinates (g d x : Nat) (hg : 0 < g) :
    (x < g*d ∧ Nat.gcd (g*d) x = g) ↔
    ∃ u : Nat, u < d ∧ Nat.Coprime d u ∧ x = g*u := by
  constructor
  · rintro ⟨hx, hh⟩
    have hd : g ∣ x := by
      rw [← hh]
      exact Nat.gcd_dvd_right _ _
    obtain ⟨u, rfl⟩ := hd
    refine ⟨u, (Nat.mul_lt_mul_left hg).mp hx, ?_, rfl⟩
    rw [Nat.gcd_mul_left] at hh
    exact (Nat.coprime_iff_gcd_eq_one).mpr
      (Nat.eq_of_mul_eq_mul_left hg (hh.trans (Nat.mul_one g).symm))
  · rintro ⟨u, hu, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hg).mpr hu, by
      rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.mul_one]⟩

theorem stratum_coordinate_unique (g u v : Nat) (hg : 0 < g) :
    g*u = g*v ↔ u=v :=
  ⟨Nat.eq_of_mul_eq_mul_left hg, fun h => congrArg (g * ·) h⟩

theorem reduced_modulus_coordinates (g d u : Nat) (hg : 0 < g)
    (hc : Nat.Coprime d u) :
    (g*d)/(Nat.gcd (g*d) (g*u)) = d := by
  rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.mul_one]
  exact Nat.mul_div_cancel_left d hg

theorem divisor_power_coordinates (p : Nat)
    (hp : ∀ t : Nat, t ∣ p → t = 1 ∨ t = p)
    (n d : Nat) (hd : d ∣ p^n) :
    ∃ a : Nat, a ≤ n ∧ d = p^a := by
  induction n generalizing d with
  | zero =>
    have he : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact ⟨0, Nat.le_refl _, by simpa using he⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    obtain ⟨a,ha,hu'⟩ := ih u hu
    rcases hp v hv with h | h
    · exact ⟨a, by omega, by rw [← he, hu', h, Nat.mul_one]⟩
    · exact ⟨a+1, by omega, by rw [← he, hu', h, Nat.pow_succ]⟩

theorem divisor_two (d : Nat) (h : d ∣ 2) : d=1 ∨ d=2 := by
  have hle := Nat.le_of_dvd (by decide : 0<2) h
  have hpos : d ≠ 0 := by
    intro he
    subst d
    exact (by decide : ¬ (0:Nat) ∣ 2) h
  omega

theorem divisor_five (d : Nat) (h : d ∣ 5) : d=1 ∨ d=5 := by
  have hle := Nat.le_of_dvd (by decide : 0<5) h
  have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases hh with he | he | he | he | he | he
  · subst d; exact False.elim ((by decide : ¬ (0:Nat) ∣ 5) h)
  · subst d; decide
  · subst d; exact False.elim ((by decide : ¬ (2:Nat) ∣ 5) h)
  · subst d; exact False.elim ((by decide : ¬ (3:Nat) ∣ 5) h)
  · subst d; exact False.elim ((by decide : ¬ (4:Nat) ∣ 5) h)
  · subst d; decide

theorem divisor_ten_power (n d : Nat) (hd : d ∣ 10^n) :
    ∃ a b : Nat, a ≤ n ∧ b ≤ n ∧ d = 2^a*5^b := by
  rw [show (10:Nat)=2*5 by decide, Nat.mul_pow] at hd
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a,ha,hu'⟩ := divisor_power_coordinates 2 divisor_two n u hu
  obtain ⟨b,hb,hv'⟩ := divisor_power_coordinates 5 divisor_five n v hv
  exact ⟨a,b,ha,hb,by rw [← he,hu',hv']⟩

theorem two_five_coordinates_unique (a b c d : Nat)
    (h : 2^a*5^b = 2^c*5^d) : a=c ∧ b=d := by
  have h1 : 2^a ∣ 2^c := (two_five_coprime a d).dvd_of_dvd_mul_right
    (h ▸ Nat.dvd_mul_right (2^a) (5^b))
  have h2 : 2^c ∣ 2^a := (two_five_coprime c b).dvd_of_dvd_mul_right
    (h.symm ▸ Nat.dvd_mul_right (2^c) (5^d))
  have he : a=c := Nat.le_antisymm
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp h1)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp h2)
  subst c
  have hp : 5^b=5^d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) h
  exact ⟨rfl, Nat.le_antisymm
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp (hp ▸ Nat.dvd_refl _))
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp (hp.symm ▸ Nat.dvd_refl _))⟩

theorem divisor_ten_power_iff (n d : Nat) :
    d ∣ 10^n ↔ ∃ a b : Nat, a ≤ n ∧ b ≤ n ∧ d = 2^a*5^b := by
  constructor
  · exact divisor_ten_power n d
  · rintro ⟨a,b,ha,hb,rfl⟩
    rw [show (10:Nat)=2*5 by decide, Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 5 hb)

#print axioms stratum_coordinates
#print axioms stratum_coordinate_unique
#print axioms reduced_modulus_coordinates
#print axioms divisor_power_coordinates
#print axioms divisor_two
#print axioms divisor_five
#print axioms divisor_ten_power
#print axioms two_five_coordinates_unique
#print axioms divisor_ten_power_iff

end CyclotomicCosets
