module
public section

namespace CyclotomicCosets

def ExactPower (p k x : Nat) : Prop :=
  ∃ c : Nat, x = 1 + p^k*c ∧ c % p ≠ 0

theorem square_identity (t c : Nat) :
    (1 + (t*4)*c)^2 = 1 + (t*8)*(c*(1+2*t*c)) := by
  grind

theorem fifth_identity (t c : Nat) :
    (1 + (t*5)*c)^5 =
      1 + (t*25)*(c*(1+10*(t*c)+50*(t*c)^2+125*(t*c)^3+125*(t*c)^4)) := by
  grind

theorem lift_two (s x : Nat) (h : ExactPower 2 (s+2) x) :
    ExactPower 2 (s+3) (x^2) := by
  obtain ⟨c, hc, hn⟩ := h
  refine ⟨c*(1+2*2^s*c), ?_, ?_⟩
  · rw [hc, Nat.pow_add 2 s 2, Nat.pow_add 2 s 3]
    exact square_identity (2^s) c
  · have hodd : (1+2*2^s*c)%2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod (2*2^s) c 2, Nat.mul_mod 2 (2^s) 2]
      simp
    rw [Nat.mul_mod, hodd]
    simpa using hn

theorem lift_five (s x : Nat) (h : ExactPower 5 (s+1) x) :
    ExactPower 5 (s+2) (x^5) := by
  obtain ⟨c, hc, hn⟩ := h
  let t := 5^s*c
  let z := 1+10*t+50*t^2+125*t^3+125*t^4
  refine ⟨c*z, ?_, ?_⟩
  · rw [hc, Nat.pow_add 5 s 1, Nat.pow_add 5 s 2]
    exact fifth_identity (5^s) c
  · have hz : z % 5 = 1 := by
      have hz' : z = 1+5*(2*t+10*t^2+25*t^3+25*t^4) := by
        dsimp [z]
        grind
      rw [hz', Nat.add_mod, Nat.mul_mod 5 _ 5]
      simp
    rw [Nat.mul_mod, hz]
    simpa using hn

theorem iterate_two (s x n : Nat) (h : ExactPower 2 (s+2) x) :
    ExactPower 2 (s+2+n) (x^(2^n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hi : ExactPower 2 ((s+n)+2) (x^(2^n)) := by
      rw [show s+n+2 = s+2+n by omega]
      exact ih
    have hl := lift_two (s+n) (x^(2^n)) hi
    rw [Nat.pow_succ, Nat.pow_mul]
    rw [show s+2+(n+1) = s+n+3 by omega]
    exact hl

theorem iterate_five (s x n : Nat) (h : ExactPower 5 (s+1) x) :
    ExactPower 5 (s+1+n) (x^(5^n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hi : ExactPower 5 ((s+n)+1) (x^(5^n)) := by
      rw [show s+n+1 = s+1+n by omega]
      exact ih
    have hl := lift_five (s+n) (x^(5^n)) hi
    rw [Nat.pow_succ, Nat.pow_mul]
    rw [show s+1+(n+1) = s+n+2 by omega]
    exact hl

theorem exact_dvd_iff (p k x j : Nat) (hp : 1 < p) (h : ExactPower p k x) :
    p^j ∣ x-1 ↔ j ≤ k := by
  obtain ⟨c, hc, hn⟩ := h
  have he : x-1 = p^k*c := by omega
  rw [he]
  constructor
  · intro hd
    by_cases hnle : j ≤ k
    · exact hnle
    · exfalso
      have hj : k+1 ≤ j := by omega
      have hh := Nat.dvd_trans (Nat.pow_dvd_pow p hj) hd
      rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < p))] at hh
      exact hn (Nat.dvd_iff_mod_eq_zero.mp hh)
  · intro hj
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hj) (Nat.dvd_mul_right _ _)

#print axioms square_identity
#print axioms fifth_identity
#print axioms lift_two
#print axioms lift_five
#print axioms iterate_two
#print axioms iterate_five
#print axioms exact_dvd_iff

end CyclotomicCosets
