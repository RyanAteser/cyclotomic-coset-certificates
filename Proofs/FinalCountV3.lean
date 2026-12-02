import CheckedFinalSlice
namespace CyclotomicCosets

theorem zmod_stratum_totient (N d : Nat) (hd : d ∣ N) (hN : 0 < N) (hp : 0 < d) :
    Nat.card (residueStratum N d) = Nat.totient d := by
  obtain ⟨g,hg⟩ := hd
  have he : N = g*d := hg.trans (Nat.mul_comm d g)
  have hgpos : 0 < g := by
    cases g with
    | zero =>
      rw [he,Nat.zero_mul] at hN
      omega
    | succ k => exact Nat.zero_lt_succ k
  rw [he]
  exact (zmod_stratum_coordinate_card g d hgpos hp).trans (stratum_cardinality g d hgpos)

theorem totient_two_five (a b : Nat) :
    Nat.totient (2^a*5^b) = phiTwo a * phiFive b := by
  rw [Nat.totient_mul (two_five_coprime a b)]
  have h2 : Nat.totient (2^a) = phiTwo a := by
    cases a with
    | zero => exact Nat.totient_one
    | succ k =>
      exact (Nat.totient_prime_pow_succ Nat.prime_two k).trans (Nat.mul_one (2^k))
  have h5 : Nat.totient (5^b) = phiFive b := by
    cases b with
    | zero => exact Nat.totient_one
    | succ k =>
      exact (Nat.totient_prime_pow_succ Nat.prime_five k).trans (Nat.mul_comm (5^k) 4)
  rw [h2,h5]

theorem zmod_quotient_weight (n a b o f r c : Nat) (u : residueUnits (10^n))
    (ha : a ≤ n) (hb : b ≤ n) (ho : 2 ≤ o) (hf : f ≤ 1) (hr : r ≤ 2) (hc : 1 ≤ c)
    (h : ∀ x : residueStratum (10^n) (2^a*5^b),
      Nat.card {y : ZMod (10^n) // residueOrbit (10^n) u x.val y} = periodProduct o f r c a b) :
    Nat.card (quotientStratum (10^n) (2^a*5^b) (Nat.pow_pos (by decide)) u) = weight o f r c a b := by
  have hpos : 0 < periodProduct o f r c a b := by
    unfold periodProduct
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hd : 2^a*5^b ∣ 10^n := (divisor_ten_power_iff n _).mpr ⟨a,b,ha,hb,rfl⟩
  have hcard := zmod_stratum_quotient_card (10^n) (2^a*5^b) _ (Nat.pow_pos (by decide)) u (Nat.ne_of_gt hpos) h
  rw [zmod_stratum_totient _ _ hd (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))),totient_two_five] at hcard
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard.symm.trans (weight_times_period o f r c a b ho hf hr hc).symm)

abbrev stratumIndex (n : Nat) := Fin (n+1) × Fin (n+1)
noncomputable abbrev quotientFamily (n : Nat) (u : residueUnits (10^n)) (i : stratumIndex n) :=
  quotientStratum (10^n) (2^i.1.val*5^i.2.val) (Nat.pow_pos (by decide)) u

theorem quotient_partition_card (n : Nat) (u : residueUnits (10^n)) :
    Nat.card (residueQuotient (10^n) u) = Nat.card (Sigma (quotientFamily n u)) := by
  let f : Sigma (quotientFamily n u) → residueQuotient (10^n) u := fun x => x.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have he : x.val = y.val := h
      have hh := x.property.symm.trans ((congrArg (quotientOrder (10^n) (Nat.pow_pos (by decide)) u) he).trans y.property)
      obtain ⟨ha,hb⟩ := two_five_coordinates_unique _ _ _ _ hh
      have hij : i = j := Prod.ext (Fin.ext ha) (Fin.ext hb)
      subst j
      have hxy : x = y := Subtype.ext he
      subst y
      rfl
    · intro z
      obtain ⟨i,hi,_⟩ := zmod_quotient_order_partition n u z
      exact ⟨⟨i,⟨z,hi⟩⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

noncomputable abbrev natSum {α : Type} (s : Finset α) (f : α → Nat) :=
  @Finset.sum α Nat Nat.instAddCommMonoid s f
noncomputable abbrev indexFintype (n : Nat) :=
  @instFintypeProd (Fin (n+1)) (Fin (n+1)) (Fin.fintype (n+1)) (Fin.fintype (n+1))
noncomputable abbrev indexUniv (n : Nat) :=
  @Finset.univ (stratumIndex n) (indexFintype n)

theorem quotient_sum_card (n : Nat) (u : residueUnits (10^n)) :
    Nat.card (residueQuotient (10^n) u) =
      natSum (indexUniv n) (fun i => Nat.card (quotientFamily n u i)) := by
  have hn : NeZero (10^n) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  have fz : Finite (ZMod (10^n)) := @Finite.of_fintype _ (@ZMod.fintype (10^n) hn)
  have fq : Finite (residueQuotient (10^n) u) :=
    @Finite.of_surjective (ZMod (10^n)) _ fz (Quotient.mk (residueOrbitSetoid (10^n) u)) (fun z => Quotient.exists_rep z)
  have ff (i : stratumIndex n) : Finite (quotientFamily n u i) :=
    @Finite.of_injective (quotientFamily n u i) _ fq Subtype.val (fun _ _ h => Subtype.ext h)
  exact (quotient_partition_card n u).trans (@Nat.card_sigma (stratumIndex n) (quotientFamily n u) (indexFintype n) ff)

theorem quotient_weight_sum (n o f r c : Nat) (u : residueUnits (10^n))
    (ho : 2 ≤ o) (hf : f ≤ 1) (hr : r ≤ 2) (hc : 1 ≤ c)
    (h : ∀ a b (x : residueStratum (10^n) (2^a*5^b)),
      Nat.card {y : ZMod (10^n) // residueOrbit (10^n) u x.val y} = periodProduct o f r c a b) :
    Nat.card (residueQuotient (10^n) u) =
      natSum (indexUniv n) (fun i => weight o f r c i.1.val i.2.val) := by
  rw [quotient_sum_card]
  apply congrArg (natSum (indexUniv n))
  funext i
  exact zmod_quotient_weight n i.1.val i.2.val o f r c u (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt) ho hf hr hc (h _ _)

#print axioms zmod_stratum_totient
#print axioms totient_two_five
#print axioms zmod_quotient_weight
#print axioms quotient_partition_card
#print axioms quotient_sum_card
#print axioms quotient_weight_sum
end CyclotomicCosets
