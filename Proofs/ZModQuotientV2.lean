import ZModStrataV2
import SpecificWeights

namespace CyclotomicCosets

noncomputable abbrev residueCyclicGroup (N : Nat) (u : residueUnits N) :=
  @Subgroup.toGroup (residueUnits N) (residueGroup N) (residueCyclic N u)

noncomputable abbrev residueOrbitSetoid (N : Nat) (u : residueUnits N) :=
  @MulAction.orbitRel (residueCyclicType N u) (ZMod N)
    (residueCyclicGroup N u) (residueCyclicAction N u)

noncomputable abbrev residueQuotient (N : Nat) (u : residueUnits N) :=
  @MulAction.orbitRel.Quotient (residueCyclicType N u) (ZMod N)
    (residueCyclicGroup N u) (residueCyclicAction N u)

noncomputable def quotientOrder (N : Nat) (hN : 0 < N) (u : residueUnits N) :
    residueQuotient N u → Nat :=
  Quotient.lift (residueAddOrder N)
    (fun a b h => zmod_orbit_order_invariant N hN u b a h)

theorem zmod_quotient_order_partition (n : Nat) (u : residueUnits (10^n))
    (x : residueQuotient (10^n) u) :
    ∃ i : Fin (n+1) × Fin (n+1),
      quotientOrder (10^n) (Nat.pow_pos (by decide)) u x = 2^i.1.val * 5^i.2.val ∧
      ∀ j : Fin (n+1) × Fin (n+1),
        quotientOrder (10^n) (Nat.pow_pos (by decide)) u x = 2^j.1.val * 5^j.2.val → j = i := by
  refine Quotient.inductionOn x ?_
  intro a
  exact zmod_order_partition n a

noncomputable abbrev residueStratum (N d : Nat) :=
  {x : ZMod N // residueAddOrder N x = d}

noncomputable abbrev quotientStratum (N d : Nat) (hN : 0 < N) (u : residueUnits N) :=
  {z : residueQuotient N u // quotientOrder N hN u z = d}

noncomputable def stratumQuotientMap (N d : Nat) (hN : 0 < N) (u : residueUnits N) :
    residueStratum N d → quotientStratum N d hN u :=
  fun x => ⟨Quotient.mk (residueOrbitSetoid N u) x.val, x.property⟩

theorem zmod_stratum_quotient_fiber_card (N d r : Nat) (hN : 0 < N)
    (u : residueUnits N) (z : quotientStratum N d hN u)
    (h : ∀ x : residueStratum N d, Nat.card {y : ZMod N // residueOrbit N u x.val y} = r) :
    Nat.card {x : residueStratum N d // stratumQuotientMap N d hN u x = z} = r := by
  obtain ⟨b,hb⟩ := Quotient.exists_rep z.val
  have hbd : residueAddOrder N b = d := by
    have hz := z.property
    rw [← hb] at hz
    exact hz
  let f : {x : residueStratum N d // stratumQuotientMap N d hN u x = z} →
      {x : ZMod N // residueOrbit N u b x} :=
    fun x => ⟨x.val.val, Quotient.exact ((congrArg Subtype.val x.property).trans hb.symm)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {x : ZMod N // residueOrbit N u b x} => z.val) he
    · intro y
      have hy : residueAddOrder N y.val = d :=
        (zmod_orbit_order_invariant N hN u b y.val y.property).trans hbd
      have hq : stratumQuotientMap N d hN u ⟨y.val,hy⟩ = z := by
        apply Subtype.ext
        exact (Quotient.sound y.property).trans hb
      exact ⟨⟨⟨y.val,hy⟩,hq⟩,Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (h ⟨b,hbd⟩)

theorem zmod_stratum_quotient_card (N d r : Nat) (hN : 0 < N)
    (u : residueUnits N) (hr : r ≠ 0)
    (h : ∀ x : residueStratum N d, Nat.card {y : ZMod N // residueOrbit N u x.val y} = r) :
    Nat.card (residueStratum N d) = Nat.card (quotientStratum N d hN u) * r :=
  uniform_fibers_card (stratumQuotientMap N d hN u) r hr
    (fun z => zmod_stratum_quotient_fiber_card N d r hN u z h)

theorem zmod_stratum_orbit_card_3 (n a b : Nat) (hc : Nat.Coprime 3 (10^n))
    (x : residueStratum (10^n) (2^a*5^b)) :
    Nat.card {y : ZMod (10^n) // residueOrbit (10^n) (ZMod.unitOfCoprime 3 hc) x.val y} =
      periodProduct 3 1 2 1 a b := by
  apply zmod_unit_exact_orbit_card (10^n) 3 _ (Nat.pow_pos (by decide)) (by decide) hc x.val
  intro m
  rw [x.property]
  exact period_product_3 a b m

theorem zmod_stratum_orbit_card_7 (n a b : Nat) (hc : Nat.Coprime 7 (10^n))
    (x : residueStratum (10^n) (2^a*5^b)) :
    Nat.card {y : ZMod (10^n) // residueOrbit (10^n) (ZMod.unitOfCoprime 7 hc) x.val y} =
      periodProduct 4 1 2 2 a b := by
  apply zmod_unit_exact_orbit_card (10^n) 7 _ (Nat.pow_pos (by decide)) (by decide) hc x.val
  intro m
  rw [x.property]
  exact period_product_7 a b m

theorem zmod_stratum_orbit_card_9 (n a b : Nat) (hc : Nat.Coprime 9 (10^n))
    (x : residueStratum (10^n) (2^a*5^b)) :
    Nat.card {y : ZMod (10^n) // residueOrbit (10^n) (ZMod.unitOfCoprime 9 hc) x.val y} =
      periodProduct 3 0 1 1 a b := by
  apply zmod_unit_exact_orbit_card (10^n) 9 _ (Nat.pow_pos (by decide)) (by decide) hc x.val
  intro m
  rw [x.property]
  exact period_product_9 a b m

theorem zmod_stratum_orbit_card_11 (n a b : Nat) (hc : Nat.Coprime 11 (10^n))
    (x : residueStratum (10^n) (2^a*5^b)) :
    Nat.card {y : ZMod (10^n) // residueOrbit (10^n) (ZMod.unitOfCoprime 11 hc) x.val y} =
      periodProduct 3 1 0 1 a b := by
  apply zmod_unit_exact_orbit_card (10^n) 11 _ (Nat.pow_pos (by decide)) (by decide) hc x.val
  intro m
  rw [x.property]
  exact period_product_11 a b m

theorem zmod_stratum_orbit_card_13 (n a b : Nat) (hc : Nat.Coprime 13 (10^n))
    (x : residueStratum (10^n) (2^a*5^b)) :
    Nat.card {y : ZMod (10^n) // residueOrbit (10^n) (ZMod.unitOfCoprime 13 hc) x.val y} =
      periodProduct 2 0 2 1 a b := by
  apply zmod_unit_exact_orbit_card (10^n) 13 _ (Nat.pow_pos (by decide)) (by decide) hc x.val
  intro m
  rw [x.property]
  exact period_product_13 a b m

#print axioms zmod_quotient_order_partition
#print axioms zmod_stratum_quotient_fiber_card
#print axioms zmod_stratum_quotient_card
#print axioms zmod_stratum_orbit_card_3
#print axioms zmod_stratum_orbit_card_7
#print axioms zmod_stratum_orbit_card_9
#print axioms zmod_stratum_orbit_card_11
#print axioms zmod_stratum_orbit_card_13
end CyclotomicCosets
