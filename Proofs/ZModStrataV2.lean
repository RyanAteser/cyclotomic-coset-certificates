import ZModUnitV3
import StratumCoordinatesV2

namespace CyclotomicCosets

theorem zmod_scalar_zero_iff (N t : Nat) (hN : 0 < N) (x : ZMod N) :
    residueMul N (residueCast N t) x = residueCast N 0 ↔ residueAddOrder N x ∣ t := by
  have hn : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hx : x.val < N := @ZMod.val_lt N hn x
  have hv : (residueMul N (residueCast N t) x).val = (t*x.val)%N := by
    calc
      _ = ((residueCast N t).val*x.val)%N := ZMod.val_mul _ _
      _ = _ := by
        rw [show (residueCast N t).val = t%N from ZMod.val_natCast N t]
        have hm := Nat.mul_mod t x.val N
        rw [Nat.mod_eq_of_lt hx] at hm
        exact hm.symm
  have hz : (residueCast N 0).val = 0 := (ZMod.val_natCast N 0).trans (Nat.zero_mod N)
  rw [zmod_additive_order N hN x, ← additive_stratum N x.val t hN]
  constructor
  · intro h
    exact hv.symm.trans ((congrArg ZMod.val h).trans hz)
  · intro h
    exact @ZMod.val_injective N hn _ _ (hv.trans (h.trans hz.symm))

theorem zmod_unit_order_invariant (N : Nat) (hN : 0 < N) (u : residueUnits N)
    (x : ZMod N) : residueAddOrder N (residueUnitSmul N u x) = residueAddOrder N x := by
  have hn : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have ha (a b c : ZMod N) :
      residueMul N (residueMul N a b) c = residueMul N a (residueMul N b c) :=
    @mul_assoc (ZMod N) (residueMonoid N).toSemigroup a b c
  have hc (a b : ZMod N) : residueMul N a b = residueMul N b a :=
    @mul_comm (ZMod N) (ZMod.commRing N).toCommMonoid.toCommSemigroup.toCommMagma a b
  have hz (a : ZMod N) : residueMul N a (residueCast N 0) = residueCast N 0 := by
    apply @ZMod.val_injective N hn
    rw [show (residueMul N a (residueCast N 0)).val = (a.val*(residueCast N 0).val)%N from ZMod.val_mul _ _,
      show (residueCast N 0).val = 0%N from ZMod.val_natCast N 0]
    simp
  have hi (y : ZMod N) : residueMul N (@Units.inv (ZMod N) (residueMonoid N) u) (residueMul N (@Units.val (ZMod N) (residueMonoid N) u) y) = y := by
    calc
      _ = residueMul N (residueMul N (@Units.inv (ZMod N) (residueMonoid N) u) (@Units.val (ZMod N) (residueMonoid N) u)) y := (ha _ _ _).symm
      _ = y := by
        rw [show residueMul N (@Units.inv (ZMod N) (residueMonoid N) u) (@Units.val (ZMod N) (residueMonoid N) u) = _ from (@Units.inv_val (ZMod N) (residueMonoid N) u)]
        exact @one_mul (ZMod N) (residueMonoid N).toMulOneClass y
  have hzero (y : ZMod N) :
      residueMul N (@Units.val (ZMod N) (residueMonoid N) u) y = residueCast N 0 ↔ y = residueCast N 0 := by
    constructor
    · intro h
      calc
        _ = residueMul N (@Units.inv (ZMod N) (residueMonoid N) u) (residueMul N (@Units.val (ZMod N) (residueMonoid N) u) y) := (hi y).symm
        _ = _ := by rw [h, hz]
    · intro h
      rw [h, hz]
  have hd (t : Nat) :
      residueAddOrder N (residueUnitSmul N u x) ∣ t ↔ residueAddOrder N x ∣ t := by
    rw [← zmod_scalar_zero_iff N t hN (residueUnitSmul N u x),
      ← zmod_scalar_zero_iff N t hN x]
    change residueMul N (residueCast N t) (residueMul N (@Units.val (ZMod N) (residueMonoid N) u) x) = residueCast N 0 ↔ _
    have he : residueMul N (residueCast N t) (residueMul N (@Units.val (ZMod N) (residueMonoid N) u) x) =
        residueMul N (@Units.val (ZMod N) (residueMonoid N) u) (residueMul N (residueCast N t) x) := by
      calc
        _ = residueMul N (residueMul N (residueCast N t) (@Units.val (ZMod N) (residueMonoid N) u)) x := (ha _ _ _).symm
        _ = residueMul N (residueMul N (@Units.val (ZMod N) (residueMonoid N) u) (residueCast N t)) x := congrArg (fun z => residueMul N z x) (hc _ _)
        _ = _ := ha _ _ _
    rw [he]
    exact hzero _
  exact Nat.dvd_antisymm ((hd _).mpr (Nat.dvd_refl _)) ((hd _).mp (Nat.dvd_refl _))

theorem zmod_orbit_order_invariant (N : Nat) (hN : 0 < N) (u : residueUnits N)
    (x y : ZMod N) (h : residueOrbit N u x y) :
    residueAddOrder N y = residueAddOrder N x := by
  change ∃ g : residueCyclicType N u,
    @SMul.smul _ _ (residueCyclicAction N u).toSemigroupAction.toSMul g x = y at h
  obtain ⟨g,hg⟩ := h
  change residueUnitSmul N g.val x = y at hg
  rw [← hg]
  exact zmod_unit_order_invariant N hN g.val x

theorem zmod_order_dvd_modulus (N : Nat) (hN : 0 < N) (x : ZMod N) :
    residueAddOrder N x ∣ N := by
  rw [zmod_additive_order N hN x]
  exact ⟨Nat.gcd N x.val, (Nat.div_mul_cancel (Nat.gcd_dvd_left N x.val)).symm⟩

theorem zmod_order_partition (n : Nat) (x : ZMod (10^n)) :
    ∃ i : Fin (n+1) × Fin (n+1),
      residueAddOrder (10^n) x = 2^i.1.val * 5^i.2.val ∧
      ∀ j : Fin (n+1) × Fin (n+1),
        residueAddOrder (10^n) x = 2^j.1.val * 5^j.2.val → j = i := by
  obtain ⟨a,b,ha,hb,he⟩ := divisor_ten_power n _ (zmod_order_dvd_modulus _ (Nat.pow_pos (by decide)) x)
  refine ⟨(⟨a, Nat.lt_succ_of_le ha⟩,⟨b, Nat.lt_succ_of_le hb⟩),he,?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := two_five_coordinates_unique j.1.val j.2.val a b (hj.symm.trans he)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem zmod_stratum_coordinate_card (g d : Nat) (hg : 0 < g) (hd : 0 < d) :
    Nat.card {x : ZMod (g*d) // residueAddOrder (g*d) x = d} =
      Nat.card {x : Nat // x < g*d ∧ Nat.gcd (g*d) x = g} := by
  have hN : 0 < g*d := Nat.mul_pos hg hd
  have hn : NeZero (g*d) := ⟨Nat.ne_of_gt hN⟩
  have hstr (x : ZMod (g*d)) : residueAddOrder (g*d) x = d ↔ Nat.gcd (g*d) x.val = g := by
    rw [zmod_additive_order (g*d) hN x]
    constructor
    · intro h
      have hp := Nat.div_mul_cancel (Nat.gcd_dvd_left (g*d) x.val)
      rw [h] at hp
      exact Nat.eq_of_mul_eq_mul_left hd (hp.trans (Nat.mul_comm g d))
    · intro h
      rw [h]
      exact Nat.mul_div_cancel_left d hg
  let f : {x : ZMod (g*d) // residueAddOrder (g*d) x = d} →
      {x : Nat // x < g*d ∧ Nat.gcd (g*d) x = g} :=
    fun x => ⟨x.val.val, @ZMod.val_lt (g*d) hn x.val, (hstr x.val).mp x.property⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    apply Subtype.ext
    exact @ZMod.val_injective (g*d) hn _ _ (congrArg Subtype.val h)
  · intro y
    have hy : (residueCast (g*d) y.val).val = y.val :=
      (ZMod.val_natCast (g*d) y.val).trans (Nat.mod_eq_of_lt y.property.1)
    have h : residueAddOrder (g*d) (residueCast (g*d) y.val) = d := by
      apply (hstr _).mpr
      rw [hy]
      exact y.property.2
    exact ⟨⟨residueCast (g*d) y.val,h⟩,Subtype.ext hy⟩

#print axioms zmod_scalar_zero_iff
#print axioms zmod_unit_order_invariant
#print axioms zmod_orbit_order_invariant
#print axioms zmod_order_dvd_modulus
#print axioms zmod_order_partition
#print axioms zmod_stratum_coordinate_card
end CyclotomicCosets
