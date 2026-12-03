/- @problem
id:          NT-0421
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Ex4_3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/421
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.3 (p. 121) — projective solutions of xᵐ + yᵐ + zᵐ = 0 over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Ex4_3

set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
private theorem projective_zero_card (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (m : ℕ) (Q : V → F) (hQ : ∀ (r : F) v, Q (r • v) = r ^ m * Q v) (h0 : Q 0 = 0) :
    Nat.card {v : V // Q v = 0} =
      Nat.card {P : Projectivization F V // Q P.rep = 0} * (Nat.card F - 1) + 1 := by
  classical
  let P := {P : Projectivization F V // Q P.rep = 0}
  let Z := {v : V // v ≠ 0 ∧ Q v = 0}
  let f : P × Fˣ → Z := fun a =>
    ⟨(a.2 : F) • a.1.val.rep,
      smul_ne_zero a.2.ne_zero a.1.val.rep_nonzero, by rw [hQ,a.1.property,mul_zero]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ he
      have hv : (r : F) • p.val.rep = (s : F) • q.val.rep := congrArg Subtype.val he
      have hpq : p.val = q.val := by
        rw [← Projectivization.mk_rep p.val, ← Projectivization.mk_rep q.val,
          Projectivization.mk_eq_mk_iff]
        refine ⟨r⁻¹ * s, ?_⟩
        have he' := congrArg (fun v : V => r⁻¹ • v) hv
        simpa [Units.smul_def, ← mul_smul] using he'.symm
      have hpqe : p = q := Subtype.ext hpq
      subst q
      have hrs : r = s := Units.ext ((smul_left_injective F p.val.rep_nonzero) hv)
      subst s
      rfl
    · rintro ⟨v,hv,hq⟩
      let p := Projectivization.mk F v hv
      obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      have hp : Q p.rep = 0 := by rw [← hr]; change Q ((r : F) • v) = 0; rw [hQ,hq,mul_zero]
      refine ⟨(⟨p,hp⟩,r⁻¹), ?_⟩
      apply Subtype.ext
      change (r⁻¹ : Fˣ) • p.rep = v
      rw [← hr, inv_smul_smul]
  have hc : Nat.card Z = Nat.card P * (Nat.card F - 1) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  let g : Z ⊕ Unit ≃ {v : V // Q v = 0} :=
    { toFun := Sum.elim (fun v => ⟨v.val,v.property.2⟩) (fun _ => ⟨0,h0⟩)
      invFun := fun v => if h : v.val = 0 then Sum.inr () else Sum.inl ⟨v.val,h,v.property⟩
      left_inv := by
        intro z
        cases z with
        | inl z => simp [z.property.1]
        | inr z => cases z; simp
      right_inv := by
        intro v
        by_cases h : v.val = 0
        · simp [h]; exact Subtype.ext h.symm
        · simp [h] }
  rw [← Nat.card_congr g, Nat.card_sum, hc, Nat.card_unique (α := Unit)]


private def unitPower (p m : ℕ) [Fact p.Prime] (hcop : Nat.Coprime m (p - 1)) :
    (ZMod p)ˣ ≃* (ZMod p)ˣ := by
  classical
  have hc : (Nat.card (ZMod p)ˣ).Coprime m := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] using hcop.symm
  exact { powCoprime hc with map_mul' := fun a b => mul_pow a b m }

private theorem fieldPower_bijective (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcop : Nat.Coprime m (p-1)) : Function.Bijective (fun x : ZMod p => x^m) := by
  classical
  have hu := (unitPower p m hcop).bijective
  constructor
  · intro x y h
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simpa [hm.ne'] using h.symm
      exact hy.symm
    · by_cases hy : y = 0
      · subst y
        have hx' : x = 0 := by simpa [hm.ne'] using h
        exact (hx hx').elim
      · have he : (Units.mk0 x hx)^m = (Units.mk0 y hy)^m := Units.ext h
        exact congrArg Units.val (hu.1 he)
  · intro x
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx,hm.ne']⟩
    · obtain ⟨y,hy⟩ := hu.2 (Units.mk0 x hx)
      exact ⟨y.val,congrArg Units.val hy⟩

private def fermatAffineEquiv (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcop : Nat.Coprime m (p-1)) :
    {v : Fin 3 → ZMod p // v 0^m + v 1^m + v 2^m = 0} ≃ ZMod p × ZMod p := by
  let e : ZMod p ≃ ZMod p := Equiv.ofBijective (fun x => x^m) (fieldPower_bijective p m hm hcop)
  let E : (Fin 3 → ZMod p) ≃ (Fin 3 → ZMod p) := Equiv.piCongrRight (fun _ => e)
  let e₁ : {v : Fin 3 → ZMod p // v 0^m+v 1^m+v 2^m=0} ≃
      {v : Fin 3 → ZMod p // v 0+v 1+v 2=0} := E.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {v : Fin 3 → ZMod p // v 0+v 1+v 2=0} ≃ ZMod p × ZMod p :=
    { toFun := fun v => (v.val 0,v.val 1)
      invFun := fun v => ⟨![v.1,v.2,-v.1-v.2],by dsimp; ring⟩
      left_inv := by
        intro v; apply Subtype.ext; funext i; fin_cases i
        · rfl
        · rfl
        · dsimp
          linear_combination -v.property
      right_inv := fun _ => rfl }
  exact e₁.trans e₂

private theorem jacobi_norm (p : ℕ) [Fact p.Prime]
    (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ*ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = Real.sqrt p := by
  classical
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have he := jacobiSum_mul_jacobiSum_inv hc hχ hψ hχψ
  have hconj : jacobiSum χ⁻¹ ψ⁻¹ = star (jacobiSum χ ψ) := by
    simp only [jacobiSum, star_sum, star_mul, MulChar.star_apply', mul_comm]
  rw [hconj, ZMod.card] at he
  have hnorm := congrArg Complex.re he
  simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im,
    Complex.natCast_re] at hnorm
  rw [Complex.norm_def]
  congr 1
  simpa [Complex.normSq_apply, pow_two] using hnorm

private theorem char_value_generator (p m : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ g) = m := by
  apply Nat.dvd_antisymm
  · rw [← hχ]
    exact orderOf_dvd_of_pow_eq_one (by
      rw [← χ.pow_apply' χ.orderOf_pos.ne', pow_orderOf_eq_one, MulChar.one_apply_coe])
  · rw [← hχ]
    apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).mpr
    rw [MulChar.one_apply_coe]
    by_cases hn : orderOf (χ g) = 0
    · simp [hn]
    · rw [χ.pow_apply' hn, pow_orderOf_eq_one]

private theorem char_kernel_power (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (a : (ZMod p)ˣ) : χ a = 1 ↔ ∃ b : (ZMod p)ˣ, b^m = a := by
  classical
  obtain ⟨g,hg⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
  obtain ⟨k,hk⟩ := hg a
  change g^k = a at hk
  have hord := char_value_generator p m χ hχ g hg
  constructor
  · intro ha
    have hpow : (χ g)^k = 1 := by
      have he := congrArg Units.val (map_zpow χ.toUnitHom g k)
      have he' : χ ↑(g^k) = (χ g)^k := by
        simpa only [MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, Units.val_zpow_eq_zpow_val] using he
      rw [← he', hk, ha]
    have hd : (m : ℤ) ∣ k := by
      have hu : (χ.toUnitHom g)^k = 1 := by
        apply Units.ext
        simpa only [Units.val_zpow_eq_zpow_val, Units.val_one,
          MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom] using hpow
      have ho : orderOf (χ.toUnitHom g) = m := by
        rw [← orderOf_units]
        exact hord
      rw [← ho]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hu
    obtain ⟨l,hl⟩ := hd
    refine ⟨g^l, ?_⟩
    rw [← hk, hl, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  · rintro ⟨b,rfl⟩
    rw [Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply' hm.ne', ← hχ,
      pow_orderOf_eq_one, MulChar.one_apply_coe]

private theorem power_fiber_card (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (a : ZMod p) (ha : a ≠ 0) :
    Nat.card {x : ZMod p // x^m=a} = if χ a = 1 then m else 0 := by
  classical
  let au : (ZMod p)ˣ := Units.mk0 a ha
  let e : {x : ZMod p // x^m=a} ≃ {x : (ZMod p)ˣ // x^m=au} :=
    { toFun := fun x => ⟨Units.mk0 x.val (by
        intro hx; have he := x.property; rw [hx,zero_pow hm.ne'] at he; exact ha he.symm),
        Units.ext x.property⟩
      invFun := fun x => ⟨x.val.val,congrArg Units.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by apply Subtype.ext; apply Units.ext; rfl }
  rw [Nat.card_congr e]
  by_cases h : χ a = 1
  · rw [if_pos h]
    obtain ⟨b,hb⟩ := (char_kernel_power p m hm hdiv χ hχ au).mp h
    let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom m
    have hf : {x : (ZMod p)ˣ // x^m=au} ≃ f.ker := by
      rw [← hb]
      exact f.fiberEquivKer b
    rw [Nat.card_congr hf, IsCyclic.card_powMonoidHom_ker,
      Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, Nat.gcd_eq_right hdiv]
  · rw [if_neg h]
    haveI : IsEmpty {x : (ZMod p)ˣ // x^m=au} := ⟨fun x =>
      h ((char_kernel_power p m hm hdiv χ hχ au).mpr ⟨x.val,x.property⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem root_count_character (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (a : ZMod p) :
    (Nat.card {x : ZMod p // x^m=a} : ℂ) =
      1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [pow_eq_zero_iff hm.ne', Nat.card_unique, Nat.cast_one, MulChar.map_zero,
      Finset.sum_const_zero, add_zero]
  · have hc := power_fiber_card p m hm hdiv χ hχ a ha
    rw [hc]
    have he : 1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a =
        ∑ i ∈ Finset.range m, (χ a)^i := by
      have hs : (∑ i ∈ Finset.Ico 1 m, (χ^i) a) =
          ∑ i ∈ Finset.Ico 1 m, (χ a)^i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact χ.pow_apply' (Nat.ne_of_gt (Finset.mem_Ico.mp hi).1) a
      rw [hs]
      rw [Finset.sum_Ico_eq_sub (fun i : ℕ => (χ a)^i) (show 1 ≤ m from hm)]
      simp
    rw [he]
    by_cases h : χ a = 1
    · simp [h]
    · rw [if_neg h, Nat.cast_zero]
      have hmχ : (χ a)^m=1 := by
        rw [← χ.pow_apply' hm.ne', ← hχ, pow_orderOf_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
      have hs := geom_sum_mul (χ a) m
      rw [hmχ, sub_self] at hs
      exact (eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr h) hs).symm

private def affineFiber (p m : ℕ) [Fact p.Prime] (t : ZMod p) :
    {v : ZMod p × ZMod p // v.1^m+v.2^m=t} ≃
      (Σ a : ZMod p, {x : ZMod p // x^m=a} × {y : ZMod p // y^m=t-a}) where
  toFun v := ⟨v.val.1^m, ⟨v.val.1,rfl⟩,⟨v.val.2,by linear_combination v.property⟩⟩
  invFun a := ⟨(a.2.1.val,a.2.2.val),by rw [a.2.1.property,a.2.2.property]; ring⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨a,⟨x,hx⟩,⟨y,hy⟩⟩
    subst a
    rfl

private theorem char_convolution (p : ℕ) [Fact p.Prime]
    (χ ψ : MulChar (ZMod p) ℂ) (t : ZMod p) (ht : t ≠ 0) :
    ∑ a : ZMod p, χ a * ψ (t-a) = (χ*ψ) t * jacobiSum χ ψ := by
  classical
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun a => χ a * ψ (t-a))]
  simp only [Equiv.mulLeft₀_apply]
  have he (a : ZMod p) : t-t*a=t*(1-a) := by ring
  simp_rw [he, map_mul]
  rw [jacobiSum, MulChar.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem affine_card_character (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (t : ZMod p) (ht : t ≠ 0) :
    (Nat.card {v : ZMod p × ZMod p // v.1^m+v.2^m=t} : ℂ) =
      p + ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 m,
        (χ^(i+j)) t * jacobiSum (χ^i) (χ^j) := by
  classical
  rw [Nat.card_congr (affineFiber p m t)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  simp_rw [root_count_character p m hm hdiv χ hχ]
  have he (a : ZMod p) :
      (1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a) *
      (1 + ∑ j ∈ Finset.Ico 1 m, (χ^j) (t-a)) =
      1 + (∑ i ∈ Finset.Ico 1 m, (χ^i) a) +
      (∑ j ∈ Finset.Ico 1 m, (χ^j) (t-a)) +
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 m, (χ^i) a * (χ^j) (t-a) := by
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ZMod.card]
  have hsum : ∑ a : ZMod p, ∑ i ∈ Finset.Ico 1 m, (χ^i) a = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    apply MulChar.sum_eq_zero_of_ne_one
    exact pow_ne_one_of_lt_orderOf (by have := Finset.mem_Ico.mp hi; omega)
      (by simpa [hχ] using (Finset.mem_Ico.mp hi).2)
  have hsum' : ∑ a : ZMod p, ∑ i ∈ Finset.Ico 1 m, (χ^i) (t-a) = 0 := by
    simpa only [Equiv.subLeft_apply] using (Equiv.sum_comp (Equiv.subLeft t)
      (fun a => ∑ i ∈ Finset.Ico 1 m, (χ^i) a)).trans hsum
  rw [hsum,hsum',add_zero,add_zero, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [char_convolution p (χ^i) (χ^j) t ht, pow_add]

private def fermatChart (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0^m+P.rep 1^m+P.rep 2^m=0} ≃
    {v : ZMod p × ZMod p // v.1^m+v.2^m= -1} ⊕ {x : ZMod p // x^m= -1} := by
  classical
  let Q : (Fin 3 → (ZMod p)) → (ZMod p) := fun v => v 0^m+v 1^m+v 2^m
  have hQ (r : (ZMod p)) (v : Fin 3 → (ZMod p)) : Q (r • v) = r^m * Q v := by
    simp only [Q, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  let af (v : (ZMod p) × (ZMod p)) : Fin 3 → (ZMod p) := ![v.1,v.2,1]
  let inf (x : (ZMod p)) : Fin 3 → (ZMod p) := ![x,1,0]
  have haf (v : (ZMod p) × (ZMod p)) : af v ≠ 0 := by
    intro h; have := congrFun h 2; simp [af] at this
  have hinf (x : (ZMod p)) : inf x ≠ 0 := by
    intro h; have := congrFun h 1; simp [inf] at this
  have hmk (v : Fin 3 → (ZMod p)) (hv : v ≠ 0) (hq : Q v=0) :
      Q (Projectivization.mk (ZMod p) v hv).rep=0 := by
    obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod p) v hv
    rw [← hr]
    change Q ((r : (ZMod p)) • v)=0
    rw [hQ,hq,mul_zero]
  let f : ({v : (ZMod p) × (ZMod p) // v.1^m+v.2^m= -1} ⊕ {x : (ZMod p) // x^m= -1}) →
      {P : Projectivization (ZMod p) (Fin 3 → (ZMod p)) // Q P.rep=0} :=
    Sum.elim (fun v => ⟨Projectivization.mk (ZMod p) (af v.val) (haf v.val), hmk _ _ (by
      change v.val.1^m+v.val.2^m+1^m=0
      rw [v.property,one_pow,neg_add_cancel])⟩)
    (fun x => ⟨Projectivization.mk (ZMod p) (inf x.val) (hinf x.val), hmk _ _ (by
      change x.val^m+1^m+0^m=0
      rw [x.property,one_pow,zero_pow hm.ne']; ring)⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have hr1 : (r : (ZMod p))=1 := by simpa [af,Units.smul_def] using congrFun hr 2
          have hab : a=b := by
            apply Subtype.ext
            apply Prod.ext
            · simpa [af,Units.smul_def,hr1] using (congrFun hr 0).symm
            · simpa [af,Units.smul_def,hr1] using (congrFun hr 1).symm
          exact congrArg Sum.inl hab
        | inr b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have := congrFun hr 2
          simp [af,inf] at this
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have := congrFun hr 2
          have hr0 : (r : (ZMod p))=0 := by simpa [af,inf,Units.smul_def] using this
          exact (r.ne_zero hr0).elim
        | inr b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have hr1 : (r : (ZMod p))=1 := by simpa [inf,Units.smul_def] using congrFun hr 1
          have hab : a=b := by
            apply Subtype.ext
            simpa [inf,Units.smul_def,hr1] using (congrFun hr 0).symm
          exact congrArg Sum.inr hab
    · intro P
      let v := P.val.rep
      have hv : v ≠ 0 := P.val.rep_nonzero
      have hq : v 0^m+v 1^m+v 2^m=0 := P.property
      by_cases hz : v 2=0
      · have hy : v 1 ≠ 0 := by
          intro hy
          have hx : v 0=0 := by simpa [hz,hy,hm.ne'] using hq
          apply hv
          funext i; fin_cases i <;> assumption
        have he : (v 0/v 1)^m= -1 := by
          rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
          have hq' : v 0^m+v 1^m=0 := by simpa [hz,hm.ne'] using hq
          simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_left hq'
        refine ⟨Sum.inr ⟨v 0/v 1,he⟩, ?_⟩
        apply Subtype.ext
        change Projectivization.mk (ZMod p) (inf (v 0/v 1)) _ = P.val
        rw [← Projectivization.mk_rep P.val, Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (v 1) hy)⁻¹, ?_⟩
        change (Units.mk0 (v 1) hy)⁻¹ • v = inf (v 0/v 1)
        funext i; fin_cases i <;> simp [inf,Units.smul_def,hz,hy,div_eq_mul_inv,mul_comm]
      · have he : (v 0/v 2)^m+(v 1/v 2)^m= -1 := by
          rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ hz)]
          simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_left hq
        refine ⟨Sum.inl ⟨(v 0/v 2,v 1/v 2),he⟩, ?_⟩
        apply Subtype.ext
        change Projectivization.mk (ZMod p) (af (v 0/v 2,v 1/v 2)) _ = P.val
        rw [← Projectivization.mk_rep P.val, Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (v 2) hz)⁻¹, ?_⟩
        change (Units.mk0 (v 2) hz)⁻¹ • v = af (v 0/v 2,v 1/v 2)
        funext i; fin_cases i <;> simp [af,Units.smul_def,hz,div_eq_mul_inv,mul_comm]
  exact (Equiv.ofBijective f hbij).symm

private theorem diagonal_jacobi (p m : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
    (χ^(i+(m-i))) (-1) * jacobiSum (χ^i) (χ^(m-i)) = -(χ^i) (-1) := by
  have hi0 : i ≠ 0 := by have := Finset.mem_Ico.mp hi; omega
  have him : i < m := (Finset.mem_Ico.mp hi).2
  have hn : χ^i ≠ 1 := pow_ne_one_of_lt_orderOf hi0 (by simpa [hχ] using him)
  have he : χ^(m-i) = (χ^i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel him.le, ← hχ, pow_orderOf_eq_one]
  have hpow : χ^m = 1 := hχ ▸ pow_orderOf_eq_one χ
  rw [Nat.add_sub_of_le him.le, hpow,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)), one_mul,
    he, jacobiSum_nontrivial_inv hn]

private theorem off_diagonal_norm (p m : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m)
    (i j : ℕ) (hi : i ∈ Finset.Ico 1 m) (hj : j ∈ (Finset.Ico 1 m).erase (m-i)) :
    ‖(χ^(i+j)) (-1) * jacobiSum (χ^i) (χ^j)‖ = Real.sqrt p := by
  classical
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp (Finset.mem_erase.mp hj).2
  have hχi : χ^i ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by simpa [hχ] using hi'.2)
  have hχj : χ^j ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by simpa [hχ] using hj'.2)
  have hχij : χ^i*χ^j ≠ 1 := by
    rw [← pow_add]
    intro h
    have hd : m ∣ i+j := hχ ▸ orderOf_dvd_of_pow_eq_one h
    have he : i+j=m := by
      obtain ⟨k,hk⟩ := hd
      have hkpos : 0 < k := by nlinarith
      have hklt : k < 2 := by nlinarith
      have : k=1 := by omega
      simpa [this] using hk
    have hne := (Finset.mem_erase.mp hj).1
    exact hne (by omega)
  rw [norm_mul, jacobi_norm p (χ^i) (χ^j) hχi hχj hχij]
  have hu : ‖(χ^(i+j)) (-1)‖ = 1 := by
    simpa using (DirichletCharacter.unit_norm_eq_one (χ := χ^(i+j)) (-1 : (ZMod p)ˣ))
  rw [hu,one_mul]

private theorem fermat_character_bound (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = m) :
    |(Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0^m+P.rep 1^m+P.rep 2^m=0} : ℝ) - p - 1| ≤
      ((m : ℝ)-1)*((m : ℝ)-2)*Real.sqrt p := by
  classical
  let M := Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    P.rep 0^m+P.rep 1^m+P.rep 2^m=0}
  have hc : (M : ℂ) = p + 1 +
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ (Finset.Ico 1 m).erase (m-i),
        (χ^(i+j)) (-1) * jacobiSum (χ^i) (χ^j) := by
    have he := Nat.card_congr (fermatChart p m hm)
    rw [Nat.card_sum] at he
    have he' := congrArg (fun n : ℕ => (n : ℂ)) he
    dsimp only at he'
    rw [Nat.cast_add, affine_card_character p m hm hdiv χ hχ (-1) (by norm_num),
      root_count_character p m hm hdiv χ hχ (-1)] at he'
    change (M : ℂ) = _ at he'
    rw [he']
    have hsum : (∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 m,
        (χ^(i+j)) (-1) * jacobiSum (χ^i) (χ^j)) =
        (∑ i ∈ Finset.Ico 1 m, ∑ j ∈ (Finset.Ico 1 m).erase (m-i),
          (χ^(i+j)) (-1) * jacobiSum (χ^i) (χ^j)) -
        ∑ i ∈ Finset.Ico 1 m, (χ^i) (-1) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have him : m-i ∈ Finset.Ico 1 m := by
        simp only [Finset.mem_Ico] at hi ⊢; omega
      rw [← Finset.sum_erase_add _ _ him, diagonal_jacobi p m χ hχ i hi, sub_eq_add_neg]
    rw [hsum]
    ring
  have hnorm : |(M : ℝ)-p-1| = ‖(M : ℂ)-p-1‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |(M : ℝ)-p-1| ≤ _
  rw [hnorm,hc]
  have he (s : ℂ) : (p:ℂ)+1+s-p-1=s := by ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 m, ‖∑ j ∈ (Finset.Ico 1 m).erase (m-i),
          (χ^(i+j)) (-1) * jacobiSum (χ^i) (χ^j)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ (Finset.Ico 1 m).erase (m-i), Real.sqrt p := by
      apply Finset.sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
        (off_diagonal_norm p m χ hχ i j hi hj).le)
    _ = ((m : ℝ)-1)*((m : ℝ)-2)*Real.sqrt p := by
      by_cases hm1 : m=1
      · simp [hm1]
      · have hm2 : 2 ≤ m := by omega
        have hcard (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
            ((Finset.Ico 1 m).erase (m-i)).card=m-2 := by
          rw [Finset.card_erase_of_mem (by simp only [Finset.mem_Ico] at hi ⊢; omega),
            Nat.card_Ico]
          omega
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun i hi => by rw [hcard i hi])]
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        push_cast [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_sub hm2]
        ring


/-- The number of projective solutions of `xᵐ + yᵐ + zᵐ = 0` with
`x, y, z ∈ 𝔽_p` (same encoding as in `SilvermanTate_Thm4_2.Mp`; the equation is
homogeneous of degree `m`, so the condition on `Projectivization.rep` is
representative-independent). -/
noncomputable def fermatCount (p m : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0}

/-- Exercise 4.3(a): for `p ≥ 3` prime and `m ≥ 1` with `gcd(m, p − 1) = 1`, the
map `x ↦ xᵐ` is an isomorphism of `𝔽_p^*` to itself, encoded as: there is a
multiplicative group automorphism of `(ZMod p)ˣ` given by `x ↦ x ^ m`. -/
theorem statement_a (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (p - 1)) :
    ∃ e : (ZMod p)ˣ ≃* (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, e x = x ^ m := by
  exact ⟨unitPower p m hcop, fun _ => rfl⟩

/-- Exercise 4.3(b): for `p ≥ 3` prime and `m ≥ 1` with `gcd(m, p − 1) = 1`, the
equation `xᵐ + yᵐ + zᵐ = 0` has exactly `p + 1` projective solutions. -/
theorem statement_b (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (p - 1)) :
    fermatCount p m = p + 1 := by
  classical
  let Q : (Fin 3 → ZMod p) → ZMod p := fun v => v 0^m+v 1^m+v 2^m
  have hQ (r : ZMod p) (v : Fin 3 → ZMod p) : Q (r • v) = r^m * Q v := by
    simp only [Q, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  have he := projective_zero_card (ZMod p) (Fin 3 → ZMod p) m Q hQ
    (by simp [Q, Nat.ne_of_gt hm])
  change Nat.card {v : Fin 3 → ZMod p // v 0^m+v 1^m+v 2^m=0} =
    fermatCount p m * (Nat.card (ZMod p)-1)+1 at he
  rw [Nat.card_congr (fermatAffineEquiv p m hm hcop), Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at he
  have hp1 : 1 ≤ p := by omega
  have he' : (p : ℤ)^2 = (fermatCount p m : ℤ) * (p-1)+1 := by
    have heZ := congrArg (fun n : ℕ => (n : ℤ)) he
    push_cast [Nat.cast_sub hp1] at heZ
    nlinarith
  have hp' : (1 : ℤ) < p := by omega
  have hc : (fermatCount p m : ℤ) = p+1 := by nlinarith
  exact_mod_cast hc

/-- Exercise 4.3(c): suppose instead that `m` divides `p − 1`, and let `M_p` be
the number of projective solutions of `xᵐ + yᵐ + zᵐ = 0`. Then
`|M_p − p − 1| ≤ (m − 1)(m − 2)√p` (an inequality of real numbers). -/
theorem statement_c (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hdvd : m ∣ p - 1) :
    |(fermatCount p m : ℝ) - p - 1|
      ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt p := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (by simpa using hdvd) (Complex.isPrimitiveRoot_exp m (by omega))
  exact fermat_character_bound p m hm hdvd χ hχ

end

end SilvermanTate_Ex4_3
