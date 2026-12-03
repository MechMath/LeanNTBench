import Mathlib


/- Inlined proof component NT0340EqualCharacteristicCoefficientField. Original attribution retained. -/
section Inline_NT0340EqualCharacteristicCoefficientField
set_option autoImplicit true

/- Scratch for NT-0340: Frobenius fixed elements in equal characteristic. -/

namespace NT0340

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R]
  (p n : ℕ) [Fact p.Prime] [CharP R p] (hn : 0 < n)

private theorem p_pow_cast_zero (hn : 0 < n) : ((p ^ n : ℕ) : R) = 0 := by
  rw [CharP.cast_eq_zero_iff R p]
  exact dvd_pow_self p (Nat.ne_of_gt hn)

private theorem frobenius_fixed_add {x y : R}
    (hx : x ^ (p ^ n) = x) (hy : y ^ (p ^ n) = y) :
    (x + y) ^ (p ^ n) = x + y := by
  rw [add_pow_char_pow]
  rw [hx, hy]

private theorem frobenius_fixed_sub {x y : R}
    (hx : x ^ (p ^ n) = x) (hy : y ^ (p ^ n) = y) :
    (x - y) ^ (p ^ n) = x - y := by
  rw [sub_pow_char_pow]
  rw [hx, hy]

section Lift

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)]
  (hq : Nat.card (ResidueField R) = p ^ n)

private theorem residue_root_lift (hn : 0 < n)
    (hq : Nat.card (ResidueField R) = p ^ n) (a : ResidueField R) :
    ∃ x : R, x ^ (p ^ n) = x ∧ residue R x = a := by
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  let f : R[X] := X ^ (p ^ n) - X
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective a
  have hroot : f.eval a₀ ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [f, eval_sub, eval_pow, eval_X, map_sub, map_pow, sub_eq_zero]
    rw [ha₀, ← hq, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card a
  have hderiv : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval a₀)) := by
    have hzero : ((p ^ n : ℕ) : R) = 0 := p_pow_cast_zero p n hn
    simp [f, derivative_X_pow, hzero]
  have hmonic : f.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast Nat.one_lt_pow (Nat.ne_of_gt hn) (Fact.out : Nat.Prime p).one_lt
  obtain ⟨x, hx, hcong⟩ := HenselianRing.is_henselian f hmonic a₀ hroot hderiv
  refine ⟨x, ?_, ?_⟩
  · simpa [f, Polynomial.IsRoot, eval_sub, eval_pow, sub_eq_zero] using hx
  · rw [← ha₀]
    have hh := (Ideal.Quotient.eq_zero_iff_mem).mpr hcong
    simpa only [map_sub, sub_eq_zero] using hh

private theorem residue_root_unique (hn : 0 < n)
    {x y : R} (hx : x ^ (p ^ n) = x) (hy : y ^ (p ^ n) = y)
    (hxy : residue R x = residue R y) : x = y := by
  let d := x - y
  have hdroot : d ^ (p ^ n) = d := frobenius_fixed_sub p n hx hy
  have hdmem : d ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [d] using sub_eq_zero.mpr hxy
  by_contra hne
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hq : 0 < p ^ n := pow_pos (Fact.out : Nat.Prime p).pos n
  have hpowe : d ^ (p ^ n - 1) = 1 := by
    apply mul_left_cancel₀ hdne
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hq]
    exact hdroot
  have hqone : 1 < p ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (Fact.out : Nat.Prime p).one_lt
  have hone : (1 : R) ∈ maximalIdeal R := by
    rw [← hpowe]
    exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hqone) (Ideal.pow_mem_pow hdmem _)
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hone)

private noncomputable def coefficientLift (hn : 0 < n)
    (hq : Nat.card (ResidueField R) = p ^ n) :
    ResidueField R →+* R := by
  classical
  let lift (a : ResidueField R) : R := (residue_root_lift p n hn hq a).choose
  have lift_root (a : ResidueField R) : lift a ^ (p ^ n) = lift a :=
    (residue_root_lift p n hn hq a).choose_spec.1
  have lift_residue (a : ResidueField R) : residue R (lift a) = a :=
    (residue_root_lift p n hn hq a).choose_spec.2
  have hzero : lift 0 = 0 := by
    apply residue_root_unique p n hn (lift_root 0) (show (0 : R) ^ (p ^ n) = 0 by
      have hp0 : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero
      exact zero_pow hp0)
    simp [lift_residue]
  have hone : lift 1 = 1 := by
    apply residue_root_unique p n hn (lift_root 1) (by simp)
    simp [lift_residue]
  have hadd (a b : ResidueField R) : lift (a + b) = lift a + lift b := by
    apply residue_root_unique p n hn
      (lift_root (a + b)) (frobenius_fixed_add p n (lift_root a) (lift_root b))
    simp [lift_residue]
  have hmul (a b : ResidueField R) : lift (a * b) = lift a * lift b := by
    apply residue_root_unique p n hn
      (lift_root (a * b)) (by rw [mul_pow, lift_root, lift_root])
    simp [lift_residue]
  exact {
    toFun := lift
    map_zero' := hzero
    map_one' := hone
    map_add' := hadd
    map_mul' := hmul
  }

private theorem coefficientLift_residue (hn : 0 < n)
    (hq : Nat.card (ResidueField R) = p ^ n) (a : ResidueField R) :
    residue R (coefficientLift p n hn hq a) = a :=
  (residue_root_lift p n hn hq a).choose_spec.2

end Lift

section AutomaticCardinality

variable [IsLocalRing R] [CharP (ResidueField R) p] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R]

private theorem residue_charP_of_equalChar (p : ℕ) [Fact p.Prime] [CharP R p] :
    CharP (ResidueField R) p := by
  apply CharP.quotient' p (maximalIdeal R)
  intro n hn
  by_contra hnon
  have hunit : IsUnit (n : R) := by
    apply (CharP.isUnit_natCast_iff (R := R) (Fact.out : Nat.Prime p)).mpr
    exact fun hdiv => hnon ((CharP.cast_eq_zero_iff R p n).mpr hdiv)
  exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hn)) hunit

private theorem exists_coefficientLiftOfFinite (p : ℕ)
    [Fact p.Prime] [CharP R p] [CharP (ResidueField R) p] :
    ∃ f : ResidueField R →+* R, ∀ a, residue R (f a) = a := by
  classical
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  obtain ⟨n, hnprime, hq⟩ :=
    FiniteField.card (ResidueField R) p
  have hq' : Nat.card (ResidueField R) = p ^ (n : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hq
  exact ⟨coefficientLift p n n.pos hq', coefficientLift_residue p n n.pos hq'⟩

end AutomaticCardinality

/-- A complete equal-characteristic DVR has a coefficient section of its finite
residue field and a nonzero uniformizer.  The section is fixed by Frobenius. -/
theorem exists_coefficient_section_and_uniformizer
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ (s : IsLocalRing.ResidueField R →+* R) (π : R),
      (∀ a, IsLocalRing.residue R (s a) = a) ∧ Irreducible π ∧ π ≠ 0 := by
  letI : CharP (IsLocalRing.ResidueField R) p :=
    residue_charP_of_equalChar (R := R) p
  obtain ⟨s, hs⟩ := exists_coefficientLiftOfFinite (R := R) p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨s, π, hs, hπ, hπ.ne_zero⟩

end NT0340

end Inline_NT0340EqualCharacteristicCoefficientField


/- Inlined proof component NT0340BareLocalFieldAdicCompleteInstantiation. Original attribution retained. -/
section Inline_NT0340BareLocalFieldAdicCompleteInstantiation
set_option autoImplicit true

/- Scratch for the bare-field NT-0340 adic completeness bridge. -/
namespace NT0340BareAdic

open Topology MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
noncomputable section

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀]

private theorem mem_principal_pow_iff
    (a x : (Valued.v : Valuation K Γ₀).valuationSubring) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      Valued.v (x : K) ≤ Valued.v (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (Valued.v : Valuation K Γ₀)
      (Valued.v : Valuation K Γ₀).valuationSubring := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

theorem valuationSubring_isAdic_of_pow_cofinal
    (a : (Valued.v : Valuation K Γ₀).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0)
    (hcofinal : ∀ γ : ValueGroup₀ (Valued.v : Valuation K Γ₀),
      γ ≠ 0 → ∃ n : ℕ, Valued.v (a : K) ^ n < embedding γ) :
    IsAdic (Ideal.span {a}) := by
  let val := (Valued.v : Valuation K Γ₀)
  letI : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : val.restrict ((a : K) ^ n) ≠ 0 := by
      have h : val ((a : K) ^ n) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero n ha0
      exact fun hz => h ((Valuation.restrict_eq_zero_iff val).mp hz)
    have hopen := Valued.isOpen_closedBall K hn
    have hpre := hopen.preimage
      (continuous_subtype_val : Continuous (fun x : val.valuationSubring => (x : K)))
    convert hpre using 1
    ext x
    change x ∈ Ideal.span {a} ^ n ↔ val.restrict (x : K) ≤ val.restrict ((a : K) ^ n)
    rw [Valuation.restrict_le_iff, map_pow]
    exact mem_principal_pow_iff a x n
  · intro s hs
    obtain ⟨t, ht, hts⟩ :=
      (mem_nhds_subtype (val.valuationSubring : Set K) (0 : val.valuationSubring) s).mp hs
    obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero K Γ₀).mem_iff.mp ht
    obtain ⟨n, hn⟩ := hcofinal γ.1 γ.ne_zero
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff a x n).mp hx) hn

private theorem valuationSubring_isAdicComplete_of_pow_cofinal [CompleteSpace K]
    (a : (Valued.v : Valuation K Γ₀).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0)
    (hcofinal : ∀ γ : ValueGroup₀ (Valued.v : Valuation K Γ₀),
      γ ≠ 0 → ∃ n : ℕ, Valued.v (a : K) ^ n < embedding γ) :
    IsAdicComplete (Ideal.span {a})
      (Valued.v : Valuation K Γ₀).valuationSubring := by
  let val := (Valued.v : Valuation K Γ₀)
  letI : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact (valuationSubring_isAdic_of_pow_cofinal a ha0 hcofinal).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

theorem cofinal_of_rankOne [Valuation.RankOne (Valued.v : Valuation K Γ₀)]
    (a : (Valued.v : Valuation K Γ₀).valuationSubring)
    (ha : Valued.v (a : K) < 1) :
    ∀ γ : ValueGroup₀ (Valued.v : Valuation K Γ₀),
      γ ≠ 0 → ∃ n : ℕ, Valued.v (a : K) ^ n < embedding γ := by
  intro γ hγ
  let v := (Valued.v : Valuation K Γ₀)
  let f := Valuation.RankOne.hom v
  have hγpos : 0 < f γ := by
    rw [← map_zero f]
    apply Valuation.RankOne.strictMono v
    exact lt_of_le_of_ne (zero_le' (a := γ)) hγ.symm
  have ha1 : f (v.restrict (a : K)) < 1 := by
    rw [← map_one f]
    apply (Valuation.RankOne.strictMono v)
    rw [← map_one v] at ha
    simpa only [map_one] using (Valuation.restrict_lt_iff (v := v)).mpr ha
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
  refine ⟨n, ?_⟩
  have h := (Valuation.RankOne.strictMono v).lt_iff_lt.mp
    (show f (v.restrict ((a : K) ^ n)) < f γ by
      rw [Valuation.map_pow]
      exact (map_pow f (v.restrict (a : K)) n).symm ▸ hn)
  simpa only [map_pow] using (Valuation.restrict_lt_iff_lt_embedding (v := v)).mp h

theorem valuationSubring_uniformizer_topologicallyNilpotent
    [Valuation.RankOne (Valued.v : Valuation K Γ₀)]
    (π : (Valued.v : Valuation K Γ₀).valuationSubring)
    [IsDiscreteValuationRing
      (Valued.v : Valuation K Γ₀).valuationSubring]
    (hπ : Irreducible π) : IsTopologicallyNilpotent π := by
  have hπ1 : Valued.v (π : K) < 1 := by
    have hm : π ∈ IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Γ₀).valuationSubring := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
      exact Ideal.mem_span_singleton_self π
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation K Γ₀))).mp hm
  change Filter.Tendsto (fun n : ℕ => π ^ n) Filter.atTop (nhds 0)
  apply tendsto_subtype_rng.mpr
  change Filter.Tendsto (fun n : ℕ => (π : K) ^ n) Filter.atTop (nhds 0)
  simp only [(Valued.hasBasis_nhds_zero K Γ₀).tendsto_right_iff,
    Set.mem_setOf_eq, Filter.eventually_atTop, forall_const]
  intro γ
  obtain ⟨n, hn⟩ := cofinal_of_rankOne π hπ1 γ.1 γ.ne_zero
  refine ⟨n, fun m hm => ?_⟩
  rw [Valuation.restrict_lt_iff_lt_embedding, map_pow]
  exact lt_of_le_of_lt (pow_le_pow_right_of_le_one' hπ1.le hm) hn

theorem valuationSubring_uniformizer_isAdic
    [Valuation.RankOne (Valued.v : Valuation K Γ₀)]
    (π : (Valued.v : Valuation K Γ₀).valuationSubring)
    [IsDiscreteValuationRing
      (Valued.v : Valuation K Γ₀).valuationSubring]
    (hπ : Irreducible π) :
    IsAdic (IsLocalRing.maximalIdeal
      (Valued.v : Valuation K Γ₀).valuationSubring) := by
  have hπne : (π : K) ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    exact Subtype.ext hz
  have hπ0 : Valued.v (π : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hπne
  have hπ1 : Valued.v (π : K) < 1 := by
    have hm : π ∈ IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Γ₀).valuationSubring := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
      exact Ideal.mem_span_singleton_self π
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation K Γ₀))).mp hm
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact valuationSubring_isAdic_of_pow_cofinal π hπ0
    (cofinal_of_rankOne π hπ1)

theorem bare_valuationSubring_isAdicComplete_of_rankOne [CompleteSpace K]
    [Valuation.RankOne (Valued.v : Valuation K Γ₀)]
    (π : (Valued.v : Valuation K Γ₀).valuationSubring)
    (hπ : Irreducible π) [IsDiscreteValuationRing
      (Valued.v : Valuation K Γ₀).valuationSubring] :
    IsAdicComplete (IsLocalRing.maximalIdeal
      (Valued.v : Valuation K Γ₀).valuationSubring)
      (Valued.v : Valuation K Γ₀).valuationSubring := by
  have hπne : (π : K) ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    exact Subtype.ext hz
  have hπ0 : Valued.v (π : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hπne
  have hπ1 : Valued.v (π : K) < 1 := by
    have hm : π ∈ IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Γ₀).valuationSubring := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
      exact Ideal.mem_span_singleton_self π
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation K Γ₀))).mp hm
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact valuationSubring_isAdicComplete_of_pow_cofinal π hπ0
    (cofinal_of_rankOne π hπ1)

end
end NT0340BareAdic

namespace NT0340BareAdic
open scoped NNReal
noncomputable section

@[implicit_reducible] def canonical_rankOne {K : Type*} [Field K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O] :
    Valuation.RankOne O.valuation := by
  let w := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  haveI : w.IsRankOneDiscrete := inferInstance
  haveI : w.RankOne := Valuation.IsRankOneDiscrete.rankOne w (by norm_num : 1 < (2 : ℝ≥0))
  have heq : w.valuationSubring = O := by
    apply ValuationSubring.ext
    intro x
    change w x ≤ 1 ↔ x ∈ O
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
        (A := O) (K := K) hx
      exact hy ▸ y.2
    · intro hx
      exact (IsDiscreteValuationRing.maximalIdeal O).valuation_le_one (K := K) ⟨x, hx⟩
  let h : w.IsEquiv O.valuation :=
    (Valuation.isEquiv_iff_valuationSubring w O.valuation).mpr (by
      rw [heq]
      exact O.valuationSubring_valuation.symm)
  let e := h.symm.orderMonoidIso
  haveI : Valuation.RankLeOne O.valuation := {
    hom' := (Valuation.RankOne.hom w).comp e.toMonoidWithZeroHom
    strictMono' := (Valuation.RankOne.strictMono w).comp e.strictMono }
  exact Valuation.RankLeOne.rankOne_of_exists O.valuation
    (by
      obtain ⟨x, hx0, hx1⟩ := Valuation.IsNontrivial.exists_val_nontrivial (v := w)
      refine ⟨x, (Valuation.ne_zero_iff w).mp hx0, ?_⟩
      intro h1
      apply hx1
      exact (Valuation.IsEquiv.eq_one_iff_eq_one h).mpr h1)

theorem localField_valuationSubring_isAdicComplete
    {K : Type*} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O]
    (uK : Valued K O.ValueGroup)
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation)
    (hc : @CompleteSpace K uK.toUniformSpace) :
    IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
  letI : Valued K O.ValueGroup := uK
  letI : CompleteSpace K := hc
  haveI : Valuation.RankOne (Valued.v : Valuation K O.ValueGroup) := by
    rw [hv]
    exact canonical_rankOne O
  have hs : (Valued.v : Valuation K O.ValueGroup).valuationSubring = O := by
    rw [hv]
    exact O.valuationSubring_valuation
  haveI : IsDiscreteValuationRing
      (Valued.v : Valuation K O.ValueGroup).valuationSubring := by
    rw [hs]
    infer_instance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible
    (Valued.v : Valuation K O.ValueGroup).valuationSubring
  rw [← hs]
  exact bare_valuationSubring_isAdicComplete_of_rankOne π hπ


end
end NT0340BareAdic

end Inline_NT0340BareLocalFieldAdicCompleteInstantiation


/- Inlined proof component NT0340PowerSeriesAdicComplete. Original attribution retained. -/
section Inline_NT0340PowerSeriesAdicComplete
set_option autoImplicit true

namespace NT0340

private theorem mem_X_pow_iff {κ : Type*} [CommRing κ]
    (f : PowerSeries κ) (n : ℕ) :
    f ∈ (Ideal.span {(PowerSeries.X : PowerSeries κ)}) ^ n ↔
      ∀ m, m < n → PowerSeries.coeff m f = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact PowerSeries.X_pow_dvd_iff

theorem powerSeries_X_adicComplete (κ : Type*) [CommRing κ] :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries κ)})
      (PowerSeries κ) := by
  let I : Ideal (PowerSeries κ) := Ideal.span {PowerSeries.X}
  have hpre : IsPrecomplete I (PowerSeries κ) := by
    constructor
    intro f hf
    let a : ℕ → κ := fun m => PowerSeries.coeff m (f (m + 1))
    refine ⟨PowerSeries.mk a, ?_⟩
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    change f n - PowerSeries.mk a ∈ I ^ n
    rw [show I = Ideal.span {(PowerSeries.X : PowerSeries κ)} from rfl,
      mem_X_pow_iff]
    intro m hm
    have hmn : n ≤ max n (m + 1) := le_max_left _ _
    have hma : m + 1 ≤ max n (m + 1) := le_max_right _ _
    have h₁ := hf hmn
    have h₂ := hf hma
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h₁ h₂
    have hc₁ := (mem_X_pow_iff (f n - f (max n (m + 1))) n).mp h₁ m hm
    have hc₂ := (mem_X_pow_iff (f (m + 1) - f (max n (m + 1))) (m + 1)).mp h₂ m
      (Nat.lt_succ_self m)
    have heq := hc₁.trans hc₂.symm
    simp only [map_sub] at heq
    apply_fun (· + PowerSeries.coeff m (f (max n (m + 1)))) at heq
    simp only [sub_add_cancel] at heq
    simpa only [map_sub, PowerSeries.coeff_mk, sub_eq_zero, a] using heq
  have hhaus : IsHausdorff I (PowerSeries κ) := by
    constructor
    intro f hf
    apply PowerSeries.ext
    intro m
    have h := hf (m + 1)
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at h
    exact (mem_X_pow_iff f (m + 1)).mp h m (Nat.lt_succ_self m)
  exact { toIsPrecomplete := hpre, toIsHausdorff := hhaus }

theorem powerSeries_eval_surjective_of_residue
    {κ R : Type*} [CommRing κ] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (f : PowerSeries κ →+* R) (π : R)
    (hX : f PowerSeries.X = π) (hπ : Irreducible π)
    (hres : ∀ r : R, ∃ a : κ,
      IsLocalRing.residue R (f (PowerSeries.C a)) =
        IsLocalRing.residue R r) : Function.Surjective f := by
  let I : Ideal (PowerSeries κ) := Ideal.span {PowerSeries.X}
  letI : IsPrecomplete I (PowerSeries κ) :=
    (powerSeries_X_adicComplete κ).toIsPrecomplete
  have him : I.map f = IsLocalRing.maximalIdeal R := by
    rw [show I = Ideal.span {(PowerSeries.X : PowerSeries κ)} from rfl,
      Ideal.map_span, Set.image_singleton, hX]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ |>.symm
  letI : IsHausdorff (I.map f) R := him ▸
    (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal R) R)
  apply surjective_of_mk_map_comp_surjective (I := I) f
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := hres r
  refine ⟨PowerSeries.C a, ?_⟩
  rw [him]
  exact ha

theorem powerSeries_eval_surjective_of_section
    {κ R : Type*} [Field κ] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (s : κ →+* R) (hs : Function.Surjective
      ((IsLocalRing.residue R).comp s))
    (f : PowerSeries κ →+* R) (π : R)
    (hC : ∀ a, f (PowerSeries.C a) = s a)
    (hX : f PowerSeries.X = π) (hπ : Irreducible π) :
    Function.Surjective f := by
  apply powerSeries_eval_surjective_of_residue f π hX hπ
  intro r
  obtain ⟨a, ha⟩ := hs (IsLocalRing.residue R r)
  exact ⟨a, by simpa only [RingHom.comp_apply, hC] using ha⟩

end NT0340

end Inline_NT0340PowerSeriesAdicComplete


/- Inlined proof component NT0340LaurentSeriesEmbeddingFromCoefficientSection. Original attribution retained. -/
section Inline_NT0340LaurentSeriesEmbeddingFromCoefficientSection
set_option autoImplicit true

/- The universal series evaluation step for the equal characteristic case. -/
namespace NT0340

variable {κ R : Type*} [Field κ] [CommRing R]
  [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R]

noncomputable def seriesEvaluation (s : κ →+* R) (hs : Continuous s)
    (π : R) (hπ : IsTopologicallyNilpotent π) : PowerSeries κ →+* R :=
  PowerSeries.eval₂Hom hs hπ

theorem seriesEvaluation_C (s : κ →+* R) (hs : Continuous s)
    (π : R) (hπ : IsTopologicallyNilpotent π) (a : κ) :
    seriesEvaluation s hs π hπ (PowerSeries.C a) = s a := by
  simp [seriesEvaluation, PowerSeries.coe_eval₂Hom]

theorem seriesEvaluation_X (s : κ →+* R) (hs : Continuous s)
    (π : R) (hπ : IsTopologicallyNilpotent π) :
    seriesEvaluation s hs π hπ PowerSeries.X = π := by
  simp [seriesEvaluation, PowerSeries.coe_eval₂Hom]

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
theorem powerSeriesMap_injective [IsDomain R] (f : PowerSeries κ →+* R)
    (hf : f PowerSeries.X ≠ 0) : Function.Injective f := by
  classical
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply (RingHom.ker_eq_bot_iff_eq_zero f).mpr
  intro x hx
  by_contra hne
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne
    PowerSeries.X_irreducible
  have hmap : Associated (f x) ((f PowerSeries.X) ^ n) := by
    simpa only [map_pow] using hn.map f
  have hpow : (f PowerSeries.X) ^ n ≠ 0 := pow_ne_zero n hf
  obtain ⟨u, hu⟩ := hmap
  rw [hx, zero_mul] at hu
  exact hpow hu.symm

theorem seriesEvaluation_injective [IsDomain R]
    (s : κ →+* R) (hs : Continuous s)
    (π : R) (hπ : IsTopologicallyNilpotent π) (hπ0 : π ≠ 0) :
    Function.Injective (seriesEvaluation s hs π hπ) := by
  apply powerSeriesMap_injective
  simpa [seriesEvaluation_X] using hπ0

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
noncomputable def laurentEvaluation {K : Type*} [Field K]
    (f : PowerSeries κ →+* K) (hf : f PowerSeries.X ≠ 0) :
    LaurentSeries κ →+* K :=
  IsFractionRing.lift (powerSeriesMap_injective f hf)

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
theorem laurentEvaluation_powerSeries {K : Type*} [Field K]
    (f : PowerSeries κ →+* K) (hf : f PowerSeries.X ≠ 0)
    (g : PowerSeries κ) :
    laurentEvaluation f hf (algebraMap (PowerSeries κ) (LaurentSeries κ) g) = f g := by
  exact IsLocalization.lift_eq _ _

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
theorem laurentEvaluation_injective {K : Type*} [Field K]
    (f : PowerSeries κ →+* K) (hf : f PowerSeries.X ≠ 0) :
    Function.Injective (laurentEvaluation f hf) :=
  (laurentEvaluation f hf).injective

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
theorem laurentEvaluation_surjective_of_powerSeries_surjective
    [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (f : PowerSeries κ →+* R) (hfs : Function.Surjective f)
    (hfX : f PowerSeries.X ≠ 0) :
    Function.Surjective
      (laurentEvaluation ((algebraMap R K).comp f)
        (by
          intro h
          apply hfX
          apply IsFractionRing.injective R K
          simpa only [RingHom.comp_apply, map_zero] using h)) := by
  intro z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
  obtain ⟨u, rfl⟩ := hfs a
  obtain ⟨v, rfl⟩ := hfs b
  refine ⟨(algebraMap (PowerSeries κ) (LaurentSeries κ) u) /
    (algebraMap (PowerSeries κ) (LaurentSeries κ) v), ?_⟩
  rw [map_div₀, laurentEvaluation_powerSeries, laurentEvaluation_powerSeries]
  rfl

omit [UniformSpace κ] [IsUniformAddGroup κ] [IsTopologicalSemiring κ]
  [UniformSpace R] [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]
  [IsTopologicalRing R] [IsLinearTopology R R] in
noncomputable def laurentEquivOfPowerSeriesSurjective
    [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (f : PowerSeries κ →+* R) (hfs : Function.Surjective f)
    (hfX : f PowerSeries.X ≠ 0) : LaurentSeries κ ≃+* K :=
  let g : PowerSeries κ →+* K := (algebraMap R K).comp f
  let hgX : g PowerSeries.X ≠ 0 := by
    intro h
    apply hfX
    apply IsFractionRing.injective R K
    simpa only [g, RingHom.comp_apply, map_zero] using h
  RingEquiv.ofBijective (laurentEvaluation g hgX)
    ⟨laurentEvaluation_injective g hgX,
      laurentEvaluation_surjective_of_powerSeries_surjective f hfs hfX⟩

theorem seriesEvaluation_surjective_of_section
    [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (s : κ →+* R) (hs : Function.Surjective
      ((IsLocalRing.residue R).comp s)) (hsc : Continuous s)
    (π : R) (hπ : Irreducible π) (hπnil : IsTopologicallyNilpotent π) :
    Function.Surjective (seriesEvaluation s hsc π hπnil) := by
  apply powerSeries_eval_surjective_of_section s hs
    (seriesEvaluation s hsc π hπnil) π
  · exact seriesEvaluation_C s hsc π hπnil
  · exact seriesEvaluation_X s hsc π hπnil
  · exact hπ

noncomputable def laurentEquivOfSection
    [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (s : κ →+* R) (hs : Function.Surjective
      ((IsLocalRing.residue R).comp s)) (hsc : Continuous s)
    (π : R) (hπ : Irreducible π) (hπnil : IsTopologicallyNilpotent π) :
    LaurentSeries κ ≃+* K :=
  laurentEquivOfPowerSeriesSurjective
    (seriesEvaluation s hsc π hπnil)
    (seriesEvaluation_surjective_of_section s hs hsc π hπ hπnil)
    (by simpa only [seriesEvaluation_X] using hπ.ne_zero)


end NT0340

end Inline_NT0340LaurentSeriesEmbeddingFromCoefficientSection


/- Inlined proof component NT0340ActualLaurentInstantiation. Original attribution retained. -/
section Inline_NT0340ActualLaurentInstantiation
set_option autoImplicit true

namespace NT0340Actual

open NT0340 NT0340BareAdic

theorem linearTopology_of_adic {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R]
    (J : Ideal R) (h : IsAdic J) : IsLinearTopology R R := by
  rw [isLinearTopology_iff_hasBasis_open_ideal]
  rw [isAdic_iff] at h
  refine ⟨?_⟩
  intro s
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := h.2 s hs
    exact ⟨J ^ n, h.1 n, hn⟩
  · rintro ⟨I, hI, hIs⟩
    exact Filter.mem_of_superset (hI.mem_nhds I.zero_mem) hIs

open scoped Valued

noncomputable section

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Valuation.RankOne (Valued.v : Valuation K Γ₀)]

def valued_equalChar_laurent_equiv [CompleteSpace K]
    [IsDiscreteValuationRing (Valued.v : Valuation K Γ₀).valuationSubring]
    [Finite (IsLocalRing.ResidueField
      (Valued.v : Valuation K Γ₀).valuationSubring)]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    LaurentSeries (IsLocalRing.ResidueField
      (Valued.v : Valuation K Γ₀).valuationSubring) ≃+* K := by
  let O := (Valued.v : Valuation K Γ₀).valuationSubring
  letI : CharP O p := CharP.subring K p O.toSubring
  let π := (IsDiscreteValuationRing.exists_irreducible O).choose
  have hπ : Irreducible π :=
    (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  have hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
    exact NT0340BareAdic.bare_valuationSubring_isAdicComplete_of_rankOne π hπ
  letI : IsAdicComplete (IsLocalRing.maximalIdeal O) O := hcomplete
  let coeff := NT0340.exists_coefficient_section_and_uniformizer (R := O) p
  let s := coeff.choose
  let π' := coeff.choose_spec.choose
  have hs : ∀ a, IsLocalRing.residue O (s a) = a :=
    coeff.choose_spec.choose_spec.1
  have hπ' : Irreducible π' := coeff.choose_spec.choose_spec.2.1
  letI : UniformSpace (IsLocalRing.ResidueField O) := ⊥
  haveI : IsUniformAddGroup (IsLocalRing.ResidueField O) := inferInstance
  haveI : IsTopologicalSemiring (IsLocalRing.ResidueField O) := inferInstance
  have hsc : Continuous s := continuous_of_discreteTopology
  letI : IsTopologicalRing O :=
    Subring.instIsTopologicalRing O.toSubring
  have htop : IsAdic (IsLocalRing.maximalIdeal O) :=
    NT0340BareAdic.valuationSubring_uniformizer_isAdic π' hπ'
  haveI : IsLinearTopology O O := linearTopology_of_adic _ htop
  letI : IsUniformAddGroup O := O.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace O := (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact NT0340.laurentEquivOfSection s
    (by intro a; exact ⟨a, hs a⟩) hsc π' hπ'
    (NT0340BareAdic.valuationSubring_uniformizer_topologicallyNilpotent π' hπ')

def bare_equalChar_laurent_equiv
    (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)]
    (uK : Valued K O.ValueGroup)
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation)
    (hc : @CompleteSpace K uK.toUniformSpace)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    LaurentSeries (IsLocalRing.ResidueField O) ≃+* K := by
  letI : Valued K O.ValueGroup := uK
  letI : CompleteSpace K := hc
  haveI : Valuation.RankOne (Valued.v : Valuation K O.ValueGroup) := by
    rw [hv]
    exact NT0340BareAdic.canonical_rankOne O
  have hs : (Valued.v : Valuation K O.ValueGroup).valuationSubring = O := by
    rw [hv]
    exact O.valuationSubring_valuation
  haveI : IsDiscreteValuationRing
      (Valued.v : Valuation K O.ValueGroup).valuationSubring := by
    rw [hs]
    infer_instance
  haveI : Finite (IsLocalRing.ResidueField
      (Valued.v : Valuation K O.ValueGroup).valuationSubring) := by
    rw [hs]
    infer_instance
  let e := valued_equalChar_laurent_equiv (K := K) (Γ₀ := O.ValueGroup) p
  rw [hs] at e
  exact e

end


end NT0340Actual

end Inline_NT0340ActualLaurentInstantiation


/- Inlined proof component NT0340FiniteCoefficientBridge. Original attribution retained. -/
section Inline_NT0340FiniteCoefficientBridge
set_option autoImplicit true

set_option autoImplicit false

/-! The coordinatewise finite-generation argument below is adapted from
Naganori Yamaguchi's `FiniteCoefficientLaurent.lean` in the recovered
ntbench-classfield reference (assisted by OpenAI Codex). -/

namespace NT0340FiniteCoefficientBridge

open scoped LaurentSeries

noncomputable section

variable {F : Type*} {k : Type*} [Field F] [Field k] [Algebra F k]

/-- Extend a coefficient field embedding to Laurent series. -/
def coeffMap : F⸨X⸩ →+* k⸨X⸩ := by
  let φ : F →+* k := algebraMap F k
  exact
  { toFun := fun f => f.map φ
    map_zero' := HahnSeries.map_zero (Γ := ℤ) (R := F) (S := k) φ.toZeroHom
    map_one' := HahnSeries.map_one (Γ := ℤ) (R := F) (S := k) φ.toMonoidWithZeroHom
    map_add' := fun x y => HahnSeries.map_add (Γ := ℤ) (R := F) (S := k)
      φ.toAddMonoidHom
    map_mul' := fun x y => HahnSeries.map_mul (Γ := ℤ) (R := F) (S := k)
      φ.toNonUnitalRingHom }

@[simp] theorem coeffMap_coeff (f : F⸨X⸩) (n : ℤ) :
    (coeffMap f).coeff n = algebraMap F k (f.coeff n) := rfl

@[simp] theorem coeffMap_C (a : F) :
    coeffMap (HahnSeries.C (Γ := ℤ) a : F⸨X⸩) =
      (HahnSeries.C (Γ := ℤ) (algebraMap F k a) : k⸨X⸩) := by
  exact HahnSeries.map_C _ _

@[reducible] def coeffAlgebra : Algebra F⸨X⸩ k⸨X⸩ :=
  RingHom.toAlgebra (coeffMap (F := F) (k := k))

def coord {ι : Type*} (b : Module.Basis ι F k) (f : k⸨X⸩) (i : ι) : F⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun n : ℤ => b.repr (f.coeff n) i)
    (by
      refine ⟨f.order, ?_⟩
      intro n hn
      by_contra hlt
      have hzero : f.coeff n = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hlt)
      exact hn (by simp [hzero]))

@[simp] theorem coord_coeff {ι : Type*} (b : Module.Basis ι F k)
    (f : k⸨X⸩) (i : ι) (n : ℤ) :
    (coord b f i).coeff n = b.repr (f.coeff n) i := by
  exact congrFun (HahnSeries.coeff_ofSuppBddBelow
    (f := fun m : ℤ => b.repr (f.coeff m) i)) n

theorem finiteDimensional [FiniteDimensional F k] :
    letI : Algebra F⸨X⸩ k⸨X⸩ := coeffAlgebra (F := F) (k := k)
    FiniteDimensional F⸨X⸩ k⸨X⸩ := by
  classical
  letI : Algebra F⸨X⸩ k⸨X⸩ := coeffAlgebra (F := F) (k := k)
  let b : Module.Basis (Fin (Module.finrank F k)) F k := Module.finBasis F k
  let gens : Finset k⸨X⸩ := Finset.univ.image fun i : Fin (Module.finrank F k) =>
    (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)
  refine ⟨gens, ?_⟩
  rw [eq_top_iff]
  intro f _hf
  let c : Fin (Module.finrank F k) → F⸨X⸩ := fun i => coord b f i
  have hsum :
      (∑ i : Fin (Module.finrank F k),
          c i • (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)) = f := by
    ext n
    rw [HahnSeries.coeff_sum]
    calc
      (∑ i : Fin (Module.finrank F k),
          (c i • (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩) : k⸨X⸩).coeff n) =
        ∑ i : Fin (Module.finrank F k),
          algebraMap F k (b.repr (f.coeff n) i) * b i := by
          apply Finset.sum_congr rfl
          intro i _
          change
            ((HahnSeries.map (coord b f i) (algebraMap F k)) *
              (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)).coeff n = _
          rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            HahnSeries.map_coeff, coord_coeff]
          exact mul_comm _ _
      _ = f.coeff n := by
        simpa [Algebra.smul_def] using (b.sum_repr (f.coeff n))
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (c i) <|
      Submodule.subset_span (by
        change (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩) ∈ (gens : Set k⸨X⸩)
        simp [gens])


end

section PrimeField

variable (p : ℕ) (k : Type*) [Fact p.Prime] [Field k] [CharP k p]

/-- The finite residue field has finite dimension over its prime field. -/
theorem finiteDimensional_primeField [Finite k] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    FiniteDimensional (ZMod p) k := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  letI : Fintype k := Fintype.ofFinite k
  exact Module.finite_def.2 <| by
    simpa using
      (Submodule.fg_span (R := ZMod p) (M := k)
        (s := Set.univ) (Set.finite_univ : (Set.univ : Set k).Finite))

theorem finiteDimensional_primeLaurent [Finite k] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    letI : Algebra (ZMod p)⸨X⸩ k⸨X⸩ := coeffAlgebra
    FiniteDimensional (ZMod p)⸨X⸩ k⸨X⸩ := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  haveI : FiniteDimensional (ZMod p) k := finiteDimensional_primeField p k
  exact finiteDimensional (F := ZMod p) (k := k)

/-- Transport the prime Laurent algebra across a field equivalence. -/
theorem finiteDimensional_primeLaurent_equiv {K : Type*} [Field K] [Finite k]
    (e : k⸨X⸩ ≃+* K) :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    letI : Algebra (ZMod p)⸨X⸩ K :=
      RingHom.toAlgebra (e.toRingHom.comp
        (coeffMap (F := ZMod p) (k := k)))
    FiniteDimensional (ZMod p)⸨X⸩ K := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  letI : Algebra (ZMod p)⸨X⸩ k⸨X⸩ := coeffAlgebra
  haveI : FiniteDimensional (ZMod p)⸨X⸩ k⸨X⸩ :=
    finiteDimensional_primeLaurent p k
  letI : Algebra (ZMod p)⸨X⸩ K :=
    RingHom.toAlgebra (e.toRingHom.comp (coeffMap (F := ZMod p) (k := k)))
  exact Module.Finite.of_equiv_equiv
    (RingEquiv.refl (ZMod p)⸨X⸩) e
    (by ext x; rfl)


end PrimeField

end NT0340FiniteCoefficientBridge

end Inline_NT0340FiniteCoefficientBridge


/- Inlined proof component NT0340MixedScratch. Original attribution retained. -/
section Inline_NT0340MixedScratch
set_option autoImplicit true

namespace NT0340Mixed

open scoped Topology

theorem residue_characteristic_prime {K : Type*} [Field K]
    (O : ValuationSubring K) [Finite (IsLocalRing.ResidueField O)] :
    (ringChar (IsLocalRing.ResidueField O)).Prime :=
  CharP.prime_ringChar (IsLocalRing.ResidueField O)

variable {K : Type*} [Field K] [CharZero K] (O : ValuationSubring K)
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

private theorem natCast_isUnit_iff (n : ℕ) : IsUnit (n : O) ↔ ¬ p ∣ n := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  rw [← (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p n).not]
  simp

private theorem intCast_isUnit_iff (z : ℤ) :
    IsUnit (z : O) ↔ ¬ (p : ℤ) ∣ z := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  rw [← (CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField O) p z).not]
  simp

theorem rational_valuation_le_one_iff (q : ℚ) :
    O.valuation (q : K) ≤ 1 ↔ ¬ p ∣ q.den := by
  rw [O.valuation_le_one_iff]
  constructor
  · intro hq hpden
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hpnum
      have hpnum' : p ∣ q.num.natAbs := (Int.natCast_dvd).mp hpnum
      exact Nat.not_coprime_of_dvd_of_dvd (Nat.Prime.one_lt Fact.out)
        hpden hpnum' q.reduced.symm
    have hunum : IsUnit (q.num : O) :=
      (intCast_isUnit_iff O p q.num).mpr hnum
    have hden : ¬ IsUnit (q.den : O) :=
      fun h => ((natCast_isUnit_iff O p q.den).mp h) hpden
    have heq : (q.num : O) = ⟨(q : K), hq⟩ * (q.den : O) := by
      apply Subtype.ext
      change (q.num : K) = (q : K) * (q.den : K)
      have hr : (q : K) = (q.num : K) / (q.den : K) := by
        exact_mod_cast q.num_div_den.symm
      rw [hr, div_mul_cancel₀]
      exact_mod_cast q.den_ne_zero
    have hprod : IsUnit (⟨(q : K), hq⟩ * (q.den : O)) := heq ▸ hunum
    exact hden (IsUnit.mul_iff.mp hprod).2
  · intro hpden
    have hun : IsUnit (q.den : O) :=
      (natCast_isUnit_iff O p q.den).mpr hpden
    have hdenval : O.valuation ((q.den : ℕ) : K) = 1 :=
      by simpa using (O.valuation_eq_one_iff (q.den : O)).mp hun
    have hnumval : O.valuation ((q.num : ℤ) : K) ≤ 1 :=
      by simpa using O.valuation_le_one (q.num : O)
    rw [← O.valuation_le_one_iff]
    rw [← Rat.num_div_den q, Rat.cast_div]
    simpa only [Rat.cast_intCast, Rat.cast_natCast, map_div₀, hdenval, div_one] using hnumval

theorem rational_valuation_isEquiv :
    (O.valuation.comap (Rat.castHom K)).IsEquiv (Rat.padicValuation p) := by
  rw [Valuation.isEquiv_iff_val_le_one]
  intro q
  simpa only [Valuation.comap_apply, Rat.coe_castHom,
    Rat.padicValuation_le_one_iff] using rational_valuation_le_one_iff O p q

section Continuity

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Valuation.RankOne (Valued.v : Valuation K Γ₀)]

theorem cast_withVal_comap_uniformContinuous
    (hp : Valued.v (p : K) < 1) :
    UniformContinuous
      ((Rat.castHom K).comp
        (WithVal.equiv ((Valued.v : Valuation K Γ₀).comap (Rat.castHom K))).toRingHom) := by
  let vR := (Valued.v : Valuation K Γ₀).comap (Rat.castHom K)
  let f : WithVal vR →+* K :=
    (Rat.castHom K).comp (WithVal.equiv vR).toRingHom
  change UniformContinuous f
  refine uniformContinuous_of_continuousAt_zero f ?_
  change Filter.Tendsto f (𝓝 (0 : WithVal vR)) (𝓝 (f 0))
  simp only [map_zero]
  rw [(Valued.hasBasis_nhds_zero (WithVal vR) Γ₀).tendsto_iff
    (Valued.hasBasis_nhds_zero K Γ₀)]
  simp only [true_and, forall_const]
  intro γ
  let a : (Valued.v : Valuation K Γ₀).valuationSubring := p
  have ha : Valued.v (a : K) < 1 := hp
  obtain ⟨n, hn⟩ :=
    NT0340BareAdic.cofinal_of_rankOne a ha γ.1 γ.ne_zero
  have hpn : vR (p ^ n : ℚ) ≠ 0 := by
    change (Valued.v : Valuation K Γ₀) (((p ^ n : ℚ) : K)) ≠ 0
    apply (Valuation.ne_zero_iff (Valued.v : Valuation K Γ₀)).mpr
    exact_mod_cast (pow_ne_zero n (Nat.Prime.ne_zero Fact.out))
  let δ : (MonoidWithZeroHom.ValueGroup₀
      (Valued.v : Valuation (WithVal vR) Γ₀))ˣ :=
    Units.mk0 ((Valued.v : Valuation (WithVal vR) Γ₀).restrict (WithVal.toVal vR (p ^ n : ℚ)))
      (fun hz => hpn (by
        have hz' := (Valuation.restrict_eq_zero_iff
          (Valued.v : Valuation (WithVal vR) Γ₀)).mp hz
        simpa [WithVal.apply_ofVal] using hz'))
  refine ⟨δ, ?_⟩
  intro q hq
  change (Valued.v : Valuation K Γ₀).restrict (q.ofVal : K) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  apply lt_of_lt_of_le ?_ hn.le
  have hv : vR (q.ofVal) < vR (p ^ n : ℚ) := by
    have hq' : (Valued.v : Valuation (WithVal vR) Γ₀).restrict q <
        (Valued.v : Valuation (WithVal vR) Γ₀).restrict
          (WithVal.toVal vR (p ^ n : ℚ)) := by
      simpa only [Set.mem_setOf_eq, δ, Units.val_mk0] using hq
    simpa only [WithVal.apply_ofVal, WithVal.valuation_equiv_symm] using
      (Valuation.restrict_lt_iff
        (v := (Valued.v : Valuation (WithVal vR) Γ₀))).mp hq'
  simpa [vR, Valuation.comap_apply] using hv

end Continuity

section PadicEmbedding

variable [Valued K O.ValueGroup]
  [Valuation.RankOne (Valued.v : Valuation K O.ValueGroup)]
  [CompleteSpace K]

noncomputable def mixed_padicRingHom
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation) :
    Padic p →+* K := by
  have hpnon : ¬ IsUnit (p : O) := by
    intro hu
    exact ((natCast_isUnit_iff O p p).mp hu) dvd_rfl
  have hpmax : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    simpa only [IsLocalRing.mem_maximalIdeal] using hpnon
  have hp : Valued.v (p : K) < 1 := by
    rw [hv]
    exact (O.valuation_lt_one_iff (p : O)).mp hpmax
  let vR := (Valued.v : Valuation K O.ValueGroup).comap (Rat.castHom K)
  have heq : (Rat.padicValuation p).IsEquiv vR := by
    change (Rat.padicValuation p).IsEquiv
      ((Valued.v : Valuation K O.ValueGroup).comap (Rat.castHom K))
    rw [hv]
    exact (rational_valuation_isEquiv O p).symm
  let g : WithVal (Rat.padicValuation p) →+* K :=
    ((Rat.castHom K).comp (WithVal.equiv vR).toRingHom).comp
      (WithVal.congr (Rat.padicValuation p) vR (.refl ℚ)).toRingHom
  have hg : Continuous g := by
    have huc : UniformContinuous g :=
      (cast_withVal_comap_uniformContinuous (K := K) (Γ₀ := O.ValueGroup) p hp).comp
        heq.uniformEquiv.uniformContinuous
    exact huc.continuous
  exact (UniformSpace.Completion.extensionHom g hg).comp
    (Padic.withValRingEquiv (p := p)).symm.toRingHom

theorem mixed_padicRingHom_continuous
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation) :
    Continuous (mixed_padicRingHom O p hv) := by
  unfold mixed_padicRingHom
  exact UniformSpace.Completion.continuous_extension.comp
    (Padic.withValUniformEquiv (p := p)).symm.continuous

open scoped Valued in
theorem mixed_padic_finite
    [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)]
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation) :
    letI : Algebra (Padic p) K := (mixed_padicRingHom O p hv).toAlgebra
    Module.Finite (Padic p) K := by
  letI : Algebra (Padic p) K := (mixed_padicRingHom O p hv).toAlgebra
  haveI : ContinuousSMul (Padic p) K :=
    continuousSMul_of_algebraMap _ _ (by
      simpa [RingHom.algebraMap_toAlgebra] using
        mixed_padicRingHom_continuous O p hv)
  haveI : ProperSpace K := by
    have hO : Valued.integer K = O.toSubring := by
      change (Valued.v : Valuation K O.ValueGroup).integer = O.toSubring
      rw [hv]
      exact O.integer_valuation
    have hDVR : IsDiscreteValuationRing O := inferInstance
    have hFin : Finite (IsLocalRing.ResidueField O) := inferInstance
    have transferDVR (S T : Subring K) (h : S = T)
        [IsDiscreteValuationRing T] : IsDiscreteValuationRing S := by
      cases h
      infer_instance
    have transferFinite (S T : Subring K) (h : S = T)
        [IsLocalRing S] [IsLocalRing T]
        [Finite (IsLocalRing.ResidueField T)] :
        Finite (IsLocalRing.ResidueField S) := by
      cases h
      infer_instance
    haveI : IsDiscreteValuationRing O.toSubring := by
      change IsDiscreteValuationRing O
      exact hDVR
    haveI : Finite (IsLocalRing.ResidueField O.toSubring) := by
      change Finite (IsLocalRing.ResidueField O)
      exact hFin
    haveI : IsDiscreteValuationRing (Valued.integer K) := by
      exact transferDVR _ _ hO
    haveI : Finite (IsLocalRing.ResidueField (Valued.integer K)) := by
      exact transferFinite _ _ hO
    exact (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact FiniteDimensional.of_locallyCompactSpace (Padic p)

end PadicEmbedding

theorem bare_mixedChar_padic_finite {K : Type*} [Field K] [CharZero K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)]
    (uK : Valued K O.ValueGroup)
    (hv : (Valued.v : Valuation K O.ValueGroup) = O.valuation)
    (hc : @CompleteSpace K uK.toUniformSpace) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (Padic p) K),
      Module.Finite (Padic p) K := by
  letI : Valued K O.ValueGroup := uK
  letI : CompleteSpace K := hc
  let p := ringChar (IsLocalRing.ResidueField O)
  letI : Fact p.Prime := ⟨residue_characteristic_prime O⟩
  haveI : Valuation.RankOne (Valued.v : Valuation K O.ValueGroup) := by
    rw [hv]
    exact NT0340BareAdic.canonical_rankOne O
  letI : Algebra (Padic p) K := (mixed_padicRingHom O p hv).toAlgebra
  exact ⟨p, inferInstance, inferInstance, mixed_padic_finite O p hv⟩

end NT0340Mixed


end Inline_NT0340MixedScratch


section Inline_NT0340Reverse
set_option autoImplicit true

namespace NT0340Reverse

open scoped NormedField NNReal WithZero

theorem normedField_isLocalField
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] :
    ∃ (O : ValuationSubring K),
      IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) ∧
      ∃ (uK : Valued K O.ValueGroup),
        @Valued.v K _ O.ValueGroup _ uK = O.valuation ∧
        @CompleteSpace K uK.toUniformSpace := by
  let v : Valuation K ℝ≥0 := NormedField.valuation
  let O : ValuationSubring K := v.valuationSubring
  have hP : ProperSpace K := inferInstance
  have hLC : LocallyCompactSpace K := inferInstance
  have hR : Valuation.RankOne v := inferInstance
  let nK : NontriviallyNormedField K := inferInstance
  letI : Valued K ℝ≥0 := NormedField.toValued
  letI : NontriviallyNormedField K := nK
  letI : Valuation.RankOne (Valued.v : Valuation K ℝ≥0) := hR
  let nK' : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℝ≥0
  have hP' : @ProperSpace K nK'.toNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing.toPseudoMetricSpace := by
    letI : NontriviallyNormedField K := nK'
    letI : LocallyCompactSpace K := hLC
    exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hprops : CompleteSpace K ∧ IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) := by
    simpa only [O, v] using
      (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
        (K := K)).mp hP'
  letI : IsDiscreteValuationRing O := hprops.2.1
  letI : Finite (IsLocalRing.ResidueField O) := hprops.2.2
  refine ⟨O, inferInstance, inferInstance, Valued.mk' O.valuation, rfl, ?_⟩
  let w := O.valuation
  have heq : w.IsEquiv v := (Valuation.isEquiv_valuation_valuationSubring v).symm
  let e : WithVal w ≃ᵤ K := WithVal.uniformEquiv rfl heq
  have hw : CompleteSpace (WithVal w) := (UniformEquiv.completeSpace_iff e).2 hprops.1
  letI : Valued K O.ValueGroup := Valued.mk' w
  let e' : WithVal w ≃ᵤ K := WithVal.uniformEquiv rfl (Valuation.IsEquiv.refl (v := w))
  exact (UniformEquiv.completeSpace_iff e').1 hw

theorem finiteExtension_isLocalField
    (F K : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    [LocallyCompactSpace F] [IsUltrametricDist F]
    [Field K] [Algebra F K] [FiniteDimensional F K] :
    ∃ (O : ValuationSubring K),
      IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) ∧
      ∃ (uK : Valued K O.ValueGroup),
        @Valued.v K _ O.ValueGroup _ uK = O.valuation ∧
        @CompleteSpace K uK.toUniformSpace := by
  letI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  letI : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
  letI : NormedAlgebra F K := spectralNorm.normedAlgebra F K
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra F
  haveI : LocallyCompactSpace K :=
    LocallyCompactSpace.of_finiteDimensional_of_complete F K
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace F
  exact normedField_isLocalField K

theorem padic_finiteExtension_isLocalField
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (Padic p) K] [FiniteDimensional (Padic p) K] :
    ∃ (O : ValuationSubring K),
      IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) ∧
      ∃ (uK : Valued K O.ValueGroup),
        @Valued.v K _ O.ValueGroup _ uK = O.valuation ∧
        @CompleteSpace K uK.toUniformSpace := by
  haveI : LocallyCompactSpace (Padic p) := inferInstance
  exact finiteExtension_isLocalField (Padic p) K

/- Adapted from `Common/LocalField/LaurentSeries.lean`; included here so the
   eventual solution proof has no proof-support dependency. -/
private noncomputable def powerSeriesEquivLaurentIntegers
    (κ : Type*) [Field κ] :
    PowerSeries κ ≃+* (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
  RingEquiv.ofBijective
    ((HahnSeries.ofPowerSeries ℤ κ).codRestrict _ (fun f =>
      (LaurentSeries.val_le_one_iff_eq_coe κ _).2 ⟨f, rfl⟩))
    ⟨fun x y h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), by
      intro x
      obtain ⟨f, hf⟩ := (LaurentSeries.val_le_one_iff_eq_coe κ x).1 x.2
      exact ⟨f, Subtype.ext hf⟩⟩

private noncomputable instance laurentRankOne (κ : Type*) [Field κ] :
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).RankOne := by
  let x := Classical.choose (LaurentSeries.valuation_surjective κ (WithZero.exp (-1)))
  have hx := Classical.choose_spec (LaurentSeries.valuation_surjective κ (WithZero.exp (-1)))
  change (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰) x = WithZero.exp (-1) at hx
  haveI : (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).IsNontrivial :=
    ⟨x, by simp [hx], by simp [hx]⟩
  apply Nonempty.some
  apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
  exact MulArchimedean.comap
    (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰))).toMonoidHom
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

private theorem laurentLocallyCompact (κ : Type*) [Field κ] [Finite κ] :
    LocallyCompactSpace (LaurentSeries κ) := by
  letI : IsDiscreteValuationRing
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (powerSeriesEquivLaurentIntegers κ)
  letI : Finite (IsLocalRing.ResidueField
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer) :=
    Finite.of_equiv κ
      ((IsLocalRing.ResidueField.mapEquiv (powerSeriesEquivLaurentIntegers κ)).symm.trans
        (PowerSeries.residueFieldOfPowerSeries (k := κ))).symm.toEquiv
  haveI : CompleteSpace
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
    (Valued.isClosed_integer (LaurentSeries κ)).completeSpace_coe
  haveI : CompactSpace
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have hc : IsCompact (X := LaurentSeries κ)
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer := by
    simpa only [Set.image_univ, Subtype.range_coe_subtype] using
      (isCompact_univ.image (continuous_subtype_val : Continuous
        (Subtype.val : (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer →
          LaurentSeries κ)))
  exact hc.locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_integer (LaurentSeries κ)).mem_nhds
      (show (0 : LaurentSeries κ) ∈
        (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer from zero_mem _))

theorem laurent_finiteExtension_isLocalField
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (LaurentSeries (ZMod p)) K]
    [FiniteDimensional (LaurentSeries (ZMod p)) K] :
    ∃ (O : ValuationSubring K),
      IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) ∧
      ∃ (uK : Valued K O.ValueGroup),
        @Valued.v K _ O.ValueGroup _ uK = O.valuation ∧
        @CompleteSpace K uK.toUniformSpace := by
  have hcomplete : CompleteSpace (LaurentSeries (ZMod p)) := inferInstance
  letI : NontriviallyNormedField (LaurentSeries (ZMod p)) :=
    Valued.toNontriviallyNormedField (LaurentSeries (ZMod p)) ℤᵐ⁰
  letI : CompleteSpace (LaurentSeries (ZMod p)) := hcomplete
  haveI : LocallyCompactSpace (LaurentSeries (ZMod p)) :=
    laurentLocallyCompact (ZMod p)
  exact finiteExtension_isLocalField (LaurentSeries (ZMod p)) K

end NT0340Reverse

namespace Neukirch_ANT_II_5_2.II_5_2

def IsLocalField (K : Type*) [Field K] : Prop :=
  ∃ (𝒪 : ValuationSubring K),
    IsDiscreteValuationRing 𝒪 ∧
    Finite (IsLocalRing.ResidueField 𝒪) ∧
    ∃ (_uK : Valued K 𝒪.ValueGroup),
      Valued.v = 𝒪.valuation ∧ CompleteSpace K

theorem reverse (K : Type*) [Field K] :
    ((∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (Padic p) K),
          Module.Finite (Padic p) K) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (LaurentSeries (ZMod p)) K),
          Module.Finite (LaurentSeries (ZMod p)) K)) → IsLocalField K := by
  intro h
  rcases h with ⟨p, hp, ha, hf⟩ | ⟨p, hp, ha, hf⟩
  · letI : Fact p.Prime := hp
    letI : Algebra (Padic p) K := ha
    letI : Module.Finite (Padic p) K := hf
    exact NT0340Reverse.padic_finiteExtension_isLocalField p
  · letI : Fact p.Prime := hp
    letI : Algebra (LaurentSeries (ZMod p)) K := ha
    letI : Module.Finite (LaurentSeries (ZMod p)) K := hf
    exact NT0340Reverse.laurent_finiteExtension_isLocalField p


end Neukirch_ANT_II_5_2.II_5_2

end Inline_NT0340Reverse


section FullClassificationAssembly
set_option autoImplicit true

namespace Neukirch_ANT_II_5_2.II_5_2

theorem statement (K : Type*) [Field K] :
    IsLocalField K ↔
      (∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (Padic p) K),
          Module.Finite (Padic p) K) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (LaurentSeries (ZMod p)) K),
          Module.Finite (LaurentSeries (ZMod p)) K) := by
  constructor
  · rintro ⟨O, hDVR, hFinite, uK, hv, hc⟩
    letI : IsDiscreteValuationRing O := hDVR
    letI : Finite (IsLocalRing.ResidueField O) := hFinite
    by_cases hzero : ringChar K = 0
    · letI : CharZero K :=
        (CharP.ringChar_zero_iff_CharZero (R := K)).mp hzero
      exact Or.inl (NT0340Mixed.bare_mixedChar_padic_finite O uK hv hc)
    · let p := ringChar K
      letI : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero K hzero⟩
      letI : CharP K p := ringChar.charP K
      letI : Valued K O.ValueGroup := uK
      haveI : Valuation.RankOne (Valued.v : Valuation K O.ValueGroup) := by
        rw [hv]
        exact NT0340BareAdic.canonical_rankOne O
      have hpK : (p : K) = 0 := by
        simpa only [p] using (ringChar.Nat.cast_ringChar (R := K))
      have hpO : (p : O) = 0 := by
        apply Subtype.ext
        exact hpK
      have hpRes : (p : IsLocalRing.ResidueField O) = 0 := by
        calc
          (p : IsLocalRing.ResidueField O) =
              IsLocalRing.residue O (p : O) := by simp
          _ = 0 := by rw [hpO, map_zero]
      have hchar : ringChar (IsLocalRing.ResidueField O) = p :=
        (Nat.prime_dvd_prime_iff_eq
          (NT0340Mixed.residue_characteristic_prime O)
          (Fact.out : Nat.Prime p)).mp (ringChar.dvd hpRes)
      letI : CharP (IsLocalRing.ResidueField O) p := ringChar.of_eq hchar
      letI : Algebra (ZMod p) (IsLocalRing.ResidueField O) :=
        ZMod.algebra (IsLocalRing.ResidueField O) p
      let e := NT0340Actual.bare_equalChar_laurent_equiv O uK hv hc p
      exact Or.inr ⟨p, inferInstance,
        RingHom.toAlgebra (e.toRingHom.comp
          (NT0340FiniteCoefficientBridge.coeffMap
            (F := ZMod p) (k := IsLocalRing.ResidueField O))),
        NT0340FiniteCoefficientBridge.finiteDimensional_primeLaurent_equiv
          p (IsLocalRing.ResidueField O) e⟩
  · exact reverse K


end Neukirch_ANT_II_5_2.II_5_2

end FullClassificationAssembly


#print axioms NT0340Actual.bare_equalChar_laurent_equiv
#print axioms NT0340Mixed.bare_mixedChar_padic_finite
#print axioms Neukirch_ANT_II_5_2.II_5_2.reverse

#print axioms Neukirch_ANT_II_5_2.II_5_2.statement
