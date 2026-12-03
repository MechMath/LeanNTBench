/- @problem
id:          NT-0212
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_4.lean
status:      proved
targets:     ex_2_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/222
-/
/-
NT-0212 standalone reference proof.
Proof-only lemmas from NT0212 scratch files are inlined below.
The shifted cyclotomic Eisenstein lemmas are adapted from
NT0110QpCyclotomicArithmetic by prior LeanNTBench contributors.
The deep-unit analytic lemmas are adapted from Naganori Yamaguchi's
ClassFieldTheory reference (Apache 2.0), with subsequent Codex work.
-/
import Mathlib
import Common.Iwasawa.CyclotomicCohomology
import Common.Iwasawa.DiscreteDual

/- Adic-completeness proof adapted from Common/LocalField/PrincipalAdicComplete.lean. -/

/-! Construction support for Fontaine's actual theta map: the valuation integer
ring of a complete real-valued field is complete for every nonzero topologically
nilpotent principal ideal. Discreteness of the valuation is not required. -/
namespace LeanNTBench.LocalField
open Topology
open scoped NNReal
noncomputable section
variable {K : Type*} [Field K] [Valued K ℝ≥0]

private theorem mem_principal_pow_iff
    (a x : (Valued.v : Valuation K ℝ≥0).valuationSubring) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      Valued.v (x : K) ≤ Valued.v (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (Valued.v : Valuation K ℝ≥0)
      (Valued.v : Valuation K ℝ≥0).valuationSubring := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

/-- The subspace topology on the valuation integer ring is the `(a)`-adic topology. -/
theorem valuationSubring_isAdic
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdic (Ideal.span {a}) := by
  let val := (Valued.v : Valuation K ℝ≥0)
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
    obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero K ℝ≥0).mem_iff.mp ht
    have hγpos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (val : K →*₀ ℝ≥0)) γ.1 := by
      apply pos_iff_ne_zero.mpr
      exact (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff a x n).mp hx) hn

/-- This supplies the completeness instance required to construct Fontaine theta. -/
theorem valuationSubring_isAdicComplete [CompleteSpace K]
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdicComplete (Ideal.span {a})
      (Valued.v : Valuation K ℝ≥0).valuationSubring := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact (valuationSubring_isAdic a ha0 ha1).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩
end
end LeanNTBench.LocalField

-- Source: .workspace/tmp/NT0212SamePrimeRootsStandalone.lean

namespace NT0212CyclotomicArithmetic

open Polynomial

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- Every shifted prime-power cyclotomic polynomial remains Eisenstein after
mapping its integer coefficients into `ℤ_p`. -/
theorem shifted_cyclotomic_eisenstein_padic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℤ_[p])).IsEisensteinAt
        (Ideal.span {(p : ℤ_[p])}) := by
  let f : ℤ[X] := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)
  have hE : f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    exact cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
  have hmonic : f.Monic := by
    dsimp [f]
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hnotSq : (p : ℤ_[p]) ∉ (Ideal.span {(p : ℤ_[p])}) ^ 2 := by
    intro h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    have hpIrr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
    have hle : 2 ≤ 1 :=
      (pow_dvd_pow_iff hpIrr.ne_zero hpIrr.not_isUnit).mp
        (by simpa only [pow_one] using h)
    omega
  have hconst : f.coeff 0 = (p : ℤ) := by
    simp [f, coeff_zero_eq_eval_zero, eval_comp]
  apply (hmonic.map (Int.castRingHom ℤ_[p])).isEisensteinAt_of_mem_of_notMem
  · intro ht
    exact (PadicInt.irreducible_p (p := p)).not_isUnit
      (Ideal.span_singleton_eq_top.mp ht)
  · intro k hk
    rw [hmonic.natDegree_map] at hk
    have hm := hE.mem hk
    rw [Ideal.mem_span_singleton] at hm
    obtain ⟨d, hd⟩ := hm
    rw [coeff_map, hd, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · simpa [coeff_map, hconst] using hnotSq

/-- The shifted prime-power cyclotomic polynomial is irreducible over the
padic integers. -/
theorem shifted_cyclotomic_irreducible_padicInt
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℤ_[p]))) := by
  let f : ℤ_[p][X] := ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom ℤ_[p])
  have hmonic : f.Monic := by
    dsimp [f]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hprime : (Ideal.span {(p : ℤ_[p])}).IsPrime :=
    (Ideal.span_singleton_prime (PadicInt.irreducible_p.ne_zero)).2
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp PadicInt.irreducible_p)
  apply (shifted_cyclotomic_eisenstein_padic p n).irreducible hprime hmonic.isPrimitive
  have hbaseMonic : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).Monic := by
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  rw [hbaseMonic.natDegree_map]
  rw [natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  exact Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)

/-- Gauss' lemma transfers the shifted irreducibility to `ℚ_p`. -/
theorem shifted_cyclotomic_irreducible_padic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℚ_[p]))) := by
  let f : ℤ_[p][X] := ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom ℤ_[p])
  have hmonic : f.Monic := by
    dsimp [f]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hirr := (hmonic.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[p])).mp (shifted_cyclotomic_irreducible_padicInt p n)
  simpa [f, map_comp] using hirr


end NT0212CyclotomicArithmetic


noncomputable section
namespace NT0212SamePrimeRootsFinite
open Polynomial

theorem cyclotomic_irreducible_padic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ (n + 1)) ℚ_[p]) := by
  have hs := NT0212CyclotomicArithmetic.shifted_cyclotomic_irreducible_padic p n
  simp only [map_comp, map_cyclotomic_int] at hs
  have hm : map (Int.castRingHom ℚ_[p]) (X + 1 : ℤ[X]) =
      (X + 1 : ℚ_[p][X]) := by simp
  rw [hm, comp_eq_aeval] at hs
  let e : ℚ_[p][X] ≃+* ℚ_[p][X] := algEquivAevalXAddC (1 : ℚ_[p])
  change Irreducible (e (cyclotomic (p ^ (n + 1)) ℚ_[p])) at hs
  have h := Irreducible.map e.toMulEquiv.symm hs
  convert h using 1
  exact (e.toMulEquiv.symm_apply_apply _).symm

theorem primitive_p_power_degree_bound (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (n : ℕ) (x : K) (hx : IsPrimitiveRoot x (p ^ (n + 1))) :
    p ^ n * (p - 1) ≤ Module.finrank ℚ_[p] K := by
  have hm := hx.minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic_irreducible_padic p n)
  have hb := minpoly.natDegree_le (K := ℚ_[p]) x
  rw [← hm, natDegree_cyclotomic, Nat.totient_prime_pow
    (Fact.out : p.Prime) (Nat.succ_pos n)] at hb
  simpa [Nat.mul_comm] using hb


theorem p_power_root_uniform_bound (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (x : K) (hx : ∃ n : ℕ, x ^ (p ^ n) = 1) :
    x ^ (p ^ (Module.finrank ℚ_[p] K + 1)) = 1 := by
  obtain ⟨n, hn⟩ := hx
  have hdiv : orderOf x ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
  have hprim : IsPrimitiveRoot x (p ^ k) := by
    rw [← hk]
    exact IsPrimitiveRoot.orderOf x
  have hle : k ≤ Module.finrank ℚ_[p] K + 1 := by
    cases k with
    | zero => omega
    | succ k =>
      have hb := primitive_p_power_degree_bound p K k x hprim
      have hp := (Fact.out : p.Prime).two_le
      have hkbound : k < p ^ k := Nat.lt_pow_self (by omega : 1 < p)
      have hmul : p ^ k ≤ p ^ k * (p - 1) := by
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  have he : Module.finrank ℚ_[p] K + 1 =
      k + (Module.finrank ℚ_[p] K + 1 - k) := by omega
  rw [he, pow_add, pow_mul, hprim.pow_eq_one, one_pow]


theorem finite_p_power_roots_same_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Finite {x : K // ∃ n : ℕ, x ^ (p ^ n) = 1} := by
  let N := p ^ (Module.finrank ℚ_[p] K + 1)
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  have hfinite : Set.Finite {x : K | IsRoot (X ^ N - C 1) x} :=
    finite_setOf_isRoot (X_pow_sub_C_ne_zero hN (1 : K))
  have hsubset : {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1} ⊆
      {x : K | IsRoot (X ^ N - C 1) x} := by
    intro x hx
    have h := p_power_root_uniform_bound p K x hx
    simpa [IsRoot, N] using sub_eq_zero.mpr h
  exact (hfinite.subset hsubset).to_subtype

end NT0212SamePrimeRootsFinite

-- Source: .workspace/tmp/NT0212OtherPrimeRootsFinite.lean

noncomputable section
namespace NT0212PrimeToResidueTorsion
open scoped BigOperators

theorem pow_eq_one_of_residue_one (R : Type*) [CommRing R] [IsDomain R]
    [IsLocalRing R] (n : ℕ) (hn : IsUnit (n : R))
    (x : R) (hx : x ^ n = 1) (hres : IsLocalRing.residue R x = 1) : x = 1 := by
  let s : R := ∑ i ∈ Finset.range n, x ^ i
  have hs : IsLocalRing.residue R s = (n : IsLocalRing.ResidueField R) := by
    simp [s, map_sum, map_pow, hres]
  have hsunit : IsUnit s := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit s).mp
    rw [hs]
    have h := hn.map (IsLocalRing.residue R)
    simpa using h.ne_zero
  have hmul : (x - 1) * s = 0 := by
    dsimp [s]
    rw [mul_geom_sum, hx, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsunit.ne_zero)


theorem residue_injective_on_p_power_torsion (R : Type*) [CommRing R]
    [IsDomain R] [IsLocalRing R] (p : ℕ) (hp : IsUnit (p : R)) :
    Function.Injective (fun x : {u : Rˣ // ∃ n : ℕ, u ^ (p ^ n) = 1} =>
      IsLocalRing.residue R (x.1 : R)) := by
  intro x y hxy
  change IsLocalRing.residue R (x.1 : R) =
    IsLocalRing.residue R (y.1 : R) at hxy
  obtain ⟨m, hm⟩ := x.2
  obtain ⟨n, hn⟩ := y.2
  let z : Rˣ := x.1 * y.1⁻¹
  have hzpow : z ^ (p ^ (m + n)) = 1 := by
    have hxpow : x.1 ^ (p ^ (m + n)) = 1 := by
      rw [pow_add, pow_mul, hm, one_pow]
    have hypow : y.1 ^ (p ^ (m + n)) = 1 := by
      rw [Nat.add_comm m n, pow_add, pow_mul, hn, one_pow]
    simp [z, mul_pow, hxpow, hypow]
  have hzres : IsLocalRing.residue R (z : R) = 1 := by
    change IsLocalRing.residue R ((x.1 : R) * (↑(y.1⁻¹) : R)) = 1
    rw [map_mul, hxy, ← map_mul]
    simp
  have hz : (z : R) = 1 := pow_eq_one_of_residue_one R (p ^ (m + n))
    (by simpa only [Nat.cast_pow] using hp.pow (m + n)) _
    (by exact congrArg Units.val hzpow) hzres
  have hzu : z = 1 := Units.ext hz
  apply Subtype.ext
  exact mul_inv_eq_one.mp hzu

theorem finite_p_power_torsion_of_residue_finite (R : Type*) [CommRing R]
    [IsDomain R] [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)]
    (p : ℕ) (hp : IsUnit (p : R)) :
    Finite {u : Rˣ // ∃ n : ℕ, u ^ (p ^ n) = 1} :=
  Finite.of_injective _ (residue_injective_on_p_power_torsion R p hp)

end NT0212PrimeToResidueTorsion

namespace NT0212OtherPrimeRootsFinite
open scoped NormedField Valued NNReal

theorem finite_roots_other_prime {l p : ℕ} [Fact l.Prime] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (Padic l) K]
    [FiniteDimensional (Padic l) K] (hne : p ≠ l) :
    Finite {x : K // ∃ n : ℕ, x ^ (p ^ n) = 1} := by
  letI : Algebra.IsAlgebraic (Padic l) K := Algebra.IsAlgebraic.of_finite _ _
  letI : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField (Padic l) K
  letI : NormedAlgebra (Padic l) K := spectralNorm.normedAlgebra (Padic l) K
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra (Padic l)
  haveI : LocallyCompactSpace K :=
    LocallyCompactSpace.of_finiteDimensional_of_complete (Padic l) K
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace (Padic l)
  have hpCoprime : l.Coprime p := by
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : l.Prime)).mpr
      (fun h => hne ((Nat.dvd_prime (Fact.out : p.Prime)).mp h |>.resolve_left
        (Fact.out : l.Prime).ne_one).symm)
  have hpNorm : ‖(p : K)‖ = 1 := by
    rw [show (p : K) = algebraMap (Padic l) K (p : Padic l) by simp]
    exact (norm_algebraMap' K (p : Padic l)).trans
      (Padic.norm_natCast_eq_one_iff.mpr hpCoprime)
  let v : Valuation K ℝ≥0 := NormedField.valuation
  let O : ValuationSubring K := v.valuationSubring
  have hR : Valuation.RankOne v := inferInstance
  have hpUnit : IsUnit (p : O) := by
    apply (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mpr
    change v (p : K) = 1
    apply NNReal.coe_inj.mp
    simpa [v, NormedField.valuation_apply] using hpNorm
  let f : {x : K // ∃ n : ℕ, x ^ (p ^ n) = 1} →
      {u : Oˣ // ∃ n : ℕ, u ^ (p ^ n) = 1} := by
    intro x
    have hxval : v x.1 = 1 := by
      obtain ⟨n, hn⟩ := x.2
      have hn0 : p ^ n ≠ 0 := by
        have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
        exact pow_ne_zero _ hp
      have hvpow : v x.1 ^ (p ^ n) = 1 := by
        rw [← map_pow, hn, map_one]
      apply NNReal.coe_inj.mp
      have hvpow' : ((v x.1 : ℝ≥0) : ℝ) ^ (p ^ n) = 1 := by
        exact_mod_cast hvpow
      exact (pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _) hn0).mp hvpow'
    let y : O := ⟨x.1, (Valuation.mem_integer_iff v x.1).mpr
      hxval.le⟩
    have hy : IsUnit y := (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mpr
      (by exact hxval)
    let u : Oˣ := hy.unit
    refine ⟨u, ?_⟩
    obtain ⟨n, hn⟩ := x.2
    refine ⟨n, Units.ext ?_⟩
    apply Subtype.ext
    simpa [u, y] using hn
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h' := congrArg (fun z : {u : Oˣ // ∃ n : ℕ, u ^ (p ^ n) = 1} =>
      ((z.1 : O) : K)) h
    simpa [f] using h'
  let nK : NontriviallyNormedField K := inferInstance
  letI : Valued K ℝ≥0 := NormedField.toValued
  letI : NontriviallyNormedField K := nK
  letI : Valuation.RankOne (Valued.v : Valuation K ℝ≥0) := hR
  let nK' : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℝ≥0
  have hP' : @ProperSpace K nK'.toNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing.toPseudoMetricSpace := by
    letI : NontriviallyNormedField K := nK'
    letI : LocallyCompactSpace K := inferInstance
    exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hprops : CompleteSpace K ∧ IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) := by
    simpa only [O, v] using
      (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
        (K := K)).mp hP'
  letI : Finite (IsLocalRing.ResidueField O) := hprops.2.2
  letI : Finite {u : Oˣ // ∃ n : ℕ, u ^ (p ^ n) = 1} :=
    NT0212PrimeToResidueTorsion.finite_p_power_torsion_of_residue_finite O p hpUnit
  exact Finite.of_injective f hf

end NT0212OtherPrimeRootsFinite

-- Source: .workspace/tmp/NT0212BoundedKernel.lean

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open scoped Pointwise

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

private theorem fixed_cyclotomic_value_mem_base {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (u : CyclotomicH0 p K) :
    (u.val.toMul.val.val : AlgebraicClosure K) ∈
      Set.range (algebraMap K (AlgebraicClosure K)) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2
  intro σ
  have hσ := u.property σ
  have heq : cyclotomicAction p K σ u.val = u.val := hσ
  exact congrArg (fun v : CyclotomicTorsion p K =>
    (v.toMul.val.val : AlgebraicClosure K)) heq

private noncomputable def fixedCyclotomicToBase {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (u : CyclotomicH0 p K) : K :=
  Classical.choose (fixed_cyclotomic_value_mem_base K u)

private theorem fixedCyclotomicToBase_spec {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (u : CyclotomicH0 p K) :
    algebraMap K (AlgebraicClosure K) (fixedCyclotomicToBase K u) =
      u.val.toMul.val.val :=
  Classical.choose_spec (fixed_cyclotomic_value_mem_base K u)

private theorem fixedCyclotomicToBase_injective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] :
    Function.Injective (fixedCyclotomicToBase (p := p) K) := by
  intro u v h
  apply Subtype.ext
  change u.val.toMul = v.val.toMul
  apply Subtype.ext
  apply Units.ext
  exact (fixedCyclotomicToBase_spec K u).symm.trans
    ((congrArg (algebraMap K (AlgebraicClosure K)) h).trans
      (fixedCyclotomicToBase_spec K v))

private theorem fixedCyclotomicToBase_pPower {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (u : CyclotomicH0 p K) :
    ∃ n : ℕ, (fixedCyclotomicToBase K u) ^ (p ^ n) = 1 := by
  obtain ⟨n, hn⟩ := u.val.toMul.property
  refine ⟨n, ?_⟩
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_pow, map_one, fixedCyclotomicToBase_spec]
  have h := congrArg Units.val (pow_orderOf_eq_one u.val.toMul.val)
  simpa only [hn, Units.val_pow_eq_pow_val, Units.val_one] using h

private theorem finite_cyclotomicH0_of_finite_base_roots {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    [Finite {x : K // ∃ n : ℕ, x ^ (p ^ n) = 1}] :
    Finite (CyclotomicH0 p K) := by
  let F : CyclotomicH0 p K → {x : K // ∃ n : ℕ, x ^ (p ^ n) = 1} :=
    fun u => ⟨fixedCyclotomicToBase K u, fixedCyclotomicToBase_pPower K u⟩
  apply Finite.of_injective F
  intro u v h
  apply fixedCyclotomicToBase_injective K
  exact congrArg Subtype.val h

theorem finite_cyclotomicH0_actual {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (K : Type) [Field K] [Algebra ℚ_[l] K] [FiniteDimensional ℚ_[l] K] :
    Finite (CyclotomicH0 p K) := by
  letI : CharZero K := charZero_of_injective_algebraMap
    (algebraMap ℚ_[l] K).injective
  by_cases h : l = p
  · subst l
    letI := NT0212SamePrimeRootsFinite.finite_p_power_roots_same_prime p K
    exact finite_cyclotomicH0_of_finite_base_roots K
  · letI := NT0212OtherPrimeRootsFinite.finite_roots_other_prime
      (K := K) (Ne.symm h)
    exact finite_cyclotomicH0_of_finite_base_roots K

/-! A finite-level Kummer cocycle. The root is supplied explicitly: choosing one
is the algebraically closed-field step in the usual Kummer construction. -/

private noncomputable def kummerRatio
    (K : Type) [Field K] [CharZero K]
    (a : (AlgebraicClosure K)ˣ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (AlgebraicClosure K)ˣ :=
  Units.map σ.toMonoidHom a * a⁻¹

private theorem kummerRatio_mul
    (K : Type) [Field K] [CharZero K]
    (a : (AlgebraicClosure K)ˣ)
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    kummerRatio K a (σ * τ) =
      Units.map σ.toMonoidHom (kummerRatio K a τ) * kummerRatio K a σ := by
  have hmap : Units.map (σ * τ).toMonoidHom a =
      Units.map σ.toMonoidHom (Units.map τ.toMonoidHom a) := by
    apply Units.ext
    rfl
  simp only [kummerRatio, map_mul, map_inv, hmap]
  group

/-- The Kummer ratio of a chosen `p^n`-th root lies in the actual cyclotomic
coefficient group. -/
private theorem kummerRatio_mem_torsion {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ∃ m : ℕ, orderOf (kummerRatio K a σ) = p ^ m := by
  have hpow : (kummerRatio K a σ) ^ (p ^ n) = 1 := by
    apply Units.ext
    simp only [kummerRatio, mul_pow, inv_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_one]
    simp only [Units.coe_map]
    rw [← map_pow, ha]
    have hx : x ≠ 0 := by
      intro h
      have hzero : (a : AlgebraicClosure K) ^ (p ^ n) = 0 := by
        simp [h] at ha ⊢
      exact (Units.ne_zero a) (eq_zero_of_pow_eq_zero hzero)
    have hfixed : σ.toMonoidHom (algebraMap K (AlgebraicClosure K) x) =
        algebraMap K (AlgebraicClosure K) x := σ.commutes x
    rw [hfixed]
    have hpowa : ((a ^ (p ^ n) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
        algebraMap K (AlgebraicClosure K) x := by simpa using ha
    rw [Units.val_inv_eq_inv_val, hpowa]
    exact mul_inv_cancel₀ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).2 hx)
  exact exists_orderOf_eq_prime_pow_iff.mpr ⟨n, hpow⟩

/-- The finite-level cocycle takes values in the actual `p`-power roots of unity. -/
private noncomputable def kummerCocycleValue {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    CyclotomicTorsion p K :=
  Additive.ofMul ⟨kummerRatio K a σ, kummerRatio_mem_torsion K n x a ha σ⟩

private theorem kummerCocycleValue_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    kummerCocycleValue K n x a ha (σ * τ) =
      kummerCocycleValue K n x a ha σ +
        cyclotomicAction p K σ (kummerCocycleValue K n x a ha τ) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (kummerRatio_mul K a σ τ).trans (mul_comm _ _)

private theorem kummerCocycleValue_continuous {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    @Continuous _ _ _ ⊥ (kummerCocycleValue K n x a ha) := by
  letI : TopologicalSpace (CyclotomicTorsion p K) := ⊥
  letI : DiscreteTopology (CyclotomicTorsion p K) := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro y
  have hfix : IsOpen (MulAction.stabilizer
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : AlgebraicClosure K) :
      Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
    stabilizer_isOpen_of_isIntegral (K := K) (L := AlgebraicClosure K) a
  by_cases hy : ∃ σ, kummerCocycleValue K n x a ha σ = y
  · obtain ⟨σ, hσ⟩ := hy
    have hfiber : (kummerCocycleValue K n x a ha) ⁻¹' {y} =
        ({σ} : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) *
          (MulAction.stabilizer
          (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : AlgebraicClosure K) :
          Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hτ
        refine ⟨σ, rfl, σ⁻¹ * τ, ?_, by group⟩
        change (σ⁻¹ * τ) (a : AlgebraicClosure K) = (a : AlgebraicClosure K)
        have hr : kummerRatio K a τ = kummerRatio K a σ := by
          have h := congrArg (fun v : CyclotomicTorsion p K => v.toMul)
            (hτ.trans hσ.symm)
          exact congrArg Subtype.val h
        have hv := congrArg Units.val hr
        simp only [kummerRatio, Units.val_mul, Units.coe_map,
          Units.val_inv_eq_inv_val] at hv
        have heq : τ (a : AlgebraicClosure K) = σ (a : AlgebraicClosure K) := by
          exact mul_right_cancel₀ (inv_ne_zero (Units.ne_zero a)) hv
        change σ⁻¹ (τ (a : AlgebraicClosure K)) = (a : AlgebraicClosure K)
        rw [heq]
        exact σ.symm_apply_apply _
      · rintro ⟨u, hu, v, hv, hτ⟩
        subst u
        subst τ
        change v (a : AlgebraicClosure K) = (a : AlgebraicClosure K) at hv
        have hval : kummerCocycleValue K n x a ha (σ * v) =
            kummerCocycleValue K n x a ha σ := by
          apply Additive.toMul.injective
          apply Subtype.ext
          apply Units.ext
          simp [kummerCocycleValue, kummerRatio, AlgEquiv.mul_apply, hv]
        exact hval.trans hσ
    rw [hfiber]
    exact hfix.mul_left
  · have hempty : (kummerCocycleValue K n x a ha) ⁻¹' {y} = ∅ := by
      ext τ
      simp [not_exists.mp hy τ]
    rw [hempty]
    exact isOpen_empty

/-- The actual continuous finite-level Kummer cocycle attached to a chosen root. -/
noncomputable def finiteKummerCocycle {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    continuousOneCocycles (cyclotomicAction p K) :=
  ⟨fun σ => kummerCocycleValue K n x a ha σ,
    kummerCocycleValue_continuous K n x a ha,
    kummerCocycleValue_mul K n x a ha⟩

/-- The cocycle of a chosen root vanishes exactly when that root is in the
base field. -/
theorem finiteKummerCocycle_eq_zero_iff_root_mem_base {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    finiteKummerCocycle K n x a ha = 0 ↔
      (a : AlgebraicClosure K) ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h σ
    have hc : kummerCocycleValue K n x a ha σ = 0 := by
      have h' := congrArg (fun f : continuousOneCocycles (cyclotomicAction p K) =>
        (f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K) σ) h
      simpa only [finiteKummerCocycle, ZeroMemClass.coe_zero, Pi.zero_apply] using h'
    have hr : kummerRatio K a σ = 1 := by
      have h' := congrArg (fun v : CyclotomicTorsion p K => v.toMul.val) hc
      simpa [kummerCocycleValue] using h'
    have hv := congrArg Units.val hr
    simp only [kummerRatio, Units.val_mul, Units.coe_map,
      Units.val_inv_eq_inv_val, Units.val_one] at hv
    change σ (a : AlgebraicClosure K) * (a : AlgebraicClosure K)⁻¹ = 1 at hv
    exact (div_eq_one_iff_eq (Units.ne_zero a)).mp (by simpa [div_eq_mul_inv] using hv)
  · intro h
    apply Subtype.ext
    funext σ
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have hσ := h σ
    simp [finiteKummerCocycle, kummerCocycleValue, kummerRatio, hσ]

/-- The ratio of two roots of the same element is a `p`-power root of unity. -/
private noncomputable def rootRatio {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    CyclotomicTorsion p K :=
  Additive.ofMul ⟨b * a⁻¹, by
    apply exists_orderOf_eq_prime_pow_iff.mpr
    refine ⟨n, ?_⟩
    apply Units.ext
    simp only [mul_pow, inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, Units.val_one]
    rw [ha, hb]
    have hx : algebraMap K (AlgebraicClosure K) x ≠ 0 := by
      rw [← ha]
      exact pow_ne_zero _ (Units.ne_zero a)
    exact mul_inv_cancel₀ hx⟩

/-- Changing the chosen Kummer root changes the cocycle by a coboundary. -/
theorem finiteKummerCocycle_root_choice {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    (finiteKummerCocycle K n x b hb :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K) -
      (finiteKummerCocycle K n x a ha :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K) =
      oneCoboundary (cyclotomicAction p K) (rootRatio K n x a b ha hb) := by
  funext σ
  change kummerCocycleValue K n x b hb σ - kummerCocycleValue K n x a ha σ =
    cyclotomicAction p K σ (rootRatio K n x a b ha hb) - rootRatio K n x a b ha hb
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [kummerCocycleValue, kummerRatio, rootRatio, cyclotomicAction]
  group

/-- The finite-level Kummer class is independent of the selected root. -/
theorem finiteKummerClass_root_choice {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) : CyclotomicH1 p K) =
      QuotientAddGroup.mk (finiteKummerCocycle K n x b hb) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change finiteKummerCocycle K n x a ha - finiteKummerCocycle K n x b hb ∈
    (oneCoboundary (cyclotomicAction p K)).range.addSubgroupOf
      (continuousOneCocycles (cyclotomicAction p K))
  refine ⟨rootRatio K n x b a hb ha, ?_⟩
  exact (finiteKummerCocycle_root_choice K n x b a hb ha).symm

/-- A Kummer class vanishes when its defining element already has a
`p^n`-th root in the base field. -/
theorem finiteKummerClass_eq_zero_of_base_root {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (b : Kˣ) (hb : (b : K) ^ (p ^ n) = x) :
    (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) : CyclotomicH1 p K) = 0 := by
  let b' : (AlgebraicClosure K)ˣ := Units.map (algebraMap K (AlgebraicClosure K)) b
  have hb' : (b' : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x := by
    change (algebraMap K (AlgebraicClosure K) (b : K)) ^ (p ^ n) = _
    rw [← map_pow, hb]
  rw [finiteKummerClass_root_choice K n x a b' ha hb']
  have hc : finiteKummerCocycle K n x b' hb' = 0 := by
    apply Subtype.ext
    funext σ
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [finiteKummerCocycle, kummerCocycleValue, kummerRatio, b', σ.commutes]
  rw [hc]
  rfl

/-- The product of chosen `p^n`-th roots is a root of the product. -/
private theorem finiteKummer_product_root {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x y : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) y) :
    ((a * b : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) (x * y) := by
  simpa only [Units.val_mul, mul_pow, map_mul, ha, hb]

/-- Multiplying roots adds their actual Kummer cocycles. -/
theorem finiteKummerCocycle_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x y : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) y) :
    finiteKummerCocycle K n (x * y) (a * b)
        (finiteKummer_product_root K n x y a b ha hb) =
      finiteKummerCocycle K n x a ha + finiteKummerCocycle K n y b hb := by
  apply Subtype.ext
  funext σ
  apply Additive.toMul.injective
  apply Subtype.ext
  change kummerRatio K (a * b) σ = kummerRatio K a σ * kummerRatio K b σ
  simp only [kummerRatio, map_mul, mul_inv_rev]
  ac_rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- Multiplication of base elements adds their actual finite-level Kummer classes. -/
theorem finiteKummerClass_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x y : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) y) :
    (QuotientAddGroup.mk (finiteKummerCocycle K n (x * y) (a * b)
        (finiteKummer_product_root K n x y a b ha hb)) : CyclotomicH1 p K) =
      (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) : CyclotomicH1 p K) +
      (QuotientAddGroup.mk (finiteKummerCocycle K n y b hb) : CyclotomicH1 p K) := by
  rw [finiteKummerCocycle_mul]
  exact map_add (QuotientAddGroup.mk' _)
    (finiteKummerCocycle K n x a ha) (finiteKummerCocycle K n y b hb)


private theorem boundedKummerCoboundary_kernel {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (u : CyclotomicTorsion p K)
    (huPow : u.toMul.val ^ (p ^ n) = 1)
    (hu : ∀ σ, kummerCocycleValue K n x a ha σ =
      cyclotomicAction p K σ u - u) :
    ∃ b : Kˣ, (b : K) ^ (p ^ n) = x := by
  let c : (AlgebraicClosure K)ˣ := a * u.toMul.val⁻¹
  have hcfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ (c : AlgebraicClosure K) = c := by
    intro σ
    have h := congrArg (fun z : CyclotomicTorsion p K => z.toMul.val.val) (hu σ)
    have h' : σ (a : AlgebraicClosure K) * (a : AlgebraicClosure K)⁻¹ =
      σ (u.toMul.val : AlgebraicClosure K) * (u.toMul.val : AlgebraicClosure K)⁻¹ := by
      simpa [kummerCocycleValue, kummerRatio, cyclotomicAction, sub_eq_add_neg]
        using h
    change σ ((a * u.toMul.val⁻¹ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
      ((a * u.toMul.val⁻¹ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    have ha0 : (a : AlgebraicClosure K) ≠ 0 := Units.ne_zero a
    have hu0 : (u.toMul.val : AlgebraicClosure K) ≠ 0 := Units.ne_zero u.toMul.val
    have hσu0 : σ (u.toMul.val : AlgebraicClosure K) ≠ 0 :=
      by simpa using σ.injective.ne hu0
    have hσa0 : σ (a : AlgebraicClosure K) ≠ 0 :=
      by simpa using σ.injective.ne ha0
    field_simp [ha0, hu0, hσa0, hσu0] at h'
    field_simp [hu0, hσu0]
    simpa [mul_comm] using h'
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (c : AlgebraicClosure K)).2 hcfix
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact Units.ne_zero c hb.symm
  refine ⟨Units.mk0 b hb0, ?_⟩
  apply (algebraMap K (AlgebraicClosure K)).injective
  change (algebraMap K (AlgebraicClosure K)) (b ^ (p ^ n)) = _
  rw [map_pow, hb]
  change (c : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x
  have huPow' := congrArg Units.val huPow
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at huPow'
  simp [c, mul_pow, ha, huPow']

/-- The actual `p^n`-torsion subgroup of cyclotomic coefficients. -/
noncomputable def finiteCyclotomicTorsion {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (n : ℕ) : AddSubgroup (CyclotomicTorsion p K) where
  carrier := {u | (p ^ n) • u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change (p ^ n) • (u + v) = 0
    change (p ^ n) • u = 0 at hu
    change (p ^ n) • v = 0 at hv
    simp [smul_add, hu, hv]
  neg_mem' := by
    intro u hu
    change (p ^ n) • (-u) = 0
    change (p ^ n) • u = 0 at hu
    simp [smul_neg, hu]

private theorem finiteCyclotomicTorsion_pow_iff {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (n : ℕ) (u : CyclotomicTorsion p K) :
    u ∈ finiteCyclotomicTorsion K n ↔ u.toMul.val ^ (p ^ n) = 1 := by
  change (p ^ n) • u = 0 ↔ _
  constructor
  · intro h
    have h' := congrArg (fun v : CyclotomicTorsion p K => v.toMul.val) h
    simpa using h'
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    change u.toMul.val ^ (p ^ n) = 1
    exact h

/-- Galois action restricted to finite roots of unity. -/
noncomputable def finiteCyclotomicAction {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (n : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    finiteCyclotomicTorsion (p := p) K n →+ finiteCyclotomicTorsion (p := p) K n where
  toFun u := ⟨cyclotomicAction p K σ u.val, by
    change (p ^ n) • cyclotomicAction p K σ u.val = 0
    rw [← map_nsmul, u.property]
    exact map_zero _⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' := by intro u v; apply Subtype.ext; exact map_add _ _ _

/-- Continuous degree-one cohomology with actual finite roots of unity. -/
abbrev FiniteCyclotomicH1 {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (n : ℕ) :=
  ContinuousH1 (finiteCyclotomicAction (p := p) K n)

private theorem kummerRatio_pow_level {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (kummerRatio K a σ) ^ (p ^ n) = 1 := by
  apply Units.ext
  simp only [kummerRatio, mul_pow, inv_pow, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_one]
  simp only [Units.coe_map]
  rw [← map_pow, ha]
  have hfixed : σ.toMonoidHom (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) x := σ.commutes x
  rw [hfixed]
  have hx : algebraMap K (AlgebraicClosure K) x ≠ 0 := by
    rw [← ha]
    exact pow_ne_zero _ (Units.ne_zero a)
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ha]
  exact mul_inv_cancel₀ hx

/-- The Kummer cocycle with its actual finite coefficient group. -/
noncomputable def finiteLevelKummerCocycle {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    continuousOneCocycles (finiteCyclotomicAction (p := p) K n) := by
  let f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
      finiteCyclotomicTorsion (p := p) K n := fun σ =>
    ⟨kummerCocycleValue K n x a ha σ,
      (finiteCyclotomicTorsion_pow_iff K n _).2 (kummerRatio_pow_level K n x a ha σ)⟩
  refine ⟨f, ?_, ?_⟩
  · letI : TopologicalSpace (CyclotomicTorsion p K) := ⊥
    letI : DiscreteTopology (CyclotomicTorsion p K) := ⟨rfl⟩
    letI : TopologicalSpace (finiteCyclotomicTorsion (p := p) K n) := ⊥
    letI : DiscreteTopology (finiteCyclotomicTorsion (p := p) K n) := ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro y
    have heq : f ⁻¹' {y} =
        (kummerCocycleValue K n x a ha) ⁻¹' {y.val} := by
      ext σ
      simp [f, Subtype.ext_iff]
    rw [heq]
    have hc := kummerCocycleValue_continuous K n x a ha
    exact (continuous_def.mp hc) {y.val} (isOpen_discrete _)
  · intro σ τ
    apply Subtype.ext
    exact kummerCocycleValue_mul K n x a ha σ τ

/-- A zero class in finite coefficient cohomology has a base-field root. -/
theorem finiteLevelKummerClass_zero_implies_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hz : (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
      FiniteCyclotomicH1 K n) = 0) :
    ∃ b : Kˣ, (b : K) ^ (p ^ n) = x := by
  have hmem : finiteLevelKummerCocycle K n x a ha ∈
      (oneCoboundary (finiteCyclotomicAction (p := p) K n)).range.addSubgroupOf
        (continuousOneCocycles (finiteCyclotomicAction (p := p) K n)) := by
    have h := QuotientAddGroup.eq_iff_sub_mem.mp hz
    simpa using h
  obtain ⟨u, hu⟩ := hmem
  apply boundedKummerCoboundary_kernel K n x a ha u.val
  · exact (finiteCyclotomicTorsion_pow_iff K n u.val).1 u.property
  · intro σ
    have h := congrArg (fun f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        finiteCyclotomicTorsion (p := p) K n => (f σ).val) hu
    simpa [finiteLevelKummerCocycle, finiteCyclotomicAction, oneCoboundary]
      using h.symm

private theorem rootRatio_pow_level {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    (rootRatio K n x a b ha hb).toMul.val ^ (p ^ n) = 1 := by
  change (b * a⁻¹) ^ (p ^ n) = 1
  have hab : b ^ (p ^ n) = a ^ (p ^ n) :=
    Units.ext (hb.trans ha.symm)
  simp [mul_pow, hab]

/-- A base-field root gives a zero class in finite coefficient cohomology. -/
theorem finiteLevelKummerClass_zero_of_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (b : Kˣ) (hb : (b : K) ^ (p ^ n) = x) :
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
      FiniteCyclotomicH1 K n) = 0 := by
  let b' : (AlgebraicClosure K)ˣ := Units.map (algebraMap K (AlgebraicClosure K)) b
  have hb' : (b' : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x := by
    change (algebraMap K (AlgebraicClosure K) (b : K)) ^ (p ^ n) = _
    rw [← map_pow, hb]
  let u : finiteCyclotomicTorsion (p := p) K n :=
    ⟨rootRatio K n x b' a hb' ha,
      (finiteCyclotomicTorsion_pow_iff K n _).2
        (rootRatio_pow_level K n x b' a hb' ha)⟩
  have hbase : finiteKummerCocycle K n x b' hb' = 0 := by
    apply Subtype.ext
    funext σ
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [finiteKummerCocycle, kummerCocycleValue, kummerRatio, b', σ.commutes]
  have hcob : (finiteLevelKummerCocycle K n x a ha :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        finiteCyclotomicTorsion (p := p) K n) =
      oneCoboundary (finiteCyclotomicAction (p := p) K n) u := by
    funext σ
    apply Subtype.ext
    have h := congrArg (fun f :
        (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K =>
        f σ) (finiteKummerCocycle_root_choice K n x b' a hb' ha)
    have hz := congrArg (fun f : continuousOneCocycles (cyclotomicAction p K) =>
        (f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K) σ)
        hbase
    simpa [finiteLevelKummerCocycle, finiteCyclotomicAction,
      oneCoboundary] using (by simpa [hz] using h :
        kummerCocycleValue K n x a ha σ =
          cyclotomicAction p K σ u.val - u.val)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [sub_zero]
  change finiteLevelKummerCocycle K n x a ha ∈
    (oneCoboundary (finiteCyclotomicAction (p := p) K n)).range.addSubgroupOf
      (continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
  exact ⟨u, hcob.symm⟩

/-- The finite Kummer cocycle has exactly the expected power kernel. -/
theorem finiteLevelKummerClass_zero_iff_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
      FiniteCyclotomicH1 K n) = 0 ↔
      ∃ b : Kˣ, (b : K) ^ (p ^ n) = x := by
  constructor
  · exact finiteLevelKummerClass_zero_implies_power K n x a ha
  · rintro ⟨b, hb⟩
    exact finiteLevelKummerClass_zero_of_power K n x a ha b hb

/-- The finite coefficient class does not depend on the chosen root. -/
theorem finiteLevelKummerClass_root_choice {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) = algebraMap K (AlgebraicClosure K) x) :
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
      FiniteCyclotomicH1 K n) =
      QuotientAddGroup.mk (finiteLevelKummerCocycle K n x b hb) := by
  let u : finiteCyclotomicTorsion (p := p) K n :=
    ⟨rootRatio K n x b a hb ha,
      (finiteCyclotomicTorsion_pow_iff K n _).2
        (rootRatio_pow_level K n x b a hb ha)⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change finiteLevelKummerCocycle K n x a ha -
    finiteLevelKummerCocycle K n x b hb ∈
    (oneCoboundary (finiteCyclotomicAction (p := p) K n)).range.addSubgroupOf
      (continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
  refine ⟨u, ?_⟩
  funext σ
  apply Subtype.ext
  have h := congrArg (fun f :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → CyclotomicTorsion p K =>
      f σ) (finiteKummerCocycle_root_choice K n x b a hb ha)
  simpa [finiteLevelKummerCocycle, finiteCyclotomicAction, oneCoboundary]
    using h.symm


/-- A continuous cocycle vanishes on the subgroup fixing some finite normal
intermediate field. This is the finite-factorization input for Hilbert 90. -/
theorem finiteLevelCocycle_vanishes_on_finite_galois {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n)) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ Normal K E ∧
        ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
          σ ∈ E.fixingSubgroup → (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0 := by
  letI : TopologicalSpace (finiteCyclotomicTorsion (p := p) K n) := ⊥
  letI : DiscreteTopology (finiteCyclotomicTorsion (p := p) K n) := ⟨rfl⟩
  have hf : Continuous (f :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
      finiteCyclotomicTorsion (p := p) K n) := f.property.1
  have hzero : (f : _ → finiteCyclotomicTorsion (p := p) K n)
      (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 0 := by
    have h := f.property.2 1 1
    simpa using h
  have hopen : IsOpen ((f :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
      finiteCyclotomicTorsion (p := p) K n) ⁻¹' {0}) :=
    hf.isOpen_preimage _ (isOpen_discrete _)
  have hnhds : ((f :
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
      finiteCyclotomicTorsion (p := p) K n) ⁻¹' {0}) ∈
        nhds (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    hopen.mem_nhds hzero
  obtain ⟨E, hfinite, hnormal, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) _).mp hnhds
  exact ⟨E, hfinite, hnormal, fun σ hσ => hsub hσ⟩

/-- After factoring a finite-level cocycle through a normal intermediate
field, each of its values is fixed by that field's absolute Galois subgroup. -/
theorem finiteLevelCocycle_value_fixed {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hσ : σ ∈ E.fixingSubgroup)
    (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    finiteCyclotomicAction K n σ
      ((f : _ → finiteCyclotomicTorsion (p := p) K n) τ) =
        (f : _ → finiteCyclotomicTorsion (p := p) K n) τ := by
  have hn : (τ⁻¹ * σ * τ) ∈ E.fixingSubgroup := by
    have hnormal : E.fixingSubgroup.Normal := by
      rw [← E.restrictNormalHom_ker]
      infer_instance
    exact hnormal.conj_mem σ hσ τ⁻¹
  have hleft := f.property.2 σ τ
  have hright := f.property.2 τ (τ⁻¹ * σ * τ)
  have hmul : σ * τ = τ * (τ⁻¹ * σ * τ) := by group
  rw [hmul] at hleft
  rw [hf σ hσ, zero_add] at hleft
  rw [hf _ hn, map_zero, add_zero] at hright
  exact hleft.symm.trans hright

/-- All finite-level cocycle values are units of the finite field through
which the cocycle factors. -/
theorem finiteLevelCocycle_value_mem_field {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (((f : _ → finiteCyclotomicTorsion (p := p) K n) τ).val.toMul.val.val :
      AlgebraicClosure K) ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have h := finiteLevelCocycle_value_fixed K n f E hf σ hσ τ
  exact congrArg (fun v : finiteCyclotomicTorsion (p := p) K n =>
    (v.val.toMul.val.val : AlgebraicClosure K)) h


/-- The cocycle depends only on restriction to the finite normal field. -/
private theorem finiteLevelCocycle_eq_of_restrict {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (h : AlgEquiv.restrictNormalHom E σ =
      AlgEquiv.restrictNormalHom E τ) :
    (f : _ → finiteCyclotomicTorsion (p := p) K n) σ =
      (f : _ → finiteCyclotomicTorsion (p := p) K n) τ := by
  have hker : σ⁻¹ * τ ∈ E.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker E]
    change AlgEquiv.restrictNormalHom E (σ⁻¹ * τ) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hc := f.property.2 σ (σ⁻¹ * τ)
  rw [hf _ hker, map_zero, add_zero] at hc
  have heq : σ * (σ⁻¹ * τ) = τ := by group
  rw [heq] at hc
  exact hc.symm

/-- Regard a finite-level cocycle value as a unit of the finite field. -/
private noncomputable def finiteLevelCocycleUnit {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : Eˣ :=
  Units.mk0
    ⟨(((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).val.toMul.val.val :
      AlgebraicClosure K), finiteLevelCocycle_value_mem_field K n f E hf σ⟩
    (by
      intro h
      exact Units.ne_zero
        (((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).val.toMul.val)
        (congrArg Subtype.val h))

private theorem finiteLevelCocycleUnit_val {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (((finiteLevelCocycleUnit K n f E hf σ : Eˣ) : E) : AlgebraicClosure K) =
      ((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).val.toMul.val.val := rfl

private theorem finiteLevelCocycleUnit_eq_of_restrict {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (h : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E τ) :
    finiteLevelCocycleUnit K n f E hf σ =
      finiteLevelCocycleUnit K n f E hf τ := by
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun u : finiteCyclotomicTorsion (p := p) K n =>
    (u.val.toMul.val.val : AlgebraicClosure K))
    (finiteLevelCocycle_eq_of_restrict K n f E hf σ τ h)

private theorem finiteLevelCocycleUnit_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    finiteLevelCocycleUnit K n f E hf (σ * τ) =
      (AlgEquiv.restrictNormalHom E σ) • finiteLevelCocycleUnit K n f E hf τ *
        finiteLevelCocycleUnit K n f E hf σ := by
  apply Units.ext
  apply Subtype.ext
  have hc := f.property.2 σ τ
  have hv := congrArg (fun u : finiteCyclotomicTorsion (p := p) K n =>
    (u.val.toMul.val.val : AlgebraicClosure K)) hc
  simp only [Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map]
  change _ = (((AlgEquiv.restrictNormalHom E σ)
    (finiteLevelCocycleUnit K n f E hf τ : E) : E) : AlgebraicClosure K) *
      ((finiteLevelCocycleUnit K n f E hf σ : E) : AlgebraicClosure K)
  rw [AlgEquiv.restrictNormalHom_apply]
  rw [finiteLevelCocycleUnit_val, finiteLevelCocycleUnit_val]
  change
    (((f : _ → finiteCyclotomicTorsion (p := p) K n) (σ * τ)).val.toMul.val.val :
      AlgebraicClosure K) =
    σ (((f : _ → finiteCyclotomicTorsion (p := p) K n) τ).val.toMul.val.val) *
      (((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).val.toMul.val.val :
        AlgebraicClosure K)
  simpa [finiteCyclotomicAction, cyclotomicAction, mul_comm] using hv

/-- Multiplicative Hilbert 90 on the finite field through which the cocycle factors. -/
private theorem finiteLevelCocycle_hilbert90 {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0) :
    ∃ r : Eˣ, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      (AlgEquiv.restrictNormalHom E σ) • r / r =
        finiteLevelCocycleUnit K n f E hf σ := by
  classical
  let q : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hq : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := E) (E := AlgebraicClosure K)
  let c : (E ≃ₐ[K] E) → Eˣ :=
    fun g => finiteLevelCocycleUnit K n f E hf (Classical.choose (hq g))
  have hc : groupCohomology.IsMulCocycle₁ c := by
    intro g h
    obtain ⟨σ, rfl⟩ := hq g
    obtain ⟨τ, rfl⟩ := hq h
    have hchoose (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
        c (q γ) = finiteLevelCocycleUnit K n f E hf γ := by
      apply finiteLevelCocycleUnit_eq_of_restrict K n f E hf
      exact Classical.choose_spec (hq (q γ))
    rw [← map_mul]
    rw [hchoose, hchoose, hchoose]
    exact finiteLevelCocycleUnit_mul K n f E hf σ τ
  obtain ⟨r, hr⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units c hc
  refine ⟨r, fun σ => ?_⟩
  have hchoose (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
      c (q γ) = finiteLevelCocycleUnit K n f E hf γ := by
    apply finiteLevelCocycleUnit_eq_of_restrict K n f E hf
    exact Classical.choose_spec (hq (q γ))
  exact (hr (q σ)).trans (hchoose σ)

/-- The Hilbert 90 element has a p^n-th power in the base field. -/
private theorem finiteLevelCocycle_hilbert90_power_fixed {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n))
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Normal K E]
    (hf : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ ∈ E.fixingSubgroup →
        (f : _ → finiteCyclotomicTorsion (p := p) K n) σ = 0)
    (r : Eˣ)
    (hr : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      (AlgEquiv.restrictNormalHom E σ) • r / r =
        finiteLevelCocycleUnit K n f E hf σ) :
    ∃ x : K, algebraMap K E x = (r : E) ^ (p ^ n) := by
  letI : IsGalois K E := ⟨⟩
  apply (IsGalois.mem_range_algebraMap_iff_fixed ((r : E) ^ (p ^ n))).2
  intro g
  obtain ⟨σ, hσ⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := E) (E := AlgebraicClosure K) g
  have hpow : (finiteLevelCocycleUnit K n f E hf σ) ^ (p ^ n) = 1 := by
    apply Units.ext
    apply Subtype.ext
    change (((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).val.toMul.val.val) ^
      (p ^ n) = 1
    have hp := (finiteCyclotomicTorsion_pow_iff K n _).1
      (((f : _ → finiteCyclotomicTorsion (p := p) K n) σ).property)
    exact congrArg Units.val hp
  have hh := hr σ
  rw [hσ] at hh
  have hhu := congrArg (fun u : Eˣ => u ^ (p ^ n)) hh
  dsimp at hhu
  rw [div_pow, hpow] at hhu
  have hfixed : g • r ^ (p ^ n) = r ^ (p ^ n) := by
    apply mul_right_cancel (b := (r ^ (p ^ n))⁻¹)
    simpa only [div_eq_mul_inv, one_mul, mul_inv_cancel, smul_pow,
      AlgEquiv.smul_units_def, map_pow] using hhu
  exact congrArg Units.val hfixed

/-- Every finite-level cocycle is the Kummer cocycle of a base-field element. -/
theorem finiteLevelCocycle_is_kummer {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (f : continuousOneCocycles (finiteCyclotomicAction (p := p) K n)) :
    ∃ (x : K) (a : (AlgebraicClosure K)ˣ)
      (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
        algebraMap K (AlgebraicClosure K) x),
      finiteLevelKummerCocycle K n x a ha = f := by
  classical
  obtain ⟨E, hfinite, hnormal, hf⟩ :=
    finiteLevelCocycle_vanishes_on_finite_galois K n f
  letI : FiniteDimensional K E := hfinite
  letI : Normal K E := hnormal
  obtain ⟨r, hr⟩ := finiteLevelCocycle_hilbert90 K n f E hf
  obtain ⟨x, hx⟩ :=
    finiteLevelCocycle_hilbert90_power_fixed K n f E hf r hr
  let a : (AlgebraicClosure K)ˣ :=
    Units.map (algebraMap E (AlgebraicClosure K)) r
  have ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x := by
    change (algebraMap E (AlgebraicClosure K) (r : E)) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x
    rw [← map_pow, ← hx]
    exact (IsScalarTower.algebraMap_apply K E (AlgebraicClosure K) x).symm
  refine ⟨x, a, ha, ?_⟩
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have hh := hr σ
  have hv := congrArg (fun u : Eˣ =>
    ((Units.map (algebraMap E (AlgebraicClosure K)) u :
      (AlgebraicClosure K)ˣ) : AlgebraicClosure K)) hh
  simpa [finiteLevelKummerCocycle, kummerCocycleValue, kummerRatio, a,
    finiteLevelCocycleUnit_val, AlgEquiv.smul_units_def,
    AlgEquiv.restrictNormalHom_apply, div_eq_mul_inv] using hv

theorem finiteLevelKummerClass_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ)
    (c : FiniteCyclotomicH1 (p := p) K n) :
    ∃ (x : K) (a : (AlgebraicClosure K)ˣ)
      (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
        algebraMap K (AlgebraicClosure K) x),
      (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
        FiniteCyclotomicH1 K n) = c := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨x, a, ha, hfa⟩ := finiteLevelCocycle_is_kummer K n f
  exact ⟨x, a, ha, congrArg QuotientAddGroup.mk hfa⟩


/-- Every continuous cocycle with p-primary discrete coefficients has bounded exponent. -/
theorem cyclotomicCocycle_bounded_level {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (f : continuousOneCocycles (cyclotomicAction p K)) :
    ∃ n : ℕ, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      (p ^ n) • (f : _ → CyclotomicTorsion p K) σ = 0 := by
  classical
  letI : TopologicalSpace (CyclotomicTorsion p K) := ⊥
  letI : DiscreteTopology (CyclotomicTorsion p K) := ⟨rfl⟩
  have hcont : @Continuous
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (CyclotomicTorsion p K) _ ⊥
      (f : _ → CyclotomicTorsion p K) := f.property.1
  have hfin : (Set.range
      (f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        CyclotomicTorsion p K)).Finite :=
    (isCompact_range hcont).finite_of_discrete
  have hpoint (u : CyclotomicTorsion p K) :
      ∃ n : ℕ, (p ^ n) • u = 0 := by
    obtain ⟨n, hn⟩ := u.toMul.property
    refine ⟨n, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    change u.toMul.val ^ (p ^ n) = 1
    exact hn ▸ pow_orderOf_eq_one u.toMul.val
  have hbound : ∀ s : Finset (CyclotomicTorsion p K),
      ∃ n : ℕ, ∀ u ∈ s, (p ^ n) • u = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := hpoint a
      refine ⟨max m n, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have hd : p ^ n ∣ p ^ max m n := pow_dvd_pow _ (le_max_right m n)
        obtain ⟨k, hk⟩ := hd
        rw [hk, mul_comm, mul_smul, hn, smul_zero]
      · have hd : p ^ m ∣ p ^ max m n := pow_dvd_pow _ (le_max_left m n)
        obtain ⟨k, hk⟩ := hd
        rw [hk, mul_comm, mul_smul, hm u hu, smul_zero]
  obtain ⟨n, hn⟩ := hbound hfin.toFinset
  refine ⟨n, fun σ => hn _ ?_⟩
  exact (Set.Finite.mem_toFinset hfin).2 ⟨σ, rfl⟩


private noncomputable def cyclotomicCocycle_toLevel {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (f : continuousOneCocycles (cyclotomicAction p K))
    (n : ℕ)
    (hn : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      (p ^ n) • (f : _ → CyclotomicTorsion p K) σ = 0) :
    continuousOneCocycles (finiteCyclotomicAction (p := p) K n) := by
  let F : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
      finiteCyclotomicTorsion (p := p) K n :=
    fun σ => ⟨(f : _ → CyclotomicTorsion p K) σ, hn σ⟩
  refine ⟨F, ?_, ?_⟩
  · letI : TopologicalSpace (CyclotomicTorsion p K) := ⊥
    letI : DiscreteTopology (CyclotomicTorsion p K) := ⟨rfl⟩
    letI : TopologicalSpace (finiteCyclotomicTorsion (p := p) K n) := ⊥
    letI : DiscreteTopology (finiteCyclotomicTorsion (p := p) K n) := ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro y
    have heq : F ⁻¹' {y} =
        (f : _ → CyclotomicTorsion p K) ⁻¹' {y.val} := by
      ext σ
      simp [F, Subtype.ext_iff]
    rw [heq]
    exact (continuous_def.mp f.property.1) {y.val} (isOpen_discrete _)
  · intro σ τ
    apply Subtype.ext
    exact f.property.2 σ τ

/-- The actual continuous H1 is covered by finite-level Kummer classes. -/
theorem cyclotomicH1_kummer_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (c : CyclotomicH1 p K) :
    ∃ (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
      (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
        algebraMap K (AlgebraicClosure K) x),
      (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) :
        CyclotomicH1 p K) = c := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨n, hn⟩ := cyclotomicCocycle_bounded_level K f
  let F := cyclotomicCocycle_toLevel K f n hn
  obtain ⟨x, a, ha, hFa⟩ := finiteLevelCocycle_is_kummer K n F
  refine ⟨n, x, a, ha, ?_⟩
  have heq : finiteKummerCocycle K n x a ha = f := by
    apply Subtype.ext
    funext σ
    have h := congrArg (fun g : continuousOneCocycles
      (finiteCyclotomicAction (p := p) K n) =>
      ((g : _ → finiteCyclotomicTorsion (p := p) K n) σ).val) hFa
    exact h
  exact congrArg QuotientAddGroup.mk heq


/-- The same algebraic-closure root realizes the Kummer transition x ↦ x^p. -/
private theorem finiteKummer_transition_root {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x) :
    (a : AlgebraicClosure K) ^ (p ^ (n + 1)) =
      algebraMap K (AlgebraicClosure K) (x ^ p) := by
  rw [pow_succ, pow_mul, ha, map_pow]

/-- Kummer transition classes agree in the actual infinite-coefficient H1. -/
theorem finiteKummerClass_transition {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x) :
    (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) :
      CyclotomicH1 p K) =
    QuotientAddGroup.mk
      (finiteKummerCocycle K (n + 1) (x ^ p) a
        (finiteKummer_transition_root K n x a ha)) := by
  congr 1


private theorem finiteKummer_transition_root_add {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n m : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x) :
    (a : AlgebraicClosure K) ^ (p ^ (n + m)) =
      algebraMap K (AlgebraicClosure K) (x ^ (p ^ m)) := by
  rw [pow_add, pow_mul, ha, map_pow]

/-- A global zero Kummer class becomes a power relation at a higher level. -/
theorem finiteKummerClass_global_zero_eventually_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x)
    (hz : (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) :
      CyclotomicH1 p K) = 0) :
    ∃ (m : ℕ) (b : Kˣ), (b : K) ^ (p ^ (n + m)) = x ^ (p ^ m) := by
  have hmem : finiteKummerCocycle K n x a ha ∈
      (oneCoboundary (cyclotomicAction p K)).range.addSubgroupOf
        (continuousOneCocycles (cyclotomicAction p K)) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mp at hz
    simpa only [sub_zero] using hz
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨m, hm⟩ := u.toMul.property
  have hupow : u.toMul.val ^ (p ^ (n + m)) = 1 := by
    have hm' : u.toMul.val ^ (p ^ m) = 1 :=
      hm ▸ pow_orderOf_eq_one u.toMul.val
    calc
      u.toMul.val ^ (p ^ (n + m)) =
          (u.toMul.val ^ (p ^ m)) ^ (p ^ n) := by
            rw [pow_add, mul_comm, pow_mul]
      _ = 1 := by rw [hm']; simp
  have hcob : ∀ σ, kummerCocycleValue K (n + m) (x ^ (p ^ m)) a
        (finiteKummer_transition_root_add K n m x a ha) σ =
      cyclotomicAction p K σ u - u := by
    intro σ
    have h := congrArg
      (fun g : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        CyclotomicTorsion p K => g σ) hu
    simpa [finiteKummerCocycle, oneCoboundary] using h.symm
  obtain ⟨b, hb⟩ :=
    boundedKummerCoboundary_kernel K (n + m) (x ^ (p ^ m)) a
      (finiteKummer_transition_root_add K n m x a ha) u hupow hcob
  exact ⟨m, b, hb⟩

/-- The eventual power relation is exactly the global Kummer kernel. -/
theorem finiteKummerClass_global_zero_iff_eventually_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (a : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x) :
    (QuotientAddGroup.mk (finiteKummerCocycle K n x a ha) :
      CyclotomicH1 p K) = 0 ↔
      ∃ (m : ℕ) (b : Kˣ),
        (b : K) ^ (p ^ (n + m)) = x ^ (p ^ m) := by
  constructor
  · exact finiteKummerClass_global_zero_eventually_power K n x a ha
  · rintro ⟨m, b, hb⟩
    let ha' := finiteKummer_transition_root_add K n m x a ha
    have htransition :
        finiteKummerCocycle K n x a ha =
          finiteKummerCocycle K (n + m) (x ^ (p ^ m)) a ha' := by
      apply Subtype.ext
      funext σ
      rfl
    rw [htransition]
    exact finiteKummerClass_eq_zero_of_base_root K (n + m)
      (x ^ (p ^ m)) a ha' b hb


private theorem finiteLevelKummerCocycle_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x y : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) y) :
    finiteLevelKummerCocycle K n (x * y) (a * b)
        (finiteKummer_product_root K n x y a b ha hb) =
      finiteLevelKummerCocycle K n x a ha +
        finiteLevelKummerCocycle K n y b hb := by
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  have h := congrArg (fun f :
    continuousOneCocycles (cyclotomicAction p K) =>
    (f : _ → CyclotomicTorsion p K) σ)
      (finiteKummerCocycle_mul K n x y a b ha hb)
  exact h

theorem finiteLevelKummerClass_mul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x y : K) (a b : (AlgebraicClosure K)ˣ)
    (ha : (a : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x)
    (hb : (b : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) y) :
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n (x * y) (a * b)
      (finiteKummer_product_root K n x y a b ha hb)) :
      FiniteCyclotomicH1 K n) =
      (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x a ha) :
        FiniteCyclotomicH1 K n) +
      QuotientAddGroup.mk (finiteLevelKummerCocycle K n y b hb) := by
  rw [finiteLevelKummerCocycle_mul]
  exact map_add (QuotientAddGroup.mk' _)
    (finiteLevelKummerCocycle K n x a ha)
    (finiteLevelKummerCocycle K n y b hb)


private theorem finiteLevelKummerRoot_exists {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) (x : Kˣ) :
    ∃ a : (AlgebraicClosure K)ˣ,
      (a : AlgebraicClosure K) ^ (p ^ n) =
        algebraMap K (AlgebraicClosure K) (x : K) := by
  obtain ⟨a, ha⟩ :=
    IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) (x : K))
      (pow_pos (Fact.out : p.Prime).pos _)
  have hne : a ≠ 0 := by
    intro h
    have hx : algebraMap K (AlgebraicClosure K) (x : K) = 0 := by
      rw [← ha, h, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
    exact ((map_ne_zero (algebraMap K (AlgebraicClosure K))).2
      (Units.ne_zero x)) hx
  exact ⟨Units.mk0 a hne, ha⟩

private noncomputable def finiteLevelKummerRoot {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) (x : Kˣ) :
    (AlgebraicClosure K)ˣ :=
  Classical.choose (finiteLevelKummerRoot_exists (p := p) K n x)

private theorem finiteLevelKummerRoot_spec {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) (x : Kˣ) :
    (finiteLevelKummerRoot (p := p) K n x : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) (x : K) :=
  Classical.choose_spec (finiteLevelKummerRoot_exists (p := p) K n x)

/-- The finite Kummer class as a homomorphism from the actual unit group. -/
noncomputable def finiteLevelKummerClassMap {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Additive Kˣ →+ FiniteCyclotomicH1 (p := p) K n where
  toFun x :=
    QuotientAddGroup.mk
      (finiteLevelKummerCocycle K n (x.toMul : K)
        (finiteLevelKummerRoot K n x.toMul)
        (finiteLevelKummerRoot_spec K n x.toMul))
  map_zero' := by
    have hr := finiteLevelKummerClass_zero_of_power K n (1 : K)
      (finiteLevelKummerRoot (p := p) K n 1)
      (finiteLevelKummerRoot_spec (p := p) K n 1)
      1 (by simp)
    simpa using hr
  map_add' := by
    intro x y
    change
      (QuotientAddGroup.mk (finiteLevelKummerCocycle K n
        ((x.toMul * y.toMul : Kˣ) : K)
        (finiteLevelKummerRoot K n (x.toMul * y.toMul))
          (finiteLevelKummerRoot_spec K n (x.toMul * y.toMul))) :
        FiniteCyclotomicH1 K n) = _
    have hchoice := finiteLevelKummerClass_root_choice K n
      ((x.toMul * y.toMul : Kˣ) : K)
      (finiteLevelKummerRoot K n (x.toMul * y.toMul))
      (finiteLevelKummerRoot K n x.toMul * finiteLevelKummerRoot K n y.toMul)
      (finiteLevelKummerRoot_spec K n (x.toMul * y.toMul))
      (by
        exact finiteKummer_product_root (p := p) K n
          (x.toMul : K) (y.toMul : K)
          (finiteLevelKummerRoot K n x.toMul)
          (finiteLevelKummerRoot K n y.toMul)
          (finiteLevelKummerRoot_spec K n x.toMul)
          (finiteLevelKummerRoot_spec K n y.toMul))
    rw [hchoice]
    exact finiteLevelKummerClass_mul K n (x.toMul : K) (y.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot K n y.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul)
      (finiteLevelKummerRoot_spec K n y.toMul)


theorem finiteLevelKummerClassMap_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Function.Surjective (finiteLevelKummerClassMap (p := p) K n) := by
  intro c
  obtain ⟨x, a, ha, hclass⟩ := finiteLevelKummerClass_surjective K n c
  have hx : x ≠ 0 := by
    intro h
    have hzero : (a : AlgebraicClosure K) ^ (p ^ n) = 0 := by
      simpa [h] using ha
    exact Units.ne_zero a (eq_zero_of_pow_eq_zero hzero)
  let y : Kˣ := Units.mk0 x hx
  refine ⟨Additive.ofMul y, ?_⟩
  change
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n (y : K)
      (finiteLevelKummerRoot K n y)
      (finiteLevelKummerRoot_spec K n y)) : FiniteCyclotomicH1 K n) = c
  change
    (QuotientAddGroup.mk (finiteLevelKummerCocycle K n x
      (finiteLevelKummerRoot K n y)
      (finiteLevelKummerRoot_spec K n y)) : FiniteCyclotomicH1 K n) = c
  rw [finiteLevelKummerClass_root_choice K n x
    (finiteLevelKummerRoot K n y) a
    (finiteLevelKummerRoot_spec K n y) ha]
  exact hclass

theorem finiteLevelKummerClassMap_ker_iff_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) (x : Kˣ) :
    finiteLevelKummerClassMap (p := p) K n (Additive.ofMul x) = 0 ↔
      ∃ b : Kˣ, (b : K) ^ (p ^ n) = (x : K) := by
  exact finiteLevelKummerClass_zero_iff_power K n (x : K)
    (finiteLevelKummerRoot K n x) (finiteLevelKummerRoot_spec K n x)


theorem finiteLevelKummerClassMap_ker_eq_power_range {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (finiteLevelKummerClassMap (p := p) K n).ker =
      (nsmulAddMonoidHom (p ^ n) : Additive Kˣ →+ Additive Kˣ).range := by
  ext x
  change finiteLevelKummerClassMap (p := p) K n x = 0 ↔
    ∃ y : Additive Kˣ, (p ^ n) • y = x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ :=
      (finiteLevelKummerClassMap_ker_iff_power K n x.toMul).1 hx
    refine ⟨Additive.ofMul b, ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hb
  · rintro ⟨y, hy⟩
    apply (finiteLevelKummerClassMap_ker_iff_power K n x.toMul).2
    refine ⟨y.toMul, ?_⟩
    have h := congrArg (fun z : Additive Kˣ => (z.toMul : K)) hy
    simpa using h

noncomputable def finiteLevelKummerEquivPowerQuotient {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (Additive Kˣ ⧸
      (nsmulAddMonoidHom (p ^ n) : Additive Kˣ →+ Additive Kˣ).range) ≃+
      FiniteCyclotomicH1 (p := p) K n := by
  rw [← finiteLevelKummerClassMap_ker_eq_power_range K n]
  exact QuotientAddGroup.quotientKerEquivOfSurjective
    (finiteLevelKummerClassMap K n)
    (finiteLevelKummerClassMap_surjective K n)


/-- The chosen-root Kummer homomorphism into actual continuous H1. -/
noncomputable def globalKummerClassMap {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Additive Kˣ →+ CyclotomicH1 p K where
  toFun x :=
    QuotientAddGroup.mk
      (finiteKummerCocycle K n (x.toMul : K)
        (finiteLevelKummerRoot K n x.toMul)
        (finiteLevelKummerRoot_spec K n x.toMul))
  map_zero' := by
    have hr := finiteKummerClass_eq_zero_of_base_root K n (1 : K)
      (finiteLevelKummerRoot (p := p) K n 1)
      (finiteLevelKummerRoot_spec (p := p) K n 1)
      1 (by simp)
    simpa using hr
  map_add' := by
    intro x y
    change
      (QuotientAddGroup.mk (finiteKummerCocycle K n
        ((x.toMul * y.toMul : Kˣ) : K)
        (finiteLevelKummerRoot K n (x.toMul * y.toMul))
          (finiteLevelKummerRoot_spec K n (x.toMul * y.toMul))) :
        CyclotomicH1 p K) = _
    have hchoice := finiteKummerClass_root_choice K n
      ((x.toMul * y.toMul : Kˣ) : K)
      (finiteLevelKummerRoot K n (x.toMul * y.toMul))
      (finiteLevelKummerRoot K n x.toMul * finiteLevelKummerRoot K n y.toMul)
      (finiteLevelKummerRoot_spec K n (x.toMul * y.toMul))
      (finiteKummer_product_root (p := p) K n (x.toMul : K) (y.toMul : K)
        (finiteLevelKummerRoot K n x.toMul)
        (finiteLevelKummerRoot K n y.toMul)
        (finiteLevelKummerRoot_spec K n x.toMul)
        (finiteLevelKummerRoot_spec K n y.toMul))
    rw [hchoice]
    exact finiteKummerClass_mul K n (x.toMul : K) (y.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot K n y.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul)
      (finiteLevelKummerRoot_spec K n y.toMul)

theorem globalKummerClassMap_ker_iff_eventually_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) (x : Kˣ) :
    globalKummerClassMap (p := p) K n (Additive.ofMul x) = 0 ↔
      ∃ (m : ℕ) (b : Kˣ),
        (b : K) ^ (p ^ (n + m)) = (x : K) ^ (p ^ m) := by
  exact finiteKummerClass_global_zero_iff_eventually_power K n (x : K)
    (finiteLevelKummerRoot K n x) (finiteLevelKummerRoot_spec K n x)


theorem globalKummerClassMap_joint_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (c : CyclotomicH1 p K) :
    ∃ (n : ℕ) (x : Additive Kˣ), globalKummerClassMap K n x = c := by
  obtain ⟨n, x, a, ha, hclass⟩ := cyclotomicH1_kummer_surjective K c
  have hx : x ≠ 0 := by
    intro h
    have hzero : (a : AlgebraicClosure K) ^ (p ^ n) = 0 := by
      simpa [h] using ha
    exact Units.ne_zero a (eq_zero_of_pow_eq_zero hzero)
  let y : Kˣ := Units.mk0 x hx
  refine ⟨n, Additive.ofMul y, ?_⟩
  change
    (QuotientAddGroup.mk (finiteKummerCocycle K n x
      (finiteLevelKummerRoot K n y)
      (finiteLevelKummerRoot_spec K n y)) : CyclotomicH1 p K) = c
  rw [finiteKummerClass_root_choice K n x
    (finiteLevelKummerRoot K n y) a
    (finiteLevelKummerRoot_spec K n y) ha]
  exact hclass

theorem globalKummerClassMap_transition {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
      globalKummerClassMap (p := p) K (n + 1) (p • x) := by
  let a := finiteLevelKummerRoot (p := p) K n x.toMul
  let ha := finiteLevelKummerRoot_spec (p := p) K n x.toMul
  have h' : (a : AlgebraicClosure K) ^ (p ^ (n + 1)) =
      algebraMap K (AlgebraicClosure K) ((x.toMul : K) ^ p) :=
    finiteKummer_transition_root K n (x.toMul : K) a ha
  change
    (QuotientAddGroup.mk (finiteKummerCocycle K n (x.toMul : K) a ha) :
      CyclotomicH1 p K) =
    QuotientAddGroup.mk
      (finiteKummerCocycle K (n + 1) ((x.toMul : K) ^ p)
        (finiteLevelKummerRoot K (n + 1) (p • x).toMul)
        (finiteLevelKummerRoot_spec K (n + 1) (p • x).toMul))
  rw [finiteKummerClass_transition K n (x.toMul : K) a ha]
  exact finiteKummerClass_root_choice K (n + 1) ((x.toMul : K) ^ p) a
    (finiteLevelKummerRoot K (n + 1) (p • x).toMul) h'
    (finiteLevelKummerRoot_spec K (n + 1) (p • x).toMul)

theorem globalKummerClassMap_transition_iter {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n k : ℕ) (x : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
      globalKummerClassMap (p := p) K (n + k) ((p ^ k) • x) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        globalKummerClassMap K n x =
            globalKummerClassMap K (n + k) ((p ^ k) • x) := ih
        _ = globalKummerClassMap K ((n + k) + 1) (p • ((p ^ k) • x)) :=
          globalKummerClassMap_transition K (n + k) ((p ^ k) • x)
        _ = globalKummerClassMap K (n + (k + 1)) ((p ^ (k + 1)) • x) := by
          simpa only [Nat.add_succ, pow_succ, mul_smul] using
            congrArg (globalKummerClassMap (p := p) K ((n + k) + 1))
              (smul_comm p (p ^ k) x)


private theorem finiteKummerRoot_lower {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (b : (AlgebraicClosure K)ˣ)
    (hb : (b : AlgebraicClosure K) ^ (p ^ (n + 1)) =
      algebraMap K (AlgebraicClosure K) x) :
    ((b ^ p : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ^ (p ^ n) =
      algebraMap K (AlgebraicClosure K) x := by
  simpa only [Units.val_pow_eq_pow_val, ← pow_mul, pow_succ,
    mul_comm p (p ^ n)] using hb

private theorem finiteKummerCocycle_lower_smul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : K) (b : (AlgebraicClosure K)ˣ)
    (hb : (b : AlgebraicClosure K) ^ (p ^ (n + 1)) =
      algebraMap K (AlgebraicClosure K) x) :
    finiteKummerCocycle K n x (b ^ p)
        (finiteKummerRoot_lower K n x b hb) =
      p • finiteKummerCocycle K (n + 1) x b hb := by
  apply Subtype.ext
  funext σ
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [finiteKummerCocycle, kummerCocycleValue, kummerRatio,
    map_pow, mul_pow]

theorem globalKummerClassMap_lower_smul {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
      p • globalKummerClassMap (p := p) K (n + 1) x := by
  let b := finiteLevelKummerRoot (p := p) K (n + 1) x.toMul
  let hb := finiteLevelKummerRoot_spec (p := p) K (n + 1) x.toMul
  let ha := finiteKummerRoot_lower K n (x.toMul : K) b hb
  have hchoice := finiteKummerClass_root_choice K n (x.toMul : K)
    (finiteLevelKummerRoot K n x.toMul) (b ^ p)
    (finiteLevelKummerRoot_spec K n x.toMul) ha
  change
    (QuotientAddGroup.mk (finiteKummerCocycle K n (x.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul)) : CyclotomicH1 p K) =
    p • QuotientAddGroup.mk
      (finiteKummerCocycle K (n + 1) (x.toMul : K) b hb)
  rw [hchoice]
  calc
    (QuotientAddGroup.mk
      (finiteKummerCocycle K n (x.toMul : K) (b ^ p) ha) :
        CyclotomicH1 p K) =
      QuotientAddGroup.mk
        (p • finiteKummerCocycle K (n + 1) (x.toMul : K) b hb) := by
          exact congrArg QuotientAddGroup.mk
            (finiteKummerCocycle_lower_smul K n (x.toMul : K) b hb)
    _ = p • QuotientAddGroup.mk
      (finiteKummerCocycle K (n + 1) (x.toMul : K) b hb) := by
        exact map_nsmul
          (QuotientAddGroup.mk' ((oneCoboundary (cyclotomicAction p K)).range.addSubgroupOf
            (continuousOneCocycles (cyclotomicAction p K))))
          p (finiteKummerCocycle K (n + 1) (x.toMul : K) b hb)

theorem cyclotomicH1_p_divisible {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (c : CyclotomicH1 p K) :
    ∃ d : CyclotomicH1 p K, p • d = c := by
  obtain ⟨n, x, hx⟩ := globalKummerClassMap_joint_surjective K c
  refine ⟨globalKummerClassMap K (n + 1) x, ?_⟩
  rw [← globalKummerClassMap_lower_smul K n x, hx]


theorem cyclotomicH1_p_primary {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (c : CyclotomicH1 p K) :
    ∃ n : ℕ, (p ^ n) • c = 0 := by
  obtain ⟨n, x, hx⟩ := globalKummerClassMap_joint_surjective K c
  refine ⟨n, ?_⟩
  rw [← hx]
  have hzero : (p ^ n) • finiteKummerCocycle (p := p) K n (x.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul) = 0 := by
    apply Subtype.ext
    funext σ
    change (p ^ n) •
      (((finiteLevelKummerCocycle K n (x.toMul : K)
        (finiteLevelKummerRoot K n x.toMul)
        (finiteLevelKummerRoot_spec K n x.toMul) :
          continuousOneCocycles (finiteCyclotomicAction (p := p) K n)) :
          (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
            finiteCyclotomicTorsion (p := p) K n) σ).val = 0
    exact (((finiteLevelKummerCocycle K n (x.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul) :
        continuousOneCocycles (finiteCyclotomicAction (p := p) K n)) :
        (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
          finiteCyclotomicTorsion (p := p) K n) σ).property
  change (p ^ n) •
    (QuotientAddGroup.mk (finiteKummerCocycle K n (x.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul)) : CyclotomicH1 p K) = 0
  have hmap := map_nsmul
    (QuotientAddGroup.mk' ((oneCoboundary (cyclotomicAction p K)).range.addSubgroupOf
      (continuousOneCocycles (cyclotomicAction p K)))) (p ^ n)
    (finiteKummerCocycle K n (x.toMul : K)
      (finiteLevelKummerRoot K n x.toMul)
      (finiteLevelKummerRoot_spec K n x.toMul))
  have hfinal := congrArg
    (QuotientAddGroup.mk' ((oneCoboundary (cyclotomicAction p K)).range.addSubgroupOf
      (continuousOneCocycles (cyclotomicAction p K)))) hzero
  simpa only [map_zero] using hmap.symm.trans hfinal



end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212CommonLevel.lean

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa


theorem globalKummerClassMap_eq_iff_common_level_zero {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n m : ℕ) (x y : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
        globalKummerClassMap (p := p) K m y ↔
      globalKummerClassMap (p := p) K (n + m)
        ((p ^ m) • x - (p ^ n) • y) = 0 := by
  rw [globalKummerClassMap_transition_iter K n m x,
    globalKummerClassMap_transition_iter K m n y]
  rw [Nat.add_comm m n, map_sub, sub_eq_zero]


theorem globalKummerClassMap_eq_iff_eventually_power {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n m : ℕ) (x y : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
        globalKummerClassMap (p := p) K m y ↔
      ∃ (t : ℕ) (b : Kˣ),
        (b : K) ^ (p ^ (n + m + t)) =
          (((p ^ m) • x - (p ^ n) • y).toMul : K) ^ (p ^ t) := by
  rw [globalKummerClassMap_eq_iff_common_level_zero K n m x y]
  exact globalKummerClassMap_ker_iff_eventually_power K (n + m)
    ((p ^ m) • x - (p ^ n) • y).toMul


theorem globalKummerClassMap_zero_of_p_power_torsion {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n : ℕ) (x : Kˣ) (hx : ∃ k : ℕ, x ^ (p ^ k) = 1) :
    globalKummerClassMap (p := p) K n (Additive.ofMul x) = 0 := by
  obtain ⟨k, hk⟩ := hx
  rw [globalKummerClassMap_transition_iter K n k (Additive.ofMul x)]
  have hsmul : (p ^ k) • Additive.ofMul x = 0 := by
    apply Additive.toMul.injective
    simpa using hk
  simp [hsmul]


theorem globalKummerClassMap_zero_of_power_mod_torsion {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n k : ℕ) (x y t : Kˣ)
    (hx : x = t * y ^ (p ^ n)) (ht : t ^ (p ^ k) = 1) :
    globalKummerClassMap (p := p) K n (Additive.ofMul x) = 0 := by
  apply (globalKummerClassMap_ker_iff_eventually_power K n x).2
  refine ⟨k, y, ?_⟩
  have hu : y ^ (p ^ (n + k)) = x ^ (p ^ k) := by
    rw [hx, mul_pow, ht, one_mul, pow_add, pow_mul]
  simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hu


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212DualVector.lean

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

/-!
Reused from the NT0213 dual calculation, with attribution to its original authors.
This proof-only material will be consolidated inline into NT0212's solution.
-/

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa
open scoped Classical

namespace GreenbergDualScalar
private abbrev Q (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

private def integerSubmodule (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] where
  carrier := PadicInt.subring p
  add_mem' := (PadicInt.subring p).add_mem
  zero_mem' := (PadicInt.subring p).zero_mem
  smul_mem' := by
    intro a x hx
    change ‖a • x‖ ≤ 1
    rw [Algebra.smul_def, norm_mul]
    calc
      ‖(a : ℚ_[p])‖ * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right a.property (norm_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 1 := by ring

private noncomputable instance (p : ℕ) [Fact p.Prime] : Module ℤ_[p] (Q p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ integerSubmodule p))

private noncomputable def j (p n : ℕ) [Fact p.Prime] : ℤ_[p] →+ Q p where
  toFun z := QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' a b := by
    simp only [PadicInt.coe_add, mul_add]
    rfl

private theorem j_torsion (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    (p ^ n) • j p n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (p ^ n) • (QuotientAddGroup.mk _ : Q p) = 0
  rw [← QuotientAddGroup.mk_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change ((p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))) ∈
    (PadicInt.subring p).toAddSubgroup
  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  have heq : (p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) = z := by
    rw [nsmul_eq_mul]
    field_simp [hp]
  rw [heq]
  exact z.property

private theorem j_eq_zero_iff (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = 0 ↔ PadicInt.toZModPow n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (QuotientAddGroup.mk _ : Q p) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ ≤ 1 ↔ _
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hnorm : ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ =
      ‖z‖ / ((p : ℝ) ^ (-(n : ℤ))) := by
    rw [norm_mul, norm_inv, Nat.cast_pow, Padic.norm_p_pow]
    simp only [PadicInt.norm_def, div_eq_mul_inv]
    ring
  rw [hnorm, div_le_iff₀ hp, one_mul, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private noncomputable def T (p n : ℕ) [Fact p.Prime] : AddSubgroup (Q p) :=
  (nsmulAddMonoidHom (p ^ n)).ker

private theorem j_surj_T (p n : ℕ) [Fact p.Prime] (q : Q p) (hq : q ∈ T p n) :
    ∃ z : ℤ_[p], j p n z = q := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    have hq' : (p ^ n) • (QuotientAddGroup.mk x : Q p) = 0 := hq
    rw [← QuotientAddGroup.mk_nsmul] at hq'
    have hz : (p ^ n) • x ∈ (PadicInt.subring p).toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hq'
    let z : ℤ_[p] := ⟨(p ^ n) • x, hz⟩
    refine ⟨z, ?_⟩
    change (QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((p ^ n) • x)) : Q p) =
      QuotientAddGroup.mk x
    have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
    congr 1
    rw [nsmul_eq_mul]
    field_simp [hp]

private theorem zmod_surj (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [map_natCast, ZMod.natCast_zmod_val]

private theorem q_primary (p : ℕ) [Fact p.Prime] (a : Q p) :
    ∃ n : ℕ, p ^ n • a = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p
      (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change ‖(p ^ n : ℕ) • x‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
    have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
      rw [inv_eq_one_div] at hn
      exact (lt_div_iff₀ (by positivity)).mp hn
    nlinarith [norm_nonneg x,
      zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]

private theorem j_eq_smul (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = z • j p n 1 := by
  have hsmul (x : ℚ_[p]) :
      z • (QuotientAddGroup.mk x : Q p) = QuotientAddGroup.mk (z • x) := by
    rfl
  simp only [j, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hsmul]
  congr 1
  simp [Algebra.smul_def, mul_comm]

private theorem j_eq_iff_digits (p n : ℕ) [Fact p.Prime] (z w : ℤ_[p]) :
    j p n z = j p n w ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [← sub_eq_zero, ← map_sub, j_eq_zero_iff,
    map_sub, sub_eq_zero]

private theorem j_succ_mul_p (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p • j p (n + 1) z = j p n z := by
  change p • (QuotientAddGroup.mk
      (((p ^ (n + 1) : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) : Q p) =
    QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  have hp : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  push_cast
  rw [pow_succ]
  field_simp

private theorem j_shift (p m k : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p ^ k • j p (m + k) z = j p m z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_nsmul]
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        j_succ_mul_p p (m + k) z]
      exact ih

private theorem exists_padic_of_compatible_digits (p : ℕ) [Fact p.Prime]
    (a : ∀ n : ℕ, ZMod (p ^ n))
    (ha : ∀ m n (_h : m ≤ n),
      ZMod.cast (a n) = a m) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = a n := by
  let f : ∀ n : ℕ, Polynomial ℤ →+* ZMod (p ^ n) :=
    fun n => Polynomial.eval₂RingHom (Int.castRingHom _) (a n)
  have hf : ∀ m n (h : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (f n) = f m := by
    intro m n h
    apply Polynomial.ringHom_ext
    · intro z
      simp [f]
    · simpa [f] using ha m n h
  refine ⟨PadicInt.lift hf Polynomial.X, ?_⟩
  intro n
  have hh := congrArg (fun F : Polynomial ℤ →+* ZMod (p ^ n) => F Polynomial.X)
    (PadicInt.lift_spec hf n)
  simpa [f] using hh

private theorem addEnd_is_scalar (p : ℕ) [Fact p.Prime] (f : Q p →+ Q p) :
    ∃ z : ℤ_[p], ∀ q : Q p, f q = z • q := by
  have hT (n : ℕ) : f (j p n 1) ∈ T p n := by
    change p ^ n • f (j p n 1) = 0
    rw [← f.map_nsmul, j_torsion, map_zero]
  let w (n : ℕ) : ℤ_[p] := Classical.choose
    (j_surj_T p n (f (j p n 1)) (hT n))
  have hw (n : ℕ) : j p n (w n) = f (j p n 1) :=
    Classical.choose_spec (j_surj_T p n (f (j p n 1)) (hT n))
  let a (n : ℕ) : ZMod (p ^ n) := PadicInt.toZModPow n (w n)
  have ha (m n : ℕ) (h : m ≤ n) : ZMod.cast (a n) = a m := by
    have hh : j p m (w n) = j p m (w m) := by
      have hs := j_shift p m (n - m) (w n)
      rw [Nat.add_sub_of_le h] at hs
      calc
        j p m (w n) = p ^ (n - m) • j p n (w n) := hs.symm
        _ = p ^ (n - m) • f (j p n 1) := by rw [hw]
        _ = f (p ^ (n - m) • j p n 1) := (f.map_nsmul _ _).symm
        _ = f (j p m 1) := by
          have hs1 := j_shift p m (n - m) (1 : ℤ_[p])
          rw [Nat.add_sub_of_le h] at hs1
          rw [hs1]
        _ = j p m (w m) := (hw m).symm
    exact (PadicInt.cast_toZModPow m n h (w n)).trans
      ((j_eq_iff_digits p m (w n) (w m)).mp hh)
  obtain ⟨z, hz⟩ := exists_padic_of_compatible_digits p a ha
  have hgen (n : ℕ) : f (j p n 1) = j p n z := by
    rw [← hw]
    exact (j_eq_iff_digits p n (w n) z).mpr ((hz n).symm)
  refine ⟨z, ?_⟩
  intro q
  obtain ⟨n, hn⟩ := q_primary p q
  obtain ⟨x, hx⟩ := j_surj_T p n q hn
  let k : ℕ := (PadicInt.toZModPow n x).val
  have hk : j p n (k : ℤ_[p]) = j p n x :=
    (j_eq_iff_digits p n (k : ℤ_[p]) x).mpr (by
      simp [k])
  have hq : q = k • j p n 1 := by
    rw [← hx, ← hk, j_eq_smul]
    exact Nat.cast_smul_eq_nsmul ℤ_[p] k (j p n 1)
  rw [hq, f.map_nsmul, hgen, j_eq_smul]
  exact smul_comm k z (j p n 1)

noncomputable def endEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* AddMonoid.End (Q p) := by
  apply RingEquiv.ofBijective (Module.toAddMonoidEnd ℤ_[p] (Q p))
  constructor
  · intro z w h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    apply (j_eq_iff_digits p n z w).mp
    have he := congrArg (fun f : AddMonoid.End (Q p) => f (j p n 1)) h
    change z • j p n 1 = w • j p n 1 at he
    calc
      j p n z = z • j p n 1 := j_eq_smul p n z
      _ = w • j p n 1 := he
      _ = j p n w := (j_eq_smul p n w).symm
  · intro f
    obtain ⟨z, hz⟩ := addEnd_is_scalar p f
    refine ⟨z, ?_⟩
    apply AddMonoidHom.ext
    intro q
    exact (hz q).symm

theorem endEquiv_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (q : Q p) :
    endEquiv p z q = z • q := rfl

theorem endEquiv_symm_apply (p : ℕ) [Fact p.Prime] (f : AddMonoid.End (Q p))
    (q : Q p) : f q = (endEquiv p).symm f • q := by
  rw [← endEquiv_apply, (endEquiv p).apply_symm_apply]
end GreenbergDualScalar

private noncomputable def qScalarEquiv {p : ℕ} [Fact p.Prime] :
    GreenbergDualScalar.Q p ≃+ QpZp p := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  have hs : (PadicInt.subring p).toAddSubgroup =
      PadicInt.Coe.ringHom.range.toAddSubgroup := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.property
  exact QuotientAddGroup.quotientAddEquivOfEq hs

private theorem qScalarEquiv_smul {p : ℕ} [Fact p.Prime]
    (z : ℤ_[p]) (q : GreenbergDualScalar.Q p) :
    qScalarEquiv (z • q) = z • qScalarEquiv q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      change qScalarEquiv (QuotientAddGroup.mk (z • x)) =
        z • qScalarEquiv (QuotientAddGroup.mk x)
      simp only [qScalarEquiv, QuotientAddGroup.quotientAddEquivOfEq_mk]
      exact (Submodule.Quotient.mk_smul (integerSubmodule p) z x).symm

private theorem q_end_is_scalar {p : ℕ} [Fact p.Prime]
    (f : QpZp p →+ QpZp p) :
    ∃ z : ℤ_[p], ∀ q : QpZp p, f q = z • q := by
  let E := qScalarEquiv (p := p)
  let fl : GreenbergDualScalar.Q p →+ GreenbergDualScalar.Q p :=
    E.symm.toAddMonoidHom.comp (f.comp E.toAddMonoidHom)
  obtain ⟨z, hz⟩ := GreenbergDualScalar.addEnd_is_scalar p fl
  refine ⟨z, fun q => ?_⟩
  let ql := E.symm q
  have hq : E ql = q := E.apply_symm_apply q
  calc
    f q = E (fl ql) := by simp [fl, hq]
    _ = E (z • ql) := by rw [hz]
    _ = z • q := by rw [qScalarEquiv_smul, hq]

private noncomputable def qEndEquiv {p : ℕ} [Fact p.Prime] :
    ℤ_[p] ≃+* AddMonoid.End (QpZp p) := by
  apply RingEquiv.ofBijective (Module.toAddMonoidEnd ℤ_[p] (QpZp p))
  constructor
  · intro z w h
    apply (GreenbergDualScalar.endEquiv p).injective
    apply AddMonoidHom.ext
    intro q
    let E := qScalarEquiv (p := p)
    have hh := congrArg (fun f : AddMonoid.End (QpZp p) => f (E q)) h
    change z • E q = w • E q at hh
    change z • q = w • q
    apply E.injective
    rw [qScalarEquiv_smul, qScalarEquiv_smul]
    exact hh
  · intro f
    obtain ⟨z, hz⟩ := q_end_is_scalar f
    refine ⟨z, ?_⟩
    apply AddMonoidHom.ext
    intro q
    exact (hz q).symm

private theorem q_primary {p : ℕ} [Fact p.Prime] (q : QpZp p) :
    ∃ n : ℕ, p ^ n • q = 0 := by
  let E := qScalarEquiv (p := p)
  obtain ⟨n, hn⟩ := GreenbergDualScalar.q_primary p (E.symm q)
  refine ⟨n, ?_⟩
  have hh := congrArg E hn
  simpa only [map_nsmul, map_zero, E.apply_symm_apply] using hh

private theorem q_divisible {p : ℕ} [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) (q : QpZp p) :
    ∃ y : QpZp p, n • y = q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      refine ⟨QuotientAddGroup.mk (x / n), ?_⟩
      rw [← QuotientAddGroup.mk_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

private noncomputable def vecEval {p : ℕ} [Fact p.Prime] (r : ℕ) (i : Fin r) :
    DiscreteDual p (Fin r → QpZp p) where
  toFun a := a i
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def vecSingle {p : ℕ} [Fact p.Prime] (r : ℕ) (i : Fin r) :
    QpZp p →+ (Fin r → QpZp p) where
  toFun q := Pi.single i q
  map_zero' := by funext j; simp [Pi.single_apply]
  map_add' a b := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

private theorem vec_dual_finite {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Module.Finite ℤ_[p] (DiscreteDual p (Fin r → QpZp p)) := by
  let L : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]]
      DiscreteDual p (Fin r → QpZp p) :=
    Fintype.linearCombination ℤ_[p] (vecEval r)
  apply Module.Finite.of_surjective L
  intro f
  have hcoeff (i : Fin r) : ∃ z : ℤ_[p], ∀ q : QpZp p,
      f (Pi.single i q) = z • q :=
    q_end_is_scalar (f.comp (vecSingle r i))
  choose z hz using hcoeff
  refine ⟨z, ?_⟩
  apply AddMonoidHom.ext
  intro a
  calc
    L z a = ∑ i : Fin r, z i • a i := by
      simp [L, Fintype.linearCombination_apply, vecEval]
    _ = ∑ i : Fin r, f (Pi.single i (a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hz i (a i)).symm
    _ = f a := by
      rw [← map_sum, Finset.univ_sum_single]

private noncomputable def dualPrecompEquiv {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    DiscreteDual p B →ₗ[ℤ_[p]] DiscreteDual p A where
  toFun f := f.comp e.toAddMonoidHom
  map_add' f g := by ext a; rfl
  map_smul' z f := by ext a; rfl

theorem dual_finite_of_vec {p : ℕ} [Fact p.Prime] (r : ℕ)
    {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p))) :
    Module.Finite ℤ_[p] (DiscreteDual p A) := by
  letI : Module.Finite ℤ_[p] (DiscreteDual p (Fin r → QpZp p)) :=
    vec_dual_finite r
  obtain ⟨e⟩ := hA
  apply Module.Finite.of_surjective (dualPrecompEquiv e)
  intro f
  refine ⟨f.comp e.symm.toAddMonoidHom, ?_⟩
  apply AddMonoidHom.ext
  intro a
  change f (e.symm (e a)) = f a
  rw [e.symm_apply_apply]

private theorem vec_primary {p : ℕ} [Fact p.Prime] (r : ℕ)
    (a : Fin r → QpZp p) : ∃ n : ℕ, p ^ n • a = 0 := by
  choose n hn using fun i => q_primary (a i)
  let N := Finset.univ.sup n
  refine ⟨N, funext fun i => ?_⟩
  have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  change p ^ N • a i = 0
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hi
  rw [hc, mul_nsmul, hn i, smul_zero]

private theorem primary_of_vec {p : ℕ} [Fact p.Prime] (r : ℕ)
    {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p))) (a : A) :
    ∃ n : ℕ, (p ^ n : ℤ) • a = 0 := by
  obtain ⟨e⟩ := hA
  obtain ⟨n, hn⟩ := vec_primary r (e a)
  refine ⟨n, ?_⟩
  apply e.injective
  rw [map_zsmul, map_zero]
  change ((p ^ n : ℕ) : ℤ) • e a = 0
  exact (Nat.cast_smul_eq_nsmul ℤ (p ^ n) (e a)).trans hn

private noncomputable def vecDualCoeff {p : ℕ} [Fact p.Prime] (r : ℕ)
    (f : DiscreteDual p (Fin r → QpZp p)) : Fin r → ℤ_[p] :=
  fun i => (qEndEquiv (p := p)).symm (f.comp (vecSingle r i))

private theorem vecDualCoeff_injective {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Function.Injective (vecDualCoeff (p := p) r) := by
  intro f g h
  apply AddMonoidHom.ext
  intro a
  have hi (i : Fin r) (q : QpZp p) :
      f (Pi.single i q) = g (Pi.single i q) := by
    have hh := congrFun h i
    have he := congrArg (qEndEquiv (p := p)) hh
    apply_fun (fun φ : AddMonoid.End (QpZp p) => φ q) at he
    simpa [vecDualCoeff] using he
  calc
    f a = f (∑ i : Fin r, Pi.single i (a i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i : Fin r, f (Pi.single i (a i)) := map_sum _ _ _
    _ = ∑ i : Fin r, g (Pi.single i (a i)) := by
      apply Finset.sum_congr rfl
      intro i _; exact hi i (a i)
    _ = g a := by rw [← map_sum, Finset.univ_sum_single]

private theorem vecDualCoeff_smul {p : ℕ} [Fact p.Prime] (r : ℕ)
    (z : ℤ_[p]) (f : DiscreteDual p (Fin r → QpZp p)) :
    vecDualCoeff r (z • f) = z • vecDualCoeff r f := by
  funext i
  apply (qEndEquiv (p := p)).injective
  apply AddMonoidHom.ext
  intro q
  have hl : (qEndEquiv (p := p) (vecDualCoeff r (z • f) i)) q =
      z • f (Pi.single i q) := by
    rw [show qEndEquiv (p := p) (vecDualCoeff r (z • f) i) =
        (z • f).comp (vecSingle r i) from
      (qEndEquiv (p := p)).apply_symm_apply _]
    rfl
  have hr : (qEndEquiv (p := p) ((z • vecDualCoeff r f) i)) q =
      z • f (Pi.single i q) := by
    change (qEndEquiv (p := p) (z * vecDualCoeff r f i)) q = _
    rw [map_mul]
    change z • ((qEndEquiv (p := p) (vecDualCoeff r f i)) q) = _
    rw [show qEndEquiv (p := p) (vecDualCoeff r f i) =
        f.comp (vecSingle r i) from
      (qEndEquiv (p := p)).apply_symm_apply _]
    rfl
  exact hl.trans hr.symm

private noncomputable def vecDualLinear {p : ℕ} [Fact p.Prime] (r : ℕ) :
    (Fin r → ℤ_[p]) →ₗ[ℤ_[p]]
      DiscreteDual p (Fin r → QpZp p) :=
  Fintype.linearCombination ℤ_[p] (vecEval r)

private theorem vecDualLinear_single {p : ℕ} [Fact p.Prime]
    (r : ℕ) (z : Fin r → ℤ_[p]) (i : Fin r) (q : QpZp p) :
    vecDualLinear r z (Pi.single i q) = z i • q := by
  simp [vecDualLinear, Fintype.linearCombination_apply, vecEval,
    Pi.single_apply]

private theorem vecDualCoeff_vecDualLinear {p : ℕ} [Fact p.Prime]
    (r : ℕ) (z : Fin r → ℤ_[p]) :
    vecDualCoeff r (vecDualLinear r z) = z := by
  funext i
  apply (qEndEquiv (p := p)).injective
  apply AddMonoidHom.ext
  intro q
  rw [show qEndEquiv (p := p) (vecDualCoeff r (vecDualLinear r z) i) =
      (vecDualLinear r z).comp (vecSingle r i) from
    (qEndEquiv (p := p)).apply_symm_apply _]
  exact vecDualLinear_single r z i q

private theorem vecDualLinear_bijective {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Function.Bijective (vecDualLinear (p := p) r) := by
  constructor
  · intro x y h
    have hc := congrArg (vecDualCoeff r) h
    simpa [vecDualCoeff_vecDualLinear] using hc
  · intro f
    refine ⟨vecDualCoeff r f, ?_⟩
    apply vecDualCoeff_injective r
    exact vecDualCoeff_vecDualLinear r _

noncomputable def vecDualLinearEquiv {p : ℕ} [Fact p.Prime] (r : ℕ) :
    (Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]]
      DiscreteDual p (Fin r → QpZp p) :=
  LinearEquiv.ofBijective (vecDualLinear r) (vecDualLinear_bijective r)

private theorem vec_zpCorank {p : ℕ} [Fact p.Prime] (r : ℕ) :
    zpCorank p (Fin r → QpZp p) = r := by
  unfold zpCorank
  rw [← (vecDualLinearEquiv (p := p) r).rank_eq, rank_fin_fun]
  simp

private noncomputable def dualPrecompLinearEquiv {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    DiscreteDual p B ≃ₗ[ℤ_[p]] DiscreteDual p A :=
  LinearEquiv.ofBijective (dualPrecompEquiv e) (by
    constructor
    · intro f g h
      apply AddMonoidHom.ext
      intro b
      have hb := congrArg (fun h : DiscreteDual p A => h (e.symm b)) h
      simpa [dualPrecompEquiv] using hb
    · intro f
      refine ⟨f.comp e.symm.toAddMonoidHom, ?_⟩
      apply AddMonoidHom.ext
      intro a
      change f (e.symm (e a)) = f a
      rw [e.symm_apply_apply])

theorem zpCorank_of_addEquiv_vec {p : ℕ} [Fact p.Prime]
    (r : ℕ) {A : Type} [AddCommGroup A]
    (e : A ≃+ (Fin r → QpZp p)) : zpCorank p A = r := by
  unfold zpCorank
  rw [← (dualPrecompLinearEquiv (p := p) e).rank_eq]
  exact vec_zpCorank r

private def qVecOneAddEquiv {p : ℕ} [Fact p.Prime] :
    QpZp p ≃+ (Fin 1 → QpZp p) where
  toFun q := fun _ => q
  invFun v := v 0
  left_inv := fun _ => rfl
  right_inv := by
    intro v
    funext i
    fin_cases i
    rfl
  map_add' := fun _ _ => rfl

private theorem q_zpCorank {p : ℕ} [Fact p.Prime] :
    zpCorank p (QpZp p) = 1 := by
  exact zpCorank_of_addEquiv_vec 1 qVecOneAddEquiv

theorem zpCorank_of_addEquiv_q {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (e : A ≃+ QpZp p) : zpCorank p A = 1 := by
  exact zpCorank_of_addEquiv_vec 1 (e.trans qVecOneAddEquiv)

theorem dual_finite_of_q {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (e : A ≃+ QpZp p) :
    Module.Finite ℤ_[p] (DiscreteDual p A) :=
  dual_finite_of_vec 1 ⟨e.trans qVecOneAddEquiv⟩


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212FiniteIndexDual.lean

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

theorem finite_dual_of_injective_with_cokernel_annihilator
    {p : ℕ} [Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module ℤ_[p] M]
    (r : ℕ) (f : M →ₗ[ℤ_[p]] (Fin r → ℤ_[p]))
    (hinj : Function.Injective f) :
    Module.Finite ℤ_[p] M := by
  letI : Module.Finite ℤ_[p] (Fin r → ℤ_[p]) := inferInstance
  exact Module.Finite.of_injective f hinj

theorem rank_of_injective_with_cokernel_annihilator
    {p : ℕ} [Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module ℤ_[p] M]
    (r : ℕ) (f : M →ₗ[ℤ_[p]] (Fin r → ℤ_[p]))
    (hinj : Function.Injective f)
    (c : ℤ_[p]) (hc : c ≠ 0)
    (hscale : ∀ v : Fin r → ℤ_[p], ∃ x : M, f x = c • v) :
    Module.rank ℤ_[p] M = r := by
  let L : Submodule ℤ_[p] (Fin r → ℤ_[p]) := LinearMap.range f
  have htors : Module.IsTorsion ℤ_[p] ((Fin r → ℤ_[p]) ⧸ L) := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ v =>
        refine ⟨⟨c, ?_⟩, ?_⟩
        · simpa only [mem_nonZeroDivisors_iff_ne_zero] using hc
        · obtain ⟨x, hx⟩ := hscale v
          rw [← Submodule.Quotient.mk_smul]
          change (Submodule.Quotient.mk (c • v) :
            (Fin r → ℤ_[p]) ⧸ L) = 0
          exact (Submodule.Quotient.mk_eq_zero L).2 ⟨x, hx⟩
  have hzero : Module.rank ℤ_[p] ((Fin r → ℤ_[p]) ⧸ L) = 0 :=
    rank_eq_zero_iff_isTorsion.mpr htors
  have hrange : Module.rank ℤ_[p] L = r := by
    have h := rank_quotient_add_rank_of_isDomain L
    rw [hzero, zero_add, rank_fin_fun] at h
    exact h
  calc
    Module.rank ℤ_[p] M = Module.rank ℤ_[p] L := by
      exact (LinearEquiv.ofInjective f hinj).rank_eq
    _ = r := hrange


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212FiniteKernelDual.lean

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

noncomputable def dualPrecompLinear {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : DiscreteDual p B →ₗ[ℤ_[p]] DiscreteDual p A where
  toFun g := g.comp f
  map_add' g h := by
    ext a
    rfl
  map_smul' c g := by
    ext a
    rfl

theorem dualPrecompLinear_injective {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) :
    Function.Injective (dualPrecompLinear (p := p) f) := by
  intro g h he
  apply AddMonoidHom.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  exact congrArg (fun k : DiscreteDual p A => k a) he

theorem finite_kernel_dual_scale_lift {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (r n : ℕ)
    (f : (Fin r → QpZp p) →+ A)
    (hf : Function.Surjective f)
    (hkill : ∀ v : Fin r → QpZp p, f v = 0 → n • v = 0)
    (g : DiscreteDual p (Fin r → QpZp p)) :
    ∃ h : DiscreteDual p A,
      dualPrecompLinear f h = (n : ℤ_[p]) • g := by
  let ng : DiscreteDual p (Fin r → QpZp p) := (n : ℤ_[p]) • g
  have hker : f.ker ≤ ng.ker := by
    intro v hv
    apply AddMonoidHom.mem_ker.mpr
    have hv0 : f v = 0 := AddMonoidHom.mem_ker.mp hv
    have hnv := hkill v hv0
    have hg : n • g v = 0 := by
      rw [← map_nsmul, hnv, map_zero]
    simpa only [Nat.cast_smul_eq_nsmul] using hg
  refine ⟨f.liftOfSurjective hf ⟨ng, hker⟩, ?_⟩
  apply AddMonoidHom.ext
  intro v
  change (f.liftOfSurjective hf ⟨ng, hker⟩) (f v) = ng v
  simp


theorem cofinite_corank_of_bounded_kernel_vector_surjection
    {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (r n : ℕ)
    (hn : n ≠ 0)
    (f : (Fin r → QpZp p) →+ A)
    (hf : Function.Surjective f)
    (hkill : ∀ v : Fin r → QpZp p, f v = 0 → n • v = 0) :
    IsZpCofinitelyGenerated p A ∧ zpCorank p A = r := by
  let D : DiscreteDual p A →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
    (vecDualLinearEquiv (p := p) r).symm.toLinearMap.comp
      (dualPrecompLinear f)
  have hDinj : Function.Injective D :=
    (vecDualLinearEquiv (p := p) r).symm.injective.comp
      (dualPrecompLinear_injective f hf)
  have hn0 : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn
  have hscale : ∀ z : Fin r → ℤ_[p], ∃ h : DiscreteDual p A,
      D h = (n : ℤ_[p]) • z := by
    intro z
    obtain ⟨h, hh⟩ := finite_kernel_dual_scale_lift r n f hf hkill
      (vecDualLinearEquiv (p := p) r z)
    refine ⟨h, ?_⟩
    change (vecDualLinearEquiv (p := p) r).symm
      (dualPrecompLinear f h) = _
    rw [hh, map_smul]
    simp
  constructor
  · exact finite_dual_of_injective_with_cokernel_annihilator r D hDinj
  · unfold zpCorank
    rw [rank_of_injective_with_cokernel_annihilator r D hDinj n hn0 hscale]
    simp


noncomputable def productQVectorAddEquiv {p : ℕ} [Fact p.Prime] (d : ℕ) :
    (QpZp p × (Fin d → QpZp p)) ≃+
      (Fin (d + 1) → QpZp p) :=
  (Fin.consLinearEquiv ℤ (fun _ : Fin (d + 1) => QpZp p)).toAddEquiv

theorem cofinite_corank_of_bounded_kernel_product_surjection
    {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (d n : ℕ)
    (hn : n ≠ 0)
    (f : (QpZp p × (Fin d → QpZp p)) →+ A)
    (hf : Function.Surjective f)
    (hkill : ∀ v : QpZp p × (Fin d → QpZp p),
      f v = 0 → n • v = 0) :
    IsZpCofinitelyGenerated p A ∧ zpCorank p A = d + 1 := by
  let g : (Fin (d + 1) → QpZp p) →+ A :=
    f.comp (productQVectorAddEquiv d).symm.toAddMonoidHom
  have hg : Function.Surjective g :=
    hf.comp (productQVectorAddEquiv d).symm.surjective
  have hkill' : ∀ v : Fin (d + 1) → QpZp p,
      g v = 0 → n • v = 0 := by
    intro v hv
    apply (productQVectorAddEquiv d).symm.injective
    rw [map_zero, map_nsmul]
    exact hkill _ hv
  exact cofinite_corank_of_bounded_kernel_vector_surjection
    (d + 1) n hn g hg hkill'


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212QpZpScalar.lean

set_option autoImplicit false

namespace NT0212QpZpScalar

open LeanNTBench.Iwasawa

theorem rational_padic_representation (p : ℕ) [Fact p.Prime]
    (x : ℚ_[p]) :
    ∃ (n : ℕ) (a : ℤ),
      x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n ∈ PadicInt.subring p := by
  let v : ℤ := Padic.valuation x
  let n : ℕ := Int.natAbs (min v 0)
  have hn : 0 ≤ v + (n : ℤ) := by
    simp only [n]
    omega
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : 0 ≤ Padic.valuation (x * (p : ℚ_[p]) ^ n) := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Padic.valuation_mul hx (pow_ne_zero _ hp0),
        Padic.valuation_pow]
      simpa [Padic.valuation_natCast, padicValNat_self] using hn
  have hint : x * (p : ℚ_[p]) ^ n ∈ PadicInt.subring p :=
    (Padic.norm_le_one_iff_val_nonneg _).2 hval
  let z : ℤ_[p] := ⟨_, hint⟩
  let a : ℤ := ((PadicInt.toZModPow n) z).val
  have hmod : PadicInt.toZModPow n z = PadicInt.toZModPow n (a : ℤ_[p]) := by
    simp [a]
  have hdiv : z - (a : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simpa only [map_sub, sub_eq_zero] using hmod
  have hnorm : ‖(z : ℚ_[p]) - (a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 hdiv
  refine ⟨n, a, ?_⟩
  rw [PadicInt.mem_subring_iff]
  have hrew : x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n =
      ((z : ℚ_[p]) - (a : ℚ_[p])) / (p : ℚ_[p]) ^ n := by
    dsimp [z]
    field_simp [hp0]
  rw [hrew, norm_div, Padic.norm_p_pow]
  have hpPos : 0 < (p : ℝ) ^ (-(n : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  exact (div_le_iff₀ hpPos).2 (by simpa using hnorm)


noncomputable def pPowerRationalClass (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ →+ QpZp p where
  toFun a := QuotientAddGroup.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n)
  map_zero' := by simp
  map_add' a b := by
    change QuotientAddGroup.mk (((a + b : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
      QuotientAddGroup.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) +
        QuotientAddGroup.mk ((b : ℚ_[p]) / (p : ℚ_[p]) ^ n)
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring

theorem pPowerRationalClass_joint_surjective (p : ℕ) [Fact p.Prime]
    (q : QpZp p) :
    ∃ n : ℕ, ∃ a : ℤ, pPowerRationalClass p n a = q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      obtain ⟨n, a, ha⟩ := rational_padic_representation p x
      refine ⟨n, a, ?_⟩
      change QuotientAddGroup.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        QuotientAddGroup.mk x
      apply QuotientAddGroup.eq.mpr
      change -((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) + x ∈
        PadicInt.Coe.ringHom.range.toAddSubgroup
      have hmem : x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n ∈
          PadicInt.Coe.ringHom.range.toAddSubgroup := ⟨⟨_, ha⟩, rfl⟩
      simpa only [sub_eq_add_neg, add_comm] using hmem


theorem pPowerRationalClass_transition (p : ℕ) [Fact p.Prime]
    (n : ℕ) (a : ℤ) :
    pPowerRationalClass p n a =
      pPowerRationalClass p (n + 1) (p * a) := by
  change QuotientAddGroup.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
    QuotientAddGroup.mk (((p * a : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 1))
  congr 1
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [pow_succ]
  field_simp [hp0]


theorem pPowerRationalClass_zero_iff (p : ℕ) [Fact p.Prime]
    (n : ℕ) (a : ℤ) :
    pPowerRationalClass p n a = 0 ↔ (p ^ n : ℤ) ∣ a := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change QuotientAddGroup.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    change (a : ℚ_[p]) / (p : ℚ_[p]) ^ n ∈
      PadicInt.Coe.ringHom.range.toAddSubgroup at h
    obtain ⟨z, hz⟩ := h
    have hnorm : ‖(a : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [← hz]
      exact z.property
    have hpadic : 0 ≤ Padic.valuation ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) :=
      (Padic.norm_le_one_iff_val_nonneg _).1 hnorm
    by_cases ha : a = 0
    · simp [ha]
    · have hac : (a : ℚ_[p]) ≠ 0 := by exact_mod_cast ha
      have hp0 : (p : ℚ_[p]) ≠ 0 := by
        exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hv : (n : ℤ) ≤ padicValInt p a := by
        rw [div_eq_mul_inv,
          Padic.valuation_mul hac (inv_ne_zero (pow_ne_zero _ hp0)),
          Padic.valuation_inv, Padic.valuation_pow,
          Padic.valuation_natCast, padicValNat_self,
          Padic.valuation_intCast] at hpadic
        simpa using hpadic
      exact (padicValInt_dvd_iff n a).2
        (Or.inr (by exact_mod_cast hv))
  · intro h
    obtain ⟨b, hb⟩ := h
    refine ⟨(b : ℤ_[p]), ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    change ((b : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) / (p : ℚ_[p]) ^ n
    rw [hb]
    push_cast
    field_simp [hp0]


noncomputable def padicPowerClass (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p] →+ QpZp p where
  toFun z := QuotientAddGroup.mk (((z : ℚ_[p]) / (p : ℚ_[p]) ^ n))
  map_zero' := by simp
  map_add' z w := by
    change QuotientAddGroup.mk (((z + w : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
      QuotientAddGroup.mk ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n) +
        QuotientAddGroup.mk ((w : ℚ_[p]) / (p : ℚ_[p]) ^ n)
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring

theorem padicPowerClass_joint_surjective (p : ℕ) [Fact p.Prime]
    (q : QpZp p) :
    ∃ n : ℕ, ∃ z : ℤ_[p], padicPowerClass p n z = q := by
  obtain ⟨n, a, ha⟩ := pPowerRationalClass_joint_surjective p q
  exact ⟨n, (a : ℤ_[p]), by simpa [padicPowerClass,
    pPowerRationalClass] using ha⟩

theorem padicPowerClass_transition (p : ℕ) [Fact p.Prime]
    (n : ℕ) (z : ℤ_[p]) :
    padicPowerClass p n z = padicPowerClass p (n + 1) (p * z) := by
  change QuotientAddGroup.mk ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
    QuotientAddGroup.mk (((p * z : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 1))
  congr 1
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [pow_succ]
  field_simp [hp0]


theorem padicPowerClass_zero_iff (p : ℕ) [Fact p.Prime]
    (n : ℕ) (z : ℤ_[p]) :
    padicPowerClass p n z = 0 ↔
      ∃ w : ℤ_[p], z = (p : ℤ_[p]) ^ n * w := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change QuotientAddGroup.mk ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, PadicInt.ext ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    change (w : ℚ_[p]) = (z : ℚ_[p]) / (p : ℚ_[p]) ^ n at hw
    push_cast
    rw [hw]
    field_simp [hp0]
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    change (w : ℚ_[p]) = (z : ℚ_[p]) / (p : ℚ_[p]) ^ n
    have hp0 : (p : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [hw]
    push_cast
    field_simp [hp0]


theorem padicPowerClass_transition_iter (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (z : ℤ_[p]) :
    padicPowerClass p n z =
      padicPowerClass p (n + k) ((p : ℤ_[p]) ^ k * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        padicPowerClass p n z =
            padicPowerClass p (n + k) ((p : ℤ_[p]) ^ k * z) := ih
        _ = padicPowerClass p ((n + k) + 1)
            ((p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * z)) :=
              padicPowerClass_transition p (n + k) _
        _ = padicPowerClass p (n + (k + 1))
            ((p : ℤ_[p]) ^ (k + 1) * z) := by
              simp only [Nat.add_succ, pow_succ]
              ring


noncomputable def vectorPadicPowerClass (p : ℕ) [Fact p.Prime]
    (d n : ℕ) : (Fin d → ℤ_[p]) →+ (Fin d → QpZp p) where
  toFun z i := padicPowerClass p n (z i)
  map_zero' := by funext i; exact map_zero (padicPowerClass p n)
  map_add' z w := by
    funext i
    exact map_add (padicPowerClass p n) (z i) (w i)

theorem vectorPadicPowerClass_joint_surjective (p : ℕ) [Fact p.Prime]
    (d : ℕ) (q : Fin d → QpZp p) :
    ∃ n : ℕ, ∃ z : Fin d → ℤ_[p], vectorPadicPowerClass p d n z = q := by
  choose n z hz using fun i : Fin d => padicPowerClass_joint_surjective p (q i)
  let N := Finset.univ.sup n
  refine ⟨N, (fun i => (p : ℤ_[p]) ^ (N - n i) * z i), ?_⟩
  funext i
  have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  have h := padicPowerClass_transition_iter p (n i) (N - n i) (z i)
  rw [Nat.add_sub_of_le hi] at h
  exact h.symm.trans (hz i)


theorem vectorPadicPowerClass_zero_iff (p : ℕ) [Fact p.Prime]
    (d n : ℕ) (z : Fin d → ℤ_[p]) :
    vectorPadicPowerClass p d n z = 0 ↔
      ∃ w : Fin d → ℤ_[p], z = (p : ℤ_[p]) ^ n • w := by
  constructor
  · intro h
    have hi (i : Fin d) : ∃ w : ℤ_[p],
        z i = (p : ℤ_[p]) ^ n * w := by
      apply (padicPowerClass_zero_iff p n (z i)).1
      exact congrFun h i
    choose w hw using hi
    refine ⟨w, funext fun i => ?_⟩
    exact hw i
  · rintro ⟨w, rfl⟩
    funext i
    exact (padicPowerClass_zero_iff p n _).2 ⟨w i, rfl⟩


theorem pPowerRationalClass_transition_iter (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (a : ℤ) :
    pPowerRationalClass p n a =
      pPowerRationalClass p (n + k) ((p ^ k : ℤ) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        pPowerRationalClass p n a =
            pPowerRationalClass p (n + k) ((p ^ k : ℤ) * a) := ih
        _ = pPowerRationalClass p ((n + k) + 1)
            ((p : ℤ) * ((p ^ k : ℤ) * a)) :=
              pPowerRationalClass_transition p (n + k) _
        _ = pPowerRationalClass p (n + (k + 1))
            ((p ^ (k + 1) : ℤ) * a) := by
              simp only [Nat.add_succ, pow_succ]
              ring

theorem vectorPadicPowerClass_transition_iter (p : ℕ) [Fact p.Prime]
    (d n k : ℕ) (z : Fin d → ℤ_[p]) :
    vectorPadicPowerClass p d n z =
      vectorPadicPowerClass p d (n + k) ((p : ℤ_[p]) ^ k • z) := by
  funext i
  exact padicPowerClass_transition_iter p n k (z i)

noncomputable def productPowerClass (p : ℕ) [Fact p.Prime]
    (d n : ℕ) : (ℤ × (Fin d → ℤ_[p])) →+
      (QpZp p × (Fin d → QpZp p)) where
  toFun a := (pPowerRationalClass p n a.1,
    vectorPadicPowerClass p d n a.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    rfl

theorem productPowerClass_joint_surjective (p : ℕ) [Fact p.Prime]
    (d : ℕ) (q : QpZp p × (Fin d → QpZp p)) :
    ∃ n : ℕ, ∃ z : ℤ × (Fin d → ℤ_[p]), productPowerClass p d n z = q := by
  obtain ⟨n, a, ha⟩ := pPowerRationalClass_joint_surjective p q.1
  obtain ⟨m, b, hb⟩ := vectorPadicPowerClass_joint_surjective p d q.2
  refine ⟨n + m, ((p ^ m : ℤ) * a, (p : ℤ_[p]) ^ n • b), ?_⟩
  apply Prod.ext
  · exact (pPowerRationalClass_transition_iter p n m a).symm.trans ha
  · have h := vectorPadicPowerClass_transition_iter p d m n b
    rw [Nat.add_comm m n] at h
    exact h.symm.trans hb


theorem productPowerClass_zero_iff (p : ℕ) [Fact p.Prime]
    (d n : ℕ) (z : ℤ × (Fin d → ℤ_[p])) :
    productPowerClass p d n z = 0 ↔
      ∃ w : ℤ × (Fin d → ℤ_[p]),
        z = ((p ^ n : ℤ) * w.1, (p : ℤ_[p]) ^ n • w.2) := by
  constructor
  · intro hz
    have hz1 : pPowerRationalClass p n z.1 = 0 := congrArg Prod.fst hz
    have hz2 : vectorPadicPowerClass p d n z.2 = 0 := congrArg Prod.snd hz
    obtain ⟨a, ha⟩ := (pPowerRationalClass_zero_iff p n z.1).1 hz1
    obtain ⟨b, hb⟩ := (vectorPadicPowerClass_zero_iff p d n z.2).1 hz2
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨w, hw⟩
    apply Prod.ext
    · exact (pPowerRationalClass_zero_iff p n z.1).2
        ⟨w.1, congrArg Prod.fst hw⟩
    · exact (vectorPadicPowerClass_zero_iff p d n z.2).2
        ⟨w.2, congrArg Prod.snd hw⟩


theorem productPowerClass_transition_iter (p : ℕ) [Fact p.Prime]
    (d n k : ℕ) (z : ℤ × (Fin d → ℤ_[p])) :
    productPowerClass p d n z =
      productPowerClass p d (n + k)
        ((p ^ k : ℤ) * z.1, (p : ℤ_[p]) ^ k • z.2) := by
  apply Prod.ext
  · exact pPowerRationalClass_transition_iter p n k z.1
  · exact vectorPadicPowerClass_transition_iter p d n k z.2


theorem productPowerClass_eq_iff_common_zero (p : ℕ) [Fact p.Prime]
    (d n m : ℕ) (x y : ℤ × (Fin d → ℤ_[p])) :
    productPowerClass p d n x = productPowerClass p d m y ↔
      productPowerClass p d (n + m)
        ((p ^ m : ℤ) * x.1 - (p ^ n : ℤ) * y.1,
          (p : ℤ_[p]) ^ m • x.2 - (p : ℤ_[p]) ^ n • y.2) = 0 := by
  rw [productPowerClass_transition_iter p d n m x,
    productPowerClass_transition_iter p d m n y]
  rw [Nat.add_comm m n]
  let z : ℤ × (Fin d → ℤ_[p]) :=
    ((p ^ m : ℤ) * x.1, (p : ℤ_[p]) ^ m • x.2)
  let w : ℤ × (Fin d → ℤ_[p]) :=
    ((p ^ n : ℤ) * y.1, (p : ℤ_[p]) ^ n • y.2)
  change productPowerClass p d (n + m) z =
      productPowerClass p d (n + m) w ↔
    productPowerClass p d (n + m) (z - w) = 0
  rw [map_sub, sub_eq_zero]


end NT0212QpZpScalar

-- Source: .workspace/tmp/NT0212OtherPrimePrincipalUnits.lean

noncomputable section
namespace NT0212OtherPrimePrincipalUnits

theorem principal_unit_pow_surjective (R : Type*) [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (p : ℕ) (hp : IsUnit (p : R))
    (x : Rˣ) (hx : IsLocalRing.residue R (x : R) = 1) :
    ∃ y : Rˣ, y ^ p = x ∧ IsLocalRing.residue R (y : R) = 1 := by
  let f : Polynomial R := Polynomial.X ^ p - Polynomial.C (x : R)
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    simpa using hp.ne_zero
  have hmonic : f.Monic := by
    exact Polynomial.monic_X_pow_sub_C _ hp0
  have heval : f.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    simp [f, hx]
  have hderiv : IsUnit (f.derivative.eval 1) := by
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.eval_mul, Polynomial.eval_pow] using hp
  have hderiv' : IsUnit (IsLocalRing.residue R (f.derivative.eval 1)) :=
    hderiv.map (IsLocalRing.residue R)
  obtain ⟨y, hy, hyres⟩ := HenselianRing.is_henselian f hmonic 1 heval hderiv'
  have hyunit : IsUnit y := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit y).mp
    have hres : IsLocalRing.residue R y = 1 := by
      have := (IsLocalRing.residue_eq_zero_iff _).mpr hyres
      simpa only [map_sub, map_one, sub_eq_zero] using this
    simp [hres]
  let u : Rˣ := hyunit.unit
  refine ⟨u, ?_, ?_⟩
  · apply Units.ext
    have hy' : y ^ p = (x : R) := by
      apply sub_eq_zero.mp
      simpa [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow] using hy
    simpa [u] using hy'
  · have := (IsLocalRing.residue_eq_zero_iff _).mpr hyres
    simpa only [u, IsUnit.unit_spec, map_sub, map_one, sub_eq_zero] using this


theorem finite_group_eventual_power_root {G : Type*} [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (x : G) :
    ∃ m : ℕ, ∀ n : ℕ, ∃ y : G,
      y ^ (p ^ (n + m)) = x ^ (p ^ m) := by
  letI : Fintype G := Fintype.ofFinite G
  have hxorder : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  obtain ⟨m, c, hc, horder⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hxorder p (Fact.out : p.Prime).ne_one
  have hcoprime : p.Coprime c :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hc
  let H : Subgroup G := Subgroup.zpowers (x ^ (p ^ m))
  have hHcard : Nat.card H = c := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
    rw [orderOf_pow_of_dvd (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · rw [horder]
      exact Nat.mul_div_cancel_left c (pow_pos (Fact.out : p.Prime).pos m)
    · rw [horder]
      exact dvd_mul_right _ _
  refine ⟨m, fun n => ?_⟩
  have hHcoprime : (Nat.card H).Coprime (p ^ (n + m)) := by
    rw [hHcard]
    exact hcoprime.symm.pow_right _
  obtain ⟨y, hy⟩ := (Nat.Coprime.pow_left_bijective hHcoprime).2
    ⟨x ^ (p ^ m), Subgroup.mem_zpowers _⟩
  exact ⟨y.1, congrArg Subtype.val hy⟩


theorem principal_unit_pow_power_surjective (R : Type*) [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (p : ℕ) (hp : IsUnit (p : R)) (x : Rˣ)
    (hx : IsLocalRing.residue R (x : R) = 1) (n : ℕ) :
    ∃ y : Rˣ, y ^ (p ^ n) = x ∧ IsLocalRing.residue R (y : R) = 1 := by
  induction n with
  | zero => exact ⟨x, by simp, hx⟩
  | succ n ih =>
      obtain ⟨u, hu, hures⟩ := ih
      obtain ⟨y, hy, hyres⟩ := principal_unit_pow_surjective R p hp u hures
      refine ⟨y, ?_, hyres⟩
      rw [pow_succ', pow_mul, hy, hu]

theorem unit_eventual_power_root (R : Type*) [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [Finite (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : R)) (x : Rˣ) :
    ∃ m : ℕ, ∀ n : ℕ, ∃ y : Rˣ,
      y ^ (p ^ (n + m)) = x ^ (p ^ m) := by
  let ρ : Rˣ →* (IsLocalRing.ResidueField R)ˣ :=
    Units.map (IsLocalRing.residue R).toMonoidHom
  have hρsurj : Function.Surjective ρ :=
    IsLocalRing.surjective_units_map_of_local_ringHom _
      Ideal.Quotient.mk_surjective (inferInstanceAs (IsLocalHom (IsLocalRing.residue R)))
  obtain ⟨m, hm⟩ := finite_group_eventual_power_root p (ρ x)
  refine ⟨m, fun n => ?_⟩
  obtain ⟨r, hr⟩ := hm n
  obtain ⟨z, hz⟩ := hρsurj r
  let w : Rˣ := x ^ (p ^ m) * (z ^ (p ^ (n + m)))⁻¹
  have hw : IsLocalRing.residue R (w : R) = 1 := by
    have hρw : ρ w = 1 := by
      simp [w, map_mul, map_pow, hz, ← hr]
    exact congrArg Units.val hρw
  obtain ⟨u, hu, _⟩ := principal_unit_pow_power_surjective R p hp w hw (n + m)
  refine ⟨u * z, ?_⟩
  rw [mul_pow, hu]
  simp [w]


theorem lift_residue_p_power_torsion (R : Type*) [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (p : ℕ) (hp : IsUnit (p : R)) (m : ℕ)
    (r : (IsLocalRing.ResidueField R)ˣ) (hr : r ^ (p ^ m) = 1) :
    ∃ t : Rˣ, t ^ (p ^ m) = 1 ∧
      Units.map (IsLocalRing.residue R).toMonoidHom t = r := by
  let ρ : Rˣ →* (IsLocalRing.ResidueField R)ˣ :=
    Units.map (IsLocalRing.residue R).toMonoidHom
  have hρsurj : Function.Surjective ρ :=
    IsLocalRing.surjective_units_map_of_local_ringHom _
      Ideal.Quotient.mk_surjective (inferInstanceAs (IsLocalHom (IsLocalRing.residue R)))
  obtain ⟨a, ha⟩ := hρsurj r
  let f : Polynomial R := Polynomial.X ^ (p ^ m) - 1
  have hp0 : p ^ m ≠ 0 := pow_ne_zero _ (by
    intro h
    have hh : (p : R) = 0 := by simp [h]
    exact hp.ne_zero hh)
  have hmonic : f.Monic := by
    simpa [f] using (Polynomial.monic_X_pow_sub_C (1 : R) hp0)
  have heval : f.eval (a : R) ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [map_sub, map_pow, map_one]
    change ((ρ a : IsLocalRing.ResidueField R) ^ (p ^ m)) - 1 = 0
    rw [ha]
    have hrval : (r : IsLocalRing.ResidueField R) ^ (p ^ m) = 1 := by
      simpa using congrArg Units.val hr
    rw [hrval, sub_self]
  have hderiv : IsUnit (f.derivative.eval (a : R)) := by
    have hn : IsUnit ((p ^ m : ℕ) : R) := by
      simpa only [Nat.cast_pow] using hp.pow m
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.eval_mul, Polynomial.eval_pow] using
      hn.mul (a.isUnit.pow (p ^ m - 1))
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian f hmonic (a : R) heval
    (hderiv.map (IsLocalRing.residue R))
  have hbunit : IsUnit b := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit b).mp
    have heq : IsLocalRing.residue R b = IsLocalRing.residue R (a : R) := by
      have := (IsLocalRing.residue_eq_zero_iff _).mpr hba
      simpa only [map_sub, sub_eq_zero] using this
    rw [heq]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (a : R)).mpr a.isUnit
  let t : Rˣ := hbunit.unit
  refine ⟨t, ?_, ?_⟩
  · apply Units.ext
    have hroot : b ^ (p ^ m) = 1 := by
      apply sub_eq_zero.mp
      simpa [f, Polynomial.IsRoot] using hb
    simpa [t] using hroot
  · apply Units.ext
    have heq : IsLocalRing.residue R b = IsLocalRing.residue R (a : R) := by
      have := (IsLocalRing.residue_eq_zero_iff _).mpr hba
      simpa only [map_sub, sub_eq_zero] using this
    simpa [ρ, t, ← ha] using heq


theorem unit_pow_times_p_power_torsion (R : Type*) [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [Finite (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : R)) (x : Rˣ) (n : ℕ) :
    ∃ m : ℕ, ∃ y t : Rˣ, t ^ (p ^ m) = 1 ∧
      x = y ^ (p ^ n) * t := by
  let ρ : Rˣ →* (IsLocalRing.ResidueField R)ˣ :=
    Units.map (IsLocalRing.residue R).toMonoidHom
  have hρsurj : Function.Surjective ρ :=
    IsLocalRing.surjective_units_map_of_local_ringHom _
      Ideal.Quotient.mk_surjective (inferInstanceAs (IsLocalHom (IsLocalRing.residue R)))
  obtain ⟨m, hm⟩ := finite_group_eventual_power_root p (ρ x)
  obtain ⟨r, hr⟩ := hm n
  obtain ⟨z, hz⟩ := hρsurj r
  let tR : (IsLocalRing.ResidueField R)ˣ := (ρ x) * (ρ z ^ (p ^ n))⁻¹
  have htRpow : tR ^ (p ^ m) = 1 := by
    have hpow : (ρ z ^ (p ^ n)) ^ (p ^ m) = (ρ x) ^ (p ^ m) := by
      rw [← pow_mul, ← pow_add, hz]
      simpa [Nat.add_comm] using hr
    simp [tR, mul_pow, hpow]
  obtain ⟨t, ht, htρ⟩ := lift_residue_p_power_torsion R p hp m tR htRpow
  let w : Rˣ := x * (z ^ (p ^ n) * t)⁻¹
  have hw : IsLocalRing.residue R (w : R) = 1 := by
    have hρw : ρ w = 1 := by
      change ρ x * (ρ (z ^ (p ^ n) * t))⁻¹ = 1
      rw [map_mul, map_pow, htρ]
      dsimp [tR]
      simp only [mul_inv_rev, inv_inv]
      calc
        ρ x * (ρ z ^ (p ^ n) * (ρ x)⁻¹ * (ρ z ^ (p ^ n))⁻¹) =
            ρ x * (ρ x)⁻¹ := by
              rw [mul_comm (ρ z ^ (p ^ n)) (ρ x)⁻¹]
              simp [mul_assoc]
        _ = 1 := mul_inv_cancel _
    exact congrArg Units.val hρw
  obtain ⟨u, hu, _⟩ := principal_unit_pow_power_surjective R p hp w hw n
  refine ⟨m, u * z, t, ht, ?_⟩
  rw [mul_pow, hu]
  dsimp [w]
  group


theorem dvr_fraction_field_decomposition {K : Type*} [Field K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O] :
    ∃ π : Kˣ, ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖK : (ϖ : K) ≠ 0 := by exact_mod_cast hϖ.ne_zero
  let π : Kˣ := Units.mk0 (ϖ : K) hϖK
  refine ⟨π, fun x => ?_⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective O (x : K)
  have hb0 : b ≠ 0 := (nonZeroDivisors.ne_zero hb)
  have ha0 : a ≠ 0 := by
    intro h
    have hx0 : (x : K) = 0 := by
      have hh : (0 : K) = (x : K) := by simpa [h] using hab
      exact hh.symm
    exact x.ne_zero hx0
  obtain ⟨j, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨k, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine ⟨(j : ℤ) - (k : ℤ), u * w⁻¹, ?_⟩
  apply Units.ext
  rw [zpow_sub, zpow_natCast, zpow_natCast]
  rw [hu, hw] at hab
  simp only [O.algebraMap_apply, map_mul, map_pow] at hab
  simp only [Units.val_mul]
  simp [π, O.algebraMap_apply, ← hab, div_eq_mul_inv, mul_inv_rev]
  ring



theorem dvr_uniformizer_units_disjoint {K : Type*} [Field K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (z : ℤ) (u : Oˣ)
    (h : (Units.mk0 (ϖ : K) (by exact_mod_cast hϖ.ne_zero)) ^ z =
      Units.map (algebraMap O K).toMonoidHom u) : z = 0 := by
  let v := O.valuation
  have hϖval : v (ϖ : K) < 1 := by
    apply (O.valuation_lt_one_iff ϖ).mp
    simpa [IsLocalRing.mem_maximalIdeal] using hϖ.not_isUnit
  have huval : v ((u : O) : K) = 1 := O.valuation_unit u
  have hv : v (ϖ : K) ^ z = 1 := by
    have hh := congrArg (fun a : Kˣ => v (a : K)) h
    simpa [v, map_zpow₀, huval] using hh
  have hϖne : v (ϖ : K) ≠ 0 := (v.ne_zero_iff).mpr (by exact_mod_cast hϖ.ne_zero)
  have hlt : (Units.mk0 (v (ϖ : K)) hϖne : O.ValueGroupˣ) < 1 := by
    exact_mod_cast hϖval
  have hv' : (Units.mk0 (v (ϖ : K)) hϖne : O.ValueGroupˣ) ^ z = 1 := by
    apply Units.ext
    simpa using hv
  exact (zpow_right_strictAnti hlt).injective (by simpa using hv')


theorem dvr_fraction_field_decomposition_unique {K : Type*} [Field K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O] :
    ∃ π : Kˣ,
      (∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
        x = π ^ z * Units.map (algebraMap O K).toMonoidHom u) ∧
      (∀ z : ℤ, ∀ u : Oˣ,
        π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0) := by
  obtain ⟨π, hπ⟩ := dvr_fraction_field_decomposition O
  let v := O.valuation
  have hπne : v (π : K) ≠ 0 := (v.ne_zero_iff).mpr π.ne_zero
  have hπval : v (π : K) ≠ 1 := by
    intro hh
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hϖlt : v (ϖ : K) < 1 := by
      apply (O.valuation_lt_one_iff ϖ).mp
      simpa [IsLocalRing.mem_maximalIdeal] using hϖ.not_isUnit
    let ϖu : Kˣ := Units.mk0 (ϖ : K) (by exact_mod_cast hϖ.ne_zero)
    obtain ⟨z, u, hu⟩ := hπ ϖu
    have hϖeq := congrArg (fun a : Kˣ => v (a : K)) hu
    have hunit : v ((u : O) : K) = 1 := O.valuation_unit u
    have heq : v (ϖ : K) = 1 := by
      simpa [ϖu, v, map_zpow₀, hh, hunit] using hϖeq
    exact (ne_of_lt hϖlt) heq
  refine ⟨π, hπ, fun z u hz => ?_⟩
  have hunit : v ((u : O) : K) = 1 := O.valuation_unit u
  have hv : v (π : K) ^ z = 1 := by
    have hh := congrArg (fun a : Kˣ => v (a : K)) hz
    simpa [v, map_zpow₀, hunit] using hh
  let a : O.ValueGroupˣ := Units.mk0 (v (π : K)) hπne
  have ha : a ≠ 1 := by
    intro h
    exact hπval (congrArg Units.val h)
  have hv' : a ^ z = 1 := by
    apply Units.ext
    simpa [a] using hv
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · exact (zpow_right_strictAnti hlt).injective (by simpa using hv')
  · exact (zpow_right_strictMono hgt).injective (by simpa using hv')




theorem dvr_fraction_field_power_torsion_decomposition {K : Type*} [Field K]
    (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [HenselianRing O (IsLocalRing.maximalIdeal O)]
    [Finite (IsLocalRing.ResidueField O)]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : O)) :
    ∃ π : Kˣ, ∀ x : Kˣ, ∀ n : ℕ,
      ∃ z : ℤ, ∃ y t : Kˣ,
        (∃ m : ℕ, t ^ (p ^ m) = 1) ∧ x = π ^ z * y ^ (p ^ n) * t := by
  obtain ⟨π, hπ⟩ := dvr_fraction_field_decomposition O
  refine ⟨π, fun x n => ?_⟩
  obtain ⟨z, u, hu⟩ := hπ x
  obtain ⟨m, a, b, hb, hub⟩ := unit_pow_times_p_power_torsion O p hp u n
  let ι : Oˣ →* Kˣ := Units.map (algebraMap O K).toMonoidHom
  refine ⟨z, ι a, ι b, ⟨m, ?_⟩, ?_⟩
  · rw [← map_pow, hb, map_one]
  · rw [hu, hub]
    simp [ι, map_mul, map_pow, mul_assoc]




open scoped NormedField NNReal Valued

theorem finite_extension_unit_eventual_power_root {l p : ℕ}
    [Fact l.Prime] [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (Padic l) K] [FiniteDimensional (Padic l) K]
    (hne : p ≠ l) :
    ∃ O : ValuationSubring K,
      IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) ∧
      (∀ x : Oˣ, IsLocalRing.residue O (x : O) = 1 →
        ∃ y : Oˣ, y ^ p = x ∧ IsLocalRing.residue O (y : O) = 1) ∧
      (∀ x : Oˣ, ∃ m : ℕ, ∀ n : ℕ, ∃ y : Oˣ,
        y ^ (p ^ (n + m)) = x ^ (p ^ m)) ∧
      (∀ x : Oˣ, ∀ n : ℕ, ∃ m : ℕ, ∃ y t : Oˣ,
        t ^ (p ^ m) = 1 ∧ x = y ^ (p ^ n) * t) ∧
      (∃ π : Kˣ,
        (∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
          x = π ^ z * Units.map (algebraMap O K).toMonoidHom u) ∧
        (∀ z : ℤ, ∀ u : Oˣ,
          π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0)) := by
  letI : Algebra.IsAlgebraic (Padic l) K := Algebra.IsAlgebraic.of_finite _ _
  letI : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField (Padic l) K
  letI : NormedAlgebra (Padic l) K := spectralNorm.normedAlgebra (Padic l) K
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra (Padic l)
  haveI : LocallyCompactSpace K :=
    LocallyCompactSpace.of_finiteDimensional_of_complete (Padic l) K
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace (Padic l)
  let v : Valuation K ℝ≥0 := NormedField.valuation
  let O : ValuationSubring K := v.valuationSubring
  have hpCoprime : l.Coprime p := by
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : l.Prime)).mpr
      (fun h => hne ((Nat.dvd_prime (Fact.out : p.Prime)).mp h |>.resolve_left
        (Fact.out : l.Prime).ne_one).symm)
  have hpNorm : ‖(p : K)‖ = 1 := by
    rw [show (p : K) = algebraMap (Padic l) K (p : Padic l) by simp]
    exact (norm_algebraMap' K (p : Padic l)).trans
      (Padic.norm_natCast_eq_one_iff.mpr hpCoprime)
  have hpUnit : IsUnit (p : O) := by
    apply (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mpr
    change v (p : K) = 1
    apply NNReal.coe_inj.mp
    simpa [v, NormedField.valuation_apply] using hpNorm
  have hR : Valuation.RankOne v := inferInstance
  let nK : NontriviallyNormedField K := inferInstance
  letI : Valued K ℝ≥0 := NormedField.toValued
  letI : NontriviallyNormedField K := nK
  letI : Valuation.RankOne (Valued.v : Valuation K ℝ≥0) := hR
  let nK' : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℝ≥0
  have hP' : @ProperSpace K nK'.toNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing.toPseudoMetricSpace := by
    letI : NontriviallyNormedField K := nK'
    letI : LocallyCompactSpace K := inferInstance
    exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hprops : CompleteSpace K ∧ IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) := by
    simpa only [O, v] using
      (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
        (K := K)).mp hP'
  letI : CompleteSpace K := hprops.1
  letI : IsDiscreteValuationRing O := hprops.2.1
  letI : Finite (IsLocalRing.ResidueField O) := hprops.2.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ0 : v (π : K) ≠ 0 := by
    exact (v.ne_zero_iff).mpr (by exact_mod_cast hπ.ne_zero)
  have hπ1 : v (π : K) < 1 := by
    have hnot : ¬ IsUnit π := hπ.not_isUnit
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := v)).mp hnot
  have hadic : IsAdicComplete (Ideal.span {π}) O := by
    simpa only [O, v] using
      LeanNTBench.LocalField.valuationSubring_isAdicComplete π hπ0 hπ1
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  letI : IsAdicComplete (IsLocalRing.maximalIdeal O) O := hmax ▸ hadic
  letI : HenselianRing O (IsLocalRing.maximalIdeal O) := inferInstance
  exact ⟨O, hprops.2.1, hprops.2.2,
    fun x hx => principal_unit_pow_surjective O p hpUnit x hx,
    fun x => unit_eventual_power_root O p hpUnit x,
    fun x n => unit_pow_times_p_power_torsion O p hpUnit x n,
    dvr_fraction_field_decomposition_unique O⟩

end NT0212OtherPrimePrincipalUnits

-- Source: .workspace/tmp/NT0212OtherPrimeH1.lean

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

noncomputable def uniformizerKummerClass {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (π : Kˣ) (n : ℕ) : ℤ →+ CyclotomicH1 p K :=
  (globalKummerClassMap (p := p) K n).comp
    (zmultiplesHom (Additive Kˣ) (Additive.ofMul π))

theorem uniformizerKummerClass_transition {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (π : Kˣ) (n : ℕ) (z : ℤ) :
    uniformizerKummerClass (p := p) K π n z =
      uniformizerKummerClass (p := p) K π (n + 1) (p * z) := by
  change globalKummerClassMap (p := p) K n (z • Additive.ofMul π) =
    globalKummerClassMap (p := p) K (n + 1) ((p * z) • Additive.ofMul π)
  rw [globalKummerClassMap_transition (p := p) K n (z • Additive.ofMul π)]
  congr 1
  simpa only [mul_zsmul] using
    (Nat.cast_smul_eq_nsmul ℤ p (z • Additive.ofMul π)).symm


theorem unitKummerClass_zero_of_eventual_roots {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K)
    (hroot : ∀ u : Oˣ, ∃ m : ℕ, ∀ n : ℕ, ∃ y : Oˣ,
      y ^ (p ^ (n + m)) = u ^ (p ^ m))
    (n : ℕ) (u : Oˣ) :
    globalKummerClassMap (p := p) K n
      (Additive.ofMul (Units.map (algebraMap O K).toMonoidHom u)) = 0 := by
  obtain ⟨m, hm⟩ := hroot u
  obtain ⟨y, hy⟩ := hm n
  apply (globalKummerClassMap_ker_iff_eventually_power K n
    (Units.map (algebraMap O K).toMonoidHom u)).2
  refine ⟨m, Units.map (algebraMap O K).toMonoidHom y, ?_⟩
  have hu := congrArg (Units.map (algebraMap O K).toMonoidHom) hy
  exact congrArg Units.val (by simpa only [map_pow] using hu)


theorem uniformizerKummerClass_joint_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hroot : ∀ u : Oˣ, ∃ m : ℕ, ∀ n : ℕ, ∃ y : Oˣ,
      y ^ (p ^ (n + m)) = u ^ (p ^ m))
    (c : CyclotomicH1 p K) :
    ∃ n : ℕ, ∃ z : ℤ, uniformizerKummerClass K π n z = c := by
  obtain ⟨n, x, hx⟩ := globalKummerClassMap_joint_surjective (p := p) K c
  obtain ⟨z, u, hu⟩ := hdec x.toMul
  refine ⟨n, z, ?_⟩
  have hsum : x = z • Additive.ofMul π +
      Additive.ofMul (Units.map (algebraMap O K).toMonoidHom u) := by
    apply Additive.toMul.injective
    simpa using hu
  change globalKummerClassMap K n (z • Additive.ofMul π) = c
  rw [← hx, hsum, map_add, unitKummerClass_zero_of_eventual_roots K O hroot n u,
    add_zero]


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212OtherPrimeH1Worker.lean

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

theorem uniformizerKummerClass_zero_iff {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hsep : ∀ z : ℤ, ∀ u : Oˣ,
      π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0)
    (n : ℕ) (a : ℤ) :
    uniformizerKummerClass (p := p) K π n a = 0 ↔ (p ^ n : ℤ) ∣ a := by
  change globalKummerClassMap (p := p) K n (a • Additive.ofMul π) = 0 ↔ _
  rw [show a • Additive.ofMul π = Additive.ofMul (π ^ a) by
    apply Additive.toMul.injective
    simp]
  rw [globalKummerClassMap_ker_iff_eventually_power K n (π ^ a)]
  constructor
  · rintro ⟨m, b, hb⟩
    obtain ⟨z, u, hu⟩ := hdec b
    let ι : Oˣ →* Kˣ := Units.map (algebraMap O K).toMonoidHom
    have hb' : b ^ (p ^ (n + m)) = (π ^ a) ^ (p ^ m) := by
      apply Units.ext
      simpa using hb
    have hsepEq : π ^ (z * (p ^ (n + m) : ℤ) - a * (p ^ m : ℤ)) =
        ι (u ^ (p ^ (n + m)))⁻¹ := by
      rw [hu, mul_pow] at hb'
      have hh : π ^ (z * (p ^ (n + m) : ℤ)) * ι (u ^ (p ^ (n + m))) =
          π ^ (a * (p ^ m : ℤ)) := by
        simpa [zpow_mul, ι, map_pow] using hb'
      calc
        π ^ (z * (p ^ (n + m) : ℤ) - a * (p ^ m : ℤ)) =
            π ^ (z * (p ^ (n + m) : ℤ)) * (π ^ (a * (p ^ m : ℤ)))⁻¹ := zpow_sub _ _ _
        _ = ι (u ^ (p ^ (n + m)))⁻¹ := by
          calc
            _ = (π ^ (z * (p ^ (n + m) : ℤ)) * ι (u ^ (p ^ (n + m)))) *
                (ι (u ^ (p ^ (n + m))))⁻¹ *
                (π ^ (a * (p ^ m : ℤ)))⁻¹ := by group
            _ = ι (u ^ (p ^ (n + m)))⁻¹ := by
              rw [hh]
              simp [mul_comm, mul_left_comm, mul_assoc]
    have heq := hsep _ _ hsepEq
    have hp0 : (p ^ m : ℤ) ≠ 0 := by
      exact_mod_cast pow_ne_zero m (Fact.out : p.Prime).ne_zero
    have hmul : (p ^ n : ℤ) * z * (p ^ m : ℤ) = a * (p ^ m : ℤ) := by
      have h := sub_eq_zero.mp heq
      rw [pow_add] at h
      calc
        (p ^ n : ℤ) * z * (p ^ m : ℤ) =
            z * ((p ^ n : ℕ) * (p ^ m : ℕ) : ℤ) := by push_cast; ring
        _ = a * (p ^ m : ℤ) := by simpa only [Nat.cast_mul] using h
    have hdiv : a = (p ^ n : ℤ) * z := by
      exact mul_right_cancel₀ hp0 hmul.symm
    exact ⟨z, hdiv⟩
  · rintro ⟨z, rfl⟩
    refine ⟨0, π ^ z, ?_⟩
    simp only [pow_zero, pow_one, Nat.add_zero]
    have hh : (π ^ z) ^ (p ^ n) = π ^ ((p ^ n : ℤ) * z) := by
      calc
        _ = (π ^ z) ^ ((p ^ n : ℕ) : ℤ) := (zpow_natCast _ _).symm
        _ = π ^ (z * (p ^ n : ℤ)) := (zpow_mul _ _ _).symm
        _ = π ^ ((p ^ n : ℤ) * z) := by rw [mul_comm]
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hh


theorem scalar_transition_iter (p : ℕ) [Fact p.Prime]
    (n m : ℕ) (a : ℤ) :
    NT0212QpZpScalar.pPowerRationalClass p n a =
      NT0212QpZpScalar.pPowerRationalClass p (n + m) ((p ^ m : ℤ) * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [ih]
      convert NT0212QpZpScalar.pPowerRationalClass_transition p (n + m)
        ((p ^ m : ℤ) * a) using 1 <;> simp [pow_succ, Nat.add_assoc] <;> congr 1 <;> ring

theorem uniformizer_transition_iter {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (π : Kˣ) (n m : ℕ) (a : ℤ) :
    uniformizerKummerClass (p := p) K π n a =
      uniformizerKummerClass (p := p) K π (n + m) ((p ^ m : ℤ) * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [ih]
      convert uniformizerKummerClass_transition K π (n + m) ((p ^ m : ℤ) * a)
        using 1 <;> simp [pow_succ, Nat.add_assoc] <;> congr 1 <;> ring


theorem scalar_eq_iff_common_zero (p : ℕ) [Fact p.Prime]
    (n m : ℕ) (a b : ℤ) :
    NT0212QpZpScalar.pPowerRationalClass p n a =
        NT0212QpZpScalar.pPowerRationalClass p m b ↔
      NT0212QpZpScalar.pPowerRationalClass p (n + m)
        ((p ^ m : ℤ) * a - (p ^ n : ℤ) * b) = 0 := by
  rw [scalar_transition_iter p n m a,
    scalar_transition_iter p m n b]
  rw [Nat.add_comm m n]
  exact (map_sub (NT0212QpZpScalar.pPowerRationalClass p (n + m)) _ _).symm ▸
    sub_eq_zero.symm

theorem uniformizer_eq_iff_common_zero {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (π : Kˣ)
    (n m : ℕ) (a b : ℤ) :
    uniformizerKummerClass (p := p) K π n a =
        uniformizerKummerClass (p := p) K π m b ↔
      uniformizerKummerClass (p := p) K π (n + m)
        ((p ^ m : ℤ) * a - (p ^ n : ℤ) * b) = 0 := by
  rw [uniformizer_transition_iter K π n m a,
    uniformizer_transition_iter K π m n b]
  rw [Nat.add_comm m n]
  let f : ℤ →+ CyclotomicH1 p K := uniformizerKummerClass K π (n + m)
  change f ((p ^ m : ℤ) * a) = f ((p ^ n : ℤ) * b) ↔
    f ((p ^ m : ℤ) * a - (p ^ n : ℤ) * b) = 0
  rw [map_sub, sub_eq_zero]


theorem scalar_eq_iff_uniformizer_eq {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hsep : ∀ z : ℤ, ∀ u : Oˣ,
      π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0)
    (n m : ℕ) (a b : ℤ) :
    NT0212QpZpScalar.pPowerRationalClass p n a =
        NT0212QpZpScalar.pPowerRationalClass p m b ↔
      uniformizerKummerClass (p := p) K π n a =
        uniformizerKummerClass (p := p) K π m b := by
  rw [scalar_eq_iff_common_zero p n m a b,
    uniformizer_eq_iff_common_zero (p := p) K π n m a b,
    NT0212QpZpScalar.pPowerRationalClass_zero_iff p (n + m),
    uniformizerKummerClass_zero_iff (p := p) K O π hdec hsep (n + m)]


private noncomputable def scalarChosenLevel (p : ℕ) [Fact p.Prime]
    (q : QpZp p) : ℕ :=
  Classical.choose (NT0212QpZpScalar.pPowerRationalClass_joint_surjective p q)

private noncomputable def scalarChosenCoeff (p : ℕ) [Fact p.Prime]
    (q : QpZp p) : ℤ :=
  Classical.choose (Classical.choose_spec
    (NT0212QpZpScalar.pPowerRationalClass_joint_surjective p q))

private theorem scalarChosen_spec (p : ℕ) [Fact p.Prime]
    (q : QpZp p) :
    NT0212QpZpScalar.pPowerRationalClass p (scalarChosenLevel p q)
      (scalarChosenCoeff p q) = q :=
  Classical.choose_spec (Classical.choose_spec
    (NT0212QpZpScalar.pPowerRationalClass_joint_surjective p q))

private noncomputable def uniformizerClassOfScalar {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (π : Kˣ)
    (q : QpZp p) : CyclotomicH1 p K :=
  uniformizerKummerClass K π (scalarChosenLevel p q) (scalarChosenCoeff p q)

private theorem uniformizerClassOfScalar_spec {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hsep : ∀ z : ℤ, ∀ u : Oˣ,
      π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0)
    (n : ℕ) (a : ℤ) :
    uniformizerClassOfScalar K π
        (NT0212QpZpScalar.pPowerRationalClass p n a) =
      uniformizerKummerClass K π n a := by
  apply (scalar_eq_iff_uniformizer_eq K O π hdec hsep _ _ _ _).mp
  exact scalarChosen_spec p _


noncomputable def uniformizerClassOfScalarHom {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hsep : ∀ z : ℤ, ∀ u : Oˣ,
      π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0) :
    QpZp p →+ CyclotomicH1 p K where
  toFun := uniformizerClassOfScalar (p := p) K π
  map_zero' := by
    have h := uniformizerClassOfScalar_spec (p := p) K O π hdec hsep 0 0
    simpa using h
  map_add' q r := by
    obtain ⟨n, a, ha⟩ := NT0212QpZpScalar.pPowerRationalClass_joint_surjective p q
    obtain ⟨m, b, hb⟩ := NT0212QpZpScalar.pPowerRationalClass_joint_surjective p r
    rw [← ha, ← hb]
    have hsum : NT0212QpZpScalar.pPowerRationalClass p n a +
        NT0212QpZpScalar.pPowerRationalClass p m b =
        NT0212QpZpScalar.pPowerRationalClass p (n + m)
          ((p ^ m : ℤ) * a + (p ^ n : ℤ) * b) := by
      rw [scalar_transition_iter p n m a,
        scalar_transition_iter p m n b]
      rw [Nat.add_comm m n, ← map_add]
    rw [hsum, uniformizerClassOfScalar_spec (p := p) K O π hdec hsep,
      uniformizerClassOfScalar_spec (p := p) K O π hdec hsep,
      uniformizerClassOfScalar_spec (p := p) K O π hdec hsep]
    rw [map_add, ← uniformizer_transition_iter K π n m a]
    have htrans := uniformizer_transition_iter (p := p) K π m n b
    rw [Nat.add_comm m n] at htrans
    rw [← htrans]


noncomputable def uniformizerQpZpAddEquiv {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (O : ValuationSubring K) (π : Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ u : Oˣ,
      x = π ^ z * Units.map (algebraMap O K).toMonoidHom u)
    (hsep : ∀ z : ℤ, ∀ u : Oˣ,
      π ^ z = Units.map (algebraMap O K).toMonoidHom u → z = 0)
    (hroot : ∀ u : Oˣ, ∃ m : ℕ, ∀ n : ℕ, ∃ y : Oˣ,
      y ^ (p ^ (n + m)) = u ^ (p ^ m)) :
    QpZp p ≃+ CyclotomicH1 p K := by
  let f := uniformizerClassOfScalarHom (p := p) K O π hdec hsep
  have hinj : Function.Injective f := by
    intro q r h
    obtain ⟨n, a, ha⟩ := NT0212QpZpScalar.pPowerRationalClass_joint_surjective p q
    obtain ⟨m, b, hb⟩ := NT0212QpZpScalar.pPowerRationalClass_joint_surjective p r
    rw [← ha, ← hb] at h ⊢
    change uniformizerClassOfScalar K π
      (NT0212QpZpScalar.pPowerRationalClass p n a) =
      uniformizerClassOfScalar K π
      (NT0212QpZpScalar.pPowerRationalClass p m b) at h
    rw [uniformizerClassOfScalar_spec K O π hdec hsep,
      uniformizerClassOfScalar_spec K O π hdec hsep] at h
    exact (scalar_eq_iff_uniformizer_eq K O π hdec hsep n m a b).mpr h
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨n, a, ha⟩ := uniformizerKummerClass_joint_surjective K O π hdec hroot c
    refine ⟨NT0212QpZpScalar.pPowerRationalClass p n a, ?_⟩
    change uniformizerClassOfScalar K π
      (NT0212QpZpScalar.pPowerRationalClass p n a) = c
    rw [uniformizerClassOfScalar_spec K O π hdec hsep, ha]
  exact AddEquiv.ofBijective f ⟨hinj, hsurj⟩


noncomputable def finite_extension_other_prime_h1_addEquiv
    {l p : ℕ} [Fact l.Prime] [Fact p.Prime]
    (K : Type) [Field K]
    [Algebra (Padic l) K] [FiniteDimensional (Padic l) K]
    (hne : p ≠ l) : CyclotomicH1 p K ≃+ QpZp p := by
  letI : CharZero K := charZero_of_injective_algebraMap
    (algebraMap (Padic l) K).injective
  let h := NT0212OtherPrimePrincipalUnits.finite_extension_unit_eventual_power_root
    (K := K) hne
  let O := Classical.choose h
  have hO := Classical.choose_spec h
  let π := Classical.choose hO.2.2.2.2.2
  have hπ := Classical.choose_spec hO.2.2.2.2.2
  have hroot := hO.2.2.2.1
  have hdec := hπ.1
  have hsep := hπ.2
  exact (uniformizerQpZpAddEquiv K O π hdec hsep hroot).symm


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212OtherPrimeConclusion.lean

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

theorem finite_extension_other_prime_h1_cofinite_corank
    {l p : ℕ} [Fact l.Prime] [Fact p.Prime]
    (K : Type) [Field K]
    [Algebra (Padic l) K] [FiniteDimensional (Padic l) K]
    (hne : p ≠ l) :
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
      zpCorank p (CyclotomicH1 p K) = 1 := by
  let e := finite_extension_other_prime_h1_addEquiv K hne
  exact ⟨dual_finite_of_q e, zpCorank_of_addEquiv_q e⟩


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212GenericKummerBridge.lean

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

private abbrev KummerLattice (p d : ℕ) [Fact p.Prime] :=
  ℤ × (Fin d → ℤ_[p])

private abbrev KummerDivisible (p d : ℕ) [Fact p.Prime] :=
  QpZp p × (Fin d → QpZp p)

noncomputable def latticeKummerLevel {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (d n : ℕ) (B : KummerLattice p d →+ Additive Kˣ) :
    KummerLattice p d →+ CyclotomicH1 p K :=
  (globalKummerClassMap K n).comp B

theorem latticeKummerLevel_transition {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (d n k : ℕ) (B : KummerLattice p d →+ Additive Kˣ)
    (z : KummerLattice p d) :
    latticeKummerLevel K d n B z =
      latticeKummerLevel K d (n + k) B ((p ^ k) • z) := by
  change globalKummerClassMap K n (B z) =
    globalKummerClassMap K (n + k) (B ((p ^ k) • z))
  rw [map_nsmul]
  exact globalKummerClassMap_transition_iter K n k (B z)

theorem productPowerClass_transition_nsmul (p : ℕ) [Fact p.Prime]
    (d n k : ℕ) (z : KummerLattice p d) :
    NT0212QpZpScalar.productPowerClass p d n z =
      NT0212QpZpScalar.productPowerClass p d (n + k) ((p ^ k) • z) := by
  convert NT0212QpZpScalar.productPowerClass_transition_iter p d n k z using 1
  congr 1
  ext
  · simp [nsmul_eq_mul]
  · simp


theorem productPowerClass_eq_iff_common_zero_nsmul (p : ℕ) [Fact p.Prime]
    (d n m : ℕ) (x y : KummerLattice p d) :
    NT0212QpZpScalar.productPowerClass p d n x =
        NT0212QpZpScalar.productPowerClass p d m y ↔
      NT0212QpZpScalar.productPowerClass p d (n + m)
        ((p ^ m) • x - (p ^ n) • y) = 0 := by
  rw [productPowerClass_transition_nsmul p d n m x,
    productPowerClass_transition_nsmul p d m n y]
  rw [Nat.add_comm m n, map_sub, sub_eq_zero]

theorem latticeKummerLevel_eq_iff_common_zero {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (d n m : ℕ) (B : KummerLattice p d →+ Additive Kˣ)
    (x y : KummerLattice p d) :
    latticeKummerLevel K d n B x = latticeKummerLevel K d m B y ↔
      latticeKummerLevel K d (n + m) B
        ((p ^ m) • x - (p ^ n) • y) = 0 := by
  rw [latticeKummerLevel_transition K d n m B x,
    latticeKummerLevel_transition K d m n B y]
  rw [Nat.add_comm m n, map_sub, sub_eq_zero]


private noncomputable def latticeChosenLevel {p : ℕ} [Fact p.Prime]
    (d : ℕ) (q : KummerDivisible p d) : ℕ :=
  Classical.choose (NT0212QpZpScalar.productPowerClass_joint_surjective p d q)

private noncomputable def latticeChosenCoeff {p : ℕ} [Fact p.Prime]
    (d : ℕ) (q : KummerDivisible p d) : KummerLattice p d :=
  Classical.choose (Classical.choose_spec
    (NT0212QpZpScalar.productPowerClass_joint_surjective p d q))

private theorem latticeChosen_spec {p : ℕ} [Fact p.Prime]
    (d : ℕ) (q : KummerDivisible p d) :
    NT0212QpZpScalar.productPowerClass p d (latticeChosenLevel d q)
      (latticeChosenCoeff d q) = q :=
  Classical.choose_spec (Classical.choose_spec
    (NT0212QpZpScalar.productPowerClass_joint_surjective p d q))

noncomputable def latticeKummerOfDivisible {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (q : KummerDivisible p d) : CyclotomicH1 p K :=
  latticeKummerLevel K d (latticeChosenLevel d q) B (latticeChosenCoeff d q)

theorem latticeKummerOfDivisible_spec {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hzero : ∀ n : ℕ, ∀ z : KummerLattice p d,
      NT0212QpZpScalar.productPowerClass p d n z = 0 →
        latticeKummerLevel K d n B z = 0)
    (n : ℕ) (z : KummerLattice p d) :
    latticeKummerOfDivisible K d B
        (NT0212QpZpScalar.productPowerClass p d n z) =
      latticeKummerLevel K d n B z := by
  apply (latticeKummerLevel_eq_iff_common_zero K d _ _ B _ _).2
  apply hzero
  exact (productPowerClass_eq_iff_common_zero_nsmul p d _ _ _ _).1
    (latticeChosen_spec d _)


noncomputable def latticeKummerOfDivisibleHom {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hzero : ∀ n : ℕ, ∀ z : KummerLattice p d,
      NT0212QpZpScalar.productPowerClass p d n z = 0 →
        latticeKummerLevel K d n B z = 0) :
    KummerDivisible p d →+ CyclotomicH1 p K where
  toFun := latticeKummerOfDivisible K d B
  map_zero' := by
    have h := latticeKummerOfDivisible_spec K d B hzero 0 0
    simpa using h
  map_add' q r := by
    obtain ⟨n, x, hx⟩ :=
      NT0212QpZpScalar.productPowerClass_joint_surjective p d q
    obtain ⟨m, y, hy⟩ :=
      NT0212QpZpScalar.productPowerClass_joint_surjective p d r
    rw [← hx, ← hy]
    have hsum :
        NT0212QpZpScalar.productPowerClass p d n x +
          NT0212QpZpScalar.productPowerClass p d m y =
        NT0212QpZpScalar.productPowerClass p d (n + m)
          ((p ^ m) • x + (p ^ n) • y) := by
      rw [productPowerClass_transition_nsmul p d n m x,
        productPowerClass_transition_nsmul p d m n y]
      rw [Nat.add_comm m n, ← map_add]
    rw [hsum, latticeKummerOfDivisible_spec K d B hzero,
      latticeKummerOfDivisible_spec K d B hzero,
      latticeKummerOfDivisible_spec K d B hzero]
    rw [map_add, ← latticeKummerLevel_transition K d n m B x]
    have htrans := latticeKummerLevel_transition K d m n B y
    rw [Nat.add_comm m n] at htrans
    rw [← htrans]


theorem latticeKummerOfDivisibleHom_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hzero : ∀ n : ℕ, ∀ z : KummerLattice p d,
      NT0212QpZpScalar.productPowerClass p d n z = 0 →
        latticeKummerLevel K d n B z = 0)
    (hcover : ∀ c : CyclotomicH1 p K,
      ∃ n : ℕ, ∃ z : KummerLattice p d,
        latticeKummerLevel K d n B z = c) :
    Function.Surjective (latticeKummerOfDivisibleHom K d B hzero) := by
  intro c
  obtain ⟨n, z, hz⟩ := hcover c
  refine ⟨NT0212QpZpScalar.productPowerClass p d n z, ?_⟩
  exact (latticeKummerOfDivisible_spec K d B hzero n z).trans hz

theorem latticeKummerOfDivisibleHom_kernel_killed {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d N : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hzero : ∀ n : ℕ, ∀ z : KummerLattice p d,
      NT0212QpZpScalar.productPowerClass p d n z = 0 →
        latticeKummerLevel K d n B z = 0)
    (hback : ∀ n : ℕ, ∀ z : KummerLattice p d,
      latticeKummerLevel K d n B z = 0 →
        N • (NT0212QpZpScalar.productPowerClass p d n z) = 0)
    (q : KummerDivisible p d)
    (hq : latticeKummerOfDivisibleHom K d B hzero q = 0) :
    N • q = 0 := by
  obtain ⟨n, z, hz⟩ :=
    NT0212QpZpScalar.productPowerClass_joint_surjective p d q
  rw [← hz] at hq ⊢
  exact hback n z ((latticeKummerOfDivisible_spec K d B hzero n z).symm.trans hq)

theorem cofinite_corank_of_latticeKummer_hypotheses {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d N : ℕ)
    (hN : N ≠ 0)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hzero : ∀ n : ℕ, ∀ z : KummerLattice p d,
      NT0212QpZpScalar.productPowerClass p d n z = 0 →
        latticeKummerLevel K d n B z = 0)
    (hcover : ∀ c : CyclotomicH1 p K,
      ∃ n : ℕ, ∃ z : KummerLattice p d,
        latticeKummerLevel K d n B z = c)
    (hback : ∀ n : ℕ, ∀ z : KummerLattice p d,
      latticeKummerLevel K d n B z = 0 →
        N • (NT0212QpZpScalar.productPowerClass p d n z) = 0) :
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
      zpCorank p (CyclotomicH1 p K) = d + 1 := by
  exact cofinite_corank_of_bounded_kernel_product_surjection d N hN
    (latticeKummerOfDivisibleHom K d B hzero)
    (latticeKummerOfDivisibleHom_surjective K d B hzero hcover)
    (latticeKummerOfDivisibleHom_kernel_killed K d N B hzero hback)


theorem latticeKummerLevel_zero_of_denominator_zero {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d n : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (z : KummerLattice p d)
    (hz : NT0212QpZpScalar.productPowerClass p d n z = 0) :
    latticeKummerLevel K d n B z = 0 := by
  obtain ⟨w, hw⟩ :=
    (NT0212QpZpScalar.productPowerClass_zero_iff p d n z).1 hz
  have hzw : z = (p ^ n) • w := by
    rw [hw]
    apply Prod.ext
    · simp [nsmul_eq_mul]
    · change (p : ℤ_[p]) ^ n • w.2 = (p ^ n) • w.2
      rw [← Nat.cast_pow]
      exact (Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n) w.2)
  rw [hzw]
  change globalKummerClassMap K n (B ((p ^ n) • w)) = 0
  rw [map_nsmul]
  apply (globalKummerClassMap_ker_iff_eventually_power K n
    ((p ^ n • B w).toMul)).2
  refine ⟨0, (B w).toMul, ?_⟩
  simp


theorem cyclotomicH1_coprime_nsmul_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (q : ℕ) (hq : q.Coprime p) :
    Function.Surjective (fun c : CyclotomicH1 p K => q • c) := by
  intro c
  obtain ⟨n, hn⟩ := cyclotomicH1_p_primary K c
  have hcop : q.Coprime (p ^ n) := hq.pow_right _
  obtain ⟨a, b, hab⟩ := hcop.isCoprime
  let z : CyclotomicH1 p K := a • c
  refine ⟨z, ?_⟩
  have hbez : (a * q + b * (p ^ n : ℤ)) • c = c := by
    simpa only [Int.natCast_pow, one_smul] using congrArg (fun t : ℤ => t • c) hab
  have hn' : (p : ℤ) ^ n • c = 0 := by
    simpa only [Int.natCast_pow, Nat.cast_smul_eq_nsmul] using hn
  have hterm : (b * (p : ℤ) ^ n) • c = 0 := by
    rw [mul_smul, hn', smul_zero]
  have hmain : (a * (q : ℤ)) • c = c := by
    calc
      (a * (q : ℤ)) • c =
          (a * (q : ℤ)) • c + (b * (p : ℤ) ^ n) • c := by rw [hterm, add_zero]
      _ = (a * (q : ℤ) + b * (p : ℤ) ^ n) • c :=
        (add_smul (a * (q : ℤ)) (b * (p : ℤ) ^ n) c).symm
      _ = c := hbez
  simpa [z, mul_smul, smul_comm, Nat.cast_smul_eq_nsmul] using hmain


theorem cyclotomicH1_pow_nsmul_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Function.Surjective (fun c : CyclotomicH1 p K => (p ^ n) • c) := by
  induction n with
  | zero => simpa using (Function.surjective_id : Function.Surjective (id :
      CyclotomicH1 p K → CyclotomicH1 p K))
  | succ n ih =>
      intro c
      obtain ⟨d, hd⟩ := cyclotomicH1_p_divisible K c
      obtain ⟨e, he⟩ := ih d
      refine ⟨e, ?_⟩
      change (p ^ (n + 1)) • e = c
      rw [pow_succ, mul_comm (p ^ n) p, mul_nsmul]
      rw [smul_comm (p ^ n) p e]
      change p • ((p ^ n) • e) = c
      have he' : (p ^ n) • e = d := he
      rw [he', hd]


theorem cyclotomicH1_nsmul_surjective {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (N : ℕ) (hN : N ≠ 0) :
    Function.Surjective (fun c : CyclotomicH1 p K => N • c) := by
  let a : ℕ := Nat.factorization N p
  let q : ℕ := ordCompl[p] N
  have hfactor : p ^ a * q = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : q.Coprime p :=
    (((Fact.out : p.Prime).coprime_iff_not_dvd).2
      (Nat.not_dvd_ordCompl (Fact.out : p.Prime) hN)).symm
  intro c
  obtain ⟨d, hd⟩ := cyclotomicH1_coprime_nsmul_surjective K q hcop c
  obtain ⟨e, he⟩ := cyclotomicH1_pow_nsmul_surjective K a d
  refine ⟨e, ?_⟩
  change N • e = c
  rw [← hfactor, mul_comm, mul_nsmul]
  rw [smul_comm (p ^ a) q e]
  have he' : p ^ a • e = d := he
  rw [he']
  exact hd


theorem globalKummerClassMap_lower_smul_iter {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K]
    (n k : ℕ) (x : Additive Kˣ) :
    globalKummerClassMap (p := p) K n x =
      (p ^ k) • globalKummerClassMap (p := p) K (n + k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        globalKummerClassMap K n x =
            (p ^ k) • globalKummerClassMap K (n + k) x := ih
        _ = (p ^ k) • (p • globalKummerClassMap K ((n + k) + 1) x) := by
          rw [← globalKummerClassMap_lower_smul K (n + k) x]
        _ = (p ^ (k + 1)) • globalKummerClassMap K (n + (k + 1)) x := by
          simp only [Nat.add_succ, pow_succ, mul_nsmul]
          rw [smul_comm]


theorem latticeKummerLevel_cover_of_power_index {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d N : ℕ) (hN : N ≠ 0)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hindex : ∀ x : Additive Kˣ, ∃ z : KummerLattice p d,
      B z = N • x) :
    ∀ c : CyclotomicH1 p K,
      ∃ n : ℕ, ∃ z : KummerLattice p d,
        latticeKummerLevel K d n B z = c := by
  intro c
  obtain ⟨v, hv⟩ := cyclotomicH1_nsmul_surjective K N hN c
  obtain ⟨n, x, hx⟩ := globalKummerClassMap_joint_surjective K v
  obtain ⟨z, hz⟩ := hindex x
  refine ⟨n, z, ?_⟩
  change globalKummerClassMap K n (B z) = c
  rw [hz, map_nsmul, hx]
  exact hv


theorem latticeKummerLevel_back_of_power_saturation {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d N : ℕ)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hinj : Function.Injective B)
    (hsat : ∀ x : Additive Kˣ,
      ∃ z : KummerLattice p d, B z = N • x)
    (n : ℕ) (z : KummerLattice p d)
    (hz : latticeKummerLevel K d n B z = 0) :
    N • (NT0212QpZpScalar.productPowerClass p d n z) = 0 := by
  have hzero : globalKummerClassMap K n (B z) = 0 := hz
  obtain ⟨m, b, hb⟩ :=
    (globalKummerClassMap_ker_iff_eventually_power K n (B z).toMul).1 hzero
  let x : Additive Kˣ := Additive.ofMul b
  obtain ⟨w, hw⟩ := hsat x
  have hpow : (p ^ m) • B z = (p ^ (n + m)) • x := by
    apply Additive.toMul.injective
    exact Units.ext hb.symm
  have hrel : (p ^ m) • (N • z) = (p ^ (n + m)) • w := by
    apply hinj
    simp only [map_nsmul]
    calc
      (p ^ m) • (N • B z) = N • ((p ^ m) • B z) := by rw [smul_comm]
      _ = N • ((p ^ (n + m)) • x) := by rw [hpow]
      _ = (p ^ (n + m)) • (N • x) := by rw [smul_comm]
      _ = (p ^ (n + m)) • B w := by rw [hw]
  have hclass : NT0212QpZpScalar.productPowerClass p d n (N • z) = 0 := by
    apply (NT0212QpZpScalar.productPowerClass_zero_iff p d n (N • z)).2
    refine ⟨w, ?_⟩
    have hcancel : N • z = (p ^ n) • w := by
      apply nsmul_right_injective (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      change (p ^ m) • (N • z) = (p ^ m) • ((p ^ n) • w)
      rw [hrel, pow_add, mul_nsmul, smul_comm]
    rw [hcancel]
    apply Prod.ext
    · simp [nsmul_eq_mul]
    · change (p ^ n) • w.2 = (p : ℤ_[p]) ^ n • w.2
      rw [← Nat.cast_pow]
      exact (Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n) w.2).symm
  simpa only [map_nsmul] using hclass


theorem cofinite_corank_of_finite_index_lattice {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] (d N : ℕ) (hN : N ≠ 0)
    (B : KummerLattice p d →+ Additive Kˣ)
    (hinj : Function.Injective B)
    (hindex : ∀ x : Additive Kˣ, ∃ z : KummerLattice p d,
      B z = N • x) :
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
      zpCorank p (CyclotomicH1 p K) = d + 1 := by
  exact cofinite_corank_of_latticeKummer_hypotheses K d N hN B
    (fun n z hz => latticeKummerLevel_zero_of_denominator_zero K d n B z hz)
    (latticeKummerLevel_cover_of_power_index K d N hN B hindex)
    (latticeKummerLevel_back_of_power_saturation K d N B hinj hindex)


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212UniformizerLatticeAssembly.lean

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

noncomputable def uniformizerUnitLattice
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharZero K]
    (d : ℕ) (π : Kˣ)
    (u : (Fin d → ℤ_[p]) →+ Additive Kˣ) :
    (ℤ × (Fin d → ℤ_[p])) →+ Additive Kˣ where
  toFun z := Additive.ofMul (π ^ z.1 * (u z.2).toMul)
  map_zero' := by
    apply Additive.toMul.injective
    simp
  map_add' x y := by
    apply Additive.toMul.injective
    change π ^ (x.1 + y.1) * (u (x.2 + y.2)).toMul =
      (π ^ x.1 * (u x.2).toMul) * (π ^ y.1 * (u y.2).toMul)
    rw [zpow_add, map_add]
    exact mul_mul_mul_comm _ _ _ _

theorem uniformizerUnitLattice_injective
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharZero K]
    (d : ℕ) (π : Kˣ) (u : (Fin d → ℤ_[p]) →+ Additive Kˣ)
    (hu : Function.Injective u)
    (hsep : ∀ z : ℤ, ∀ v : Fin d → ℤ_[p],
      π ^ z = (u v).toMul → z = 0) :
    Function.Injective (uniformizerUnitLattice d π u) := by
  intro x y hxy
  have hmul : π ^ x.1 * (u x.2).toMul = π ^ y.1 * (u y.2).toMul :=
    congrArg Additive.toMul hxy
  have hz : x.1 = y.1 := by
    have hratio : π ^ (x.1 - y.1) = (u (y.2 - x.2)).toMul := by
      calc
        π ^ (x.1 - y.1) = π ^ x.1 * (π ^ y.1)⁻¹ := by rw [zpow_sub]
        _ = (u y.2).toMul * ((u x.2).toMul)⁻¹ := by
          calc
            π ^ x.1 * (π ^ y.1)⁻¹ =
                (π ^ x.1 * (u x.2).toMul) *
                  ((π ^ y.1 * (u x.2).toMul)⁻¹) := by group
            _ = (π ^ y.1 * (u y.2).toMul) *
                  ((π ^ y.1 * (u x.2).toMul)⁻¹) := by rw [hmul]
            _ = (u y.2).toMul * ((u x.2).toMul)⁻¹ := by
              simp only [mul_inv_rev]
              rw [mul_comm (π ^ y.1) (u y.2).toMul]
              calc
                (u y.2).toMul * π ^ y.1 *
                    (((u x.2).toMul)⁻¹ * (π ^ y.1)⁻¹) =
                    (u y.2).toMul * ((u x.2).toMul)⁻¹ *
                      (π ^ y.1 * (π ^ y.1)⁻¹) := by ac_rfl
                _ = _ := by simp
        _ = (u (y.2 - x.2)).toMul := by rw [map_sub]; rfl
    exact sub_eq_zero.mp (hsep _ _ hratio)
  have hv : x.2 = y.2 := by
    apply hu
    simpa [hz] using hmul
  exact Prod.ext hz hv


theorem uniformizerUnitLattice_power_cover
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharZero K]
    (d N : ℕ) (π : Kˣ) (U : Subgroup Kˣ)
    (u : (Fin d → ℤ_[p]) →+ Additive Kˣ)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ v : U,
      x = π ^ z * v.val)
    (hunit : ∀ v : U, ∃ w : Fin d → ℤ_[p],
      (u w).toMul = v.val ^ N) :
    ∀ x : Additive Kˣ, ∃ z : ℤ × (Fin d → ℤ_[p]),
      uniformizerUnitLattice d π u z = N • x := by
  intro x
  obtain ⟨z, v, hv⟩ := hdec x.toMul
  obtain ⟨w, hw⟩ := hunit v
  refine ⟨(N * z, w), ?_⟩
  apply Additive.toMul.injective
  change π ^ ((N : ℤ) * z) * (u w).toMul = x.toMul ^ N
  rw [hw, hv, mul_pow]
  congr 1
  simpa only [← zpow_natCast, ← zpow_mul] using
    congrArg (fun t : ℤ => π ^ t) (mul_comm (N : ℤ) z)


theorem cofinite_corank_of_uniformizer_unit_lattice
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharZero K]
    (d N : ℕ) (hN : N ≠ 0)
    (π : Kˣ) (U : Subgroup Kˣ)
    (u : (Fin d → ℤ_[p]) →+ Additive Kˣ)
    (hu : Function.Injective u)
    (hsep : ∀ z : ℤ, ∀ v : Fin d → ℤ_[p],
      π ^ z = (u v).toMul → z = 0)
    (hdec : ∀ x : Kˣ, ∃ z : ℤ, ∃ v : U,
      x = π ^ z * v.val)
    (hunit : ∀ v : U, ∃ w : Fin d → ℤ_[p],
      (u w).toMul = v.val ^ N) :
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
      zpCorank p (CyclotomicH1 p K) = d + 1 := by
  exact cofinite_corank_of_finite_index_lattice K d N hN
    (uniformizerUnitLattice d π u)
    (uniformizerUnitLattice_injective d π u hu hsep)
    (uniformizerUnitLattice_power_cover d N π U u hdec hunit)


theorem power_cover_of_finite_index_subgroup
    {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ g : G, g ^ N ∈ H := by
  let N : ℕ := Nat.card (G ⧸ H)
  have hN : N ≠ 0 := (Nat.card_ne_zero).2 ⟨⟨1⟩, inferInstance⟩
  refine ⟨N, hN, ?_⟩
  intro g
  have hg : (QuotientGroup.mk g : G ⧸ H) ^ N = 1 := pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hg
  exact hg



end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4

-- Source: .workspace/tmp/NT0212SamePrimeInlineFragment.lean

-- Source: .workspace/tmp/nt0212-logport/StandaloneDeepUnitRank.lean
/-
Adapted from Naganori Yamaguchi’s ClassFieldTheory reference, Apache 2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


/- Source: ExpRadius.lean -/
set_option autoImplicit false

namespace NT0212LogPort

theorem norm_inv_factorial_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℚ_[p])⁻¹‖ = (p : ℝ) ^ (padicValNat p n.factorial) := by
  rw [norm_inv, show (n.factorial : ℚ_[p]) = ((n.factorial : ℚ) : ℚ_[p]) by norm_cast,
    Padic.eq_padicNorm]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [padicNorm.eq_zpow_of_nonzero hn, padicValRat.of_nat]
  simp [zpow_neg]

theorem norm_inv_factorial_le_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ) ^ n := by
  rw [norm_inv_factorial_eq]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (padicValNat_factorial_le p n)

theorem qpadic_expSeries_radius_pos (p : ℕ) [Fact p.Prime] :
    0 < (NormedSpace.expSeries ℚ_[p] ℚ_[p]).radius := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let r : NNReal := ⟨1 / (2 * (p : ℝ)), by positivity⟩
  have hr : (p : ℝ) * (r : ℝ) = 1 / 2 := by
    dsimp [r]
    field_simp
  have hcoeff (n : ℕ) :
      ‖NormedSpace.expSeries ℚ_[p] ℚ_[p] n‖ =
        ‖(n.factorial : ℚ_[p])⁻¹‖ := by
    rw [NormedSpace.expSeries_eq_ofScalars]
    exact FormalMultilinearSeries.ofScalars_norm ℚ_[p]
      (fun k : ℕ => (k.factorial : ℚ_[p])⁻¹) n
  have hsum : Summable (fun n : ℕ =>
      ‖NormedSpace.expSeries ℚ_[p] ℚ_[p] n‖ * (r : ℝ) ^ n) := by
    apply Summable.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _))
      (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [hcoeff, ← hr, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_inv_factorial_le_pow p n)
      (pow_nonneg (by positivity) n)
  have hrpos : (0 : NNReal) < r := by
    change (0 : ℝ) < 1 / (2 * (p : ℝ))
    exact div_pos one_pos (mul_pos (by norm_num) hp)
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hrpos)
    ((NormedSpace.expSeries ℚ_[p] ℚ_[p]).le_radius_of_summable_norm hsum)

theorem finiteExtension_expSeries_radius_pos (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NormedField K] [Algebra ℚ_[p] K]
    [NormedAlgebra ℚ_[p] K] :
    0 < (NormedSpace.expSeries ℚ_[p] K).radius := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let r : NNReal := ⟨1 / (2 * (p : ℝ)), by positivity⟩
  have hr : (p : ℝ) * (r : ℝ) = 1 / 2 := by
    dsimp [r]
    field_simp
  have hcoeff (n : ℕ) :
      ‖NormedSpace.expSeries ℚ_[p] K n‖ =
        ‖(n.factorial : ℚ_[p])⁻¹‖ := by
    rw [NormedSpace.expSeries_eq_ofScalars]
    exact FormalMultilinearSeries.ofScalars_norm K
      (fun k : ℕ => (k.factorial : ℚ_[p])⁻¹) n
  have hsum : Summable (fun n : ℕ =>
      ‖NormedSpace.expSeries ℚ_[p] K n‖ * (r : ℝ) ^ n) := by
    apply Summable.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _))
      (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [hcoeff, ← hr, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_inv_factorial_le_pow p n)
      (pow_nonneg (by positivity) n)
  have hrpos : (0 : NNReal) < r := by
    change (0 : ℝ) < 1 / (2 * (p : ℝ))
    exact div_pos one_pos (mul_pos (by norm_num) hp)
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hrpos)
    ((NormedSpace.expSeries ℚ_[p] K).le_radius_of_summable_norm hsum)

theorem finiteExtension_spectral_expSeries_radius_pos
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NormedField K := spectralNorm.normedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    0 < (NormedSpace.expSeries ℚ_[p] K).radius := by
  letI : NormedField K := spectralNorm.normedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  exact finiteExtension_expSeries_radius_pos p K

noncomputable def finiteExtension_expLocalHomeomorph
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    OpenPartialHomeomorph K K := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  have hradius : 0 < (NormedSpace.expSeries ℚ_[p] K).radius :=
    finiteExtension_expSeries_radius_pos p K
  have hderiv : HasStrictFDerivAt (NormedSpace.exp : K → K)
      ((ContinuousLinearEquiv.refl ℚ_[p] K) : K →L[ℚ_[p]] K) 0 := by
    simpa using hasStrictFDerivAt_exp_zero_of_radius_pos hradius
  exact hderiv.toOpenPartialHomeomorph (NormedSpace.exp : K → K)

theorem finiteExtension_exp_small_ball
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ r : ℝ, 0 < r ∧
      (∀ x : K, ‖x‖ < r →
        x ∈ (finiteExtension_expLocalHomeomorph p K).source) ∧
      (ENNReal.ofReal r) < (NormedSpace.expSeries ℚ_[p] K).radius := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  let e := finiteExtension_expLocalHomeomorph p K
  have hradius : 0 < (NormedSpace.expSeries ℚ_[p] K).radius :=
    finiteExtension_expSeries_radius_pos p K
  have hderiv : HasStrictFDerivAt (NormedSpace.exp : K → K)
      ((ContinuousLinearEquiv.refl ℚ_[p] K) : K →L[ℚ_[p]] K) 0 := by
    simpa using hasStrictFDerivAt_exp_zero_of_radius_pos hradius
  have h0 : (0 : K) ∈ e.source := by
    change (0 : K) ∈ (hderiv.toOpenPartialHomeomorph NormedSpace.exp).source
    exact hderiv.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  obtain ⟨s, hs0, hspos, hsrad⟩ := ENNReal.lt_iff_exists_real_btwn.mp hradius
  refine ⟨min r s, lt_min hr ?_, ?_, ?_⟩
  · exact ENNReal.ofReal_pos.mp (by simpa using hspos)
  · intro x hx
    apply hball
    simpa only [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hx (min_le_left r s)
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (min_le_right r s)) hsrad

theorem finiteExtension_exp_injective_on_small_ball
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ r : ℝ, 0 < r ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        NormedSpace.exp x = NormedSpace.exp y → x = y) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  obtain ⟨r, hr, hsource, _⟩ := finiteExtension_exp_small_ball p K
  refine ⟨r, hr, ?_⟩
  intro x y hx hy heq
  exact (finiteExtension_expLocalHomeomorph p K).injOn
    (hsource x hx) (hsource y hy) heq

noncomputable def finiteExtension_smallBallAddSubgroup
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r : ℝ) (hr : 0 < r) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    AddSubgroup K := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  exact (IsUltrametricDist.ball_openAddSubgroup K hr).toAddSubgroup

theorem finiteExtension_exp_add_on_small_ball
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ r : ℝ, 0 < r ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y) ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        NormedSpace.exp x = NormedSpace.exp y → x = y) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  obtain ⟨r, hr, hsource, hrad⟩ := finiteExtension_exp_small_ball p K
  refine ⟨r, hr, ?_, ?_⟩
  · intro x y hx hy
    apply NormedSpace.exp_add_of_mem_ball (𝕂 := ℚ_[p])
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2 hx) hrad
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2 hy) hrad
  · intro x y hx hy heq
    exact (finiteExtension_expLocalHomeomorph p K).injOn
      (hsource x hx) (hsource y hy) heq

theorem finiteExtension_exp_norm_one_on_small_ball
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ r : ℝ, 0 < r ∧
      (∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  have hcont : ContinuousAt (NormedSpace.exp : K → K) 0 :=
    (hasStrictFDerivAt_exp_zero_of_radius_pos
      (finiteExtension_expSeries_radius_pos p K)).continuousAt
  obtain ⟨r, hr, hnear⟩ := (Metric.continuousAt_iff.mp hcont) 1 one_pos
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hclose : ‖NormedSpace.exp x - (1 : K)‖ < 1 := by
    simpa only [dist_zero_right, NormedSpace.exp_zero, dist_eq_norm] using
      hnear (x := x) (by simpa only [dist_zero_right] using hx)
  have hne : ‖NormedSpace.exp x - (1 : K)‖ ≠ ‖(1 : K)‖ := by
    rw [norm_one]
    exact ne_of_lt hclose
  have heq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (x := NormedSpace.exp x - (1 : K)) (y := (1 : K)) hne
  simpa only [sub_add_cancel, norm_one, max_eq_right hclose.le] using heq

theorem finiteExtension_exp_group_ball
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ r : ℝ, 0 < r ∧
      (∀ x : K, ‖x‖ < r →
        x ∈ (finiteExtension_expLocalHomeomorph p K).source) ∧
      (ENNReal.ofReal r) < (NormedSpace.expSeries ℚ_[p] K).radius ∧
      (∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  obtain ⟨r₁, hr₁, hsource, hrad⟩ := finiteExtension_exp_small_ball p K
  obtain ⟨r₂, hr₂, hnorm⟩ := finiteExtension_exp_norm_one_on_small_ball p K
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, ?_⟩
  · intro x hx
    exact hsource x (lt_of_lt_of_le hx (min_le_left _ _))
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hrad
  · intro x hx
    exact hnorm x (lt_of_lt_of_le hx (min_le_right _ _))

noncomputable def finiteExtension_smallBallExpHom
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r : ℝ) (hr : 0 < r)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    Multiplicative (finiteExtension_smallBallAddSubgroup p K r hr) →*
      Metric.sphere (0 : K) 1 := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  let B := finiteExtension_smallBallAddSubgroup p K r hr
  have hmem (x : B) : ‖(x : K)‖ < r := by
    have hx := x.property
    change (x : K) ∈ Metric.ball (0 : K) r at hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  let f : Multiplicative B → Metric.sphere (0 : K) 1 :=
    fun x => ⟨NormedSpace.exp (x.toAdd : K),
      mem_sphere_zero_iff_norm.mpr (hnorm _ (hmem x.toAdd))⟩
  refine {
    toFun := f
    map_one' := ?_
    map_mul' := ?_
  }
  · apply Subtype.ext
    exact NormedSpace.exp_zero
  · intro x y
    apply Subtype.ext
    apply NormedSpace.exp_add_of_mem_ball (𝕂 := ℚ_[p])
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2
          (hmem x.toAdd)) hrad
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2
          (hmem y.toAdd)) hrad

theorem finiteExtension_smallBallExpHom_range_open
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r : ℝ) (hr : 0 < r)
    (hsource : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → x ∈ (finiteExtension_expLocalHomeomorph p K).source)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    IsOpen ((finiteExtension_smallBallExpHom p K r hr hrad hnorm).range :
      Set (Metric.sphere (0 : K) 1)) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  let e := finiteExtension_expLocalHomeomorph p K
  let S : Set K := Metric.ball 0 r
  have hS : IsOpen S := Metric.isOpen_ball
  have hsub : S ⊆ e.source := by
    intro x hx
    exact hsource x (by simpa only [S, Metric.mem_ball, dist_zero_right] using hx)
  have hA : IsOpen (e '' S) := e.isOpen_image_of_subset_source hS hsub
  have hrange : ((finiteExtension_smallBallExpHom p K r hr hrad hnorm).range :
      Set (Metric.sphere (0 : K) 1)) =
      ((↑) : Metric.sphere (0 : K) 1 → K) ⁻¹' (e '' S) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := hz
      exact ⟨(x.toAdd : K), by
        exact x.toAdd.property, rfl⟩
    · rintro ⟨x, hx, hzx⟩
      have hxB : x ∈ finiteExtension_smallBallAddSubgroup p K r hr := hx
      exact ⟨Multiplicative.ofAdd ⟨x, hxB⟩, Subtype.ext (by simpa [e,
        finiteExtension_expLocalHomeomorph] using hzx)⟩
  rw [hrange]
  exact hA.preimage continuous_subtype_val

theorem finiteExtension_smallBallExpHom_finiteIndex
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r : ℝ) (hr : 0 < r)
    (hsource : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → x ∈ (finiteExtension_expLocalHomeomorph p K).source)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    (finiteExtension_smallBallExpHom p K r hr hrad hnorm).range.FiniteIndex := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let H := (finiteExtension_smallBallExpHom p K r hr hrad hnorm).range
  have hH : IsOpen (H : Set (Metric.sphere (0 : K) 1)) :=
    finiteExtension_smallBallExpHom_range_open p K r hr hsource hrad hnorm
  letI : DiscreteTopology (Metric.sphere (0 : K) 1 ⧸ H) :=
    QuotientGroup.discreteTopology_iff.mpr hH
  letI : Finite (Metric.sphere (0 : K) 1 ⧸ H) :=
    finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

noncomputable def finiteExtension_closedBallAddSubgroup
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (s : ℝ) (hs : 0 < s) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    AddSubgroup K := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  exact (IsUltrametricDist.closedBall_openAddSubgroup K hs).toAddSubgroup

noncomputable def finiteExtension_closedBallExpHom
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    Multiplicative (finiteExtension_closedBallAddSubgroup p K s hs) →*
      Metric.sphere (0 : K) 1 := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : CompleteSpace K := inferInstance
  let B := finiteExtension_closedBallAddSubgroup p K s hs
  have hmem (x : B) : ‖(x : K)‖ < r := by
    have hx := x.property
    change (x : K) ∈ Metric.closedBall (0 : K) s at hx
    exact lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx) hsr
  let f : Multiplicative B → Metric.sphere (0 : K) 1 :=
    fun x => ⟨NormedSpace.exp (x.toAdd : K),
      mem_sphere_zero_iff_norm.mpr (hnorm _ (hmem x.toAdd))⟩
  refine {
    toFun := f
    map_one' := ?_
    map_mul' := ?_
  }
  · apply Subtype.ext
    exact NormedSpace.exp_zero
  · intro x y
    apply Subtype.ext
    apply NormedSpace.exp_add_of_mem_ball (𝕂 := ℚ_[p])
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2 (hmem x.toAdd)) hrad
    · simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr).2 (hmem y.toAdd)) hrad

theorem finiteExtension_closedBallExpHom_range_open
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hsource : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → x ∈ (finiteExtension_expLocalHomeomorph p K).source)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    IsOpen ((finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm).range :
      Set (Metric.sphere (0 : K) 1)) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  let e := finiteExtension_expLocalHomeomorph p K
  let S : Set K := Metric.closedBall 0 s
  have hS : IsOpen S := IsUltrametricDist.isOpen_closedBall 0 hs.ne'
  have hsub : S ⊆ e.source := by
    intro x hx
    exact hsource x (lt_of_le_of_lt
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx) hsr)
  have hA : IsOpen (e '' S) := e.isOpen_image_of_subset_source hS hsub
  have hrange : ((finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm).range :
      Set (Metric.sphere (0 : K) 1)) =
      ((↑) : Metric.sphere (0 : K) 1 → K) ⁻¹' (e '' S) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := hz
      exact ⟨(x.toAdd : K), x.toAdd.property, rfl⟩
    · rintro ⟨x, hx, hzx⟩
      have hxB : x ∈ finiteExtension_closedBallAddSubgroup p K s hs := hx
      exact ⟨Multiplicative.ofAdd ⟨x, hxB⟩, Subtype.ext (by simpa [e,
        finiteExtension_expLocalHomeomorph] using hzx)⟩
  rw [hrange]
  exact hA.preimage continuous_subtype_val

theorem finiteExtension_closedBallExpHom_finiteIndex
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hsource : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → x ∈ (finiteExtension_expLocalHomeomorph p K).source)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    (finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm).range.FiniteIndex := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let H := (finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm).range
  have hH : IsOpen (H : Set (Metric.sphere (0 : K) 1)) :=
    finiteExtension_closedBallExpHom_range_open p K r s hr hs hsr
      hsource hrad hnorm
  letI : DiscreteTopology (Metric.sphere (0 : K) 1 ⧸ H) :=
    QuotientGroup.discreteTopology_iff.mpr hH
  letI : Finite (Metric.sphere (0 : K) 1 ⧸ H) :=
    finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finiteExtension_closedBallExpHom_injective
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hsource : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → x ∈ (finiteExtension_expLocalHomeomorph p K).source)
    (hrad : ENNReal.ofReal r <
      (letI : NontriviallyNormedField K :=
        spectralNorm.nontriviallyNormedField ℚ_[p] K
       letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
       (NormedSpace.expSeries ℚ_[p] K).radius))
    (hnorm : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
      ∀ x : K, ‖x‖ < r → ‖NormedSpace.exp x‖ = 1) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    Function.Injective
      (finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  intro x y hxy
  have hmem (z : finiteExtension_closedBallAddSubgroup p K s hs) :
      ‖(z : K)‖ < r := by
    have hz := z.property
    change (z : K) ∈ Metric.closedBall (0 : K) s at hz
    exact lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) hsr
  have heq : (x.toAdd : K) = (y.toAdd : K) :=
    (finiteExtension_expLocalHomeomorph p K).injOn
      (hsource _ (hmem x.toAdd)) (hsource _ (hmem y.toAdd))
      (congrArg Subtype.val hxy)
  apply (EquivLike.injective (Multiplicative.ofAdd :
    finiteExtension_closedBallAddSubgroup p K s hs ≃
      Multiplicative (finiteExtension_closedBallAddSubgroup p K s hs)))
  exact Subtype.val_injective heq

end NT0212LogPort


/- Source: DeepClosedBall.lean -/
set_option autoImplicit false
noncomputable section

namespace NT0212LogPort

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance deepClosedBallAlgebra : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance deepClosedBallTower : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

theorem spectralNorm_le_one_of_mem_integralClosure'
    {x : K} (hx : x ∈ integralClosure ℤ_[p] K) :
    spectralNorm ℚ_[p] K x ≤ 1 := by
  have hmin : minpoly ℚ_[p] x =
      (minpoly ℤ_[p] x).map (algebraMap ℤ_[p] ℚ_[p]) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hx
  have hcoeff (n : ℕ) : ‖(minpoly ℚ_[p] x).coeff n‖ ≤ 1 := by
    rw [hmin, Polynomial.coeff_map]
    exact (minpoly ℤ_[p] x).coeff n |>.property
  exact (spectralValue_le_one_iff
    (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)).2 hcoeff

theorem mem_integralClosure_of_spectralNorm_le_one'
    {x : K} (hx : spectralNorm ℚ_[p] K x ≤ 1) :
    x ∈ integralClosure ℤ_[p] K := by
  let P := minpoly ℚ_[p] x
  have hPmonic : P.Monic :=
    minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hcoeff (n : ℕ) : ‖P.coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hPmonic).1 hx n
  have hrange : P ∈ (Polynomial.mapRingHom
      (algebraMap ℤ_[p] ℚ_[p])).range := by
    apply (Polynomial.mem_map_range (algebraMap ℤ_[p] ℚ_[p])).2
    intro n
    exact ⟨⟨P.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hrange
  have hQmap : Q.map (algebraMap ℤ_[p] ℚ_[p]) = P := by
    simpa only [Polynomial.coe_mapRingHom] using hQ
  have hQmonic : Q.Monic := by
    apply Polynomial.monic_of_injective
      (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [hQmap]
    exact hPmonic
  change IsIntegral ℤ_[p] x
  refine ⟨Q, hQmonic, ?_⟩
  change Polynomial.aeval x Q = 0
  calc
    Polynomial.aeval x Q = Polynomial.aeval x (Q.map (algebraMap ℤ_[p] ℚ_[p])) :=
      (Polynomial.aeval_map_algebraMap ℚ_[p] x Q).symm
    _ = Polynomial.aeval x P := by rw [hQmap]
    _ = 0 := minpoly.aeval ℚ_[p] x

theorem deep_closedBall_mem_iff
    (N : ℕ) (x : K) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    x ∈ Metric.closedBall (0 : K) ‖((p : ℚ_[p]) ^ N)‖ ↔
      ∃ y : integralClosure ℤ_[p] K,
        x = ((p : ℚ_[p]) ^ N) • (y : K) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  let a : ℚ_[p] := (p : ℚ_[p]) ^ N
  have ha : a ≠ 0 := by
    dsimp [a]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  constructor
  · intro hx
    let y : K := a⁻¹ • x
    have hy : spectralNorm ℚ_[p] K y ≤ 1 := by
      have hxa : ‖x‖ ≤ ‖a‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, a] using hx
      calc
        spectralNorm ℚ_[p] K y = ‖a⁻¹‖ * ‖x‖ := by
          rw [spectralNorm_smul _ (Algebra.IsAlgebraic.isAlgebraic x)]
          rfl
        _ ≤ ‖a⁻¹‖ * ‖a‖ := mul_le_mul_of_nonneg_left hxa (norm_nonneg _)
        _ = 1 := by rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    refine ⟨⟨y, mem_integralClosure_of_spectralNorm_le_one' p K hy⟩, ?_⟩
    change x = a • (a⁻¹ • x)
    simp [smul_smul, ha]
  · rintro ⟨y, rfl⟩
    have hy := spectralNorm_le_one_of_mem_integralClosure' p K y.property
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsmul := spectralNorm_smul a
      (Algebra.IsAlgebraic.isAlgebraic (y : K))
    change spectralNorm ℚ_[p] K (a • (y : K)) ≤ ‖a‖
    rw [hsmul]
    simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg a)

noncomputable def deepClosedBallAddEquiv
    (N : ℕ) :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : IsUltrametricDist K :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
    integralClosure ℤ_[p] K ≃+
      (IsUltrametricDist.closedBall_openAddSubgroup K
        (show 0 < ‖((p : ℚ_[p]) ^ N)‖ from by
          apply norm_pos_iff.mpr
          exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).toAddSubgroup := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  let a : ℚ_[p] := (p : ℚ_[p]) ^ N
  have ha : a ≠ 0 := by
    dsimp [a]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hs : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let B := (IsUltrametricDist.closedBall_openAddSubgroup K hs).toAddSubgroup
  let f : integralClosure ℤ_[p] K → B := fun x =>
    ⟨a • (x : K), (deep_closedBall_mem_iff p K N _).2 ⟨x, rfl⟩⟩
  let g : B → integralClosure ℤ_[p] K := fun x =>
    ⟨a⁻¹ • (x : K), by
      obtain ⟨y, hy⟩ := (deep_closedBall_mem_iff p K N _).1 x.property
      simp [a, hy, smul_smul, ha]⟩
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
  }
  · intro x
    apply Subtype.ext
    simp [f, g, smul_smul, ha]
  · intro x
    apply Subtype.ext
    simp [f, g, smul_smul, ha]
  · intro x y
    apply Subtype.ext
    simp [f, smul_add]

end NT0212LogPort

/- Source: IntegralClosureLattice.lean -/
set_option autoImplicit false

noncomputable section

namespace NT0212LogPort

open Module

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

theorem integralClosure_moduleFinite :
    Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) := by
  exact IsIntegralClosure.finite ℤ_[p] ℚ_[p] K
    (integralClosure ℤ_[p] K)

theorem integralClosure_moduleFree :
    Module.Free ℤ_[p] (integralClosure ℤ_[p] K) := by
  let : FaithfulSMul ℤ_[p] K :=
    FaithfulSMul.of_field_isFractionRing ℤ_[p] K ℚ_[p] K
  let : Module.IsTorsionFree ℤ_[p] K := inferInstance
  exact IsIntegralClosure.module_free
    ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)

theorem integralClosure_finrank :
    Module.finrank ℤ_[p] (integralClosure ℤ_[p] K) =
      Module.finrank ℚ_[p] K := by
  let : FaithfulSMul ℤ_[p] K :=
    FaithfulSMul.of_field_isFractionRing ℤ_[p] K ℚ_[p] K
  let : Module.IsTorsionFree ℤ_[p] K := inferInstance
  exact IsIntegralClosure.rank
    ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)

theorem nonzeroIdeal_moduleFinite
    (I : Ideal (integralClosure ℤ_[p] K)) :
    Module.Finite ℤ_[p] I := by
  letI : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) :=
    integralClosure_moduleFinite p K
  exact Module.Finite.of_injective
    (I.subtype.restrictScalars ℤ_[p]) Subtype.val_injective

theorem nonzeroIdeal_moduleFree
    (I : Ideal (integralClosure ℤ_[p] K)) :
    Module.Free ℤ_[p] I := by
  letI : Module.Finite ℤ_[p] I := nonzeroIdeal_moduleFinite p K I
  let : FaithfulSMul ℤ_[p] K :=
    FaithfulSMul.of_field_isFractionRing ℤ_[p] K ℚ_[p] K
  let : Module.IsTorsionFree ℤ_[p] K := inferInstance
  let : Module.IsTorsionFree ℤ_[p] (integralClosure ℤ_[p] K) := inferInstance
  let : Module.IsTorsionFree ℤ_[p] I := inferInstance
  exact Module.free_of_finite_type_torsion_free'

theorem nonzeroIdeal_finrank
    (I : Ideal (integralClosure ℤ_[p] K)) (hI : I ≠ ⊥) :
    Module.finrank ℤ_[p] I = Module.finrank ℚ_[p] K := by
  letI : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) :=
    integralClosure_moduleFinite p K
  letI : Module.Free ℤ_[p] (integralClosure ℤ_[p] K) :=
    integralClosure_moduleFree p K
  let b : Basis (Fin (Module.finrank ℚ_[p] K)) ℤ_[p]
      (integralClosure ℤ_[p] K) :=
    Module.finBasisOfFinrankEq ℤ_[p] (integralClosure ℤ_[p] K)
      (integralClosure_finrank p K)
  calc
    Module.finrank ℤ_[p] I =
        Module.finrank ℤ_[p] (integralClosure ℤ_[p] K) :=
      Ideal.finrank_eq_finrank b I hI
    _ = Module.finrank ℚ_[p] K := integralClosure_finrank p K

noncomputable def nonzeroIdeal_linearEquivPi
    (I : Ideal (integralClosure ℤ_[p] K)) (hI : I ≠ ⊥) :
    I ≃ₗ[ℤ_[p]] (Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) := by
  letI : Module.Finite ℤ_[p] I := nonzeroIdeal_moduleFinite p K I
  letI : Module.Free ℤ_[p] I := nonzeroIdeal_moduleFree p K I
  exact (Module.finBasisOfFinrankEq ℤ_[p] I
    (nonzeroIdeal_finrank p K I hI)).equivFun

end NT0212LogPort

/- Source: DeepUnitRank.lean -/
set_option autoImplicit false
noncomputable section

namespace NT0212LogPort

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

theorem exists_finiteIndex_exp_rank_subgroup_sphere :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
    ∃ H : Subgroup (Metric.sphere (0 : K) 1), H.FiniteIndex ∧
      Nonempty (Additive H ≃+
        (Fin (Module.finrank ℚ_[p] K) → ℤ_[p])) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  obtain ⟨r, hr, hsource, hrad, hnorm⟩ := finiteExtension_exp_group_ball p K
  have hp : ‖(p : ℚ_[p])‖ < (1 : ℝ) := Padic.norm_p_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr hp
  let s := ‖((p : ℚ_[p]) ^ N)‖
  have hs : 0 < s := by
    dsimp [s]
    apply norm_pos_iff.mpr
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hsr : s < r := by simpa only [s, norm_pow] using hN
  let f := finiteExtension_closedBallExpHom p K r s hr hs hsr hrad hnorm
  have hf : Function.Injective f :=
    finiteExtension_closedBallExpHom_injective p K r s hr hs hsr
      hsource hrad hnorm
  let H := f.range
  have hH : H.FiniteIndex :=
    finiteExtension_closedBallExpHom_finiteIndex p K r s hr hs hsr
      hsource hrad hnorm
  let e₁ : integralClosure ℤ_[p] K ≃+
      finiteExtension_closedBallAddSubgroup p K s hs := by
    simpa only [s, finiteExtension_closedBallAddSubgroup] using
      deepClosedBallAddEquiv p K N
  letI : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) :=
    integralClosure_moduleFinite p K
  letI : Module.Free ℤ_[p] (integralClosure ℤ_[p] K) :=
    integralClosure_moduleFree p K
  let e₂ : integralClosure ℤ_[p] K ≃+
      (Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) :=
    (Module.finBasisOfFinrankEq ℤ_[p] (integralClosure ℤ_[p] K)
      (integralClosure_finrank p K)).equivFun.toAddEquiv
  let e₃ : Multiplicative (finiteExtension_closedBallAddSubgroup p K s hs) ≃* H :=
    MonoidHom.ofInjective hf
  refine ⟨H, hH, ⟨?_⟩⟩
  exact (e₃.toAdditiveRight.symm).trans
    ((AddEquiv.additiveMultiplicative
      (finiteExtension_closedBallAddSubgroup p K s hs)).trans
      (e₁.symm.trans e₂))

end NT0212LogPort

/- Source: SpectralIntegerRing.lean -/
set_option autoImplicit false
noncomputable section

namespace NT0212LogPort

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance spectralIntegerRingAlgebra : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance spectralIntegerRingTower : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

theorem spectralNorm_le_one_of_mem_integralClosure
    {x : K} (hx : x ∈ integralClosure ℤ_[p] K) :
    spectralNorm ℚ_[p] K x ≤ 1 := by
  have hmin : minpoly ℚ_[p] x =
      (minpoly ℤ_[p] x).map (algebraMap ℤ_[p] ℚ_[p]) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hx
  have hcoeff (n : ℕ) : ‖(minpoly ℚ_[p] x).coeff n‖ ≤ 1 := by
    rw [hmin, Polynomial.coeff_map]
    exact (minpoly ℤ_[p] x).coeff n |>.property
  exact (spectralValue_le_one_iff
    (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)).2 hcoeff

theorem mem_integralClosure_of_spectralNorm_le_one
    {x : K} (hx : spectralNorm ℚ_[p] K x ≤ 1) :
    x ∈ integralClosure ℤ_[p] K := by
  let P := minpoly ℚ_[p] x
  have hPmonic : P.Monic :=
    minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hcoeff (n : ℕ) : ‖P.coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hPmonic).1 hx n
  have hrange : P ∈ (Polynomial.mapRingHom
      (algebraMap ℤ_[p] ℚ_[p])).range := by
    apply (Polynomial.mem_map_range (algebraMap ℤ_[p] ℚ_[p])).2
    intro n
    exact ⟨⟨P.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hrange
  have hQmap : Q.map (algebraMap ℤ_[p] ℚ_[p]) = P := by
    simpa only [Polynomial.coe_mapRingHom] using hQ
  have hQmonic : Q.Monic := by
    apply Polynomial.monic_of_injective
      (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [hQmap]
    exact hPmonic
  change IsIntegral ℤ_[p] x
  refine ⟨Q, hQmonic, ?_⟩
  change Polynomial.aeval x Q = 0
  calc
    Polynomial.aeval x Q = Polynomial.aeval x (Q.map (algebraMap ℤ_[p] ℚ_[p])) :=
      (Polynomial.aeval_map_algebraMap ℚ_[p] x Q).symm
    _ = Polynomial.aeval x P := by rw [hQmap]
    _ = 0 := minpoly.aeval ℚ_[p] x

end NT0212LogPort

/- Source: SphereUnits.lean -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace NT0212LogPort

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

noncomputable def normOneSphereEquivIntegralClosureUnits :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    Metric.sphere (0 : K) 1 ≃* (integralClosure ℤ_[p] K)ˣ := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  let O := integralClosure ℤ_[p] K
  have hmem (x : K) (hx : ‖x‖ = 1) : x ∈ O :=
    mem_integralClosure_of_spectralNorm_le_one p K hx.le
  have hmem_inv (x : K) (hx : ‖x‖ = 1) : x⁻¹ ∈ O := by
    apply hmem
    rw [norm_inv, hx, inv_one]
  let f : Metric.sphere (0 : K) 1 → Oˣ := fun x =>
    ⟨⟨(x : K), hmem x (mem_sphere_zero_iff_norm.mp x.property)⟩,
      ⟨(x : K)⁻¹, hmem_inv x (mem_sphere_zero_iff_norm.mp x.property)⟩,
      by apply Subtype.ext; exact mul_inv_cancel₀ (by
        intro h; have hx : ‖(x : K)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
        rw [h, norm_zero] at hx
        norm_num at hx),
      by apply Subtype.ext; exact inv_mul_cancel₀ (by
        intro h; have hx : ‖(x : K)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
        rw [h, norm_zero] at hx
        norm_num at hx)⟩
  have hnorm_unit (u : Oˣ) : ‖((u : O) : K)‖ = 1 := by
    have hu : ‖((u : O) : K)‖ ≤ 1 :=
      spectralNorm_le_one_of_mem_integralClosure p K u.val.property
    have huinv : ‖(((u⁻¹ : Oˣ) : O) : K)‖ ≤ 1 :=
      spectralNorm_le_one_of_mem_integralClosure p K (u⁻¹ : Oˣ).val.property
    have hmul : ‖((u : O) : K)‖ * ‖(((u⁻¹ : Oˣ) : O) : K)‖ = 1 := by
      rw [← norm_mul]
      have h : ((u : O) : K) * (((u⁻¹ : Oˣ) : O) : K) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [h, norm_one]
    apply le_antisymm hu
    calc
      (1 : ℝ) = ‖((u : O) : K)‖ * ‖(((u⁻¹ : Oˣ) : O) : K)‖ := hmul.symm
      _ ≤ ‖((u : O) : K)‖ * 1 :=
        mul_le_mul_of_nonneg_left huinv (norm_nonneg _)
      _ = ‖((u : O) : K)‖ := mul_one _
  let g : Oˣ → Metric.sphere (0 : K) 1 := fun u =>
    ⟨((u : O) : K), mem_sphere_zero_iff_norm.mpr (hnorm_unit u)⟩
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
  }
  · intro x
    apply Subtype.ext
    rfl
  · intro u
    apply Units.ext
    apply Subtype.ext
    rfl
  · intro x y
    apply Units.ext
    apply Subtype.ext
    rfl

theorem exists_finiteIndex_exp_rank_subgroup_units :
    ∃ H : Subgroup (integralClosure ℤ_[p] K)ˣ, H.FiniteIndex ∧
      Nonempty (Additive H ≃+
        (Fin (Module.finrank ℚ_[p] K) → ℤ_[p])) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  let e := normOneSphereEquivIntegralClosureUnits p K
  obtain ⟨H, hH, ⟨hE⟩⟩ := exists_finiteIndex_exp_rank_subgroup_sphere p K
  let U : Subgroup (integralClosure ℤ_[p] K)ˣ := H.map e.toMonoidHom
  have hU : U.FiniteIndex := by
    have hi : U.index = H.index := H.index_map_equiv e
    exact Subgroup.finiteIndex_iff.mpr (hi ▸ Subgroup.finiteIndex_iff.mp hH)
  refine ⟨U, hU, ⟨?_⟩⟩
  let eH : H ≃* U := e.subgroupMap H
  exact eH.symm.toAdditive.trans hE

end NT0212LogPort

-- Source: .workspace/tmp/nt0212-logport/SphereToValuationUnits.lean

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace NT0212LogPort

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance : Algebra ℤ_[p] K :=
  Algebra.restrictScalars ℤ_[p] ℚ_[p] K
local instance : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

private noncomputable def normOneUnitMap :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    Metric.sphere (0 : K) 1 →* Kˣ := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  exact (Units.map (algebraMap (integralClosure ℤ_[p] K) K).toMonoidHom).comp
    (normOneSphereEquivIntegralClosureUnits p K).toMonoidHom

private theorem normOneUnitMap_apply
    (x : letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      Metric.sphere (0 : K) 1) :
    ((normOneUnitMap p K x : Kˣ) : K) = x := rfl

private theorem normOneUnitMap_injective :
    Function.Injective (normOneUnitMap p K) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun u : Kˣ => (u : K)) h

private theorem normOneUnitMap_surjective_normOne
    (u : Kˣ) (hu : (letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
      ‖(u : K)‖) = 1) :
    ∃ x, normOneUnitMap p K x = u := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  refine ⟨⟨(u : K), mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
  apply Units.ext
  rfl

theorem exists_normOneUnitLattice :
    ∃ (N : ℕ) (u : (Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) →+
        Additive Kˣ),
      N ≠ 0 ∧ Function.Injective u ∧
      (∀ w, (letI : NontriviallyNormedField K :=
          spectralNorm.nontriviallyNormedField ℚ_[p] K
        ‖((u w).toMul : Kˣ).val‖) = 1) ∧
      (∀ v : Kˣ, (letI : NontriviallyNormedField K :=
          spectralNorm.nontriviallyNormedField ℚ_[p] K
        ‖(v : K)‖) = 1 →
        ∃ w, (u w).toMul = v ^ N) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_finiteIndex_exp_rank_subgroup_sphere p K
  letI : H.FiniteIndex := hH
  let N : ℕ := Nat.card (Metric.sphere (0 : K) 1 ⧸ H)
  have hN : N ≠ 0 := (Nat.card_ne_zero).2 ⟨⟨1⟩, inferInstance⟩
  have hpow (x : Metric.sphere (0 : K) 1) : x ^ N ∈ H := by
    have hx : (QuotientGroup.mk x : Metric.sphere (0 : K) 1 ⧸ H) ^ N = 1 :=
      pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
    exact hx
  let m : H →* Kˣ := (normOneUnitMap p K).comp H.subtype
  let u : (Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) →+ Additive Kˣ :=
    m.toAdditive.comp e.symm.toAddMonoidHom
  have hu : Function.Injective u := by
    intro x y hxy
    apply e.symm.injective
    apply Subtype.ext
    apply normOneUnitMap_injective p K
    exact congrArg Additive.toMul hxy
  refine ⟨N, u, hN, hu, ?_, ?_⟩
  · intro w
    change ‖((e.symm w).toMul : Metric.sphere (0 : K) 1).val‖ = 1
    exact mem_sphere_zero_iff_norm.mp (e.symm w).toMul.val.property
  intro v hv
  obtain ⟨x, hx⟩ := normOneUnitMap_surjective_normOne p K v hv
  let y : H := ⟨x ^ N, hpow x⟩
  refine ⟨e (Additive.ofMul y), ?_⟩
  change normOneUnitMap p K ((e.symm (e (Additive.ofMul y))).toMul :
      Metric.sphere (0 : K) 1) = v ^ N
  rw [e.symm_apply_apply]
  change normOneUnitMap p K (y : Metric.sphere (0 : K) 1) = v ^ N
  change normOneUnitMap p K (x ^ N) = v ^ N
  rw [map_pow, hx]


end NT0212LogPort

-- Source: .workspace/tmp/NT0212SamePrimeActualDecomp.lean
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace NT0212LogPort

open scoped NormedField NNReal Valued

variable (p : ℕ) [Fact p.Prime]
variable (K : Type) [Field K] [Algebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]

local instance : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite _ _

theorem exists_uniformizer_sphere_decomposition :
    letI : NontriviallyNormedField K :=
      spectralNorm.nontriviallyNormedField ℚ_[p] K
    ∃ π : Kˣ,
      (∀ x : Kˣ, ∃ z : ℤ, ∃ u : Metric.sphere (0 : K) 1,
        x = π ^ z * unitSphereToUnits K u) ∧
      (∀ z : ℤ, ∀ u : Metric.sphere (0 : K) 1,
        π ^ z = unitSphereToUnits K u → z = 0) := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  letI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm : IsNonarchimedean (spectralNorm ℚ_[p] K))
  letI : NormedSpace ℚ_[p] K := spectralNorm.normedSpace ℚ_[p] K
  haveI : LocallyCompactSpace K :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[p] K
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace ℚ_[p]
  let v : Valuation K ℝ≥0 := NormedField.valuation
  let O : ValuationSubring K := v.valuationSubring
  have hprops : CompleteSpace K ∧ IsDiscreteValuationRing O ∧
      Finite (IsLocalRing.ResidueField O) := by
    have hR : Valuation.RankOne v := inferInstance
    let nK : NontriviallyNormedField K := inferInstance
    letI : Valued K ℝ≥0 := NormedField.toValued
    letI : NontriviallyNormedField K := nK
    letI : Valuation.RankOne (Valued.v : Valuation K ℝ≥0) := hR
    let nK' : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℝ≥0
    have hP' : @ProperSpace K nK'.toNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing.toPseudoMetricSpace := by
      letI : NontriviallyNormedField K := nK'
      letI : LocallyCompactSpace K := inferInstance
      exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    simpa only [O, v] using
      (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
        (K := K)).mp hP'
  letI : IsDiscreteValuationRing O := hprops.2.1
  obtain ⟨π, hdecO, hsepO⟩ :=
    NT0212OtherPrimePrincipalUnits.dvr_fraction_field_decomposition_unique O
  have hnorm (u : Oˣ) : ‖((u : O) : K)‖ = 1 := by
    have huval : v ((u : O) : K) = 1 := by
      exact (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp u.isUnit
    have hh : ‖((u : O) : K)‖₊ = 1 := by
      simpa only [v, NormedField.valuation_apply] using huval
    have hhr := congrArg (fun a : ℝ≥0 => (a : ℝ)) hh
    simpa only [coe_nnnorm, NNReal.coe_one] using hhr
  have hsphere (u : Oˣ) : ((u : O) : K) ∈ Metric.sphere (0 : K) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm u
  let f : Oˣ → Metric.sphere (0 : K) 1 :=
    fun u => ⟨((u : O) : K), hsphere u⟩
  have hf (u : Oˣ) :
      unitSphereToUnits K (f u) =
        Units.map (algebraMap O K).toMonoidHom u := by
    apply Units.ext
    rfl
  refine ⟨π, ?_, ?_⟩
  · intro x
    obtain ⟨z, u, hu⟩ := hdecO x
    exact ⟨z, f u, by simpa only [hf] using hu⟩
  · intro z u hu
    have hunit : ‖(u : K)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    have hval : v (u : K) = 1 := by
      have hh : ‖(u : K)‖₊ = 1 := by
        apply NNReal.coe_inj.mp
        simpa only [coe_nnnorm] using hunit
      simpa only [v, NormedField.valuation_apply] using hh
    have hmem : (u : K) ∈ O := by
      change v (u : K) ≤ 1
      exact hval.le
    let uO : O := ⟨(u : K), hmem⟩
    have huO : IsUnit uO := by
      apply (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mpr
      exact hval
    let u' : Oˣ := huO.unit
    have heq : unitSphereToUnits K u =
        Units.map (algebraMap O K).toMonoidHom u' := by
      apply Units.ext
      rfl
    exact hsepO z u' (heq ▸ hu)

end NT0212LogPort

-- Source: .workspace/tmp/NT0212SamePrimeCorank.lean

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace NT0212LogPort

open LeanNTBench.Iwasawa

theorem actual_same_prime_corank (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] :
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
    zpCorank p (CyclotomicH1 p K) =
      Module.finrank ℚ_[p] K + 1 := by
  letI : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI : CharZero K := Algebra.charZero_of_charZero ℚ_[p] K
  obtain ⟨π, hdec, hsep⟩ := exists_uniformizer_sphere_decomposition p K
  obtain ⟨N, u, hN, hu, hunorm, hpow⟩ := exists_normOneUnitLattice p K
  let U : Subgroup Kˣ := (unitSphereToUnits K).range
  have hdec' : ∀ x : Kˣ, ∃ z : ℤ, ∃ v : U,
      x = π ^ z * v.val := by
    intro x
    obtain ⟨z, v, hv⟩ := hdec x
    exact ⟨z, ⟨unitSphereToUnits K v, ⟨v, rfl⟩⟩, hv⟩
  have hsep' : ∀ z : ℤ, ∀ w : Fin (Module.finrank ℚ_[p] K) → ℤ_[p],
      π ^ z = (u w).toMul → z = 0 := by
    intro z w hw
    let s : Metric.sphere (0 : K) 1 :=
      ⟨((u w).toMul : Kˣ).val, mem_sphere_zero_iff_norm.mpr (hunorm w)⟩
    apply hsep z s
    calc
      π ^ z = (u w).toMul := hw
      _ = unitSphereToUnits K s := by apply Units.ext; rfl
  have hunit : ∀ v : U, ∃ w : Fin (Module.finrank ℚ_[p] K) → ℤ_[p],
      (u w).toMul = v.val ^ N := by
    intro v
    obtain ⟨s, hs⟩ := v.property
    apply hpow v.val
    rw [← hs]
    exact mem_sphere_zero_iff_norm.mp s.property
  exact Greenberg_Ex_2_4.Greenberg.IwasawaBenchmark.cofinite_corank_of_uniformizer_unit_lattice
    (Module.finrank ℚ_[p] K) N hN π U u hu hsep' hdec' hunit


end NT0212LogPort

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

/-- Greenberg Exercise 2.4 for actual cyclotomic cohomology. -/
theorem ex_2_4 {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (K : Type) [Field K] [Algebra ℚ_[l] K] [FiniteDimensional ℚ_[l] K] :
    Finite (CyclotomicH0 p K) ∧
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
    zpCorank p (CyclotomicH1 p K) =
      if l = p then (Module.finrank ℚ_[l] K : ℕ∞) + 1 else 1 := by
  refine ⟨finite_cyclotomicH0_actual (p := p) (l := l) K, ?_⟩
  by_cases h : l = p
  · subst l
    obtain ⟨hcof, hrank⟩ := NT0212LogPort.actual_same_prime_corank p K
    refine ⟨hcof, ?_⟩
    simpa using hrank
  · obtain ⟨hcof, hrank⟩ := finite_extension_other_prime_h1_cofinite_corank K (Ne.symm h)
    exact ⟨hcof, by simpa [h] using hrank⟩

#print axioms ex_2_4

end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4
