/- @problem
id:          NT-9019
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.1.3
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_1_3.lean
status:      accepted
targets:     instance#1, algNTex_4_1_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/4 https://github.com/ahhwuhu/LeanANT/pull/111
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_1_3

open Polynomial NumberField Algebra

noncomputable abbrev f : ℚ[X] := X ^ 2 + 5

private theorem f_monic : f.Monic := by
  simpa [f] using (monic_X_pow_add_C (a := (5 : ℚ)) (by decide : 2 ≠ 0))

private theorem f_irreducible : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [f, natDegree_add_eq_left_of_natDegree_lt]
  · intro x hx
    have h : x ^ 2 + 5 = 0 := by simpa [f] using hx
    have h' : (x : ℝ) ^ 2 + 5 = 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (x : ℝ)]

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

noncomputable abbrev K := AdjoinRoot f

private noncomputable abbrev F5 : ℤ[X] := X ^ 2 + 5
private noncomputable abbrev F2 : ℤ[X] := X ^ 2 - 2 * X + 6

private theorem F5_eisenstein : F5.IsEisensteinAt (Ideal.span {(5 : ℤ)}) := by
  apply (show F5.Monic by simpa [F5] using (monic_X_pow_add_C (a := (5 : ℤ)) (by decide : 2 ≠ 0))).isEisensteinAt_of_mem_of_notMem
  · exact (Ideal.span_singleton_ne_top (by norm_num [Int.isUnit_iff] : ¬ IsUnit (5 : ℤ)))
  · intro n hn
    have hn' : n < 2 := by simpa [F5, natDegree_add_eq_left_of_natDegree_lt] using hn
    interval_cases n <;> simp [F5, Ideal.mem_span_singleton]
  · simp [F5, Ideal.mem_span_singleton, Ideal.span_singleton_pow]

private theorem F2_eisenstein : F2.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  apply (show F2.Monic by simpa [F2] using
    (isMonicOfDegree_sub_add_two (2 : ℤ) (6 : ℤ)).monic).isEisensteinAt_of_mem_of_notMem
  · exact (Ideal.span_singleton_ne_top (by norm_num [Int.isUnit_iff] : ¬ IsUnit (2 : ℤ)))
  · intro n hn
    have hdeg : F2.natDegree = 2 := by
      simpa [F2] using (isMonicOfDegree_sub_add_two (2 : ℤ) (6 : ℤ)).natDegree_eq
    have hn' : n < 2 := hdeg ▸ hn
    interval_cases n <;> simp [F2, Ideal.mem_span_singleton]
  · simp [F2, Ideal.mem_span_singleton, Ideal.span_singleton_pow]

private theorem F5_map : F5.map (algebraMap ℤ ℚ) = f := by
  simp [F5, f]

private theorem root_integral : IsIntegral ℤ (AdjoinRoot.root f) := by
  refine ⟨F5, by simpa [F5] using (monic_X_pow_add_C (a := (5 : ℤ)) (by decide : 2 ≠ 0)), ?_⟩
  change aeval (AdjoinRoot.root f) F5 = 0
  rw [← Polynomial.aeval_map_algebraMap (A := ℚ) (AdjoinRoot.root f) F5, F5_map]
  exact AdjoinRoot.eval₂_root f

private theorem minpoly_root : minpoly ℚ (AdjoinRoot.root f) = f := by
  exact (minpoly.eq_of_irreducible_of_monic f_irreducible
    (by exact AdjoinRoot.eval₂_root f) f_monic).symm

private theorem minpoly_root_int : minpoly ℤ (AdjoinRoot.root f) = F5 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  simpa only [F5_map] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ root_integral).symm.trans minpoly_root

private theorem F2_map : F2.map (algebraMap ℤ ℚ) = f.comp (X - C 1) := by
  simp [F2, f]
  ring

private theorem root_shift_integral : IsIntegral ℤ (AdjoinRoot.root f + 1) := by
  exact root_integral.add isIntegral_one

private theorem minpoly_root_shift : minpoly ℚ (AdjoinRoot.root f + 1) = F2.map (algebraMap ℤ ℚ) := by
  rw [show (1 : K) = algebraMap ℚ K 1 by simp, minpoly.add_algebraMap, minpoly_root]
  exact F2_map.symm

private theorem minpoly_root_shift_int : minpoly ℤ (AdjoinRoot.root f + 1) = F2 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ root_shift_integral).symm.trans minpoly_root_shift

private noncomputable abbrev B : PowerBasis ℚ K := AdjoinRoot.powerBasis f_monic.ne_zero

private theorem discr_B : discr ℚ B.basis = -20 := by
  rw [Algebra.discr_powerBasis_eq_norm]
  rw [show B.gen = AdjoinRoot.root f by rfl, minpoly_root]
  have hderiv : aeval (AdjoinRoot.root f) f.derivative = 2 * AdjoinRoot.root f := by
    simp [f, Polynomial.derivative_add, Polynomial.derivative_pow]
  rw [hderiv, map_mul]
  have hdim : B.dim = 2 := by simp [B, f, AdjoinRoot.powerBasis_dim, natDegree_add_eq_left_of_natDegree_lt]
  have hrnorm : Algebra.norm ℚ (AdjoinRoot.root f) = 5 := by
    rw [← show B.gen = AdjoinRoot.root f by rfl, B.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_root, f, natDegree_add_eq_left_of_natDegree_lt]
  rw [show (2 : K) = algebraMap ℚ K 2 by simp, Algebra.norm_algebraMap]
  rw [B.finrank]
  simp [hrnorm, f, natDegree_add_eq_left_of_natDegree_lt]
  norm_num

private theorem adjoin_root_shift : Algebra.adjoin ℚ {AdjoinRoot.root f + 1} = ⊤ := by
  apply B.adjoin_eq_top_of_gen_mem_adjoin
  change AdjoinRoot.root f ∈ Algebra.adjoin ℚ {AdjoinRoot.root f + 1}
  convert (Algebra.adjoin ℚ {AdjoinRoot.root f + 1}).sub_mem
    (Algebra.subset_adjoin (Set.mem_singleton _)) (Algebra.adjoin ℚ {AdjoinRoot.root f + 1}).one_mem using 1
  ring

private noncomputable abbrev B2 : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop root_shift_integral.tower_top adjoin_root_shift

private theorem B2_gen : B2.gen = AdjoinRoot.root f + 1 := by
  exact PowerBasis.ofAdjoinEqTop_gen root_shift_integral.tower_top adjoin_root_shift

private theorem adjoin_shift_eq : Algebra.adjoin ℤ {AdjoinRoot.root f + 1} =
    Algebra.adjoin ℤ {AdjoinRoot.root f} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    simp only [Set.singleton_subset_iff]
    exact (Algebra.adjoin ℤ {AdjoinRoot.root f}).add_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      (Algebra.adjoin ℤ {AdjoinRoot.root f}).one_mem
  · refine Algebra.adjoin_le ?_
    simp only [Set.singleton_subset_iff]
    convert (Algebra.adjoin ℤ {AdjoinRoot.root f + 1}).sub_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      (Algebra.adjoin ℤ {AdjoinRoot.root f + 1}).one_mem using 1
    ring

private theorem integral_mem_adjoin (z : K) (hz : IsIntegral ℤ z) :
    z ∈ Algebra.adjoin ℤ {AdjoinRoot.root f} := by
  have Hraw := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) root_integral hz
  have H20 : (20 : ℤ) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root f} := by
    rw [discr_B] at Hraw
    have Hneg : (-20 : ℤ) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root f} := by
      simpa [B, zsmul_eq_mul, Algebra.smul_def] using Hraw
    simpa using (Algebra.adjoin ℤ {AdjoinRoot.root f}).neg_mem Hneg
  have H4 : (4 : ℤ) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root f} := by
    have h5 : (5 : ℤ) ^ 1 • ((4 : ℤ) • z) ∈ Algebra.adjoin ℤ {B.gen} := by
      convert H20 using 1
      norm_num [zsmul_eq_mul]
      ring
    exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := B) (p := (5 : ℤ)) (n := 1) (Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 5))
      root_integral (hz.smul _) h5 (by simpa [B, minpoly_root_int] using F5_eisenstein)
  have H4' : (4 : ℤ) • z ∈ Algebra.adjoin ℤ {B2.gen} := by
    rw [B2_gen, adjoin_shift_eq]
    exact H4
  have H2 : z ∈ Algebra.adjoin ℤ {B2.gen} := by
    have h2 : (2 : ℤ) ^ 2 • z ∈ Algebra.adjoin ℤ {B2.gen} := by
      norm_num only [show (2 : ℤ) ^ 2 = 4 by norm_num]
      exact H4'
    exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := B2) (p := (2 : ℤ)) (n := 2) (Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 2))
      (by simpa [B2_gen] using root_shift_integral) hz h2
      (by simpa [B2_gen, minpoly_root_shift_int] using F2_eisenstein)
  simpa [B2_gen, adjoin_shift_eq] using H2

theorem algNTex_4_1_3 : integralClosure ℤ K =
    Algebra.adjoin ℤ {AdjoinRoot.root f} := by
  apply le_antisymm
  · intro z hz
    exact integral_mem_adjoin z hz
  · exact adjoin_le_integralClosure root_integral

end AlgNTex_4_1_3
