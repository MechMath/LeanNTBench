import Mathlib
set_option backward.isDefEq.respectTransparency false
namespace NT9037ProofSupport
open scoped nonZeroDivisors
open Polynomial Module NumberField
theorem basis_of_squarefree_discr {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι A S) (v : ι → S)
    (h : Squarefree (Algebra.discr A v)) :
    Function.Bijective (Finsupp.linearCombination A v) := by
  have hd : Algebra.discr A v = (e.toMatrix v).det ^ 2 * Algebra.discr A e := by
    simpa only [e.toMatrix_map_vecMul v] using
      (Algebra.discr_of_matrix_vecMul (A := A) e (e.toMatrix v))
  have hu : IsUnit (e.det v) := by
    apply h
    rw [Basis.det_apply, ← pow_two]
    exact ⟨Algebra.discr A e, hd⟩
  obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.mpr hu
  refine ⟨hli, ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  exact hspan


noncomputable abbrev f : ℚ[X] := X^2+C 31
instance : Fact (Irreducible f) := ⟨by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : f.natDegree = 2 := by
      rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]; simp
    simp [hd]
  · intro x hx
    simp [f, Polynomial.IsRoot.def] at hx
    nlinarith [sq_nonneg x]⟩
noncomputable abbrev K := AdjoinRoot f
noncomputable abbrev θ : K := AdjoinRoot.root f
noncomputable abbrev ω : K := (1+θ)/2
lemma f_monic : f.Monic := by unfold f; monicity <;> norm_num
lemma f_degree : f.natDegree = 2 := by unfold f; compute_degree <;> norm_num
lemma root_relation : θ^2+31=0 := by
  simpa [f] using AdjoinRoot.eval₂_root f
lemma omega_relation : ω^2-ω+8=0 := by
  dsimp [ω]
  linear_combination (1/4 : K)*root_relation
lemma omega_integral : IsIntegral ℤ ω := by
  refine ⟨X^2-X+8, ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using omega_relation
noncomputable def pb : PowerBasis ℚ K where
  gen := θ
  dim := 2
  basis := (AdjoinRoot.powerBasis f_monic.ne_zero).basis.reindex (finCongr f_degree)
  basis_eq_pow i := by
    rw [Basis.reindex_apply, (AdjoinRoot.powerBasis f_monic.ne_zero).basis_eq_pow]
    rfl
lemma pb_minpoly : pb.minpolyGen = f := by
  rw [PowerBasis.minpolyGen_eq]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic f_monic
lemma theta_matrix : Algebra.leftMulMatrix pb.basis θ =
    !![0,-31;1,0] := by
  change Algebra.leftMulMatrix pb.basis pb.gen = _
  rw [PowerBasis.leftMulMatrix, pb_minpoly]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [f, pb, Polynomial.coeff_X]
lemma trace_theta_pow (n : ℕ) : Algebra.trace ℚ K (θ^n) =
    Matrix.trace ((!![0,-31;1,0] : Matrix (Fin 2) (Fin 2) ℚ)^n) := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, map_pow, theta_matrix]
lemma trace_values : Algebra.trace ℚ K 1 = 2 ∧ Algebra.trace ℚ K θ = 0 ∧
    Algebra.trace ℚ K (θ^2) = -62 := by
  have h0 := trace_theta_pow 0
  have h1 := trace_theta_pow 1
  have h2 := trace_theta_pow 2
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pow_succ,
    Matrix.mul_apply, Matrix.one_apply] at h0 h1 h2
  simpa [pow_succ] using And.intro h0 (And.intro h1 h2)
lemma trace_aux : Algebra.trace ℚ K ω = 1 ∧ Algebra.trace ℚ K (ω^2) = -15 := by
  obtain ⟨h0,h1,h2⟩ := trace_values
  have hω : ω = (1/2 : ℚ) • (1+θ) := by simp [ω, Algebra.smul_def]; ring
  have hωω : ω^2 = (1/4 : ℚ) • (1+(2:ℚ) • θ+θ^2) := by
    simp [ω, Algebra.smul_def]; ring
  constructor
  · rw [hω, map_smul, map_add, h0, h1]; norm_num
  · rw [hωω, map_smul, map_add, map_add, map_smul, h0, h1, h2]; norm_num
lemma discr_basis : Algebra.discr ℚ ![1,ω] = -31 := by
  have ht : Algebra.traceMatrix ℚ ![1,ω] =
      (!![2,1;1,-15] : Matrix (Fin 2) (Fin 2) ℚ) := by
    obtain ⟨h0,h1,h2⟩ := trace_values
    obtain ⟨hω,hωω⟩ := trace_aux
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0,hω,hωω, ← pow_two]
  rw [Algebra.discr_def, ht]
  norm_num [Matrix.det_fin_two]
open NumberField
noncomputable def intVectors : Fin 2 → 𝓞 K :=
  ![1, ⟨ω,omega_integral⟩]
lemma discr_cast (v : Fin 2 → 𝓞 K) :
    (Algebra.discr ℤ v : ℚ) = Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def, Algebra.discr_def]
  change (algebraMap ℤ ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (v i * v j)).symm
lemma discr_intVectors : Algebra.discr ℤ intVectors = -31 := by
  apply Int.cast_injective (α := ℚ)
  rw [discr_cast]
  have he : (fun i => (intVectors i : K)) = ![1,ω] := by
    ext i; fin_cases i <;> rfl
  rw [he, discr_basis]
  norm_num
lemma intVectors_basis : Function.Bijective (Finsupp.linearCombination ℤ intVectors) := by
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank]
    exact pb.finrank
  let e := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr hrank)
  apply basis_of_squarefree_discr e
  rw [discr_intVectors]
  exact Int.squarefree_natAbs.mp (show Squarefree (31 : ℕ) from (by norm_num : Nat.Prime 31).squarefree)



lemma discr_field : NumberField.discr K = -31 := by
  have hli : LinearIndependent ℤ intVectors := intVectors_basis.1
  have hs : Submodule.span ℤ (Set.range intVectors) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact intVectors_basis.2
  let b := Basis.mk hli hs.ge
  have h := NumberField.discr_eq_discr K b
  have hb : (b : Fin 2 → 𝓞 K) = intVectors := Basis.coe_mk _ _
  rw [hb, discr_intVectors] at h
  exact h.symm

lemma no_norm_three (I : Ideal (𝓞 K)) : Ideal.absNorm I ≠ 3 := by
  intro hn
  have hc : Nat.card ((𝓞 K) ⧸ I) = 3 := hn
  letI : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype ((𝓞 K) ⧸ I) := Fintype.ofFinite _
  let e := ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by norm_num : Nat.Prime 3)
    (by simpa only [Nat.card_eq_fintype_card] using hc)
  let q : 𝓞 K →+* ZMod 3 := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hi : (⟨ω,omega_integral⟩ : 𝓞 K)^2-⟨ω,omega_integral⟩+8=0 := by
    apply Subtype.ext
    exact omega_relation
  have h := congrArg q hi
  simp only [map_add,map_sub,map_pow,map_ofNat,map_zero] at h
  have hnroot (x : ZMod 3) : x^2-x+8 ≠ 0 := by fin_cases x <;> decide
  exact hnroot _ h

lemma minkowski_lt_four :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K : ℕ).factorial : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 4 := by
  have hr : Module.finrank ℚ K = 2 := pb.finrank
  have hc : InfinitePlace.nrComplexPlaces K ≤ 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [hr] at h
    omega
  have hp : 3 < Real.pi := Real.pi_gt_three
  have hs : Real.sqrt 31 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hr, discr_field]
  norm_num
  interval_cases h : InfinitePlace.nrComplexPlaces K
  · norm_num
    nlinarith
  · norm_num
    have he : 4 / Real.pi * (1 / 2 * Real.sqrt 31) =
        (2 * Real.sqrt 31) / Real.pi := by ring
    rw [he]
    apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith

lemma class_representatives (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) = 1 ∨ Ideal.absNorm (I : Ideal (𝓞 K)) = 2) := by
  obtain ⟨I,hI,hn⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I,hI,?_⟩
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 4 := hn.trans_lt minkowski_lt_four
  have hn4 : Ideal.absNorm (I : Ideal (𝓞 K)) < 4 := by exact_mod_cast hlt
  have hp := Ideal.absNorm_pos_of_nonZeroDivisors I
  have hne := no_norm_three (I : Ideal (𝓞 K))
  omega
end NT9037ProofSupport
