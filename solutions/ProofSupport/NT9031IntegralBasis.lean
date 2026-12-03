import Mathlib
set_option backward.isDefEq.respectTransparency false
namespace NT9031IntegralBasis
open Polynomial Module NumberField
noncomputable abbrev f : ℚ[X] := X^2+C 5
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
lemma f_monic : f.Monic := by unfold f; monicity <;> norm_num
lemma f_degree : f.natDegree = 2 := by unfold f; compute_degree <;> norm_num
lemma root_relation : θ^2+5=0 := by
  simpa [f] using AdjoinRoot.eval₂_root f
lemma theta_integral : IsIntegral ℤ θ := by
  refine ⟨X^2+5, ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using root_relation
noncomputable abbrev pb : PowerBasis ℚ K where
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
    !![0,-5;1,0] := by
  change Algebra.leftMulMatrix pb.basis pb.gen = _
  rw [PowerBasis.leftMulMatrix, pb_minpoly]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [f, pb, Polynomial.coeff_X]
lemma trace_theta_pow (n : ℕ) : Algebra.trace ℚ K (θ^n) =
    Matrix.trace ((!![0,-5;1,0] : Matrix (Fin 2) (Fin 2) ℚ)^n) := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, map_pow, theta_matrix]
lemma trace_values : Algebra.trace ℚ K 1 = 2 ∧ Algebra.trace ℚ K θ = 0 ∧
    Algebra.trace ℚ K (θ^2) = -10 := by
  have h0 := trace_theta_pow 0
  have h1 := trace_theta_pow 1
  have h2 := trace_theta_pow 2
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pow_succ,
    Matrix.mul_apply, Matrix.one_apply] at h0 h1 h2
  simpa [pow_succ] using And.intro h0 (And.intro h1 h2)

lemma representation (x : K) : ∃ a b : ℚ, x = a • (1 : K) + b • θ := by
  refine ⟨pb.basis.repr x 0, pb.basis.repr x 1, ?_⟩
  have h := pb.basis.sum_repr x
  simpa [Fin.sum_univ_two, pb.basis_eq_pow, pb] using h.symm
lemma trace_form (a b : ℚ) : Algebra.trace ℚ K (a • (1:K) + b • θ) = 2*a := by
  obtain ⟨h0,h1,h2⟩ := trace_values
  rw [map_add, map_smul, map_smul, h0,h1]
  simp; ring
lemma norm_form (a b : ℚ) : Algebra.norm ℚ (a • (1:K)+b • θ) = a^2+5*b^2 := by
  rw [Algebra.norm_eq_matrix_det pb.basis, map_add, map_smul, map_smul, map_one, theta_matrix]
  change Matrix.det (a • (1 : Matrix (Fin 2) (Fin 2) ℚ)+b • !![0,-5;1,0]) = _
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring
lemma trace_mul_theta (a b : ℚ) :
    Algebra.trace ℚ K ((a • (1:K)+b • θ)*θ) = -10*b := by
  obtain ⟨h0,h1,h2⟩ := trace_values
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
    map_add, map_smul, map_smul, h1,h2]
  simp; ring
lemma even_of_mod4 (a c : ZMod 4) (h : a^2+5*c^2=0) :
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = 0 ∧
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) c = 0 := by
  fin_cases a <;> fin_cases c <;> (first | decide | (exfalso; exact absurd h (by decide)))
lemma integral_coordinates (x : K) (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = (a : K) + (b : K)*θ := by
  obtain ⟨a,b,rfl⟩ := representation x
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨B,hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (hx.mul theta_integral))
  obtain ⟨N,hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  rw [trace_form] at hA
  rw [trace_mul_theta] at hB
  rw [norm_form] at hN
  change (A : ℚ) = 2*a at hA
  change (B : ℚ) = -10*b at hB
  change (N : ℚ) = a^2+5*b^2 at hN
  have hAa : a = (A : ℚ)/2 := by linarith
  have hBb : b = -(B : ℚ)/10 := by linarith
  have he : (20*N : ℤ) = 5*A^2+B^2 := by
    have hrat : (20*(N:ℚ)) = 5*(A:ℚ)^2+(B:ℚ)^2 := by
      rw [hAa,hBb] at hN
      nlinarith
    exact_mod_cast hrat
  have h5 : (5:ℤ) ∣ B := by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hz : (20:ZMod 5)*(N:ZMod 5)=5*(A:ZMod 5)^2+(B:ZMod 5)^2 := by
      simpa only [map_mul, map_add, map_pow, map_ofNat] using congrArg (Int.castRingHom (ZMod 5)) he
    have hb : (B : ZMod 5)^2=0 := by simpa only [show (20:ZMod 5)=0 from rfl, show (5:ZMod 5)=0 from rfl, zero_mul, zero_add] using hz.symm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd B 5).mp (eq_zero_of_pow_eq_zero hb)
  obtain ⟨C,hC⟩ := h5
  have he4 : 4*N = A^2+5*C^2 := by rw [hC] at he; nlinarith
  have hz : (4:ZMod 4)*(N:ZMod 4)=(A:ZMod 4)^2+5*(C:ZMod 4)^2 := by
    simpa only [map_mul, map_add, map_pow, map_ofNat] using congrArg (Int.castRingHom (ZMod 4)) he4
  have hm : (A : ZMod 4)^2+5*(C : ZMod 4)^2=0 := by simpa only [show (4:ZMod 4)=0 from rfl, zero_mul] using hz.symm
  have hev := even_of_mod4 (A : ZMod 4) (C : ZMod 4) hm
  have hAe : (2:ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp (by simpa using hev.1)
  have hCe : (2:ℤ) ∣ C := (ZMod.intCast_zmod_eq_zero_iff_dvd C 2).mp (by simpa using hev.2)
  obtain ⟨u,hu⟩ := hAe
  obtain ⟨v,hv⟩ := hCe
  refine ⟨u,-v,?_⟩
  have ha : a = u := by rw [hAa,hu]; push_cast; ring
  have hb : b = -v := by rw [hBb,hC,hv]; push_cast; ring
  rw [ha,hb]
  simp [Algebra.smul_def]
noncomputable def intVectors : Fin 2 → 𝓞 K := ![1, ⟨θ,theta_integral⟩]
lemma intVectors_basis : Function.Bijective (Finsupp.linearCombination ℤ intVectors) := by
  constructor
  · change LinearIndependent ℤ intVectors
    apply LinearIndependent.of_comp ((algebraMap (𝓞 K) K).toIntLinearMap)
    have hi := pb.basis.linearIndependent.restrict_scalars' ℤ
    convert hi using 1
    ext i
    fin_cases i <;> simp [intVectors, pb.basis_eq_pow, pb]
  · intro x
    obtain ⟨a,b,h⟩ := integral_coordinates (x : K) x.property
    refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_⟩
    apply Subtype.ext
    change (((Finsupp.linearCombination ℤ intVectors)
      (Finsupp.single 0 a + Finsupp.single 1 b) : 𝓞 K) : K) = (x : K)
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    change (algebraMap (𝓞 K) K) (a • intVectors 0 + b • intVectors 1) = (x : K)
    rw [map_add, map_zsmul, map_zsmul]
    simpa [intVectors, zsmul_eq_mul] using h.symm
lemma discr_basis : Algebra.discr ℚ ![1,θ] = -20 := by
  have ht : Algebra.traceMatrix ℚ ![1,θ] =
      (!![2,0;0,-10] : Matrix (Fin 2) (Fin 2) ℚ) := by
    obtain ⟨h0,h1,h2⟩ := trace_values
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0,h1,h2, ← pow_two]
  rw [Algebra.discr_def, ht]
  norm_num [Matrix.det_fin_two]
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
lemma discr_intVectors : Algebra.discr ℤ intVectors = -20 := by
  apply Int.cast_injective (α := ℚ)
  rw [discr_cast]
  have he : (fun i => (intVectors i : K)) = ![1,θ] := by
    ext i; fin_cases i <;> rfl
  rw [he, discr_basis]
  norm_num
lemma discr_field : NumberField.discr K = -20 := by
  have hli : LinearIndependent ℤ intVectors := intVectors_basis.1
  have hs : Submodule.span ℤ (Set.range intVectors) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact intVectors_basis.2
  let b := Basis.mk hli hs.ge
  have h := NumberField.discr_eq_discr K b
  have hb : (b : Fin 2 → 𝓞 K) = intVectors := Basis.coe_mk _ _
  rw [hb, discr_intVectors] at h
  exact h.symm
end NT9031IntegralBasis
