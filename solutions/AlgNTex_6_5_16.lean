/- @problem
id:          NT-9031
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.16
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_16.lean
status:      accepted
targets:     instance#1, algNTex_6_5_16
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/17 https://github.com/ahhwuhu/LeanANT/pull/133
reviewed_by: @Multramate @jjaassoonn @ryfeng78
defects:
-/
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

noncomputable def normTwoMap (I : Ideal (𝓞 K)) (h : Ideal.absNorm I = 2) : 𝓞 K →+* ZMod 2 := by
  have hc : Nat.card ((𝓞 K) ⧸ I) = 2 := h
  letI : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype ((𝓞 K) ⧸ I) := Fintype.ofFinite _
  exact (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by norm_num : Nat.Prime 2)
    (by simpa only [Nat.card_eq_fintype_card] using hc)).symm.toRingHom.comp (Ideal.Quotient.mk I)
lemma normTwoMap_ker (I : Ideal (𝓞 K)) (h : Ideal.absNorm I = 2) :
    RingHom.ker (normTwoMap I h) = I := by
  ext x
  simp [normTwoMap, RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem
lemma normTwoMap_theta (I : Ideal (𝓞 K)) (h : Ideal.absNorm I = 2) :
    normTwoMap I h ⟨θ,theta_integral⟩ = 1 := by
  have hi : (⟨θ,theta_integral⟩ : 𝓞 K)^2+5=0 := by
    apply Subtype.ext
    exact root_relation
  have hh := congrArg (normTwoMap I h) hi
  simp only [map_add, map_pow, map_ofNat, map_zero] at hh
  generalize normTwoMap I h ⟨θ,theta_integral⟩ = z at *
  fin_cases z <;> first | rfl | (exfalso; exact absurd hh (by decide))
lemma normTwo_unique (I J : Ideal (𝓞 K)) (hI : Ideal.absNorm I = 2)
    (hJ : Ideal.absNorm J = 2) : I = J := by
  have he : normTwoMap I hI = normTwoMap J hJ := by
    ext x
    obtain ⟨a,b,h⟩ := integral_coordinates (x : K) x.property
    have hx : x = a • intVectors 0 + b • intVectors 1 := by
      apply Subtype.ext
      change (x : K) = (algebraMap (𝓞 K) K) (a • intVectors 0 + b • intVectors 1)
      rw [map_add, map_zsmul, map_zsmul]
      simpa [intVectors, zsmul_eq_mul] using h
    rw [hx]
    simp [map_add, map_zsmul, intVectors, normTwoMap_theta]
  rw [← normTwoMap_ker I hI, ← normTwoMap_ker J hJ, he]

noncomputable abbrev R := QuadraticAlgebra ℤ (-5) 0
noncomputable def intBasis : Basis (Fin 2) ℤ (𝓞 K) := by
  classical
  have hli : LinearIndependent ℤ intVectors := intVectors_basis.1
  have hs : Submodule.span ℤ (Set.range intVectors) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact intVectors_basis.2
  exact Basis.mk hli hs.ge

@[simp] lemma intBasis_apply (i : Fin 2) : intBasis i = intVectors i := by
  simp [intBasis, Basis.mk_apply]

noncomputable def omegaO : 𝓞 K := ⟨θ, theta_integral⟩

lemma omegaO_relation : omegaO * omegaO = (-5 : ℤ) • (1 : 𝓞 K) + (0 : ℤ) • omegaO := by
  apply Subtype.ext
  change θ * θ = (-5 : ℤ) • (1 : K) + (0 : ℤ) • θ
  simp only [zero_smul, smul_eq_mul, mul_one, add_zero]
  linear_combination root_relation

noncomputable def toO : R →+* 𝓞 K :=
  (QuadraticAlgebra.lift ⟨omegaO, omegaO_relation⟩).toRingHom

lemma toO_apply (z : R) : toO z = z.re • (1 : 𝓞 K) + z.im • omegaO := rfl

lemma intBasis_repr_toO (z : R) : (intBasis.repr (toO z)) = ![z.re, z.im] := by
  have h0 : intBasis.repr (1 : 𝓞 K) = Finsupp.single 0 1 := by
    rw [← show intBasis 0 = (1 : 𝓞 K) by simp [intVectors]]
    exact intBasis.repr_self 0
  have h1 : intBasis.repr omegaO = Finsupp.single 1 1 := by
    rw [← show intBasis 1 = omegaO by simp [intVectors, omegaO]]
    exact intBasis.repr_self 1
  rw [toO_apply, map_add, map_smul, map_smul]
  rw [h0, h1]
  ext i
  fin_cases i <;> simp

lemma toO_bijective : Function.Bijective toO := by
  constructor
  · intro x y h
    have hr := congrArg (intBasis.repr) h
    have hr' : ![x.re, x.im] = ![y.re, y.im] := by
      ext i
      have hi := congrArg (fun v : Fin 2 →₀ ℤ => v i) hr
      simpa [intBasis_repr_toO] using hi
    apply QuadraticAlgebra.ext
    · exact congrArg (fun v : Fin 2 → ℤ => v 0) hr'
    · exact congrArg (fun v : Fin 2 → ℤ => v 1) hr'
  · intro y
    let v := intBasis.repr y
    refine ⟨⟨v 0, v 1⟩, ?_⟩
    apply intBasis.repr.injective
    ext i
    have hi := congrArg (fun w : Fin 2 → ℤ => w i) (intBasis_repr_toO (⟨v 0, v 1⟩ : R))
    fin_cases i <;> simpa [v] using hi

noncomputable def equivO : R ≃+* 𝓞 K := RingEquiv.ofBijective toO toO_bijective

private def evalR : R →+* ZMod 2 :=
  (QuadraticAlgebra.lift ⟨(1 : ZMod 2), by decide⟩).toRingHom

noncomputable def evalO : 𝓞 K →+* ZMod 2 :=
  evalR.comp equivO.symm.toRingHom

noncomputable def P : Ideal (𝓞 K) := RingHom.ker evalO

lemma evalO_surjective  : Function.Surjective evalO := by
  intro z
  fin_cases z
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

lemma absNorm_P  : Ideal.absNorm P = 2 := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change Nat.card ((𝓞 K) ⧸ RingHom.ker evalO) = 2
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective evalO_surjective).toEquiv,
    Nat.card_zmod]


lemma norm_integer_coordinates (x : 𝓞 K) :
    ∃ a b : ℤ, Algebra.norm ℤ x = a^2+5*b^2 := by
  obtain ⟨a,b,h⟩ := integral_coordinates (x : K) x.property
  refine ⟨a,b,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, h]
  have hh := norm_form (a : ℚ) (b : ℚ)
  simpa [Algebra.smul_def] using hh
lemma no_element_norm_two (x : 𝓞 K) : (Algebra.norm ℤ x).natAbs ≠ 2 := by
  obtain ⟨a,b,h⟩ := norm_integer_coordinates x
  rw [h]
  intro he
  have hn : 0 ≤ a^2+5*b^2 := by positivity
  have heq : a^2+5*b^2 = 2 := by
    have := Int.natCast_natAbs (a^2+5*b^2)
    rw [he, abs_of_nonneg hn] at this
    exact this.symm
  have hb : b=0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b-1), sq_nonneg (b+1)]
  rw [hb] at heq
  have ha : -2 < a ∧ a < 2 := by constructor <;> nlinarith
  obtain ⟨ha1,ha2⟩ := ha
  interval_cases a <;> norm_num at heq
lemma P_not_principal : ¬ Submodule.IsPrincipal P := by
  intro h
  obtain ⟨x,hx⟩ := h.principal
  have hn := absNorm_P
  rw [hx] at hn
  change Ideal.absNorm (Ideal.span {x}) = 2 at hn
  rw [Ideal.absNorm_span_singleton] at hn
  exact no_element_norm_two x hn

lemma minkowski_lt_three :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K : ℕ).factorial : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 3 := by
  have hr : Module.finrank ℚ K = 2 := pb.finrank
  have hc : InfinitePlace.nrComplexPlaces K ≤ 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [hr] at h
    omega
  have hp : 3 < Real.pi := Real.pi_gt_three
  have hs : Real.sqrt 20 < (9/2:ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hr, discr_field]
  norm_num
  interval_cases h : InfinitePlace.nrComplexPlaces K
  · norm_num
    nlinarith
  · norm_num
    have he : 4 / Real.pi * (1 / 2 * Real.sqrt 20) =
        (2 * Real.sqrt 20) / Real.pi := by ring
    rw [he]
    apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith


open scoped nonZeroDivisors
lemma class_representatives (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) = 1 ∨ Ideal.absNorm (I : Ideal (𝓞 K)) = 2) := by
  obtain ⟨I,hI,hn⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I,hI,?_⟩
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 3 := hn.trans_lt minkowski_lt_three
  have hn3 : Ideal.absNorm (I : Ideal (𝓞 K)) < 3 := by exact_mod_cast hlt
  have hp := Ideal.absNorm_pos_of_nonZeroDivisors I
  omega
lemma P_ne_zero : P ≠ 0 := by
  intro h
  have hn := absNorm_P
  simp [h] at hn
noncomputable def Pnz : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr P_ne_zero⟩
lemma class_dichotomy (C : ClassGroup (𝓞 K)) : C = 1 ∨ C = ClassGroup.mk0 Pnz := by
  obtain ⟨I,hI,h1|h2⟩ := class_representatives C
  · left
    rw [← hI, ClassGroup.mk0_eq_one_iff]
    have ht : (I : Ideal (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
    rw [ht]
    infer_instance
  · right
    rw [← hI]
    congr 1
    apply Subtype.ext
    exact normTwo_unique _ _ h2 absNorm_P
lemma classNumber_two : NumberField.classNumber K = 2 := by
  change Fintype.card (ClassGroup (𝓞 K)) = 2
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_eq_two_iff.mpr
  refine ⟨1, ClassGroup.mk0 Pnz, ?_, ?_⟩
  · intro he
    have hp : Submodule.IsPrincipal (Pnz : Ideal (𝓞 K)) := by
      rw [← ClassGroup.mk0_eq_one_iff]
      exact he.symm
    exact P_not_principal hp
  · ext C
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact class_dichotomy C

end NT9031IntegralBasis

namespace AlgNTex_6_5_16

open NumberField Polynomial

instance : Fact (Irreducible (X ^ 2 + C (5 : ℚ))) := by infer_instance

/-- Show that the class number of $K = \mathbb{Q}(\sqrt{-5})$ is 2.. -/
theorem algNTex_6_5_16 : classNumber (AdjoinRoot (X ^ 2 + C (5 : ℚ))) = 2 := by
  exact NT9031IntegralBasis.classNumber_two

end AlgNTex_6_5_16
