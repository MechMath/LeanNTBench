/- @problem
id:          NT-9037
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.6.25
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_6_25.lean
status:      accepted
targets:     instance#1, algNTex_7_6_25
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/40 https://github.com/ahhwuhu/LeanANT/pull/143
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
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
abbrev R := QuadraticAlgebra ℤ (-8) 1

noncomputable def intBasis : Basis (Fin 2) ℤ (𝓞 K) := by
  classical
  have hli : LinearIndependent ℤ intVectors := intVectors_basis.1
  have hs : Submodule.span ℤ (Set.range intVectors) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact intVectors_basis.2
  exact Basis.mk hli hs.ge

@[simp] lemma intBasis_apply (i : Fin 2) : intBasis i = intVectors i := by
  simp [intBasis, Basis.mk_apply]

noncomputable def omegaO : 𝓞 K := ⟨ω, omega_integral⟩

lemma omegaO_relation : omegaO * omegaO = (-8 : ℤ) • (1 : 𝓞 K) + (1 : ℤ) • omegaO := by
  apply Subtype.ext
  change ω * ω = (-8 : ℤ) • (1 : K) + (1 : ℤ) • ω
  simp only [one_smul, smul_eq_mul, mul_one]
  linear_combination omega_relation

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

private def evalR (t : ZMod 2) : R →+* ZMod 2 :=
  (QuadraticAlgebra.lift ⟨t, by
    fin_cases t <;> decide⟩).toRingHom

noncomputable def evalO (t : ZMod 2) : 𝓞 K →+* ZMod 2 :=
  (evalR t).comp equivO.symm.toRingHom

noncomputable def P (t : ZMod 2) : Ideal (𝓞 K) := RingHom.ker (evalO t)

lemma evalO_surjective (t : ZMod 2) : Function.Surjective (evalO t) := by
  intro z
  fin_cases z
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

lemma absNorm_P (t : ZMod 2) : Ideal.absNorm (P t) = 2 := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change Nat.card ((𝓞 K) ⧸ RingHom.ker (evalO t)) = 2
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective (evalO_surjective t)).toEquiv,
    Nat.card_zmod]

@[simp] lemma evalO_omegaO (t : ZMod 2) : evalO t omegaO = t := by
  change evalR t (equivO.symm omegaO) = t
  have h : equivO.symm omegaO = (⟨0, 1⟩ : R) := by
    apply equivO.injective
    simp [equivO, toO_apply, omegaO]
  rw [h]
  simp [evalR, QuadraticAlgebra.mk_eq_add_smul_omega]

lemma omega_mem_P0 : omegaO ∈ P 0 := by
  change evalO 0 omegaO = 0
  simp

lemma one_sub_omega_mem_P1 : 1 - omegaO ∈ P 1 := by
  change evalO 1 (1 - omegaO) = 0
  simp

lemma P0_coprime_P1 : IsCoprime (P 0) (P 1) := by
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨omegaO, omega_mem_P0, 1 - omegaO, one_sub_omega_mem_P1, ?_⟩
  ring

lemma P0_ne_P1 : P 0 ≠ P 1 := by
  intro h
  have hm : omegaO ∈ P 1 := h ▸ omega_mem_P0
  change evalO 1 omegaO = 0 at hm
  simpa using hm

lemma norm_form (a b : ℚ) :
    Algebra.norm ℚ (a • (1 : K) + b • θ) = a ^ 2 + 31 * b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det pb.basis, map_add, map_smul, map_smul, map_one,
    theta_matrix]
  change Matrix.det (a • (1 : Matrix (Fin 2) (Fin 2) ℚ) +
    b • !![0, -31; 1, 0]) = _
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

lemma norm_integer_coordinates (x : 𝓞 K) :
    ∃ a b : ℤ, Algebra.norm ℤ x = a ^ 2 + a * b + 8 * b ^ 2 := by
  let v := intBasis.repr x
  refine ⟨v 0, v 1, ?_⟩
  have hx : (x : K) = (v 0 : ℚ) • (1 : K) + (v 1 : ℚ) • ω := by
    have h := intBasis.sum_repr x
    apply_fun (fun z : 𝓞 K => (z : K)) at h
    simpa [v, Fin.sum_univ_two, intBasis_apply, intVectors, Algebra.smul_def] using h.symm
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, hx]
  have hω : ω = (1 / 2 : ℚ) • (1 + θ) := by
    simp [ω, Algebra.smul_def]
    ring
  rw [hω]
  have he : (v 0 : ℚ) • (1 : K) + (v 1 : ℚ) • ((1 / 2 : ℚ) • (1 + θ)) =
      ((v 0 : ℚ) + (v 1 : ℚ) / 2) • (1 : K) + ((v 1 : ℚ) / 2) • θ := by
    simp [Algebra.smul_def]
    ring
  rw [he, norm_form]
  push_cast
  ring

lemma no_element_norm_two (x : 𝓞 K) : (Algebra.norm ℤ x).natAbs ≠ 2 := by
  obtain ⟨a, b, h⟩ := norm_integer_coordinates x
  rw [h]
  intro he
  have hn : 0 ≤ a ^ 2 + a * b + 8 * b ^ 2 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have heq : a ^ 2 + a * b + 8 * b ^ 2 = 2 := by
    have := Int.natCast_natAbs (a ^ 2 + a * b + 8 * b ^ 2)
    rw [he, abs_of_nonneg hn] at this
    exact this.symm
  have hb : b = 0 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg (b - 1), sq_nonneg (b + 1)]
  rw [hb] at heq
  have ha : -2 < a ∧ a < 2 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha
  interval_cases a <;> norm_num at heq

lemma P0_not_principal : ¬ Submodule.IsPrincipal (P 0) := by
  intro h
  obtain ⟨x, hx⟩ := h.principal
  have hn := absNorm_P 0
  rw [hx] at hn
  change Ideal.absNorm (Ideal.span {x}) = 2 at hn
  rw [Ideal.absNorm_span_singleton] at hn
  exact no_element_norm_two x hn

lemma norm_two_ideal_eq_P (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = 2) :
    I = P 0 ∨ I = P 1 := by
  have hc : Nat.card ((𝓞 K) ⧸ I) = 2 := by
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hI
  letI : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype ((𝓞 K) ⧸ I) := Fintype.ofFinite _
  let e : (𝓞 K) ⧸ I ≃+* ZMod 2 :=
    (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by norm_num) (by
      rw [Fintype.card_eq_nat_card, hc])).symm
  let q : 𝓞 K →+* ZMod 2 := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hqker : RingHom.ker q = I := by
    simpa [q] using RingHom.ker_equiv_comp (Ideal.Quotient.mk I) e
  have hq : q = evalO (q omegaO) := by
    apply RingHom.ext
    intro z
    obtain ⟨v, rfl⟩ := equivO.surjective z
    have he : (q.comp equivO.toRingHom) = evalR (q omegaO) := by
      apply RingHom.ext
      intro w
      have hw : w = ⟨w.re, w.im⟩ := rfl
      rw [hw]
      simp [QuadraticAlgebra.mk_eq_add_smul_omega, evalR, equivO, toO]
    simpa [evalO] using congrArg (fun f : R →+* ZMod 2 => f v) he
  have ht : q omegaO = 0 ∨ q omegaO = 1 := by
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by
      intro t
      fin_cases t <;> simp
    exact h _
  rcases ht with ht | ht
  · left
    rw [← hqker, hq, ht]
    rfl
  · right
    rw [← hqker, hq, ht]
    rfl



lemma norm_four_elements (x : 𝓞 K) (hx : (Algebra.norm ℤ x).natAbs = 4) :
    x = 2 ∨ x = -2 := by
  let a : ℤ := intBasis.repr x 0
  let b : ℤ := intBasis.repr x 1
  have hrepr : x = a • (1 : 𝓞 K) + b • omegaO := by
    have hh := intBasis.sum_repr x
    simpa [a,b,Fin.sum_univ_two,intBasis_apply,intVectors,omegaO] using hh.symm
  have hnorm : Algebra.norm ℤ x = a^2+a*b+8*b^2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    have he : (x : K) = ((a:ℚ)+(b:ℚ)/2) • (1:K) + ((b:ℚ)/2) • θ := by
      have hh := congrArg (algebraMap (𝓞 K) K) hrepr
      simp [omegaO,ω,Algebra.smul_def] at hh ⊢
      change (algebraMap (𝓞 K) K) x = _
      rw [hh]
      ring
    rw [he,norm_form]
    push_cast
    ring
  rw [hnorm] at hx
  have hnonneg : 0 ≤ a^2+a*b+8*b^2 := by nlinarith [sq_nonneg (2*a+b),sq_nonneg b]
  have hn : a^2+a*b+8*b^2=4 := by
    have hh := Int.natCast_natAbs (a^2+a*b+8*b^2)
    rw [hx,abs_of_nonneg hnonneg] at hh
    exact hh.symm
  have hb : b=0 := by nlinarith [sq_nonneg (2*a+b),sq_nonneg (b-1),sq_nonneg (b+1)]
  have ha : a=2 ∨ a= -2 := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    simp only [hb, mul_zero, zero_pow (by omega : 2 ≠ 0), add_zero] at hn
    norm_num at hn ⊢
    exact hn
  rcases ha with ha | ha <;> simp [hrepr,ha,hb]

lemma ideal_eq_of_le_absNorm_eq {I J : Ideal (𝓞 K)}
    (hJI : J ≤ I) (hn : Ideal.absNorm J = Ideal.absNorm I)
    (hI : Ideal.absNorm I ≠ 0) : J = I := by
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hJI
  have hnorm : Ideal.absNorm I * Ideal.absNorm L = Ideal.absNorm I := by
    rw [← map_mul, ← hL]
    exact hn
  have hLone : Ideal.absNorm L = 1 := by
    have hp : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero hI
    nlinarith
  rw [hL, Ideal.absNorm_eq_one_iff.mp hLone, ← Ideal.one_eq_top, mul_one]

lemma norm_two_int : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have h : ((2 : 𝓞 K) : K) = (2 : ℚ) • (1 : K) + (0 : ℚ) • θ := by
    change (algebraMap (𝓞 K) K) 2 = _
    rw [map_ofNat]
    simp
  rw [h, norm_form]
  norm_num

lemma absNorm_span_two : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 4 := by
  rw [Ideal.absNorm_span_singleton, norm_two_int]
  norm_num

lemma two_mem_P (t : ZMod 2) : (2 : 𝓞 K) ∈ P t := by
  change evalO t 2 = 0
  rw [map_ofNat]
  rfl

lemma P0_mul_P1 : P 0 * P 1 = Ideal.span {(2 : 𝓞 K)} := by
  have hle : Ideal.span {(2 : 𝓞 K)} ≤ P 0 * P 1 := by
    rw [Ideal.mul_eq_inf_of_isCoprime P0_coprime_P1]
    exact Ideal.span_le.mpr (by simpa using ⟨two_mem_P 0, two_mem_P 1⟩)
  have hn : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) =
      Ideal.absNorm (P 0 * P 1) := by
    rw [absNorm_span_two, map_mul, absNorm_P, absNorm_P]
  exact (ideal_eq_of_le_absNorm_eq hle hn (by rw [map_mul, absNorm_P, absNorm_P]; norm_num)).symm



lemma P_ne_zero (t : ZMod 2) : P t ≠ 0 := by
  intro h
  have hn := absNorm_P t
  simp [h] at hn
noncomputable def Pnz (t : ZMod 2) : (Ideal (𝓞 K))⁰ :=
  ⟨P t,mem_nonZeroDivisors_iff_ne_zero.mpr (P_ne_zero t)⟩
lemma P0_sq_not_principal : ¬ Submodule.IsPrincipal (P 0 * P 0) := by
  intro hp
  obtain ⟨x,hx⟩ := hp.principal
  change P 0 * P 0 = Ideal.span {x} at hx
  have hn : (Algebra.norm ℤ x).natAbs = 4 := by
    rw [← Ideal.absNorm_span_singleton, ← hx, map_mul, absNorm_P]
  have hspan : Ideal.span {x} = Ideal.span {(2 : 𝓞 K)} := by
    rcases norm_four_elements x hn with hx | hx
    · rw [hx]
    · rw [hx, Ideal.span_singleton_neg]
  have he : P 0 * P 0 = P 0 * P 1 := by rw [hx,hspan,P0_mul_P1]
  exact P0_ne_P1 (mul_left_cancel₀ (P_ne_zero 0) he)
lemma class_inverse : ClassGroup.mk0 (Pnz 0) = (ClassGroup.mk0 (Pnz 1))⁻¹ := by
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  exact ⟨2,by norm_num, P0_mul_P1⟩
lemma class_zero_ne_one : ClassGroup.mk0 (Pnz 0) ≠ 1 := by
  intro he
  apply P0_not_principal
  exact (ClassGroup.mk0_eq_one_iff (Pnz 0).property).mp he
lemma class_one_ne_one : ClassGroup.mk0 (Pnz 1) ≠ 1 := by
  intro he
  apply class_zero_ne_one
  rw [class_inverse,he,inv_one]
lemma class_zero_ne_class_one : ClassGroup.mk0 (Pnz 0) ≠ ClassGroup.mk0 (Pnz 1) := by
  intro he
  have hh : ClassGroup.mk0 (Pnz 0 * Pnz 0) = 1 := by
    rw [map_mul]
    conv_lhs => arg 1; rw [class_inverse]
    rw [he, inv_mul_cancel]
  apply P0_sq_not_principal
  exact (ClassGroup.mk0_eq_one_iff (Pnz 0 * Pnz 0).property).mp hh
lemma class_trichotomy (C : ClassGroup (𝓞 K)) :
    C = 1 ∨ C = ClassGroup.mk0 (Pnz 0) ∨ C = ClassGroup.mk0 (Pnz 1) := by
  obtain ⟨I,hI,h1|h2⟩ := class_representatives C
  · left
    rw [← hI, ClassGroup.mk0_eq_one_iff]
    rw [Ideal.absNorm_eq_one_iff.mp h1]
    infer_instance
  · rcases norm_two_ideal_eq_P I h2 with h0 | h1
    · right; left
      rw [← hI]
      congr 1
      exact Subtype.ext h0
    · right; right
      rw [← hI]
      congr 1
      exact Subtype.ext h1
lemma classNumber_three : NumberField.classNumber K = 3 := by
  classical
  have hu : (Finset.univ : Finset (ClassGroup (𝓞 K))) =
      {1,ClassGroup.mk0 (Pnz 0),ClassGroup.mk0 (Pnz 1)} := by
    ext C
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact class_trichotomy C
  change Fintype.card (ClassGroup (𝓞 K)) = 3
  rw [← Finset.card_univ,hu]
  simp [class_zero_ne_one.symm, class_one_ne_one.symm,class_zero_ne_class_one]

end NT9037ProofSupport

namespace AlgNTex_7_6_25

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-31}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 31

/-- The polynomial f is irreducible. -/
instance : Fact (Irreducible f) where
  out := by
    simpa [f, NT9037ProofSupport.f] using
      (inferInstance : Fact (Irreducible NT9037ProofSupport.f)).out

/-- Show that $\mathbb{Q}(\sqrt{-31})$ has class number 3. -/
theorem algNTex_7_6_25 : classNumber (AdjoinRoot f) = 3 := by
  simpa [f, NT9037ProofSupport.f] using NT9037ProofSupport.classNumber_three

end AlgNTex_7_6_25
