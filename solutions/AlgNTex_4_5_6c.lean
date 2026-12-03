/- @problem
id:          NT-9023
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.6c
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_6c.lean
status:      accepted
targets:     instance#1, θ_integral, β_integral, algNTex_4_5_6c
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/6 https://github.com/ahhwuhu/LeanANT/pull/106
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

set_option backward.isDefEq.respectTransparency false
namespace NT9023ProofSupport

open Polynomial

private noncomputable def g : ℤ[X] := X ^ 3 - X ^ 2 - 2 * X - 8

private theorem g_monic : g.Monic := by
  unfold g
  monicity <;> norm_num

private theorem g_mod_irreducible :
    Irreducible (g.map (Int.castRingHom (ZMod 3))) := by
  have heq : g.map (Int.castRingHom (ZMod 3)) =
      (X ^ 3 - X ^ 2 + X + 1 : (ZMod 3)[X]) := by
    simp [g, Polynomial.map_sub, Polynomial.map_mul]
    have hchar : (3 : (ZMod 3)[X]) = 0 := by exact CharP.cast_eq_zero _ 3
    linear_combination -((X : (ZMod 3)[X]) + 3) * hchar
  rw [heq]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X ^ 3 - X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 3 := by
      compute_degree <;> norm_num
    simp [Finset.mem_Icc, hd]
  · intro x
    fin_cases x <;> norm_num [Polynomial.IsRoot, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow] <;> decide

theorem g_irreducible : Irreducible g :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) g
    g_monic g_mod_irreducible

theorem f_irreducible : Irreducible (X ^ 3 - X ^ 2 - 2 * X - 8 : ℚ[X]) := by
  have h := (g_monic.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mp g_irreducible
  simpa [g] using h


open Module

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

noncomputable abbrev f : ℚ[X] := X^3-X^2-2*X-8
instance : Fact (Irreducible f) := ⟨f_irreducible⟩
noncomputable abbrev K := AdjoinRoot f
noncomputable abbrev θ : K := AdjoinRoot.root f
noncomputable abbrev β : K := (θ^2+θ)/2
lemma f_monic : f.Monic := by unfold f; monicity <;> norm_num
lemma f_degree : f.natDegree = 3 := by unfold f; compute_degree <;> norm_num
lemma root_relation : θ^3-θ^2-2*θ-8=0 := by
  simpa [f] using AdjoinRoot.eval₂_root f
lemma theta_integral : IsIntegral ℤ θ := by
  refine ⟨X^3-X^2-2*X-8, ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using root_relation
lemma beta_relation : β^3-3*β^2-10*β-8=0 := by
  dsimp [β]
  linear_combination ((θ^3+4*θ^2+3*θ+8)/8)*root_relation
lemma beta_integral : IsIntegral ℤ β := by
  refine ⟨X^3-3*X^2-10*X-8, ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using beta_relation
noncomputable def pb : PowerBasis ℚ K where
  gen := θ
  dim := 3
  basis := (AdjoinRoot.powerBasis f_monic.ne_zero).basis.reindex (finCongr f_degree)
  basis_eq_pow i := by
    rw [Basis.reindex_apply, (AdjoinRoot.powerBasis f_monic.ne_zero).basis_eq_pow]
    rfl
lemma pb_minpoly : pb.minpolyGen = f := by
  rw [PowerBasis.minpolyGen_eq]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic f_monic
lemma theta_matrix : Algebra.leftMulMatrix pb.basis θ =
    !![0,0,8; 1,0,2; 0,1,1] := by
  change Algebra.leftMulMatrix pb.basis pb.gen = _
  rw [PowerBasis.leftMulMatrix, pb_minpoly]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [f, pb, Polynomial.coeff_sub, Polynomial.coeff_X]
lemma trace_theta_pow (n : ℕ) : Algebra.trace ℚ K (θ^n) =
    Matrix.trace ((!![0,0,8; 1,0,2; 0,1,1] : Matrix (Fin 3) (Fin 3) ℚ)^n) := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, map_pow, theta_matrix]
lemma trace_values : Algebra.trace ℚ K 1 = 3 ∧ Algebra.trace ℚ K θ = 1 ∧
    Algebra.trace ℚ K (θ^2) = 5 ∧ Algebra.trace ℚ K (θ^3) = 31 ∧
    Algebra.trace ℚ K (θ^4) = 49 := by
  have h0 := trace_theta_pow 0
  have h1 := trace_theta_pow 1
  have h2 := trace_theta_pow 2
  have h3 := trace_theta_pow 3
  have h4 := trace_theta_pow 4
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pow_succ,
    Matrix.mul_apply, Matrix.one_apply] at h0 h1 h2 h3 h4
  simpa [pow_succ] using And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 h4)))

lemma trace_aux : Algebra.trace ℚ K β = 3 ∧ Algebra.trace ℚ K (θ*β) = 18 ∧
    Algebra.trace ℚ K (β*β) = 29 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := trace_values
  have hb : β = (1/2 : ℚ) • (θ^2+θ) := by simp [β, Algebra.smul_def]; ring
  have htb : θ*β = (1/2 : ℚ) • (θ^3+θ^2) := by simp [β, Algebra.smul_def]; ring
  have hbb : β*β = (1/4 : ℚ) • (θ^4+ (2:ℚ) • θ^3+θ^2) := by
    simp [β, Algebra.smul_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; norm_num [map_add, map_smul, h1, h2]
  · rw [htb]; norm_num [map_add, map_smul, h2, h3]
  · rw [hbb]; norm_num [map_add, map_smul, h2, h3, h4]
lemma discr_basis : Algebra.discr ℚ ![1,θ,β] = -503 := by
  have ht : Algebra.traceMatrix ℚ ![1,θ,β] =
      (!![3,1,3; 1,5,18; 3,18,29] : Matrix (Fin 3) (Fin 3) ℚ) := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := trace_values
    obtain ⟨hb,htb,hbb⟩ := trace_aux
    rw [← pow_two] at hbb
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0,h1,h2,hb,htb,hbb,
        ← pow_two, mul_comm β θ]
  rw [Algebra.discr_def, ht]
  norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
lemma discr_pb : Algebra.discr ℚ pb.basis = -2012 := by
  have ht : Algebra.traceMatrix ℚ pb.basis =
      (!![3,1,5; 1,5,31; 5,31,49] : Matrix (Fin 3) (Fin 3) ℚ) := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := trace_values
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, pb.basis_eq_pow, ← pow_add]
    fin_cases i <;> fin_cases j <;> norm_num [pb, h0,h1,h2,h3,h4]
  rw [Algebra.discr_def, ht]
  change (Matrix.det (!![3,1,5;1,5,31;5,31,49] : Matrix (Fin 3) (Fin 3) ℚ)) = -2012
  norm_num [Matrix.det_fin_three, Matrix.cons_val_two]

open NumberField
noncomputable def intVectors : Fin 3 → 𝓞 K :=
  ![1, ⟨θ,theta_integral⟩, ⟨β,beta_integral⟩]
lemma discr_cast (v : Fin 3 → 𝓞 K) :
    (Algebra.discr ℤ v : ℚ) = Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def, Algebra.discr_def]
  change (algebraMap ℤ ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (v i * v j)).symm
lemma discr_intVectors : Algebra.discr ℤ intVectors = -503 := by
  apply Int.cast_injective (α := ℚ)
  rw [discr_cast]
  have he : (fun i => (intVectors i : K)) = ![1,θ,β] := by
    ext i; fin_cases i <;> rfl
  rw [he, discr_basis]
  norm_num
lemma intVectors_basis : Function.Bijective (Finsupp.linearCombination ℤ intVectors) := by
  have hrank : Module.finrank ℤ (𝓞 K) = 3 := by
    rw [NumberField.RingOfIntegers.rank]
    exact pb.finrank
  let e := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr hrank)
  apply basis_of_squarefree_discr e
  rw [discr_intVectors]
  exact Int.squarefree_natAbs.mp (show Squarefree (503 : ℕ) from (by norm_num : Nat.Prime 503).squarefree)

lemma discr_adjoin : Algebra.discr ℚ
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)).basis =
    -2012 := by
  let a := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)
  have he : minpoly ℚ a.gen = minpoly ℚ pb.gen := by
    change minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ θ) = minpoly ℚ θ
    exact IntermediateField.minpoly_gen ℚ θ
  let e := a.equivOfMinpoly pb he
  have hd : a.dim = 3 := by
    rw [← a.natDegree_minpoly, he, pb.natDegree_minpoly]
    rfl
  let b := a.basis.reindex (finCongr hd)
  have hb : e ∘ b = pb.basis := by
    ext i
    simp only [Function.comp_apply, b, Basis.reindex_apply]
    rw [a.basis_eq_pow, map_pow, PowerBasis.equivOfMinpoly_gen, pb.basis_eq_pow]
    rfl
  calc
    Algebra.discr ℚ a.basis = Algebra.discr ℚ b := by
      simpa only [b, Basis.coe_reindex] using
        (Algebra.discr_reindex ℚ a.basis (finCongr hd)).symm
    _ = Algebra.discr ℚ pb.basis := by
      rw [Algebra.discr_eq_discr_of_algEquiv b e, hb]
    _ = -2012 := discr_pb
end NT9023ProofSupport

namespace AlgNTex_4_5_6c

open NumberField Polynomial

/-- The polynomial we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 3 - X ^ 2 - 2 * X - 8

/-- The polynomial is irreducible. -/
instance : Fact (Irreducible f) where
  out := NT9023ProofSupport.f_irreducible

/-- The field of adjoining an arbitrary root of $f$. -/
noncomputable abbrev K := AdjoinRoot f

/-- An arbitrary root of $f$. -/
noncomputable abbrev θ := AdjoinRoot.root f

/-- $\theta$ is in $\mathcal{O}_K$. -/
lemma θ_integral : IsIntegral ℤ θ := NT9023ProofSupport.theta_integral

/-- Define $\beta$ to be $\frac{\theta^2 + \theta}{2}$. -/
noncomputable abbrev β := (θ ^ 2 + θ) / 2

/-- $\beta$ is in $\mathcal{O}_K$. -/
lemma β_integral : IsIntegral ℤ β := NT9023ProofSupport.beta_integral

/-- The discriminant of an element $a \in K$ over $\mathbb{Q}$.
It is defined as the discriminant of $\{1, a, \dots, a^{n-1}\}$. -/
noncomputable def discrElem {K : Type*} [Field K] [NumberField K] (a : K) :=
  Algebra.discr ℚ (IntermediateField.adjoin.powerBasis <|
  Algebra.IsIntegral.isIntegral (R := ℚ) a).basis

/-- Let $K=\mathbb{Q}(\theta)$, where $\theta^{3}-\theta^{2}-2\theta-8=0$. Consider
$\beta=(\theta^{2}+\theta)/2$. Show that $d_{K/\mathbb{Q}}(\theta)=-4(503)$,
and $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$.
  Deduce that $1, \theta, \beta$ is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$. -/
structure ProblemStatement where
  /-- $d_{K/\mathbb{Q}}(\theta)=-4(503)$ -/
  discr_θ : discrElem θ = -4 * 503
  /-- $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$ -/
  discr_basis : Algebra.discr ℚ ![1, θ, β] = -503
  /-- ${1, \theta, \beta} is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$ -/
  is_basis : Function.Bijective <|
    Finsupp.linearCombination ℤ ![(1 : 𝓞 K), ⟨θ, θ_integral⟩, ⟨β, β_integral⟩]

/-- Let $K=\mathbb{Q}(\theta)$, where $\theta^{3}-\theta^{2}-2\theta-8=0$. Consider
$\beta=(\theta^{2}+\theta)/2$. Show that $d_{K/\mathbb{Q}}(\theta)=-4(503)$,
and $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$.
  Deduce that $1, \theta, \beta$ is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$. -/
theorem algNTex_4_5_6c : ProblemStatement := by
  refine ⟨?_, NT9023ProofSupport.discr_basis, NT9023ProofSupport.intVectors_basis⟩
  convert NT9023ProofSupport.discr_adjoin using 1 <;> norm_num [discrElem]

end AlgNTex_4_5_6c
