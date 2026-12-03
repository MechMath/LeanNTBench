/- @problem
id:          NT-0193
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.19
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Ex_3_19.lean
status:      in-review
targets:     ex_3_19_a, ex_3_19_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/203
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option maxHeartbeats 1600000

namespace GTM106_Ch3_Ex_3_19


set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

/-! ## Shared shells (real data; never tautological) -/

/-- Shell: a **definite quaternion algebra over `ℚ`** `K = ℚ + ℚα + ℚβ + ℚαβ` with
`α² = a < 0`, `β² = b < 0`, `βα = -αβ`. -/
structure DefQuaternionAlgebra where
  /-- `a = α² ∈ ℚ`. -/
  a : ℚ
  /-- `b = β² ∈ ℚ`. -/
  b : ℚ
  /-- `α² < 0` (definite). -/
  a_neg : a < 0
  /-- `β² < 0` (definite). -/
  b_neg : b < 0

/-- The underlying `ℚ`-algebra `ℍ[ℚ, a, b]` (`i²=a`, `j²=b`, `ji=-ij`). -/
abbrev DefQuaternionAlgebra.toAlg (Q : DefQuaternionAlgebra) : Type :=
  QuaternionAlgebra ℚ Q.a 0 Q.b

/- The scalar extension has a concrete 2 by 2 matrix representation. -/
namespace SplittingMatrices
variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
private noncomputable def matBasis (a b : ℚ) (s : F) (hs : s^2 = algebraMap ℚ F a) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) a 0 b where
  i := !![s, 0; 0, -s]
  j := !![0, algebraMap ℚ F b; 1, 0]
  k := !![0, s * algebraMap ℚ F b; -s, 0]
  i_mul_i := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply, Algebra.smul_def,
        ← sq, hs]
  j_mul_j := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def]
  i_mul_j := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]


private noncomputable def splitMap (a b : ℚ) (s : F) (hs : s^2 = algebraMap ℚ F a) :
    (F ⊗[ℚ] QuaternionAlgebra ℚ a 0 b) →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  AlgHom.liftEquiv ℚ F _ _ (matBasis a b s hs).liftHom

private lemma splitMap_surjective (a b : ℚ) (s : F) (hs : s^2 = algebraMap ℚ F a)
    (hb : (algebraMap ℚ F b) ≠ 0) (hs0 : s ≠ 0) :
    Function.Surjective (splitMap a b s hs) := by
  intro M
  have hb' : (b : F) ≠ 0 := by simpa using hb
  let i : QuaternionAlgebra ℚ a 0 b := ⟨0,1,0,0⟩
  let j : QuaternionAlgebra ℚ a 0 b := ⟨0,0,1,0⟩
  let k : QuaternionAlgebra ℚ a 0 b := ⟨0,0,0,1⟩
  refine ⟨((M 0 0 + M 1 1) / 2) ⊗ₜ[ℚ] (1 : QuaternionAlgebra ℚ a 0 b) +
    ((M 0 0 - M 1 1) / (2*s)) ⊗ₜ[ℚ] i +
    ((M 0 1 / algebraMap ℚ F b + M 1 0) / 2) ⊗ₜ[ℚ] j +
    ((M 0 1 / algebraMap ℚ F b - M 1 0) / (2*s)) ⊗ₜ[ℚ] k, ?_⟩
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [splitMap, AlgHom.liftEquiv_tmul, QuaternionAlgebra.Basis.liftHom,
      QuaternionAlgebra.Basis.lift, matBasis, i, j, k, Matrix.smul_apply,
      smul_eq_mul] <;>
    field_simp [hb', hs0] <;> ring

private lemma splitEquiv (a b : ℚ) (s : F) (hs : s^2 = algebraMap ℚ F a)
    (hb : (algebraMap ℚ F b) ≠ 0) (hs0 : s ≠ 0) :
    Nonempty ((F ⊗[ℚ] QuaternionAlgebra ℚ a 0 b) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F) := by
  let f := splitMap a b s hs
  have hsur : Function.Surjective f := splitMap_surjective a b s hs hb hs0
  have hdim : Module.finrank F (F ⊗[ℚ] QuaternionAlgebra ℚ a 0 b) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
    simp [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mpr hsur, hsur⟩⟩
end SplittingMatrices

/- Left multiplication and conjugate right multiplication span all endomorphisms. -/
namespace TensorAction
private abbrev H (a b : ℚ) := QuaternionAlgebra ℚ a 0 b
private noncomputable def action (a b : ℚ) : H a b ⊗[ℚ] H a b →ₐ[ℚ] Module.End ℚ (H a b) :=
  (AlgHom.mulLeftRight ℚ (H a b)).comp
    (Algebra.TensorProduct.congr (AlgEquiv.refl : H a b ≃ₐ[ℚ] H a b)
      QuaternionAlgebra.starAe).toAlgHom
@[simp] private lemma action_tmul (a b : ℚ) (r s x : H a b) :
    action a b (r ⊗ₜ[ℚ] s) x = r * x * star s := by
  simp [action]
private def qi (a b : ℚ) : H a b := ⟨0,1,0,0⟩
private def qj (a b : ℚ) : H a b := ⟨0,0,1,0⟩
private def qk (a b : ℚ) : H a b := ⟨0,0,0,1⟩
private noncomputable def projTensor (a b : ℚ) : H a b ⊗[ℚ] H a b :=
  (1/4 : ℚ) • ((1 : H a b) ⊗ₜ[ℚ] (1 : H a b) -
    a⁻¹ • (qi a b ⊗ₜ[ℚ] qi a b) -
    b⁻¹ • (qj a b ⊗ₜ[ℚ] qj a b) +
    (a*b)⁻¹ • (qk a b ⊗ₜ[ℚ] qk a b))
private lemma projTensor_apply (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (x : H a b) :
    action a b (projTensor a b) x = algebraMap ℚ (H a b) x.re := by
  simp only [projTensor, map_smul, map_add, map_sub, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, action_tmul]
  ext <;> simp [qi, qj, qk, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    field_simp [ha, hb] <;> ring


private lemma action_surjective (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Surjective (action a b) := by
  intro f
  let P := projTensor a b
  refine ⟨(f 1 ⊗ₜ[ℚ] (1 : H a b)) * P +
    (f (qi a b) ⊗ₜ[ℚ] (1 : H a b)) * P *
      (a⁻¹ • (qi a b ⊗ₜ[ℚ] (1 : H a b))) +
    (f (qj a b) ⊗ₜ[ℚ] (1 : H a b)) * P *
      (b⁻¹ • (qj a b ⊗ₜ[ℚ] (1 : H a b))) -
    (f (qk a b) ⊗ₜ[ℚ] (1 : H a b)) * P *
      ((a*b)⁻¹ • (qk a b ⊗ₜ[ℚ] (1 : H a b))), ?_⟩
  apply LinearMap.ext
  intro x
  simp only [map_add, map_sub, map_mul, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    action_tmul, star_one, mul_one, P, projTensor_apply a b ha hb]
  have hc (r : ℚ) (y : H a b) : y * algebraMap ℚ (H a b) r = r • y :=
    (Algebra.commutes r y).symm.trans (Algebra.smul_def r y).symm
  simp only [hc, smul_smul]
  have hi : a⁻¹ * (qi a b * x).re = x.imI := by simp [qi, ha]
  have hj : b⁻¹ * (qj a b * x).re = x.imJ := by simp [qj, hb]
  have hk : (a*b)⁻¹ * (qk a b * x).re = -x.imK := by
    simp [qk]
    field_simp
  rw [hi, hj, hk]
  have hd : x = x.re • (1 : H a b) + x.imI • qi a b +
      x.imJ • qj a b + x.imK • qk a b := by
    ext <;> simp [qi, qj, qk]
  conv_rhs => rw [hd]
  simp only [map_add, map_smul]
  simp only [neg_smul, sub_neg_eq_add]

private lemma tensorEquiv (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty ((H a b ⊗[ℚ] H a b) ≃ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ) := by
  let e := LinearMap.toMatrixAlgEquiv (QuaternionAlgebra.basisOneIJK a 0 b)
  let f := e.toAlgHom.comp (action a b)
  have hsur : Function.Surjective f := e.surjective.comp (action_surjective a b ha hb)
  have hdim : Module.finrank ℚ (H a b ⊗[ℚ] H a b) =
      Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ) := by
    simp [Module.finrank_tensorProduct, H, QuaternionAlgebra.finrank_eq_four,
      Module.finrank_matrix]
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mpr hsur, hsur⟩⟩
end TensorAction

section Silverman_3_19

/-- **Exercise 3.19(a).** `K ⊗ ℚ̄ ≅ M₂(ℚ̄)`. -/
theorem ex_3_19_a (Q : DefQuaternionAlgebra) :
    Nonempty ((AlgebraicClosure ℚ ⊗[ℚ] Q.toAlg) ≃ₐ[AlgebraicClosure ℚ]
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ (AlgebraicClosure ℚ) Q.a) (by decide : 0 < 2)
  have ha : algebraMap ℚ (AlgebraicClosure ℚ) Q.a ≠ 0 :=
    (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr (ne_of_lt Q.a_neg)
  have hb : algebraMap ℚ (AlgebraicClosure ℚ) Q.b ≠ 0 :=
    (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr (ne_of_lt Q.b_neg)
  have hs0 : s ≠ 0 := by
    intro h
    apply ha
    simpa [h] using hs.symm
  exact SplittingMatrices.splitEquiv Q.a Q.b s hs hb hs0

/-- **Exercise 3.19(b).** `K ⊗_ℚ K ≅ M₄(ℚ)`. -/
theorem ex_3_19_b (Q : DefQuaternionAlgebra) :
    Nonempty ((Q.toAlg ⊗[ℚ] Q.toAlg) ≃ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ) := by
  exact TensorAction.tensorEquiv Q.a Q.b (ne_of_lt Q.a_neg) (ne_of_lt Q.b_neg)

end Silverman_3_19

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_19
