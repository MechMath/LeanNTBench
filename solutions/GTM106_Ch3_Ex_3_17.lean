/- @problem
id:          NT-0192
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Ex_3_17.lean
status:      in-review
targets:     ex_3_17
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/202
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106_Ch3_Ex_3_17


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

/-- "Splits at `∞`": `K ⊗ ℝ ≅ M₂(ℝ)`. -/
def SplitsAtInfinity (Q : DefQuaternionAlgebra) : Prop :=
  Nonempty ((ℝ ⊗[ℚ] Q.toAlg) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)

private lemma matrix_impossible (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (ha : a < 0) (hb : b < 0)
    (hA : A * A = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hB : B * B = b • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hAB : A * B = -(B * A)) : False := by
  have ha00 := congrFun (congrFun hA 0) 0
  have ha01 := congrFun (congrFun hA 0) 1
  have hb00 := congrFun (congrFun hB 0) 0
  have hab00 := congrFun (congrFun hAB 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at ha00 ha01 hb00 hab00
  have hv : A 0 1 ≠ 0 := by
    intro h
    rw [h] at ha00
    nlinarith [sq_nonneg (A 0 0)]
  have hid : (A 0 1)^2 * b = (A 0 1 * B 0 0 - A 0 0 * B 0 1)^2 - a * (B 0 1)^2 := by
    linear_combination -(B 0 1)^2 * ha00 - (A 0 1)^2 * hb00 + (A 0 1 * B 0 1) * hab00
  have hneg : (A 0 1)^2 * b < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hv) hb
  have hnonpos : a * (B 0 1)^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sq_nonneg _)
  nlinarith [sq_nonneg (A 0 1 * B 0 0 - A 0 0 * B 0 1)]

section Silverman_3_17

/-- **Exercise 3.17.** A definite quaternion algebra is ramified at `∞`
(`K ⊗ ℝ ≇ M₂(ℝ)`). -/
theorem ex_3_17 (Q : DefQuaternionAlgebra) :
    ¬ SplitsAtInfinity Q := by
  rintro ⟨e⟩
  let f : Q.toAlg →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℝ :=
    (e.toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  let i : Q.toAlg := ⟨0, 1, 0, 0⟩
  let j : Q.toAlg := ⟨0, 0, 1, 0⟩
  have hi : i * i = algebraMap ℚ Q.toAlg Q.a := by
    ext <;> simp [i, QuaternionAlgebra.mk_mul_mk]
  have hj : j * j = algebraMap ℚ Q.toAlg Q.b := by
    ext <;> simp [j, QuaternionAlgebra.mk_mul_mk]
  have hij : i * j = -(j * i) := by
    ext <;> simp [i, j, QuaternionAlgebra.mk_mul_mk]
  apply matrix_impossible (f i) (f j) (Q.a : ℝ) (Q.b : ℝ)
  · exact_mod_cast Q.a_neg
  · exact_mod_cast Q.b_neg
  · rw [← map_mul, hi, f.commutes]
    ext x y
    simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
  · rw [← map_mul, hj, f.commutes]
    ext x y
    simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
  · simpa only [map_mul, map_neg] using congrArg f hij

end Silverman_3_17

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_17
