/- @problem
id:          NT-0342
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex1.lean
status:      in-review
targets:     exercise_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/351
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_3_Ex1


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- **Hilbert symbol setup** over a field `K` containing `μ_n`: the symbol
`( · , · ) : K* × K* → μ_n = rootsOfUnity n K`, bimultiplicative. At `n = 2`,
its value `1` is pinned by splitting of the associated quaternion algebra. -/
structure HilbertSetup (K : Type) [Field K] (n : ℕ) where
  /-- The Hilbert symbol. -/
  hilbert : Kˣ → Kˣ → rootsOfUnity n K
  /-- Bimultiplicativity in the first slot. -/
  hilbert_mul_left : ∀ a₁ a₂ b : Kˣ,
    hilbert (a₁ * a₂) b = hilbert a₁ b * hilbert a₂ b
  /-- Bimultiplicativity in the second slot. -/
  hilbert_mul_right : ∀ a b₁ b₂ : Kˣ,
    hilbert a (b₁ * b₂) = hilbert a b₁ * hilbert a b₂
  /-- The Hilbert symbol detects the split quaternion algebra. -/
  split_iff : n = 2 → ∀ a b : Kˣ,
    hilbert a b = 1 ↔
      Nonempty ((QuaternionAlgebra K (a : K) 0 (b : K)) ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) K)

private theorem quaternion_hom_injective {K R : Type*} [Field K] [Ring R]
    [Nontrivial R] [Algebra K R] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : K) ≠ 0) (F : QuaternionAlgebra K a 0 b →ₐ[K] R) :
    Function.Injective F := by
  let i : QuaternionAlgebra K a 0 b := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra K a 0 b := ⟨0, 0, 1, 0⟩
  let k : QuaternionAlgebra K a 0 b := ⟨0, 0, 0, 1⟩
  have hre (q : QuaternionAlgebra K a 0 b) (hq : F q = 0) : q.re = 0 := by
    have hid : (a * b) • q + b • (i * q * i) + a • (j * q * j) - k * q * k =
        (4 * a * b * q.re) • (1 : QuaternionAlgebra K a 0 b) := by
      ext <;> simp [i, j, k] <;> ring
    have hz := congrArg F hid
    simp only [map_add, map_sub, map_smul, map_mul, hq, smul_zero, mul_zero,
      zero_mul, add_zero, sub_zero, map_one] at hz
    have hz' : algebraMap K R (4 * a * b * q.re) = 0 := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hz.symm
    have hz'' : 4 * a * b * q.re = 0 :=
      (algebraMap K R).injective (by simpa only [map_zero] using hz')
    have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
    exact (mul_eq_zero.mp hz'').resolve_left (mul_ne_zero (mul_ne_zero h4 ha) hb)
  apply (injective_iff_map_eq_zero F).mpr
  intro q hq
  have hr := hre q hq
  have hi := hre (q * i) (by simp [hq])
  have hj := hre (q * j) (by simp [hq])
  have hk := hre (q * k) (by simp [hq])
  simp [i] at hi
  simp [j] at hj
  simp [k] at hk
  have hqi : q.imI = 0 := hi.resolve_left ha
  have hqj : q.imJ = 0 := hj.resolve_left hb
  have hqk : q.imK = 0 := hk.resolve_left (not_or.mpr ⟨ha, hb⟩)
  ext <;> simp [hr, hqi, hqj, hqk]

private theorem quaternion_split_of_basis {K : Type*} [Field K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b) :
    Nonempty (QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  have hi := quaternion_hom_injective a b ha hb h2 q.liftHom
  have hd : Module.finrank K (QuaternionAlgebra K a 0 b) =
      Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four]
    change 4 = Module.finrank K (Fin 2 → Fin 2 → K)
    simp [Module.finrank_pi_fintype]
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := q.liftHom.toLinearMap)).mp hi⟩⟩

private theorem conic_of_matrix_basis {K : Type*} [Field K] (a b : K)
    (q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b) :
    ∃ X Y Z : K, ¬ (X = 0 ∧ Y = 0 ∧ Z = 0) ∧ a * X ^ 2 + b * Y ^ 2 - Z ^ 2 = 0 := by
  have hi := q.i_mul_i
  have hj := q.j_mul_j
  have hc : q.j * q.i = -(q.i * q.j) := by simpa only [zero_smul, zero_sub, q.i_mul_j] using q.j_mul_i
  have hi00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hi
  have hj00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hj
  have hc00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hi00 hj00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hc00
  by_cases ht : q.i 1 0 = 0
  · refine ⟨1, 0, q.i 0 0, by simp, ?_⟩
    simp only [ht, mul_zero, add_zero] at hi00
    linear_combination -hi00
  · refine ⟨q.j 1 0, q.i 1 0, q.j 0 0 * q.i 1 0 - q.i 0 0 * q.j 1 0,
      fun h => ht h.2.1, ?_⟩
    linear_combination -(q.j 1 0)^2 * hi00 - (q.i 1 0)^2 * hj00 +
      q.i 1 0 * q.j 1 0 * hc00

private theorem split_of_square {K : Type*} [Field K] (a b z : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (hz : z ^ 2 = a) :
    Nonempty (QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  subst a
  apply quaternion_split_of_basis (z ^ 2) b ha hb h2
  refine
    { i := !![z, 0; 0, -z]
      j := !![0, b; 1, 0]
      k := !![0, z * b; -z, 0]
      i_mul_i := ?_
      j_mul_j := ?_
      i_mul_j := ?_
      j_mul_i := ?_ }
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem split_of_norm {K : Type*} [Field K] (a b u v : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (huv : b = u ^ 2 - a * v ^ 2) :
    Nonempty (QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  subst b
  apply quaternion_split_of_basis a (u ^ 2 - a * v ^ 2) ha hb h2
  refine
    { i := !![0, a; 1, 0]
      j := !![u, -a * v; v, -u]
      k := !![a * v, -a * u; u, -a * v]
      i_mul_i := ?_
      j_mul_j := ?_
      i_mul_j := ?_
      j_mul_i := ?_ }
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- §3 Exercise 1: For `n = 2` the Hilbert symbol has the concrete meaning
`(a, b)/𝔭 = 1 ⟺ aX² + bY² - Z² = 0` has a nontrivial solution in `K`.
The input identifies the symbol through quaternion splitting; the equivalence
with the displayed conic remains the proof obligation. -/
theorem exercise_3_1
    {K : Type} [Field K] (hchar : (2 : K) ≠ 0)
    (S : HilbertSetup K 2) (a b : Kˣ) :
    (S.hilbert a b = 1) ↔
      (∃ X Y Z : K, ¬ (X = 0 ∧ Y = 0 ∧ Z = 0) ∧
        (a : K) * X ^ 2 + (b : K) * Y ^ 2 - Z ^ 2 = 0) := by
  rw [S.split_iff rfl]
  constructor
  · rintro ⟨φ⟩
    exact conic_of_matrix_basis (a : K) (b : K)
      ((QuaternionAlgebra.Basis.self K).compHom φ.toAlgHom)
  · rintro ⟨X, Y, Z, hn, he⟩
    by_cases hY : Y = 0
    · have hX : X ≠ 0 := by
        intro hX
        have hZ : Z = 0 := by simpa [hX, hY] using he
        exact hn ⟨hX, hY, hZ⟩
      apply split_of_square (a : K) (b : K) (Z / X) a.ne_zero b.ne_zero hchar
      field_simp
      simp only [hY, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
      linear_combination -he
    · apply split_of_norm (a : K) (b : K) (Z / Y) (X / Y)
        a.ne_zero b.ne_zero hchar
      field_simp
      linear_combination he

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex1
