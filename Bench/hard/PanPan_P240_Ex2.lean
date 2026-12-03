/- @problem
id:          NT-0373
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P240.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P240_Ex2.lean
status:      in-review
targets:     statement_a, statement_d, statement_e, statement_i
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/382
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P240_Ex2



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- `χ` is a **real character** (real non-principal = real primitive / quadratic),
encoded by `MulChar.IsQuadratic` (values in `{0, ±1}`, equivalently `χ² = χ⁰`). -/
def IsRealChar {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop := χ.IsQuadratic


/- ═══════════════ P240, 习题2 — lower bounds for L(1,χ) (Chapter 17) ═══════════════ -/

namespace P240_Ex2

/-- (P240, 习题2(a)).  *Let `χ` be a real primitive character modulo `q` (`q ≥ 3`).
Then `τ(χ) L(1,χ) = -∑_{n=1}^{q} χ(n) log(1 - e(n/q))` (with `e(x) = e^{2πix}` and
`τ(χ)` the Gauss sum); moreover, if `χ(-1) = -1`, then
`τ(χ) L(1,χ) = -iπ q⁻¹ ∑_{n=1}^{q} n χ(n)`.* -/
theorem statement_a :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q →
      τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) →
      (τ * DirichletCharacter.LFunction χ 1 =
          -∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) *
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)))
        ∧ (χ (-1) = -1 →
            τ * DirichletCharacter.LFunction χ 1 =
              -Complex.I * Real.pi * (q : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))) := by
  sorry

/-- (P240, 习题2(d)).  *If `χ(-1) = -1`, then `|S| ≥ q/12` (where `S = ∑_{n=1}^{q} n χ(n)`),
and hence (using `|τ(χ)| = √q`) `L(1,χ) ≥ (π/12) q^{-1/2}`.* -/
theorem statement_d :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = -1 →
      (‖(∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))‖ ≥ (q : ℝ) / 12)
        ∧ ‖DirichletCharacter.LFunction χ 1‖ ≥ (Real.pi / 12) * (q : ℝ) ^ (-(1 : ℝ) / 2) := by
  sorry

/-- (P240, 习题2(e)).  *If `χ(-1) = 1` (an even real primitive character), then
`τ(χ) L(1,χ) = -(1/2)∑_{n=1}^{q-1} χ(n) log(4 sin²(πn/q))`.
The source TeX omits the factor `1/2`: pairing `n` and `q-n` in part (a)
replaces two logarithms by `log(4 sin²(πn/q))`.* -/
theorem statement_e :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = 1 →
      τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) →
      τ * DirichletCharacter.LFunction χ 1 =
        -(1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 (q - 1), χ (n : ZMod q) *
          (Real.log (4 * (Real.sin (Real.pi * n / q)) ^ 2) : ℂ) := by
  sorry

/-- (P240, 习题2(i)).  *If `χ(-1) = 1` (an even real primitive character), then
`L(1,χ) ≥ q^{-1/2} log((3+√5)/2)`.* -/
theorem statement_i :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = 1 →
      ‖DirichletCharacter.LFunction χ 1‖ ≥
        (q : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((3 + Real.sqrt 5) / 2) := by
  sorry

end P240_Ex2

end PanPan.FoundationsAnalyticNT

end PanPan_P240_Ex2
