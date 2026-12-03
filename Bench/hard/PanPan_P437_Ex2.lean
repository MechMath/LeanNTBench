/- @problem
id:          NT-0377
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P437.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P437_Ex2.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_c_three, statement_c_four
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/386
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.AnalyticNumberTheory.Stieltjes

namespace PanPan_P437_Ex2



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- The generalized divisor function `d_k(n)` with the book's 1-indexing:
`d₁(n) = 1`, and for `k ≥ 1`, `d_{k+1}(n) = ∑_{l ∣ n} d_k(l)`; in particular
`d₂ = d` is the ordinary divisor count.  Honest recursive definition via Dirichlet
convolution with the constant‑`1` function (`dk 0` is the unused all‑`1` unit). -/
noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

/-- The ordinary divisor function `d(n) = d₂(n)` = number of divisors of `n`. -/
noncomputable def dDiv (n : ℕ) : ℕ := n.divisors.card

/-- The summatory divisor function `D(x) = ∑_{n≤x} d(n)`, `x ≥ 1`. -/
noncomputable def D (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dDiv n : ℝ)

/-- The general summatory divisor function `D_k(x) = ∑_{n≤x} d_k(n)`. -/
noncomputable def Dk (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

/-- The general divisor-problem remainder `Δ_k(x) = D_k(x) − x P_k(log x)`,
with `P_k` the degree-`(k−1)` main polynomial (carried as a parameter). -/
noncomputable def DeltaK (Pk : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := Dk k x - x * Pk (Real.log x)


/- ═══════════════ P437, 习题2 — Perron + main polynomial (Chapter 27) ═══════════════ -/

namespace P437_Ex2

/-- (P437, 习题2(a)).  *With `D_k` as above, `b > 1`, `T ≥ 2`, and `x` a half-odd
integer, for every `ε > 0` the truncated Perron formula represents `D_k(x)`:*
`D_k(x) = (2πi)^{-1} ∫_{b−iT}^{b+iT} ζ(s)^k x^s s^{-1} ds + O(x^{1+ε} T^{-1})`.
The displayed error requires `b ≤ 1 + ε`; the source's unrestricted `b > 1`
does not imply an error of this order. -/
theorem statement_a (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) (ε : ℝ) (hε : 0 < ε)
    (hbε : b ≤ 1 + ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ (x : ℝ), 1 ≤ x →
      (∃ m : ℕ, x = (m : ℝ) + 1 / 2) →
      ‖((Dk k x : ℂ))
          - (1 / (2 * Real.pi * Complex.I))
              * ∫ t in (-T)..T,
                  riemannZeta ((b : ℂ) + t * Complex.I) ^ k
                    * (x : ℂ) ^ ((b : ℂ) + t * Complex.I)
                    / ((b : ℂ) + t * Complex.I) * Complex.I‖
        ≤ C * (x ^ (1 + ε) / T) := by
  sorry

/-- (P437, 习题2(b)).  *There is a polynomial `P_k(y)` of degree `k−1` such that for
all `x > 0`, `D_k(x) = x P_k(log x) + Δ_k(x)` with `Δ_k(x) = o(x)`* (the residue
polynomial makes the remainder a genuine sublinear error term). -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Pk : ℝ → ℝ) (degPk : Polynomial ℝ),
      degPk.natDegree = k - 1 ∧ (∀ y : ℝ, Pk y = degPk.eval y) ∧
      (∀ x : ℝ, 0 < x → Dk k x = x * Pk (Real.log x) + DeltaK Pk k x) ∧
      (fun x : ℝ => DeltaK Pk k x) =o[atTop] (fun x : ℝ => x) := by
  sorry

/-- (P437, 习题2(c)).  *The certain explicit case `k = 2`: the Dirichlet divisor
theorem* `D₂(x) = ∑_{n≤x} d(n) = x(log x + 2γ − 1) + O(√x)`, with `γ` the
Euler–Mascheroni constant.

The k = 3 and k = 4 main polynomials from the same source part are stated
below using the actual Stieltjes constants, with the DLMF alternating-sign
convention. This target retains the existing k = 2 error bound. -/
theorem statement_c :
    (fun x : ℝ => D x - x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1))
      =O[atTop] (fun x : ℝ => Real.sqrt x) := by
  sorry


/-- The degree-two main polynomial of D₃. The Stieltjes convention is
ζ(1+z) = z⁻¹ + γ − γ₁ z + γ₂ z²/2 + ⋯. -/
noncomputable def P3 (y : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let γ₁ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1
  y ^ 2 / 2 + (3 * γ - 1) * y + 3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1

/-- The degree-three main polynomial of D₄, in the same Stieltjes convention. -/
noncomputable def P4 (y : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let γ₁ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1
  let γ₂ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 2
  y ^ 3 / 6 + (4 * γ - 1) * y ^ 2 / 2 +
    (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) * y +
    4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 - 12 * γ * γ₁ + 4 * γ₁ + 2 * γ₂

/-- P437 Exercise 2(c), the explicit degree-two main term of D₃.
The o(x) assertion identifies this polynomial as the main polynomial from (b),
not merely an unrelated expression in named constants. -/
theorem statement_c_three :
    (fun x : ℝ => DeltaK P3 3 x) =o[atTop] (fun x : ℝ => x) := by
  sorry

/-- P437 Exercise 2(c), the explicit degree-three main term of D₄. -/
theorem statement_c_four :
    (fun x : ℝ => DeltaK P4 4 x) =o[atTop] (fun x : ℝ => x) := by
  sorry

end P437_Ex2

end PanPan.FoundationsAnalyticNT

end PanPan_P437_Ex2
