/- @problem
id:          NT-0376
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P436.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P436_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/385
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P436_Ex1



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

/-- The general summatory divisor function `D_k(x) = ∑_{n≤x} d_k(n)`. -/
noncomputable def Dk (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

/-- The general divisor-problem remainder `Δ_k(x) = D_k(x) − x P_k(log x)`,
with `P_k` the degree-`(k−1)` main polynomial (carried as a parameter). -/
noncomputable def DeltaK (Pk : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := Dk k x - x * Pk (Real.log x)


/- ═══════════════ P436, 习题1 — general Dirichlet divisor problem (Chapter 27) ═══════════════ -/

namespace P436_Ex1

/-- (P436, 习题1).  *With `d₂ = d` and `d_k(n) = ∑_{l∣n} d_{k−1}(l)`, for `k ≥ 2`
there is a polynomial `P_k(y)` of degree `k−1` such that
`D_k(x) = ∑_{n≤x} d_k(n) = x P_k(log x) + Δ_k(x)`, where
`Δ_k(x) ≪ x^{1−1/k} (log x)^{k−2}`* (the most elementary general-divisor result). -/
theorem statement (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Pk : ℝ → ℝ) (degPk : Polynomial ℝ),
      degPk.natDegree = k - 1 ∧ (∀ y : ℝ, Pk y = degPk.eval y) ∧
      (fun x : ℝ => DeltaK Pk k x)
        =O[atTop] (fun x : ℝ => x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ (k - 2)) := by
  sorry

end P436_Ex1

end PanPan.FoundationsAnalyticNT

end PanPan_P436_Ex1
