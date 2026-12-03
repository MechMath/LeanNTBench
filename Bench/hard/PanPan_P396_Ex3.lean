/- @problem
id:          NT-0375
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P396.Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P396_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/384
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P396_Ex3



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


/- ═══════════════ P396, 习题3 — 2k-th moment of ζ for σ>1 (Chapter 25) ═══════════════ -/

namespace P396_Ex3

/-- (P396, 习题3).  *Let `k ≥ 1` be a fixed integer and `σ > 1` a fixed real number.
With `d_k` defined by `d₁(n) = 1`, `d_{k+1}(n) = ∑_{l∣n} d_k(l)`, for every `ε > 0`
`∫₀ᵀ |ζ(σ+it)|^{2k} dt = T ∑_{n≥1} d_k(n)² n^{-2σ} + O(1)`* (for `σ > 1` the
off-diagonal contribution is bounded, so the error is `O(1)`). -/
theorem statement (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) (ε : ℝ) (hε : 0 < ε) :
    (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, ‖riemannZeta (σ + t * Complex.I)‖ ^ (2 * k))
          - T * (∑' n : ℕ, (dk k (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  sorry

end P396_Ex3

end PanPan.FoundationsAnalyticNT

end PanPan_P396_Ex3
