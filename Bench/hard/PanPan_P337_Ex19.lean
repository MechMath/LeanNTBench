/- @problem
id:          NT-0374
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P337.Ex19
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P337_Ex19.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/383
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P337_Ex19



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- The additive character `e(t) = e^{2πi t}` (book's `e(·)`). -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))


/- ═══════════════ P337, 习题19 — Weyl/Vinogradov exp-sum bound (Chapter 22) ═══════════════ -/

namespace P337_Ex19

/-- (P337, 习题19).  *Let `c₀ > 0`, let `λ` satisfy `1 < λ < 3/2`, let `m ≠ 0` be an
integer and `P ≥ 1`.  Put `f(x) = exp(c₀(log x)^λ)` and `S = ∑_{r=1}^{P} e(m f(r))`.
If `0 < |m| < exp((log P)^{3-2λ-ε₀})` for some `0 < ε₀ < 3-2λ`, then there are
positive constants `c₁, c₂` such that `|S| ≤ c₁ P exp(-c₂(log P)^{3-2λ})`.* -/
theorem statement (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ) (hlam : 1 < lam ∧ lam < 3 / 2)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀ ∧ ε₀ < 3 - 2 * lam) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (m : ℤ) (P : ℕ), m ≠ 0 → 1 ≤ P →
      |(m : ℝ)| < Real.exp ((Real.log P) ^ (3 - 2 * lam - ε₀)) →
      ‖∑ r ∈ Finset.Icc 1 P, e ((m : ℝ) * Real.exp (c₀ * (Real.log r) ^ lam))‖ ≤
        c₁ * (P : ℝ) * Real.exp (-c₂ * (Real.log P) ^ (3 - 2 * lam)) := by
  sorry

end P337_Ex19

end PanPan.FoundationsAnalyticNT

end PanPan_P337_Ex19
