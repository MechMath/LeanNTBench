import Mathlib

/-!
# Stieltjes constants for explicit divisor main terms

These are the Laurent coefficients of the actual Riemann zeta function at 1,
with the convention ζ(s) = 1/(s−1) + Σ (-1)^n γ_n (s−1)^n/n!.
Source: NIST DLMF 25.2.4, https://dlmf.nist.gov/25.2.E4.
Used to state Pan–Pan p.437 Exercise 2(c), NT-0377. No divisor asymptotic
or coefficient formula for the exercise's main polynomials is proved here.
-/

noncomputable section
open Complex Filter Topology

namespace LeanNTBench.AnalyticNumberTheory

/-- The regular part of the actual zeta function, with its removable
singularity filled by its proved limit, the Euler–Mascheroni constant. -/
def zetaRegularPart : ℂ → ℂ :=
  Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1
    (Real.eulerMascheroniConstant : ℂ)

@[simp] theorem zetaRegularPart_one :
    zetaRegularPart 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [zetaRegularPart]

theorem zetaRegularPart_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaRegularPart s = riemannZeta s - 1 / (s - 1) := by
  simp [zetaRegularPart, hs]

/-- Analyticity verifies that all derivatives used in the coefficient
objects below are derivatives of a genuine analytic regular part. -/
theorem analyticAt_zetaRegularPart (s : ℂ) : AnalyticAt ℂ zetaRegularPart s := by
  have hd (z : ℂ) (hz : z ≠ 1) : DifferentiableAt ℂ zetaRegularPart z := by
    have he : zetaRegularPart =ᶠ[𝓝 z] (fun s => riemannZeta s - 1 / (s - 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact zetaRegularPart_of_ne_one hw
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    exact (differentiableAt_riemannZeta hz).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz))
  by_cases hs : s = 1
  · subst s
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hd z hz
    · exact continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact hd z hz

/-- Stieltjes coefficients, extracted from the real restriction of the
analytic regular part. This uses the conventional alternating sign and
includes γ₀ = Euler's constant. -/
def stieltjesConstant (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * iteratedDeriv n (fun x : ℝ => (zetaRegularPart x).re) 1

@[simp] theorem stieltjesConstant_zero :
    stieltjesConstant 0 = Real.eulerMascheroniConstant := by
  simp [stieltjesConstant]

end LeanNTBench.AnalyticNumberTheory
