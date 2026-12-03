/- @problem
id:          NT-0249
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.17
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_9_17.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/259
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.17 -/
namespace ENT_9_ex17

/-- **J&J Exercise 9.17 (first identity).** "[Here `s = σ + it` is a complex
variable with real part `σ`.]  Show that
$\zeta'(s)=-\sum_{n=1}^{\infty}\ln(n)/n^{s}$ … for all `s` with `σ > 1`." -/
theorem statement_a (s : ℂ) (hs : 1 < s.re) :
    deriv riemannZeta s
      = -LSeries (fun n => (Real.log n : ℂ)) s := by
  have heq : (fun z : ℂ => LSeries 1 z) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact LSeries_one_eq_riemannZeta hz
  rw [← heq.deriv_eq]
  have habs : LSeries.abscissaOfAbsConv 1 < s.re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  rw [LSeries_deriv habs]
  congr 1
  apply LSeries_congr
  intro n hn
  simp [LSeries.logMul, Complex.natCast_log]

/-- **J&J Exercise 9.17 (second identity).** "… and
$-\zeta'(s)/\zeta(s)=\sum_{n=1}^{\infty}\Lambda(n)/n^{s}$ for all `s` with
`σ > 1`", where `Λ` is Mangoldt's function of Exercise 8.24 (`Λ(n) = ln p` if
`n = pᵉ` for a prime `p` and integer `e > 0`, and `Λ(n) = 0` otherwise);
`Λ = ArithmeticFunction.vonMangoldt` in Mathlib. -/
theorem statement_b (s : ℂ) (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s
      = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  simpa using (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

end ENT_9_ex17
