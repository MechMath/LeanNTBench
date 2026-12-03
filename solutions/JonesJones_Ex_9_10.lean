/- @problem
id:          NT-0262
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.10
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_9_10.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/272
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.10 -/
namespace ENT_9_ex10

/-- **J&J Exercise 9.10.** "[Here `τ(n)` denotes the number of (positive) divisors
of `n`.]  Show that $\sum_{n=1}^{\infty}\tau(n)/n^{s}=\zeta(s)^{2}$ for all
`s > 1`."

`τ = σ₀` is `ArithmeticFunction.sigma 0` in Mathlib. -/
theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.sigma 0 n : ℂ)) s
      = riemannZeta s ^ 2 := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hz : (ArithmeticFunction.sigma 0 : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta := by
    calc
      (ArithmeticFunction.sigma 0 : ArithmeticFunction ℂ) =
          ↑(ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) := rfl
      _ = ↑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) * ArithmeticFunction.pow 0) := by
        rw [ArithmeticFunction.zeta_mul_pow_eq_sigma]
      _ = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta := by
        simp [ArithmeticFunction.pow_zero_eq_zeta]
  change LSeries (⇑(ArithmeticFunction.sigma 0 : ArithmeticFunction ℂ)) (s : ℂ) = _
  rw [hz]
  have hsum : LSeriesSummable (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (s : ℂ) :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsC
  rw [ArithmeticFunction.LSeries_mul' hsum hsum]
  change LSeries (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (s : ℂ) *
      LSeries (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (s : ℂ) = _
  have hZ : LSeries (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (s : ℂ) =
      riemannZeta (s : ℂ) := by
    change LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℂ))
      (s : ℂ) = riemannZeta (s : ℂ)
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsC
  rw [hZ]
  ring

end ENT_9_ex10
