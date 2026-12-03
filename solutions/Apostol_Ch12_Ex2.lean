/- @problem
id:          NT-0051
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch12_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/60
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Complex HurwitzZeta
open scoped Real

/-! ## Exercise 2 (Apostol Ch. 12, Ex. 2) -/

namespace Apostol_Ch12_Ex2

noncomputable section

/-- The periodic zeta function `F(x,s) = ∑_{n≥1} e^{2πi n x} / nˢ`
(Apostol, Chapter 12, eq. (9)), realised in Mathlib as `HurwitzZeta.expZeta`. -/
def periodicZeta (x : UnitAddCircle) (s : ℂ) : ℂ := expZeta x s

/-- **Apostol Ch. 12, Ex. 2.**
If `0 < a < 1` and `σ > 1`, then Hurwitz's formula implies
`F(a,s) = Γ(1-s)/(2π)^{1-s} · { e^{πi(1-s)/2} ζ(1-s,a) + e^{πi(s-1)/2} ζ(1-s,1-a) }`,
where `F` is the periodic zeta function and `ζ(·,·)` is the Hurwitz zeta function.
The equality is asserted away from the removable singularities at integral `s`:
Mathlib's pointwise `Gamma` value at its poles does not encode their limits.
-/
theorem statement (a : ℝ) (ha : 0 < a ∧ a < 1) {s : ℂ} (hs : 1 < s.re)
    (hsPole : ∀ n : ℕ, s ≠ (n : ℂ)) :
    periodicZeta (a : UnitAddCircle) s =
      Complex.Gamma (1 - s) / (2 * π) ^ (1 - s) *
        (Complex.exp (π * I * (1 - s) / 2) * hurwitzZeta (a : UnitAddCircle) (1 - s) +
         Complex.exp (π * I * (s - 1) / 2) *
            hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (1 - s)) := by
  have hpole (n : ℕ) : (1-s) ≠ 1-(n:ℂ) := by
    intro h
    apply hsPole n
    linear_combination -h
  have he := expZeta_one_sub (a : UnitAddCircle) hpole
  rw [show 1-(1-s)=s by ring] at he
  have hc : ((1-a:ℝ):UnitAddCircle) = -(a:UnitAddCircle) := by simp
  rw [periodicZeta, he, hc, Complex.cpow_neg]
  congr 1
  · ring
  · congr 1
    congr 1
    ring

end

end Apostol_Ch12_Ex2
