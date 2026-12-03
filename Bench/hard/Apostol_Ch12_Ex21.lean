/- @problem
id:          NT-0052
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex21
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch12_Ex21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/61
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Complex HurwitzZeta
open scoped Real

/-! ## Exercise 21 (Apostol Ch. 12, Ex. 21) -/

namespace Apostol_Ch12_Ex21

noncomputable section

/-- **Apostol Ch. 12, Ex. 21.**
Let `f` be an arithmetical function which is periodic mod `k`, and let
`g(n) = (1/k) ∑_{m mod k} f(m) e^{-2πi m n / k}` denote the finite Fourier
coefficients of `f`.  If
`F(s) = k^{-s} ∑_{r=1}^{k} f(r) ζ(s, r/k)`,
then
`F(1-s) = Γ(s)/(2π)^s · { e^{πis/2} ∑_{r=1}^k g(r) ζ(s,r/k)
                          + e^{-πis/2} ∑_{r=1}^k g(-r) ζ(s,r/k) }`,
where `ζ(·,·)` is the Hurwitz zeta function.

The functions `f` and `g` are taken on `ℤ` (with `f` periodic mod `k`) so that the
book's `g(-r)` can be stated verbatim; `g` is fixed to be the finite Fourier
coefficient of `f` by hypothesis `hg`, and `F` is fixed by hypothesis `hF`.
The formula is asserted away from the poles of its pointwise factors;
Mathlib's totalized values at these points do not encode analytic limits. -/
theorem statement (k : ℕ) (hk : 0 < k) (f g : ℤ → ℂ)
    (hper : ∀ n : ℤ, f (n + k) = f n)
    (hg : ∀ n : ℤ, g n =
        (1 / k) * ∑ m ∈ Finset.range k, f m * Complex.exp (-2 * π * I * m * n / k))
    (F : ℂ → ℂ)
    (hF : ∀ s : ℂ, F s =
        (k : ℂ) ^ (-s) *
          ∑ r ∈ Finset.Icc 1 k, f r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s)
    (s : ℂ) (hsPole : ∀ n : ℕ, s ≠ 1 - (n : ℂ)) :
    F (1 - s) =
      Complex.Gamma s / (2 * π) ^ s *
        (Complex.exp (π * I * s / 2) *
            ∑ r ∈ Finset.Icc 1 k,
              g r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s +
         Complex.exp (-π * I * s / 2) *
            ∑ r ∈ Finset.Icc 1 k,
              g (-r) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) := by
  sorry

end

end Apostol_Ch12_Ex21
