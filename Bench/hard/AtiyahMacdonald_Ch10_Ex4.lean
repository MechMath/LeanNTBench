/- @problem
id:          NT-0098
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex4.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/107
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch10_Ex4



universe u


/- ═══════════════ AM 10.4 — x̂ not a zero-divisor; Â of a domain need not be a domain ═══════════════ -/

namespace AM_10_ex4

/-- **A&M, Chapter 10, Exercise 4, first part.** "Let `A` be a Noetherian ring,
`𝔞` an ideal in `A`, and `Â` the `𝔞`-adic completion [`Â = lim← A/𝔞ⁿ`]. For
any `x ∈ A`, let `x̂` be the image of `x` in `Â`. Show that `x` not a
zero-divisor in `A` ⇒ `x̂` not a zero-divisor in `Â`."

`Â` is `AdicCompletion a A`, `x̂ = algebraMap A (AdicCompletion a A) x`, and
"not a zero-divisor" is membership in `nonZeroDivisors`. -/
theorem statement_a (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (x : A) (hx : x ∈ nonZeroDivisors A) :
    algebraMap A (AdicCompletion a A) x ∈ nonZeroDivisors (AdicCompletion a A) := by
  sorry

/-- **A&M, Chapter 10, Exercise 4, second part.** "Does this imply that `A` is
an integral domain ⇒ `Â` is an integral domain?"

The answer is NO, encoded as the negation of the universal statement (a
counterexample: the nodal curve `A = ℚ[x,y]/(y² - x² - x³)` is a Noetherian
domain whose `(x,y)`-adic completion factors as `y² - x²(1+x)` splits, since
`√(1+x)` exists in the completion). -/
theorem statement_b :
    ¬ ∀ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (a : Ideal A),
        IsDomain A → IsDomain (AdicCompletion a A) := by
  sorry

end AM_10_ex4

end AtiyahMacdonald_Ch10_Ex4
