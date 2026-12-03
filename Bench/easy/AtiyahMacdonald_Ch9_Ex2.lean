/- @problem
id:          NT-0089
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch9_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/98
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch9_Ex2



universe u


/- ═══════════════ AM 9.2 — Gauss's lemma in a Dedekind domain: c(fg) = c(f)c(g) ═══════════════ -/

namespace AM_9_ex2

/-- **A&M, Chapter 9, Exercise 2.** "Let `A` be a Dedekind domain. If
`f = a₀ + a₁x + ⋯ + aₙxⁿ` is a polynomial with coefficients in `A`, the
*content* of `f` is the ideal `c(f) = (a₀, …, aₙ)` in `A`. Prove *Gauss's
lemma* that `c(fg) = c(f)c(g)`."

The content ideal is Mathlib's `Polynomial.contentIdeal`, the ideal spanned by
the coefficients of the polynomial. -/
theorem statement (A : Type u) [CommRing A] [IsDedekindDomain A]
    (f g : Polynomial A) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  sorry

end AM_9_ex2

end AtiyahMacdonald_Ch9_Ex2
