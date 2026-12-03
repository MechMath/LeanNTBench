/- @problem
id:          NT-0090
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch9_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/99
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch9_Ex4



universe u


/- ═══════════════ AM 9.4 — local domain, 𝔪 principal, ⋂𝔪ⁿ = 0 ⇒ DVR ═══════════════ -/

namespace AM_9_ex4

/-- **A&M, Chapter 9, Exercise 4.** "Let `A` be a local domain which is not a
field and in which the maximal ideal `𝔪` is principal and `⋂_{n=1}^∞ 𝔪ⁿ = 0`.
Prove that `A` is a discrete valuation ring." -/
theorem statement (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
    (hA : ¬IsField A)
    (hprin : (IsLocalRing.maximalIdeal A).IsPrincipal)
    (hsep : (⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ (n + 1)) = ⊥) :
    IsDiscreteValuationRing A := by
  sorry

end AM_9_ex4

end AtiyahMacdonald_Ch9_Ex4
