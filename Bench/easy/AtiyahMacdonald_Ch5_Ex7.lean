/- @problem
id:          NT-0083
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex7
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/92
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex7




/- ═══════════ [AM 5.7] complement closed under multiplication ⟹ integrally
   closed (Ch 5, Ex 7) ═══════════ -/

namespace AM_5_ex7

/-- **A&M, Ch 5, Ex 7.** "Let `A` be a subring of a ring `B`, such that the set
`B − A` is closed under multiplication. Show that `A` is integrally closed
in `B`." -/
theorem statement {B : Type*} [CommRing B] (A : Subring B)
    (h : ∀ x y : B, x ∉ A → y ∉ A → x * y ∉ A) :
    ∀ x : B, IsIntegral A x → x ∈ A := by
  sorry

end AM_5_ex7

end AtiyahMacdonald_Ch5_Ex7
