/- @problem
id:          NT-0094
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/AtiyahMacdonald_Ch5_Ex5.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/103
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex5




/- ═══════════ [AM 5.5] units descend; Jacobson radical contracts
   (Ch 5, Ex 5) ═══════════ -/

namespace AM_5_ex5

/-- **A&M, Ch 5, Ex 5(a).** "Let `A ⊆ B` be rings, `B` integral over `A`.
If `x ∈ A` is a unit in `B` then it is a unit in `A`." -/
theorem statement_a {B : Type*} [CommRing B] (A : Subring B)
    [Algebra.IsIntegral A B] (x : A) (hx : IsUnit (x : B)) :
    IsUnit x := by
  sorry

/-- **A&M, Ch 5, Ex 5(b).** "Let `A ⊆ B` be rings, `B` integral over `A`.
The Jacobson radical of `A` is the contraction of the Jacobson radical of `B`."

The Jacobson radical of a ring `R` is `(⊥ : Ideal R).jacobson`, the
intersection of all maximal ideals. -/
theorem statement_b {B : Type*} [CommRing B] (A : Subring B)
    [Algebra.IsIntegral A B] :
    ((⊥ : Ideal B).jacobson).comap A.subtype = (⊥ : Ideal A).jacobson := by
  sorry

end AM_5_ex5

end AtiyahMacdonald_Ch5_Ex5
