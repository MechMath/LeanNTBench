/- @problem
id:          NT-0086
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch7_Ex1.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/95
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch7_Ex1




/- ═══════════ [AM 7.1] maximal non-finitely-generated ideals are prime; Cohen's
   theorem (Ch 7, Ex 1) ═══════════ -/

namespace AM_7_ex1

/-- **A&M, Ch 7, Ex 1, first part.** "Let `A` be a non-Noetherian ring and let
`Σ` be the set of ideals in `A` which are not finitely generated. Show that `Σ`
has maximal elements …" -/
theorem statement_a {A : Type*} [CommRing A] (hA : ¬ IsNoetherianRing A) :
    ∃ a : Ideal A, ¬ a.FG ∧ ∀ b : Ideal A, ¬ b.FG → a ≤ b → b = a := by
  sorry

/-- **A&M, Ch 7, Ex 1, second part.** "… and that the maximal elements of `Σ`
are prime ideals." -/
theorem statement_b {A : Type*} [CommRing A] (hA : ¬ IsNoetherianRing A)
    (a : Ideal A) (ha : ¬ a.FG) (hmax : ∀ b : Ideal A, ¬ b.FG → a ≤ b → b = a) :
    a.IsPrime := by
  sorry

/-- **A&M, Ch 7, Ex 1, conclusion (I. S. Cohen).** "Hence a ring in which every
prime ideal is finitely generated is Noetherian." -/
theorem statement_c {A : Type*} [CommRing A]
    (h : ∀ p : Ideal A, p.IsPrime → p.FG) :
    IsNoetherianRing A := by
  sorry

end AM_7_ex1

end AtiyahMacdonald_Ch7_Ex1
