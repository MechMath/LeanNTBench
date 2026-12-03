/- @problem
id:          NT-9014
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.5.8
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_5_8.lean
status:      accepted
targets:     algNTex_2_5_8
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/78 https://github.com/ahhwuhu/LeanANT/pull/198
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_5_8

abbrev IsNormEuclidean (d : ℤ) : Prop :=
  ∀ (a b : ℤ√d), b ≠ 0 →
    ∃ (q r : ℤ√d), a = q * b + r ∧
      (r = 0 ∨ (Zsqrtd.norm r).natAbs < (Zsqrtd.norm b).natAbs)

/-- Show that there are only finitely many rings $\mathbb{Z}[\sqrt{d}]$
 with $d\equiv2$ or 3 (mod 4) which are norm Euclidean. -/
theorem algNTex_2_5_8 :
  Set.Finite {d : ℤ | (d ≡ 2 [ZMOD 4] ∨ d ≡ 3 [ZMOD 4]) ∧ IsNormEuclidean d} := by
  sorry

end AlgNTex_2_5_8
