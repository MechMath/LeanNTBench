/- @problem
id:          NT-0366
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 7.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_7_Ex2.lean
status:      in-review
targets:     exercise_7_2
interface:   Common.NumberField.IdealNumbers
issue:       https://github.com/EonMath/LeanNTBench/issues/375
upstream:
reviewed_by:
defects:
-/
import Common.NumberField.IdealNumbers

namespace Neukirch_ANT_VII_7_Ex2

open NumberField.IdealNumbers

/-- Neukirch VII.7, Exercise 2.  For ideal integers `a`, `b`, and their
ideal-theoretic gcd `d`, there are ideal integers or zero `x`, `y` with
`d = x*a + y*b` in the complex embedding coordinates.  Each nonzero
coefficient lies in the similarity class of the corresponding quotient. -/
theorem exercise_7_2
    (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) (a b d : IdealNumber K R)
    (ha : IsIntegral K R a) (hb : IsIntegral K R b)
    (hd : IsGcd K R d a b) :
    ∃ x y : Option (IdealNumber K R),
      IsIntegralOrZero K R x ∧ IsIntegralOrZero K R y ∧
      coordinatesRing K R d =
        coordinatesWithZero K R x * coordinatesRing K R a +
          coordinatesWithZero K R y * coordinatesRing K R b ∧
      (∀ x' : IdealNumber K R, x = some x' → Similar K R x' (d * a⁻¹)) ∧
      (∀ y' : IdealNumber K R, y = some y' → Similar K R y' (d * b⁻¹)) := by
  sorry

end Neukirch_ANT_VII_7_Ex2
