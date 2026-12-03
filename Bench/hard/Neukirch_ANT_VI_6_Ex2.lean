/- @problem
id:          NT-0357
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 6.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_6_Ex2.lean
status:      in-review
targets:     exercise_6_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/366
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.NumberField.QuadraticUnits

namespace Neukirch_ANT_VI_6_Ex2

open NumberField NumberField.HilbertClassFields

/-- Neukirch VI.6 Exercise 2, preserving the printed totally-positive
hypothesis. K is presented as the real quadratic field Q(sqrt(d)); the
quadratic-degree condition makes explicit the source's implicit d > 1.

Source review required: total positivity makes the norm -1 branch impossible.
The formal statement below retains that source restriction; it does not silently
replace it by positivity at one embedding. Norm and Hilbert-field degree are
computed from the concrete objects, not supplied as independent parameters. -/
theorem exercise_6_2
    (d : ℕ) (hd : Squarefree d) (hd0 : 0 < d)
    (K : Type*) [Field K] [NumberField K]
    (r : K) (hr : r ^ 2 = (d : K))
    (hgen : IntermediateField.adjoin ℚ ({r} : Set K) = ⊤)
    (hquadratic : Module.finrank ℚ K = 2)
    (ε : (𝓞 K)ˣ) (hε : IsRealQuadraticFundamentalUnit K ε)
    (hpositive : ε ∈ totallyPositiveUnits K) :
    (Algebra.norm ℚ ((ε : 𝓞 K) : K) = -1 →
      bigOverOrdinaryDegree K = 1) ∧
    (Algebra.norm ℚ ((ε : 𝓞 K) : K) = 1 →
      bigOverOrdinaryDegree K = 2) := by
  sorry

end Neukirch_ANT_VI_6_Ex2
