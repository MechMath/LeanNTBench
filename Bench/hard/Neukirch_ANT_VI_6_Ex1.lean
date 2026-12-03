/- @problem
id:          NT-0361
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 6.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VI_6_Ex1.lean
status:      in-review
targets:     exercise_6_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/370
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.NumberField.HilbertClassFields

namespace Neukirch_ANT_VI_6_Ex1


open scoped Classical
open NumberField NumberField.HilbertClassFields

namespace Neukirch.Chapter6.Exercises

/-- Neukirch VI.6, Exercise 1. The big Hilbert field is the compositum of
finite abelian extensions unramified at finite primes; the ordinary Hilbert
field also requires real places to stay real. The source group is their actual
relative automorphism group. The index equation specifies `l` using genuine
totally positive units of `𝓞 K`. -/
theorem exercise_6_1 (K : Type*) [Field K] [NumberField K]
    (l : ℕ) (hl : 2 ^ l = (totallyPositiveUnits K).index) :
    Nonempty (bigOverOrdinary K ≃*
      Multiplicative (Fin (InfinitePlace.nrRealPlaces K - l) → ZMod 2)) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_6_Ex1
