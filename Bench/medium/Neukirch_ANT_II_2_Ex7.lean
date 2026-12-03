/- @problem
id:          NT-0329
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 2.Ex7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_2_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/339
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_2_Ex7


/- ═══════════════ II.§2 Exercise 7 — the algebraic closure of ℚ_p has infinite degree ═══════════════ -/

namespace II_2_ex7

/-- II.§2 Exercise 7: The algebraic closure of `ℚ_p` has infinite degree over `ℚ_p`.
We use Mathlib's `AlgebraicClosure ℚ_[p]` as an algebraic closure of `ℚ_[p]`, and encode
"has infinite degree", i.e. `[\overline{ℚ_p} : ℚ_p]` is not finite, as the failure of
`FiniteDimensional` (= `Module.Finite`) of the extension. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    ¬ FiniteDimensional ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  sorry

end II_2_ex7

end Neukirch_ANT_II_2_Ex7
