/- @problem
id:          NT-0167
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, Extra
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_Extra.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/177
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [Extra] ∀ k ≥ 1: infinitely many squarefree d > 0 with 2^k ∣ h(ℚ(√-d)) ═══════════════ -/

namespace Cox_Extra

/- FIDELITY: the field `ℚ(√-d)` is encoded abstractly: a number field `K` with
`[K : ℚ] = 2` containing an `α` with `α² = -d` (for squarefree `d > 0` such an
`α` is irrational, so `K = ℚ(α) ≅ ℚ(√-d)`; such a `K` always exists, e.g.
`AdjoinRoot (X² + d)`, and `NumberField.classNumber` is an isomorphism
invariant, so quantifying universally over all such `K` is equivalent to the
source statement and non-vacuous). -/

/-- Cox, [Extra]. For every integer `k ≥ 1`, there exist infinitely many
squarefree positive integers `d` such that `2^k` divides the class number of
`ℚ(√-d)`. -/
theorem statement (k : ℕ) (hk : 1 ≤ k) :
    {d : ℕ | Squarefree d ∧ 0 < d ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → (∃ α : K, α ^ 2 = -(d : K)) →
          2 ^ k ∣ NumberField.classNumber K}.Infinite := by
  sorry

end Cox_Extra
