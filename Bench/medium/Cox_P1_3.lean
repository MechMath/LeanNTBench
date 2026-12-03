/- @problem
id:          NT-0160
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P1.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P1_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/170
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P1-3] p odd prime: p = x² + 3y² ⟺ p = 3 or p ≡ 1 (mod 3) ═══════════════ -/

namespace Cox_P1_3

/-- Cox, [P1-3]. Let `p` be an odd prime. The equation `p = x² + 3y²` has an integer
solution if and only if `p = 3` or `p ≡ 1 (mod 3)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2) ↔ p = 3 ∨ p % 3 = 1 := by
  sorry

end Cox_P1_3
