/- @problem
id:          NT-0159
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P1.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P1_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/169
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P1-2] p odd prime: p = x² + 2y² ⟺ p ≡ 1, 3 (mod 8) ═══════════════ -/

namespace Cox_P1_2

/-- Cox, [P1-2]. Let `p` be an odd prime. The equation `p = x² + 2y²` has an integer
solution if and only if `p ≡ 1, 3 (mod 8)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  sorry

end Cox_P1_2
