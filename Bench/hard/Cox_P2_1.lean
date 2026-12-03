/- @problem
id:          NT-0169
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P2_1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/179
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P2-1] p odd prime, p ≠ 5: p = x² + 5y² ⟺ p ≡ 1, 9 (mod 20) ═══════════════ -/

namespace Cox_P2_1

/-- Cox, [P2-1]. Let `p` be an odd prime distinct from `5`. The equation `p = x² + 5y²` has an integer
solution if and only if `p ≡ 1, 9 (mod 20)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hp5 : p ≠ 5) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ↔ p % 20 = 1 ∨ p % 20 = 9 := by
  sorry

end Cox_P2_1
