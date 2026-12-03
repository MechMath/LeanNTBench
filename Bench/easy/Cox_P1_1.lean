/- @problem
id:          NT-0158
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P1.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Cox_P1_1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/168
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P1-1] p odd prime: p = x² + y² ⟺ p ≡ 1 (mod 4) ═══════════════ -/

namespace Cox_P1_1

/-- Cox, [P1-1]. Let `p` be an odd prime. The equation `p = x² + y²` has an integer
solution if and only if `p ≡ 1 (mod 4)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2) ↔ p % 4 = 1 := by
  sorry

end Cox_P1_1
