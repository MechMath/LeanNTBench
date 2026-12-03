/- @problem
id:          NT-0166
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P2_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/176
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P2-3] p odd prime: p = x² + 27y² or 4x² + 2xy + 7y² ⟺ p ≡ 1 (mod 3) ═══════════════ -/

namespace Cox_P2_3

/-- Cox, [P2-3]. Let `p` be an odd prime. Then `p` can be expressed in the form
`x² + 27y²` or `4x² + 2xy + 7y²` with `x, y` integers, if and only if `p ≡ 1 (mod 3)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ∨
      (∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2)) ↔ p % 3 = 1 := by
  sorry

end Cox_P2_3
