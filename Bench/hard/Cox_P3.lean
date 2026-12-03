/- @problem
id:          NT-0171
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/181
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P3] p odd prime: p = x² + 14y² ⟺ (-14/p) = 1 and (x²+1)² ≡ 8 (mod p) solvable ═══════════════ -/

namespace Cox_P3

/-- Cox, [P3]. Let `p` be an odd prime. The equation `p = x² + 14y²` has an integer
solution if and only if the Legendre symbol `(-14/p) = 1` and `(x² + 1)² ≡ 8 (mod p)`
has an integer solution. -/
theorem statement (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 14 * y ^ 2) ↔
      (legendreSym p (-14) = 1 ∧ ∃ x : ZMod p, (x ^ 2 + 1) ^ 2 = 8) := by
  sorry

end Cox_P3
