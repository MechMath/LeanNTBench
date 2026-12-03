/- @problem
id:          NT-0170
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P2_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/180
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P2-2] p odd prime: p = x² + 27y² ⟺ p ≡ 1 (mod 3) and 2 cubic residue mod p ═══════════════ -/

namespace Cox_P2_2

/-- Cox, [P2-2]. Let `p` be an odd prime. The equation `p = x² + 27y²` has an integer
solution if and only if `p ≡ 1 (mod 3)` and `2` is a cubic residue modulo `p`
(i.e. `z³ ≡ 2 (mod p)` has a solution). -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      (p % 3 = 1 ∧ ∃ z : ZMod p, z ^ 3 = 2) := by
  sorry

end Cox_P2_2
