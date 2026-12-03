/- @problem
id:          NT-0417
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.4d
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_4d.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/417
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_ex2_4d



/- ═══════════════ [P59] Ex 2.4d — y² = x³ + x over 𝔽_p, p ≡ 3 (mod 4): M_p = p + 1 ═══════════════ -/

namespace ST_2_ex2_4d

/-- [P59] Ex 2.4d: let `C` be the cubic curve `y² = x³ + x` and, for a prime `p`,
let `M_p` be the number of points of `C` with coordinates in the field `𝔽_p`,
including the point at infinity. For every prime `p ≡ 3 (mod 4)`, `M_p = p + 1`.

(`M_p` is encoded as the number of affine solutions `(x, y) ∈ 𝔽_p²` of
`y² = x³ + x`, plus `1` for the point at infinity.) -/
theorem statement (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1} + 1 = p + 1 := by
  sorry

end ST_2_ex2_4d

end SilvermanTate_ST_2_ex2_4d
