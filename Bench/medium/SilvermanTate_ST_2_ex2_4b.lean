/- @problem
id:          NT-0416
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.4b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_4b.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/416
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_ex2_4b



/- ═══════════════ [P59] Ex 2.4b — y² = x³ + 1 over 𝔽_p, p ≡ 2 (mod 3): M_p = p + 1 ═══════════════ -/

namespace ST_2_ex2_4b

/-- [P59] Ex 2.4b: let `C` be the cubic curve `y² = x³ + 1` and, for a prime `p`,
let `M_p` be the number of points of `C` with coordinates in the field `𝔽_p`,
including the point at infinity. For every prime `p > 2` with `p ≡ 2 (mod 3)`,
`M_p = p + 1`.

(`M_p` is encoded as the number of affine solutions `(x, y) ∈ 𝔽_p²` of
`y² = x³ + 1`, plus `1` for the point at infinity.) -/
theorem statement (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hp3 : p % 3 = 2) :
    Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} + 1 = p + 1 := by
  sorry

end ST_2_ex2_4b

end SilvermanTate_ST_2_ex2_4b
