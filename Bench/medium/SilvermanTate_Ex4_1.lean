/- @problem
id:          NT-0398
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ex4_1.lean
status:      in-review
targets:     statement_a, statement_b, statement_b_both_occur
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/398
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.1 (p. 121) — points of the conic ax² + bxy + cy² = dz² over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Ex4_1

/-- `#C(𝔽_p)` for the conic `C : ax² + bxy + cy² = dz²`: the number of points of
`ℙ²(𝔽_p)` whose representative satisfies the homogeneous equation.

FIDELITY: both sides of the equation are homogeneous of degree 2, so the
condition on `Projectivization.rep` is representative-independent; this is the
book's projective point count `#C(𝔽_p)`. -/
noncomputable def conicCount (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    a * P.rep 0 ^ 2 + b * (P.rep 0 * P.rep 1) + c * P.rep 1 ^ 2 = d * P.rep 2 ^ 2}

/-- Exercise 4.1(a): if `p ≠ 2`, `acd ≠ 0` and `b² ≠ 4ac`, then `#C(𝔽_p) = p + 1`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b c d : ZMod p)
    (hacd : a * c * d ≠ 0) (hb : b ^ 2 ≠ 4 * a * c) :
    conicCount p a b c d = p + 1 := by
  sorry

/-- Exercise 4.1(b), first part: if `p ≠ 2`, `acd ≠ 0` and `b² = 4ac`, then
`#C(𝔽_p) = 1` or `#C(𝔽_p) = 2p + 1`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b c d : ZMod p)
    (hacd : a * c * d ≠ 0) (hb : b ^ 2 = 4 * a * c) :
    conicCount p a b c d = 1 ∨ conicCount p a b c d = 2 * p + 1 := by
  sorry

/-- Exercise 4.1(b), second part: both possibilities of `statement_b` occur for
every odd prime `p`.

FIDELITY: the book first asks for examples for `p = 3` and then to "show that
both possibilities occur for all odd primes"; the latter (stated here) contains
the former as the instance `p = 3`. -/
theorem statement_b_both_occur (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∃ a b c d : ZMod p, a * c * d ≠ 0 ∧ b ^ 2 = 4 * a * c ∧
      conicCount p a b c d = 1) ∧
    (∃ a b c d : ZMod p, a * c * d ≠ 0 ∧ b ^ 2 = 4 * a * c ∧
      conicCount p a b c d = 2 * p + 1) := by
  sorry

end SilvermanTate_Ex4_1
