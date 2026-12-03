/- @problem
id:          NT-0431
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Thm4.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Thm4_2.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/431
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Theorem 4.2 (p. 121) — M_p for x³ + y³ + z³ = 0 over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Thm4_2

/-- `M_p`: the number of projective solutions of `x³ + y³ + z³ = 0` with
`x, y, z ∈ 𝔽_p`, encoded as the number of points of the projective plane
`ℙ²(𝔽_p) = Projectivization (ZMod p) (Fin 3 → ZMod p)` whose (arbitrary)
representative satisfies the equation.

FIDELITY: `x³ + y³ + z³` is homogeneous of degree 3, so a representative
satisfies the equation iff every representative does; counting points of the
projectivization satisfying the equation on `Projectivization.rep` is therefore
exactly the book's count of projective solutions. -/
noncomputable def Mp (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 = 0}

/-- Theorem 4.2(a): if `p ≢ 1 (mod 3)`, then `M_p = p + 1`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : ¬ p ≡ 1 [MOD 3]) :
    Mp p = p + 1 := by
  sorry

/-- Theorem 4.2(b): if `p ≡ 1 (mod 3)`, then there are integers `A`, `B` with
`4p = A² + 27B²`; the numbers `A` and `B` are unique up to changing their signs;
and if the sign of `A` is fixed so that `A ≡ 1 (mod 3)`, then `M_p = p + 1 + A`.

FIDELITY: the existence clause also records that the sign of `A` *can* be fixed
so that `A ≡ 1 (mod 3)` (implicit in the book's "if we fix the sign of `A` so
that `A ≡ 1 (mod 3)`"); the formula clause holds for every `A`, `B` with
`4p = A² + 27B²` and `A ≡ 1 (mod 3)`, which by the uniqueness clause pins down
the value `M_p = p + 1 + A`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≡ 1 [MOD 3]) :
    (∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧ A ≡ 1 [ZMOD 3]) ∧
    (∀ A B A' B' : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 →
      4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2 →
      (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B)) ∧
    (∀ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 → A ≡ 1 [ZMOD 3] →
      (Mp p : ℤ) = p + 1 + A) := by
  sorry

end SilvermanTate_Thm4_2
