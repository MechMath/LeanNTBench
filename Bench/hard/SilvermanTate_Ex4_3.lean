/- @problem
id:          NT-0421
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Ex4_3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/421
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.3 (p. 121) — projective solutions of xᵐ + yᵐ + zᵐ = 0 over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Ex4_3

/-- The number of projective solutions of `xᵐ + yᵐ + zᵐ = 0` with
`x, y, z ∈ 𝔽_p` (same encoding as in `SilvermanTate_Thm4_2.Mp`; the equation is
homogeneous of degree `m`, so the condition on `Projectivization.rep` is
representative-independent). -/
noncomputable def fermatCount (p m : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0}

/-- Exercise 4.3(a): for `p ≥ 3` prime and `m ≥ 1` with `gcd(m, p − 1) = 1`, the
map `x ↦ xᵐ` is an isomorphism of `𝔽_p^*` to itself, encoded as: there is a
multiplicative group automorphism of `(ZMod p)ˣ` given by `x ↦ x ^ m`. -/
theorem statement_a (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (p - 1)) :
    ∃ e : (ZMod p)ˣ ≃* (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, e x = x ^ m := by
  sorry

/-- Exercise 4.3(b): for `p ≥ 3` prime and `m ≥ 1` with `gcd(m, p − 1) = 1`, the
equation `xᵐ + yᵐ + zᵐ = 0` has exactly `p + 1` projective solutions. -/
theorem statement_b (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (p - 1)) :
    fermatCount p m = p + 1 := by
  sorry

/-- Exercise 4.3(c): suppose instead that `m` divides `p − 1`, and let `M_p` be
the number of projective solutions of `xᵐ + yᵐ + zᵐ = 0`. Then
`|M_p − p − 1| ≤ (m − 1)(m − 2)√p` (an inequality of real numbers). -/
theorem statement_c (p m : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hdvd : m ∣ p - 1) :
    |(fermatCount p m : ℝ) - p - 1|
      ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt p := by
  sorry

end SilvermanTate_Ex4_3
