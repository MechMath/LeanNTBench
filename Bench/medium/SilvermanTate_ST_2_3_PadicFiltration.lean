/- @problem
id:          NT-0413
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.3.PadicFiltration
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_3_PadicFiltration.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/413
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_3_PadicFiltration



/- ═══════════════ [P54] Proposition 2.3 — the p-adic filtration C(p) ⊇ C(p²) ⊇ ⋯ and t(P) = x/y ═══════════════ -/

namespace ST_2_3_PadicFiltration

open WeierstrassCurve

/-!
`p` is a prime, `R = {α ∈ ℚ : p ∤ den α}` is the ring of rational numbers with
denominator prime to `p`, and `C : y² = f(x) = x³ + ax² + bx + c` with `f ∈ ℤ[x]`
(nonsingular, the chapter's running hypothesis, encoded as `D ≠ 0`).

`C(pᵛ)` is the set of rational points `(x, y)` of `C` for which `p^(2ν)` divides
the denominator of `x`, together with the point at infinity `O`.

FIDELITY (part (c)): the source asserts that
  `C(pᵛ)/C(p^(3ν)) → pᵛR/p^(3ν)R`, `P = (x, y) ↦ t(P) = x/y` (and `O ↦ 0`)
is a one-to-one homomorphism. Since parts (b) and (c) themselves establish the
group structures involved, the quotient formulation is unfolded into its
congruence form: `t` maps `C(pᵛ)` into `pᵛR` and `C(p^(3ν))` into `p^(3ν)R`
(well-definedness), `t(P + Q) ≡ t(P) + t(Q) (mod p^(3ν)R)` (homomorphism), and
`t(P) ∈ p^(3ν)R ⟹ P ∈ C(p^(3ν))` for `P ∈ C(pᵛ)` (injectivity, i.e. trivial
kernel of the induced map). Membership in `p^k R` is
`∃ r : ℚ, p ∤ r.den ∧ α = p^k * r`.
-/

/-- The curve `y² = x³ + ax² + bx + c` (integer coefficients) over `ℚ`. -/
def W (a b c : ℤ) : WeierstrassCurve ℚ := ⟨0, a, 0, b, c⟩

/-- The discriminant of `f(x) = x³ + ax² + bx + c`. -/
def D (a b c : ℤ) : ℤ :=
  -4 * a ^ 3 * c + a ^ 2 * b ^ 2 + 18 * a * b * c - 4 * b ^ 3 - 27 * c ^ 2

/-- `C(pᵛ)`: the rational points `(x, y)` with `p^(2ν) ∣ den x`, together with `O`. -/
def Cp (p : ℕ) (a b c : ℤ) (ν : ℕ) : Set (W a b c).toAffine.Point :=
  {P | P = 0 ∨ ∃ (x y : ℚ) (h : (W a b c).toAffine.Nonsingular x y),
    P = Affine.Point.some x y h ∧ p ^ (2 * ν) ∣ x.den}

/-- Membership in `p^k R`, where `R` is the ring of rationals with denominator
prime to `p`: `α ∈ p^k R ↔ ∃ r ∈ R, α = p^k r`. -/
def MemPowR (p : ℕ) (k : ℕ) (α : ℚ) : Prop :=
  ∃ r : ℚ, ¬ (p ∣ r.den) ∧ α = (p : ℚ) ^ k * r

/-- The map `t(P) = x/y` for `P = (x, y)`, with the convention `t(O) = 0`. -/
def t (a b c : ℤ) : (W a b c).toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => x / y

/-- [P54] Proposition 2.3(a): `C(p)` consists of all rational points `(x, y)` for
which the denominator of either `x` or `y` is divisible by `p`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (a b c : ℤ) (hns : D a b c ≠ 0)
    (x y : ℚ) (h : (W a b c).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ Cp p a b c 1 ↔ p ∣ x.den ∨ p ∣ y.den := by
  sorry

/-- [P54] Proposition 2.3(b): for every `ν ≥ 1`, the set `C(pᵛ)` is a subgroup of
the group of rational points `C(ℚ)`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (a b c : ℤ) (hns : D a b c ≠ 0)
    (ν : ℕ) (hν : 1 ≤ ν) :
    ∃ H : AddSubgroup (W a b c).toAffine.Point, (H : Set _) = Cp p a b c ν := by
  sorry

/-- [P54] Proposition 2.3(c): the map
`C(pᵛ)/C(p^(3ν)) → pᵛR/p^(3ν)R`, `P = (x, y) ↦ t(P) = x/y` (with `O ↦ 0`),
is a one-to-one homomorphism — encoded in congruence form (see the namespace
docstring): `t` maps `C(pᵛ)` into `pᵛR` and `C(p^(3ν))` into `p^(3ν)R`, is
additive modulo `p^(3ν)R`, and has trivial kernel modulo `C(p^(3ν))`. -/
theorem statement_c (p : ℕ) [Fact p.Prime] (a b c : ℤ) (hns : D a b c ≠ 0)
    (ν : ℕ) (hν : 1 ≤ ν) :
    -- `t` maps `C(pᵛ)` into `pᵛ R`
    (∀ P ∈ Cp p a b c ν, MemPowR p ν (t a b c P)) ∧
    -- well-definedness on the quotient: `t` maps `C(p^(3ν))` into `p^(3ν) R`
    (∀ P ∈ Cp p a b c (3 * ν), MemPowR p (3 * ν) (t a b c P)) ∧
    -- homomorphism: `t(P + Q) ≡ t(P) + t(Q) (mod p^(3ν) R)`
    (∀ P ∈ Cp p a b c ν, ∀ Q ∈ Cp p a b c ν,
      MemPowR p (3 * ν) (t a b c (P + Q) - t a b c P - t a b c Q)) ∧
    -- one-to-one: the induced map has trivial kernel
    (∀ P ∈ Cp p a b c ν, MemPowR p (3 * ν) (t a b c P) → P ∈ Cp p a b c (3 * ν)) := by
  sorry

end ST_2_3_PadicFiltration

end SilvermanTate_ST_2_3_PadicFiltration
