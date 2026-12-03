/- @problem
id:          NT-0420
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Ex4_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/420
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.12 (p. 161) — reduction mod p is a homomorphism with kernel C(p) ═══════════════ -/

namespace SilvermanTate_Ex4_12

/-- The curve `C : y² = x³ + ax² + bx + c` over `ℚ` (integer coefficients). -/
def W (a b c : ℤ) : WeierstrassCurve ℚ := ⟨0, (a : ℚ), 0, (b : ℚ), (c : ℚ)⟩

/-- The same Weierstrass equation over `ℤ`, used only to express
"`p` does not divide the discriminant".

FIDELITY: Mathlib's `WeierstrassCurve.Δ` of `y² = x³ + ax² + bx + c` is `16·D`
where `D = −4a³c + a²b² + 18abc − 4b³ − 27c²` is the book's discriminant of the
cubic; since `p ≥ 3` is odd, `p ∤ Δ ↔ p ∤ D`, so the hypothesis below is the
book's hypothesis. -/
def Wint (a b c : ℤ) : WeierstrassCurve ℤ := ⟨0, a, 0, b, c⟩

/-- The reduced curve `C̃ : y² = x³ + ãx² + b̃x + c̃` over `𝔽_p`. -/
def Wred (a b c : ℤ) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, (a : ZMod p), 0, (b : ZMod p), (c : ZMod p)⟩

/-- The set `C(p) = {(x, y) ∈ C(ℚ) : ord_p(x) ≤ −2 and ord_p(y) ≤ −3} ∪ {O}`,
with `ord_p = padicValRat p`. -/
def CpSet (a b c : ℤ) (p : ℕ) : Set (W a b c).toAffine.Point :=
  {P | P = 0 ∨ ∃ (x y : ℚ) (h : (W a b c).toAffine.Nonsingular x y),
    P = WeierstrassCurve.Affine.Point.some x y h ∧
      padicValRat p x ≤ -2 ∧ padicValRat p y ≤ -3}

/-- Exercise 4.12. Let `C : y² = x³ + ax² + bx + c` have integer coefficients
and let `p ≥ 3` be a prime not dividing the discriminant, with reduced curve
`C̃` over `𝔽_p`. The reduction-mod-`p` map — defined on
`P = (u/d², v/d³) ∈ C(ℚ)` (lowest terms, `d ≥ 1`) by
`P̃ = (ũ ẽ², ṽ ẽ³)` where `de ≡ 1 (mod p)` if `p ∤ d`, and by `P̃ = Õ` if
`p ∣ d` — is a group homomorphism `C(ℚ) → C̃(𝔽_p)` whose kernel is `C(p)`;
consequently `C(ℚ)/C(p)` injects into `C̃(𝔽_p)`.

FIDELITY (encoding of the map): we assert the existence of a group homomorphism
`ρ` that satisfies the book's explicit formula on every affine point whose
denominator `d` is prime to `p` (for every choice of lowest-terms data
`u, v, d` and every inverse `e` of `d` mod `p`), and whose kernel — as a set —
is exactly `C(p)`. Since every rational point of `C` is either `O` or has
coordinates `(u/d², v/d³)` in lowest terms with `p ∣ d` or `p ∤ d`, and the
kernel clause forces `ρ P = Õ` exactly on `C(p)` (which contains all points
with `p ∣ d`), these two clauses pin `ρ` down to the book's map. The final
clause is the book's concluding one-to-one homomorphism, with `C(ℚ)/C(p)`
realized as the quotient by `ker ρ` (`= C(p)`). -/
theorem statement (a b c : ℤ) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hΔ : ¬ ((p : ℤ) ∣ (Wint a b c).Δ)) :
    ∃ ρ : (W a b c).toAffine.Point →+ (Wred a b c p).toAffine.Point,
      -- the explicit formula on points with denominator prime to `p`:
      (∀ (x y : ℚ) (h : (W a b c).toAffine.Nonsingular x y) (u v d e : ℤ),
        0 < d → x = (u : ℚ) / (d : ℚ) ^ 2 → y = (v : ℚ) / (d : ℚ) ^ 3 →
        Int.gcd u d = 1 → Int.gcd v d = 1 →
        ¬ ((p : ℤ) ∣ d) → d * e ≡ 1 [ZMOD (p : ℤ)] →
        ∃ hns : (Wred a b c p).toAffine.Nonsingular
            ((u : ZMod p) * (e : ZMod p) ^ 2) ((v : ZMod p) * (e : ZMod p) ^ 3),
          ρ (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some
              ((u : ZMod p) * (e : ZMod p) ^ 2)
              ((v : ZMod p) * (e : ZMod p) ^ 3) hns) ∧
      -- the kernel is `C(p)`:
      (ρ.ker : Set (W a b c).toAffine.Point) = CpSet a b c p ∧
      -- conclusion: `C(ℚ)/C(p) → C̃(𝔽_p)` is a one-to-one homomorphism:
      ∃ ι : ((W a b c).toAffine.Point ⧸ ρ.ker) →+ (Wred a b c p).toAffine.Point,
        Function.Injective ι := by
  sorry

end SilvermanTate_Ex4_12
