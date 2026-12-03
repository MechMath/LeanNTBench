/- @problem
id:          NT-0058
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex15.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/67
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.15 -/
namespace Apostol_Ch14_Ex15

/-- The unrestricted partition function `p(n) = #(Nat.Partition n)`. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Exercise 15(a).  Since `∏_{h=1}^4 (I₀ + I₁ αʰ + I₂ α^{2h})` is a homogeneous
degree-4 polynomial in `I₀, I₁, I₂`, the terms of type `4` mod `5` (with
`I₀I₂ = -I₁²`, Ex. 14(b), and `I₁ = -x φ(x²⁵)`, Ex. 14(c)) collapse so that
there is a constant `c` with `V₄ = c · I₁⁴`, and hence
`∑_{m=0}^∞ p(5m+4) x^{5m+4} = c x⁴ · φ(x²⁵)⁵ / φ(x⁵)⁶`.

We state: there exist such a constant `c` and a type-`4`-mod-`5` series `V₄`
(supported on exponents `≡ 4 (mod 5)`) representing the generating function of
`p(5m+4)`, with `V₄ = c · I₁⁴` (`I₁⁴` written via Ex. 14(c) as
`(-x φ(x²⁵))⁴ = x⁴ φ(x²⁵)⁴`), giving the displayed identity.

In LaTeX:
`V_{4} = c\,I_{1}^{4}`, hence
`\sum_{m=0}^{\infty}p(5m+4)x^{5m+4}
   = c\,x^{4}\,\frac{\varphi(x^{25})^{5}}{\varphi(x^{5})^{6}}`.

(Apostol Ch.14, Ex. 15a) -/
theorem statement_a :
    ∃ c : ℂ, ∀ x : ℂ, ‖x‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        c * x ^ 4 *
          ((∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) ^ 5 /
            (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6) := by
  sorry

/-- Exercise 15(b).  The constant `c` of part (a) equals `5`, giving Ramanujan's
identity:
`∑_{m=0}^∞ p(5m+4) xᵐ = 5 · φ(x⁵)⁵ / φ(x)⁶`,
where `φ(x) = ∏_{n=1}^∞ (1 - xⁿ)`.

In LaTeX:
`\sum_{m=0}^{\infty}p(5m+4)x^{m}
   = 5\,\frac{\varphi(x^{5})^{5}}{\varphi(x)^{6}}`.

(Stated over the reals for `0 ≤ x < 1`; the products are real-valued.)

(Apostol Ch.14, Ex. 15b) -/
theorem statement_b (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    ∑' m : ℕ, (p (5 * m + 4) : ℝ) * x ^ m =
      5 * (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 /
        (∏' n : ℕ, (1 - x ^ (n + 1))) ^ 6 := by
  sorry

end Apostol_Ch14_Ex15
