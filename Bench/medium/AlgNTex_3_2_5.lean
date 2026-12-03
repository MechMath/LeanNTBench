/- @problem
id:          NT-9016
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 3.2.5
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_3_2_5.lean
status:      accepted
targets:     algNTex_3_2_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/80 https://github.com/ahhwuhu/LeanANT/pull/199
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_3_2_5

/-- Roth theorem statement -/
def RothTheorem : Prop :=
  ∀ (α : ℝ) (n : ℕ), n ≠ 1 →
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree = n →
    ∀ (ε : ℝ), 0 < ε → ∃ (c : ℝ), 0 < c ∧ ∀ (q : ℚ),
      c / (q.den : ℝ) ^ (2 + ε) < |α - (q : ℝ)|

/-- We admit the Roth’s theorem, i.e. given $\alpha$, a real algebraic number of degree $n\ne1$,
 for any $\varepsilon > 0$, there is a positive constant $c=c(\alpha, \varepsilon)$ such that
  for all rational numbers $p/q$, $(p,q)=1$ and $q>0$,
  the inequality $|\alpha-\frac{p}{q}|>\frac{c(\alpha, \varepsilon)}{q^{2 + \varepsilon}}$ holds.
Show that, $\sum_{n=1}^{\infty}2^{-f(n)}$ is transcendental
when $$\lim_{n\rightarrow\infty}\frac{f(n+1)}{f(n)}>2.$$ -/
theorem algNTex_3_2_5
    (f : ℕ → ℕ) (r : ℝ)
    (h_limit : Filter.Tendsto (fun n => (f (n + 1) : ℝ) / (f n : ℝ)) Filter.atTop (nhds r))
    (hr : 2 < r)
    (h_roth : RothTheorem) :
    Transcendental ℚ (∑' n : ℕ, (2 : ℝ) ^ (- f n : ℤ)) := by
  sorry

end AlgNTex_3_2_5
