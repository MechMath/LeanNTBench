/- @problem
id:          NT-9040
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 8.1.1b
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_8_1_1b.lean
status:      accepted
targets:     algNTex_8_1_1b
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/32 https://github.com/ahhwuhu/LeanANT/pull/137
reviewed_by: @Multramate @jjaassoonn
defects:
-/
import Mathlib

namespace AlgNTex_8_1_1b

open NumberField

/-- Let $K$ be a number field, and $[K : \mathbb{Q}] = n$. Show that for any positive constant $c$,
there are only finitely many $\alpha \in \mathcal{O}_K$ for which $|\alpha^{(i)}| \le c$ for
all $i$, where $\alpha^{(1)}, \alpha^{(2)},...,\alpha^{(n)}$ are all conjugate roots of $\alpha$. -/

theorem algNTex_8_1_1b (K : Type*) [Field K] [NumberField K] (n : ℕ) (h_deg : Module.finrank ℚ K = n)
  (c : ℝ) (hc : 0 < c) : Set.Finite {α : K | IsIntegral ℤ α ∧ ∀ σ : K →+* ℂ, ‖σ α‖ ≤ c}:= by sorry

end AlgNTex_8_1_1b
