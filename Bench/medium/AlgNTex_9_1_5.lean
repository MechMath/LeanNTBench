/- @problem
id:          NT-9043
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 9.1.5
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_9_1_5.lean
status:      accepted
targets:     algNTex_9_1_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/52 https://github.com/ahhwuhu/LeanANT/pull/176
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_9_1_5

open NumberField EuclideanDomain

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- A primitive $3$-rd root of unity. -/
noncomputable def ρ : 𝓞 K := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

/-- Let $\rho = \zeta_3$, the primitive $3$-rd root of unity, and $\pi$ be a prime not
associated to $(1 - \rho)$. First show that $3 \mid N(\pi) - 1$. If $(\alpha, \pi) = 1$,
show that there is a unique integer $m = 0, 1$, or $2$ such that
    $$\alpha^{(N(\pi)-1)/3} \equiv \rho^m \pmod{\pi}.$$ -/
theorem algNTex_9_1_5 (π : 𝓞 K) (hp : Prime π) (hna : ¬ Associated π (1 - ρ)) (α : 𝓞 K) :
    3 ∣ Algebra.norm ℤ π - 1 ∧
    (IsCoprime α π → ∃! (m : ZMod 3),
    π ∣ α ^ ((Algebra.norm ℤ π - 1) / 3).toNat - ρ ^ m.val) := by
  sorry

end AlgNTex_9_1_5
