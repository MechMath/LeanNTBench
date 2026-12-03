/- @problem
id:          NT-9022
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.24
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_24.lean
status:      accepted
targets:     algNTex_4_5_24
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/16 https://github.com/ahhwuhu/LeanANT/pull/114
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_5_24

open NumberField

/--
For a number field $M$, we define the logarithmic discriminant
$\delta(M) = \frac{\mathrm{log} |d_M|}{[M : \mathbb{Q}]}$.

This normalized variant of the discriminant is additive for
the compositum of linearly disjoint fields.
-/
noncomputable def δ (M : Type*) [Field M] [NumberField M] : Real :=
  (Real.log |discr M|) / (Module.finrank ℚ M)

/--
Let $K$ and $L$ be algebraic number fields of degree $m$ and $n$, respectively,
with $\gcd(d_{K},d_{L})=1.$
Show that $d_{KL}=d_{K}^{n}\cdot d_{L}^{m}.$
If we set $\delta(M)=\frac{\mathrm{log}|d_{M}|}{[M : \mathbb{Q}]}$,
deduce that $\delta(KL)=\delta(K)+\delta(L)$ whenever $\gcd(d_{K},d_{L})=1$.
-/
theorem algNTex_4_5_24
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E) (h : gcd (discr K) (discr L) = 1) :
    discr (K ⊔ L :) = (discr K) ^ (Module.finrank ℚ L) * (discr L) ^ (Module.finrank ℚ K) ∧
      δ (K ⊔ L :) = δ K + δ L := by
  sorry

end AlgNTex_4_5_24
