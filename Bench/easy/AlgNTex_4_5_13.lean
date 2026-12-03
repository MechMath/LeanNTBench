/- @problem
id:          NT-9020
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.13
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_13.lean
status:      accepted
targets:     algNTex_4_5_13
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/pull/110
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_5_13

open NumberField IntermediateField

/-- Let $K$ and $L$ be algebraic number fields of degree $m$ and $n$, respectively,
with $\gcd(d_K, d_L)=1$. If $\{\alpha_1, \dots, \alpha_m\}$ is an integral basis of $\mathcal{O}_K$
and $\{\beta_1, \dots, \beta_n\}$ is an integral basis of $\mathcal{O}_L$,
show that $\mathcal{O}\_{KL}$ has an integral basis $\{\alpha_i\beta_j\}$
given that $[KL : \mathbb{Q}]= mn$. -/
theorem algNTex_4_5_13
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E) (h : gcd (discr K) (discr L) = 1)
    (m n : ℕ)
    (dim_sup : Module.finrank ℚ (K ⊔ L :) = m * n)
    (a : Module.Basis (Fin m) ℤ (𝓞 K))
    (b : Module.Basis (Fin n) ℤ (𝓞 L)) :
    Function.Bijective <|
      Finsupp.linearCombination ℤ
        fun ((i, j) : Fin m × Fin n) =>
          RingOfIntegers.mapAlgHom (K.inclusion le_sup_left) (a i) *
          RingOfIntegers.mapAlgHom (L.inclusion le_sup_right) (b j) := by
  sorry

end AlgNTex_4_5_13
