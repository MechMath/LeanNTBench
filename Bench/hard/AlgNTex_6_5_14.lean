/- @problem
id:          NT-9030
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.14
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_14.lean
status:      accepted
targets:     algNTex_6_5_14
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/27 https://github.com/ahhwuhu/LeanANT/pull/145
reviewed_by: @Multramate @jjaassoonn
defects:
-/
import Mathlib

namespace AlgNTex_6_5_14

open NumberField

/--
If $K$ and $L$ are algebraic number fields such that $d_K$ and $d_L$ are coprime,
where $d_K$ denotes the discriminant of K,
show that $K \cap L = \mathbb{Q}$.
Deduce that $$[KL : \mathbb{Q}] = [K : \mathbb{Q}][L : \mathbb{Q}].$$
-/
theorem algNTex_6_5_14
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E) (h_gcd : gcd (discr K) (discr L) = 1) :
    K ⊓ L = ⊥ ∧ Module.finrank ℚ (K ⊔ L :) = Module.finrank ℚ K * Module.finrank ℚ L := by sorry

end AlgNTex_6_5_14
