/- @problem
id:          NT-9021
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.2
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_2.lean
status:      accepted
targets:     algNTex_4_5_2
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/5 https://github.com/ahhwuhu/LeanANT/pull/104
reviewed_by: @ahhwuhu @jjaassoonn
defects:
-/
import Mathlib

namespace AlgNTex_4_5_2

/-- (Stickelberger's criterion) Let $K/ \mathbb{Q}$ be an algebraic number field of degree $n$.
Show that $d_{K} \equiv 0$ or $1 (mod 4)$. -/
theorem algNTex_4_5_2 (K : Type*) [Field K] [NumberField K] :
    NumberField.discr K ≡ 0 [ZMOD 4] ∨ NumberField.discr K ≡ 1 [ZMOD 4] := by
  sorry

end AlgNTex_4_5_2
