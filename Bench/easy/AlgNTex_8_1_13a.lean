/- @problem
id:          NT-9038
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 8.1.13a
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_8_1_13a.lean
status:      accepted
targets:     algNTex_8_1_13a
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/45 https://github.com/ahhwuhu/LeanANT/pull/159
reviewed_by: @Multramate @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_8_1_13a

open NumberField Polynomial

/-- Show that, if $\alpha \in K$ is a root of a monic polynomial $f \in \mathbb{Z}[x]$
and $f(r) = \pm 1$, for some $r \in \mathbb{Z}$, then $\alpha - r$ is a unit in $K$. -/
theorem algNTex_8_1_13a (K : Type*) [Field K] [NumberField K] (a : 𝓞 K)
  (f : ℤ[X]) (hf : f.Monic) (ha : aeval a f = 0) (r : ℤ) (hr : aeval r f = 1 ∨ aeval r f = -1) :
  IsUnit <| a - r := by sorry

end AlgNTex_8_1_13a
