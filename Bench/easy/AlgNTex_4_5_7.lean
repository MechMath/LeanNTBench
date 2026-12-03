/- @problem
id:          NT-9024
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.7
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_7.lean
status:      accepted
targets:     algNTex_4_5_7
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/7 https://github.com/ahhwuhu/LeanANT/pull/107
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_5_7

open NumberField Algebra Ideal FiniteDimensional

/--
Let m = pᵃ , K = ℚ(ζₘ). Show that (1 - ζₘ) ^ ϕ(m) = p(𝓞 K)
-/
theorem algNTex_4_5_7 (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ a} ℚ K] :
    let ζ := IsPrimitiveRoot.toInteger (IsCyclotomicExtension.zeta_spec (p ^ a) ℚ K)
    Ideal.span { (1 - ζ) ^ (Nat.totient (p ^ a)) } = Ideal.span { (p : 𝓞 K) } := by sorry

end AlgNTex_4_5_7
