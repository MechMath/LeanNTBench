/- @problem
id:          NT-9025
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 5.6.25
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_5_6_25.lean (proof moved to solutions/)
status:      accepted
targets:     algNTex_5_6_25
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/29 https://github.com/ahhwuhu/LeanANT/pull/122
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_5_6_25

open NumberField

/-- Let $L/K$ be a finite extension of algebraic number fields.
We define the relative discriminant of $L/K$, denoted $d\_{L/K}$, as $N\_{L/K}(\mathcal{D}\_{L/K})$.
This is an integral ideal of $\mathcal{O}\_{K}$. -/
noncomputable def relDiscr (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Ideal (𝓞 K) :=
  (differentIdeal (𝓞 K) (𝓞 L)).relNorm (𝓞 K)

/--
If $K \subseteq L \subseteq M$ are algebraic number fields of finite degree over the rationals,
show that $d\_{M/K}=d\_{L/K}^{[M:L]} N\_{L/K}(d\_{M/L})$. -/
theorem algNTex_5_6_25 {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    relDiscr K M = (relDiscr K L) ^ (Module.finrank L M) *
      (relDiscr L M).relNorm (𝓞 K) := sorry
