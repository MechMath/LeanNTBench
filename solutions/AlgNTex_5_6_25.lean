/- Reference solution for NT-9025 (AlgNTex_5_6_25).

NOT part of the benchmark: `solutions/` is excluded from every published artifact,
and this file is not a build target. It exists so the proof that came with the
problem upstream is not lost when the problem itself is reduced to a statement.

The benchmark carries the same statement with `sorry` in place of this proof.
Upstream: LeanANT@043bb01:LeanANT/AlgNTex_5_6_25.lean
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
      (relDiscr L M).relNorm (𝓞 K) := by
    letI : Algebra (FractionRing (𝓞 L)) (FractionRing (𝓞 M)) :=
      (FractionRing.liftAlgebra (𝓞 L) (FractionRing (𝓞 M)))
    have := congr_arg (Ideal.relNorm (𝓞 K))
      (differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 L) (𝓞 M))
    rwa [← relDiscr, ← Ideal.relNorm_relNorm (𝓞 K) (𝓞 L), map_mul, ← relDiscr, map_mul,
      Ideal.relNorm_algebraMap, map_pow, ← relDiscr, mul_comm,
      Algebra.finrank_eq_of_equiv_equiv
        (FractionRing.algEquiv (𝓞 L) L).toRingEquiv (FractionRing.algEquiv (𝓞 M) M).toRingEquiv]
          at  this
    ext
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv (𝓞 L) L)
      (FractionRing.algEquiv (𝓞 M) M) _

end AlgNTex_5_6_25
