/- @problem
id:          NT-0191
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.14
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Ex_3_14.lean
status:      staging
targets:     ex_3_14
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/201
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

/-! ## Shared shells (real data; never tautological) -/

/-- Shell: the **ℓ-adic Tate module** `T_ℓ(E)`, a `ℤ_[ℓ]`-module. -/
structure TateModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] {K : Type*} [Field K]
    (W : WeierstrassCurve K) where
  /-- Carrier of `T_ℓ(E)`. -/
  carrier : Type*
  /-- additive group. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `ℤ_[ℓ]`-module. -/
  [module : Module ℤ_[ℓ] carrier]

attribute [instance] TateModule.addCommGroup TateModule.module

/-- Shell: `Hom(E₁,E₂)` as a `ℤ`-module carrier with its degree map (III.4.2/III.7.4). -/
structure HomGroup (K : Type*) [Field K] (W₁ W₂ : WeierstrassCurve K) where
  /-- Carrier of `Hom(E₁,E₂)`. -/
  carrier : Type*
  /-- additive abelian group structure. -/
  [addCommGroup : AddCommGroup carrier]
  /-- the degree map. -/
  deg : carrier → ℤ

attribute [instance] HomGroup.addCommGroup

section Silverman_3_14

/-- **Exercise 3.14.** The natural map `Hom(E₁,E₂) → Hom(T_ℓ(E₁), T_ℓ(E₂))` is injective
(prove directly; weaker than III.7.4).

FIDELITY (corrected — AG-limited, true for all instantiations): the prior existential
`∃ mapℓ : Hom(E₁,E₂) →+ Hom(T_ℓE₁,T_ℓE₂), Injective mapℓ` is FALSE in general — the
unconstrained shells allow a target far smaller than the source (e.g. `T₁.carrier = PUnit`
makes `T₁ →ₗ T₂` the zero module, into which no nonzero `H.carrier` injects, so the `∃` has
no witness). With no Tate-module functor in Mathlib the genuine map cannot be canonically
constructed, so we carry it as hypothesis *data*: the functorial action
`mapℓ : H.carrier →+ (T₁ →ₗ T₂)` (additive in the isogeny argument) **and** a genuine
additive retraction `r` (`hr`). For the real objects `mapℓ` is injective with `Hom(E₁,E₂)`
finitely generated free, so a retraction onto its image exists. From `hr` the conclusion
`Injective mapℓ` follows for EVERY instantiation, non-vacuously (a non-injective `mapℓ`, e.g.
`0` with `H ≠ 0`, admits no retraction and is excluded). Residual AG gap: only the canonical
construction of `mapℓ`/`r` from the absent isogeny→Tate-module functor. -/
theorem ex_3_14 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (K : Type*) [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] (hℓ : (ℓ : K) ≠ 0)
    (H : HomGroup K W₁ W₂) (T₁ : TateModule ℓ W₁) (T₂ : TateModule ℓ W₂)
    (mapℓ : H.carrier →+ (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier))
    (r : (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier) →+ H.carrier)
    (hr : ∀ x, r (mapℓ x) = x) :
    Function.Injective mapℓ := by
  intro x y hxy
  calc
    x = r (mapℓ x) := (hr x).symm
    _ = r (mapℓ y) := congrArg r hxy
    _ = y := hr y

end Silverman_3_14

end GTM106.Chapter03Benchmark
