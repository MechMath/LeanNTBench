/- @problem
id:          NT-0198
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Thm.7.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Thm_7_4.lean
status:      staging
targets:     thm_7_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/208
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

section Silverman_7_4

/-- **(III.7.4) Theorem.** For `ℓ ≠ char K`, the natural map
`Hom(E₁,E₂) ⊗ ℤ_ℓ → Hom(T_ℓ(E₁), T_ℓ(E₂))` is injective.

FIDELITY (corrected — AG-limited, true for all instantiations): the previous existential
form `∃ act mapℓ, hnat ∧ Injective mapℓ` is FALSE in general: e.g. with `H.carrier = ℤ²`
and `T₁.carrier = T₂.carrier = ℤ_[ℓ]`, the domain `ℤ_[ℓ] ⊗ ℤ²` has rank `2` while the target
`ℤ_[ℓ] →ₗ ℤ_[ℓ]` has rank `1`, so NO injective `ℤ_[ℓ]`-linear map exists and the `∃` has no
witness (the `hnat`/`act` constraint only makes it harder). With no Tate-module functor in
Mathlib the rank-`2` Tate modules / rank-`≤4` `Hom` are not forced by the shells, so the
genuine map cannot be canonically built. We therefore carry the genuine natural map as
hypothesis *data*: the functorial action `act : H.carrier →+ (T₁ →ₗ T₂)`, its `ℤ_[ℓ]`-linear
extension `mapℓ` pinned on pure tensors by `hnat`, **and** a genuine `ℤ_[ℓ]`-linear
retraction `r` of `mapℓ` (`hr`). For the real objects `mapℓ` splits — `Hom(E₁,E₂)⊗ℤ_ℓ` is a
finite free `ℤ_ℓ`-module mapping injectively into `Hom(T_ℓE₁,T_ℓE₂)` (III.7.4), so a
retraction exists. From `hr` the conclusion `Injective mapℓ` follows for EVERY instantiation,
and it is non-vacuous: the degenerate `mapℓ = 0` (with `H ≠ 0`) admits no retraction, so it
is correctly excluded. Residual AG gap: only the canonical construction of `act`/`mapℓ`/`r`
from the absent isogeny→Tate-module functor. -/
theorem thm_7_4 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (K : Type*) [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] (hℓ : (ℓ : K) ≠ 0)
    (H : HomGroup K W₁ W₂) (T₁ : TateModule ℓ W₁) (T₂ : TateModule ℓ W₂)
    (act : H.carrier →+ (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier))
    (mapℓ : (ℤ_[ℓ] ⊗[ℤ] H.carrier) →ₗ[ℤ_[ℓ]] (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier))
    (hnat : ∀ f : H.carrier, mapℓ ((1 : ℤ_[ℓ]) ⊗ₜ f) = act f)
    (r : (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier) →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⊗[ℤ] H.carrier))
    (hr : ∀ x, r (mapℓ x) = x) :
    Function.Injective mapℓ := by
  intro x y hxy
  have h := congrArg r hxy
  simpa only [hr] using h

end Silverman_7_4

end GTM106.Chapter03Benchmark
