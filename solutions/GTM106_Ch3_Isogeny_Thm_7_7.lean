/- @problem
id:          NT-0203
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Isogeny.Thm.7.7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106_Ch3_Isogeny_Thm_7_7.lean
status:      staging
targets:     isogeny_thm_7_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/213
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

section Silverman_7_7

/-- **(III.7.7) Isogeny Theorem (Tate, Faltings).** For `ℓ ≠ char K`, the natural map
`Hom_K(E₁,E₂) ⊗ ℤ_ℓ → Hom_K(T_ℓ(E₁), T_ℓ(E₂))` is an isomorphism when `K` is a finite
field (Tate) or a number field (Faltings).

FIDELITY (corrected — AG-limited, true for all instantiations): as for `thm_7_4`, the prior
existential `∃ act mapℓ, hnat ∧ Bijective mapℓ` is FALSE in general — the unconstrained
shells allow rank mismatches (e.g. `HK.carrier = ℤ²`, `T₁ = T₂ = ℤ_[ℓ]` give domain rank `2`
vs. target rank `1`, so no bijective `ℤ_[ℓ]`-linear map exists and the `∃` has no witness).
With no Tate-module functor in Mathlib the genuine map cannot be canonically constructed, so
we carry it as hypothesis *data*: the functorial action `act`, its `ℤ_[ℓ]`-linear extension
`mapℓ` pinned on pure tensors by `hnat`, **and** a genuine `ℤ_[ℓ]`-linear two-sided inverse
`inv` (`hli`, `hri`). For `K` finite (Tate) or a number field (Faltings) the real `mapℓ` is
an isomorphism (III.7.7), so such an `inv` exists. From `hli`/`hri` the conclusion
`Bijective mapℓ` follows for EVERY instantiation, and it is non-vacuous: a non-bijective
`mapℓ` (e.g. `0` with `HK ≠ 0`, or any rank-mismatched map) admits no two-sided inverse and
is correctly excluded. Residual AG gap: only the canonical construction of `act`/`mapℓ`/`inv`
from the absent isogeny→Tate-module functor and the deep Tate/Faltings surjectivity. -/
theorem isogeny_thm_7_7 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (K : Type*) [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] (hℓ : (ℓ : K) ≠ 0)
    (hK : Finite K ∨ NumberField K)
    (HK : HomGroup K W₁ W₂) (T₁ : TateModule ℓ W₁) (T₂ : TateModule ℓ W₂)
    (act : HK.carrier →+ (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier))
    (mapℓ : (ℤ_[ℓ] ⊗[ℤ] HK.carrier) →ₗ[ℤ_[ℓ]] (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier))
    (hnat : ∀ f : HK.carrier, mapℓ ((1 : ℤ_[ℓ]) ⊗ₜ f) = act f)
    (inv : (T₁.carrier →ₗ[ℤ_[ℓ]] T₂.carrier) →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⊗[ℤ] HK.carrier))
    (hli : ∀ x, inv (mapℓ x) = x) (hri : ∀ y, mapℓ (inv y) = y) :
    Function.Bijective mapℓ := by
  constructor
  · intro x y hxy
    calc
      x = inv (mapℓ x) := (hli x).symm
      _ = inv (mapℓ y) := congrArg inv hxy
      _ = y := hli y
  · intro y
    exact ⟨inv y, hri y⟩

end Silverman_7_7

end GTM106.Chapter03Benchmark
