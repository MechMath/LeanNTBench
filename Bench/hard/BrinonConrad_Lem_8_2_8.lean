/- @problem
id:          NT-0147
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.2.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_8_2_8.lean
status:      in-review
targets:     lem_8_2_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/157
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_8_2_8


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-! ### Isocrystals and the Newton number -/

/-- An **isocrystal** over `K₀ = W(k)[1/p]` (object of `Mod^φ_{K₀}`): a finite-dimensional
`K₀`-vector space `D` with a *bijective* `σ`-semilinear Frobenius `φ`. By Exercise 7.4.10
injectivity already forces bijectivity, but we record the bijectivity hypothesis. -/
structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  /-- the `σ`-semilinear Frobenius -/
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  /-- `φ` is bijective -/
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

/-- [def:8.2.5] A **`(φ, N)`-module** over `K₀`: an isocrystal `D` over `K₀` together with a
`K₀`-*linear* endomorphism `N : D → D` (the monodromy operator) satisfying the literal
commutation `N ∘ φ = p · (φ ∘ N)`, i.e. `N (φ d) = p • φ (N d)` for all `d`. (Here `p` is
the residue characteristic, supplied as a scalar `p : K₀`.) Nilpotence of `N` is *not*
assumed; it is deduced in Lemma 8.2.8. -/
structure PhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0) where
  /-- underlying isocrystal -/
  iso : Isocrystal.{u, _} K0 σ
  /-- the `K₀`-linear monodromy operator -/
  N : iso.carrier →ₗ[K0] iso.carrier
  /-- the commutation `N φ = p φ N` -/
  comm : ∀ d : iso.carrier, N (iso.φ d) = p • iso.φ (N d)

section BrinonConrad_8_2_8

/-- [lem:8.2.8] For any `(φ, N)`-module `D` over `K₀`, the monodromy operator `N_D` is
**nilpotent**; in particular, if `dim D = 1` then `N_D = 0`. The proof goes through the
isoclinic (slope) decomposition `D = ⊕_{α} D(α)` of Lemma 8.1.11 together with the shift
`N(D(α)) ⊆ D(α-1)` of Example 8.2.7; we carry exactly this decomposition data — a finite
slope set `S`, independent spanning φ-pieces `Dα`, and the `N`-shift — and DERIVE the
nilpotence. (Repaired: the previous version carried no decomposition; over an arbitrary
abstract `(φ,N)`-parameterization with e.g. `p`-multiplication trivial, `N = id` satisfies
the commutation and the statement was false.) -/
theorem lem_8_2_8 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (D : PhiNModule K0 σ p)
    -- the isoclinic decomposition of Lemma 8.1.11, with the shift of Example 8.2.7:
    (S : Finset ℚ) (Dα : ℚ → Submodule K0 D.iso.carrier)
    (hspan : (⨆ α ∈ S, Dα α) = ⊤)
    (hindep : iSupIndep Dα)
    (hshift : ∀ α : ℚ, Submodule.map D.N (Dα α) ≤ Dα (α - 1))
    (hsupp : ∀ α : ℚ, α ∉ S → Dα α = ⊥) :
    IsNilpotent D.N ∧ (Module.finrank K0 D.iso.carrier = 1 → D.N = 0) := by
  sorry

end BrinonConrad_8_2_8

end PAdicHodge.Section08

end BrinonConrad_Lem_8_2_8
