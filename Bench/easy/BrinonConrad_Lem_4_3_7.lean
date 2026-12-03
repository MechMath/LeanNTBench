/- @problem
id:          NT-0112
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.4.3.7
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Lem_4_3_7.lean
status:      in-review
targets:     lem_4_3_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/121
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_4_3_7


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_3_7

/-- [lem:4.3.7] Let `E ⊆ Frac(R)` be the canonical subfield, `E_s` its separable
closure inside `Frac(R)`, and `K_∞ = K(μ_{p^∞})`. The natural map of Galois groups
`ρ : G_{K_∞} → G_E = Aut(E_s/E)` is continuous, where `G_E` carries the genuine
Krull topology (`krullTopology` on `E_s ≃ₐ[E] E_s`). `ρ` is *pinned*: `ρ g` acts on
`E_s ⊆ Frac(R)` exactly as the extension `act g` of the action of `g` on `R` does.
(The earlier formalization used an arbitrary topological group `G_E` and an arbitrary
homomorphism `ρ`, which is false.) -/
theorem lem_4_3_7
    (R : Type*) [CommRing R] [IsDomain R]
    (FR : Type*) [Field FR] [Algebra R FR] [IsFractionRing R FR]
    -- `G_{K_∞}` acts continuously on the Hausdorff space `R`.
    (GKinf : Type*) [Group GKinf] [TopologicalSpace GKinf] [IsTopologicalGroup GKinf]
    [MulSemiringAction GKinf R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [ContinuousSMul GKinf R]
    (E : Subfield FR) (Es : IntermediateField E FR)
    -- `act` extends the `G_{K_∞}`-action on `R` to `Frac(R)`.
    (act : GKinf → FR ≃+* FR)
    (hact : ∀ (g : GKinf) (x : R), act g (algebraMap R FR x) = algebraMap R FR (g • x))
    -- each `G_{K_∞}`-orbit of an element mapping into `E_s` is finite (algebraicity
    -- input, as in the source proof); orbits of general elements (e.g. `p̃`) may be infinite.
    (hfin : ∀ x : R, algebraMap R FR x ∈ Es → (Set.range fun g : GKinf => g • x).Finite)
    -- `ρ : G_{K_∞} →* Gal(E_s/E)` is pinned by the action `act` on `Frac(R)`.
    (ρ : GKinf →* (Es ≃ₐ[E] Es))
    (hρ : ∀ (g : GKinf) (x : Es), ((ρ g) x : FR) = act g (x : FR)) :
    Continuous ρ := by
  sorry

end BrinonConrad_4_3_7

end PAdicHodge.Section04

end BrinonConrad_Lem_4_3_7
