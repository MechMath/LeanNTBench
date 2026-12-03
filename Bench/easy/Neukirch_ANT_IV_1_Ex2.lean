/- @problem
id:          NT-0273
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/283
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_1_Ex2


namespace Sec1

namespace IV_1_ex2

variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
variable {ι : Type*} (Ki : ι → IntermediateField k Ω)

/-- Each `Kᵢ` sits inside the composite `K = ⨆ j, Kⱼ`, via the inclusion
`Kᵢ ≤ ⨆ j, Kⱼ`; this is the algebra structure along which automorphisms of `K|k`
are restricted to `Kᵢ|k`. -/
noncomputable scoped instance (i : ι) : Algebra ↥(Ki i) ↥(⨆ j, Ki j) :=
  (IntermediateField.inclusion (le_iSup Ki i)).toAlgebra

scoped instance (i : ι) : IsScalarTower k ↥(Ki i) ↥(⨆ j, Ki j) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `Kᵢ' = ` the composite of the extensions `Kⱼ|k` with `j ≠ i`. -/
def compositeAway (i : ι) : IntermediateField k Ω :=
  ⨆ (j : ι) (_ : j ≠ i), Ki j

variable [∀ i, IsGalois k ↥(Ki i)]

/-- The canonical map `G(K|k) → ∏ᵢ G(Kᵢ|k)`, `σ ↦ (σ|_{Kᵢ})ᵢ` (each component well
defined because `Kᵢ|k` is normal), as a group homomorphism. Its target carries the
product topology, each factor having its Krull topology. -/
noncomputable def restrictionHom :
    (↥(⨆ i, Ki i) ≃ₐ[k] ↥(⨆ i, Ki i)) →* (∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) :=
  Pi.monoidHom fun i =>
    AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥(⨆ j, Ki j)) ↥(Ki i)

/-- **Neukirch IV.§1, Exercise 2** (p. 264).

"Given a family of Galois extensions `Kᵢ|k` in `Ω|k`, let `K|k` be the composite
of all `Kᵢ|k`, and `Kᵢ'|k` the composite of the extensions `Kⱼ|k` such that
`j ≠ i`. If `Kᵢ ∩ Kᵢ' = k` for all `i`, then one has a topological isomorphism
`G(K|k) ≅ ∏ᵢ G(Kᵢ|k)`."

The composite `K` is `⨆ i, Ki i`, `Kᵢ ∩ Kᵢ' = k` is `Ki i ⊓ compositeAway k Ω Ki i = ⊥`,
and the topological isomorphism is realized by the canonical restriction map
`restrictionHom` (a `MonoidHom` by construction) being bijective and a
homeomorphism onto the product of the groups `G(Kᵢ|k)` with the product topology. -/
theorem statement (h : ∀ i, Ki i ⊓ compositeAway k Ω Ki i = ⊥) :
    Function.Bijective (restrictionHom k Ω Ki) ∧
      IsHomeomorph (restrictionHom k Ω Ki) := by
  sorry

end IV_1_ex2

end Sec1

end Neukirch_ANT_IV_1_Ex2
