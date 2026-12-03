/- @problem
id:          NT-0272
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/282
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_1_Ex1


namespace Sec1

namespace IV_1_ex1

variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
variable (L K : IntermediateField k Ω)

/-- The composite `LK = L ⊔ K` (inside `Ω`) is an algebra over `K`,
via the inclusion `K ≤ L ⊔ K`. This realizes the extension `LK|K`, so that
`↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)` is the Galois group `G(LK|K)` with its Krull topology. -/
noncomputable scoped instance : Algebra ↥K ↥(L ⊔ K) :=
  (IntermediateField.inclusion (le_sup_right : K ≤ L ⊔ K)).toAlgebra

scoped instance : IsScalarTower k ↥K ↥(L ⊔ K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The composite `LK = L ⊔ K` is an algebra over `L`, via the inclusion `L ≤ L ⊔ K`
(used to restrict automorphisms of `LK` to the normal subextension `L|k`). -/
noncomputable scoped instance : Algebra ↥L ↥(L ⊔ K) :=
  (IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ K)).toAlgebra

scoped instance : IsScalarTower k ↥L ↥(L ⊔ K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Forgetting scalars: a `K`-automorphism of `LK = L ⊔ K` is in particular a
`k`-automorphism (`K|k` being an extension), as a homomorphism of groups. -/
noncomputable def restrictScalarsHom :
    (↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)) →* (↥(L ⊔ K) ≃ₐ[k] ↥(L ⊔ K)) where
  toFun σ := AlgEquiv.restrictScalars k σ
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsGalois k ↥L]

/-- The canonical restriction map `G(LK|K) → G(L|k)`, `σ ↦ σ|_L` (well defined
because `L|k` is normal, via `AlgEquiv.restrictNormalHom`), as a group homomorphism. -/
noncomputable def restrictionHom :
    (↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)) →* (↥L ≃ₐ[k] ↥L) :=
  (AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥(L ⊔ K)) ↥L).comp
    (restrictScalarsHom k Ω L K)

/-- **Neukirch IV.§1, Exercise 1** (p. 264).

"Let `L|k` be a Galois extension and `K|k` an arbitrary extension, both contained
in a common extension `Ω|k`. If `L ∩ K = k`, then the mapping
`G(LK|K) → G(L|k)`, `σ ↦ σ|_L`,
is a topological isomorphism, that is, an isomorphism of groups and a
homeomorphism of topological spaces."

Here `L ∩ K = k` is `L ⊓ K = ⊥` (the bottom intermediate field of `Ω|k` is `k`),
the map is the canonical `restrictionHom` above (a `MonoidHom` by construction),
and both automorphism groups carry the Krull topology. -/
theorem statement (h : L ⊓ K = ⊥) :
    Function.Bijective (restrictionHom k Ω L K) ∧
      IsHomeomorph (restrictionHom k Ω L K) := by
  sorry

end IV_1_ex1

end Sec1

end Neukirch_ANT_IV_1_Ex1
