/- @problem
id:          NT-0208
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_3.lean
status:      in-review
targets:     ex_1_3_iso, ex_1_3_mult
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/218
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_3


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- `E(K)` for `E = W` an elliptic curve over `ℚ` and `K` a field extension of `ℚ`:
the group of `K`-rational points of the base change `W.baseChange K`. -/
abbrev MW (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] : Type _ :=
  W⟮K⟯

/-- The multiplicity `m_σ(ρ)` of an irreducible representation `σ` of a group `G`
inside a `G`-representation `ρ`: the `ℂ`-dimension of the space
`Hom_G(V_σ, W_ρ)` of intertwining (equivariant) `ℂ`-linear maps, here Mathlib's
`Representation.IntertwiningMap σ ρ`.  For `G` finite and `ρ` semisimple — as is
the Mordell–Weil representation `E(K) ⊗ ℂ` of `G = Gal(K/ℚ)`, by Maschke's
theorem — Schur's lemma identifies `dim_ℂ Hom_G(V_σ, W_ρ)` with the multiplicity
`m_χ(E)` of the isotypic decomposition (1.15):
`E(K) ⊗ ℂ ≅ ⊕_χ V_χ^{m_χ(E)}`.  This is a genuine definition, not a
placeholder. -/
noncomputable def multiplicityIn {G V W : Type} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G V)
    (ρ : Representation ℂ G W) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap σ ρ)

section Greenberg_1_3

/-- **Exercise 1.3 (part 1).** Let `K/ℚ` be a finite Galois extension, `H ≤ G =
Gal(K/ℚ)`, `L = K^H`.  The inclusion `E(L) ⊆ E(K)` induces a `ℂ`-linear map
`E(L) ⊗_ℤ ℂ → (E(K) ⊗_ℤ ℂ)^H`.  Prove this map is an isomorphism.

`E(L) ⊗ ℂ` is `TensorProduct ℤ (W⟮L⟯) ℂ`; the `H`-invariants of `E(K) ⊗ ℂ` are
the fixed points `(ρ).invariants` of the induced `ℂ`-linear `H`-action `ρ` on
`E(K) ⊗ ℂ`.  We assert the existence of a `ℂ`-linear isomorphism between
`E(L) ⊗ ℂ` and that fixed submodule.

NOTE: the genuine Galois action of `H ≤ Gal(K/ℚ)` on `E(K)` is supplied as
explicit data (`[DistribMulAction H (MW W K)]` with `hact` pinning `h • a` to the
push-forward of the point through the field automorphism `h`, via
`WeierstrassCurve.Affine.Point.map`), since `Mathlib` does not assemble it for us.
The representation `ρ` is the `ℂ`-linear extension of this action, pinned by
`hρ : ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)`.  These two explicit hypotheses determine the
action completely (pure tensors `1 ⊗ₜ a` generate `E(K) ⊗ ℂ` as a `ℂ`-module);
the content is that `E(L) ⊗ ℂ ≅ (E(K) ⊗ ℂ)^H`. -/
theorem ex_1_3_iso (W : WeierstrassCurve ℚ) [W.IsElliptic] (K : Type) [Field K]
    [Algebra ℚ K] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) (L : IntermediateField ℚ K)
    (hL : L = IntermediateField.fixedField H)
    [DistribMulAction H (MW W K)]
    (hact : ∀ (h : H) (a : MW W K),
      (h • a : MW W K) = WeierstrassCurve.Affine.Point.map ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a)
    (ρ : Representation ℂ H (TensorProduct ℤ ℂ (MW W K)))
    (hρ : ∀ (h : H) (a : MW W K), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)) :
    Nonempty (TensorProduct ℤ ℂ (W⟮L⟯) ≃ₗ[ℂ] (ρ.invariants)) := by
  sorry

/-- **Exercise 1.3 (part 2).** If moreover `H ◁ G` and `σ : G → GL_d(ℂ)` is an
irreducible representation with `H ⊆ ker σ`, regarded as an irreducible
representation `σ'` of `G/H = Gal(L/ℚ)`, then the multiplicity of `σ'` in
`E(L) ⊗ ℂ` equals the multiplicity of `σ` in `E(K) ⊗ ℂ`; i.e.
`m_{σ'}(E over L) = m_σ(E over K)`.

Here `L = K^H` is the fixed field of the normal subgroup `H ≤ G = Gal(K/ℚ)`, and
`σ'` is `σ` *inflated* through `G ↠ G/H ≅ Gal(L/ℚ)`: the hypothesis `hinfl`
states `σ g = σ' (restrictNormalHom L g)` for all `g ∈ G`, where
`AlgEquiv.restrictNormalHom L : Gal(K/ℚ) →* Gal(L/ℚ)` realises the composite
`G ↠ G/H ≅ Gal(L/ℚ)`.  This pins `σ'` to `σ`.

The Mordell–Weil representations are supplied as explicit data, exactly as in
part 1: `ρK` is the `Gal(K/ℚ)`-representation on `E(K) ⊗ ℂ` and `ρL` the
`Gal(L/ℚ)`-representation on `E(L) ⊗ ℂ`, each pinned on the generating pure
tensors (`hρK`, `hρL`) to the genuine Galois action on points via
`WeierstrassCurve.Affine.Point.map`.  The multiplicity is the genuine
`multiplicityIn` (`dim_ℂ` of the intertwiner space, which by Schur's lemma is
the isotypic multiplicity of (1.15) since `σ`, `σ'` are irreducible), so the
conclusion `multiplicityIn σ' ρL = multiplicityIn σ ρK` is a faithful rendering
of `m_{σ'}(E/L) = m_σ(E/K)`. -/
theorem ex_1_3_mult (W : WeierstrassCurve ℚ) [W.IsElliptic] (K : Type) [Field K]
    [Algebra ℚ K] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal]
    [IsGalois ℚ ↥(IntermediateField.fixedField H)]
    [NumberField ↥(IntermediateField.fixedField H)]
    (σ : Representation ℂ (K ≃ₐ[ℚ] K) V)
    (hirr : σ.IsIrreducible)
    (hker : H ≤ σ.ker)
    (σ' : Representation ℂ (↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
        ↥(IntermediateField.fixedField H)) V)
    (hinfl : ∀ g : K ≃ₐ[ℚ] K,
      σ g = σ' (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g))
    -- the Galois representation of `Gal(K/ℚ)` on `E(K) ⊗ ℂ`, pinned on pure tensors:
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (TensorProduct ℤ ℂ (MW W K)))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : MW W K),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a))
    -- the Galois representation of `Gal(L/ℚ)` on `E(L) ⊗ ℂ`, `L = K^H`:
    (ρL : Representation ℂ
        (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H))
        (TensorProduct ℤ ℂ (MW W ↥(IntermediateField.fixedField H))))
    (hρL : ∀ (τ : ↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
          ↥(IntermediateField.fixedField H))
        (a : MW W ↥(IntermediateField.fixedField H)),
      ρL τ (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map
        (τ : ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a)) :
    multiplicityIn σ' ρL = multiplicityIn σ ρK := by
  sorry

end Greenberg_1_3

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_3
