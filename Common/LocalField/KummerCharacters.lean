import Mathlib

/-! The two concrete degree-one cohomology objects in local Kummer duality. -/

namespace LeanNTBench.LocalField

open scoped Classical

/-- Continuous characters on the actual Galois group over a chosen common
algebraic closure, representing `H¹(K, ℤ/nℤ)` for the trivial action. -/
abbrev H1CyclicCharactersOver (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] (n : ℕ) :=
  (Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod n)

/-- The same character group with Mathlib's chosen separable closure. -/
abbrev H1CyclicCharacters (K : Type*) [Field K] (n : ℕ) :=
  H1CyclicCharactersOver K (SeparableClosure K) n

/-- Inclusion of absolute Galois groups over a common closure, obtained by
forgetting which intermediate field is fixed. -/
def galInclusion (K L Ω : Type*) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] :
    (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

theorem galInclusion_continuous
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] :
    Continuous (galInclusion K L Ω) := by
  let f := galInclusion K L Ω
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, map_one]
  apply Filter.tendsto_def.mpr
  intro s hs
  obtain ⟨E, hE, hEs⟩ :=
    (krullTopology_mem_nhds_one_iff K Ω s).mp hs
  let E' : IntermediateField L Ω := IntermediateField.adjoin L (E : Set Ω)
  haveI : FiniteDimensional K E := hE
  have hEadjoin : IntermediateField.adjoin K (E : Set Ω) = E :=
    IntermediateField.adjoin_self K E
  have hfinite : FiniteDimensional L E' := by
    have htotal : FiniteDimensional K E' := by
      change FiniteDimensional K (E'.restrictScalars K)
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      rw [hEadjoin]
      infer_instance
    exact FiniteDimensional.right K L E'
  exact (krullTopology_mem_nhds_one_iff L Ω (f ⁻¹' s)).mpr
    ⟨E', hfinite, by
      intro σ hσ
      apply hEs
      change f σ ∈ E.fixingSubgroup
      apply (IntermediateField.mem_fixingSubgroup_iff E (f σ)).mpr
      intro x hx
      exact (IntermediateField.mem_fixingSubgroup_iff E' σ).mp hσ x
        (IntermediateField.subset_adjoin L (E : Set Ω) hx)⟩

/-- Restriction of a continuous cyclic character to a finite intermediate
extension in the same algebraic closure. -/
def cyclicCharacterRestriction
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n) :
    H1CyclicCharactersOver L Ω n :=
  { toMonoidHom := χ.toMonoidHom.comp (galInclusion K L Ω)
    continuous_toFun := χ.continuous.comp (galInclusion_continuous K Ω L) }

/-- The subgroup `(Kˣ)^n` of all `n`-th powers. -/
def nthPowers (K : Type*) [Field K] (n : ℕ) : Subgroup Kˣ :=
  (powMonoidHom n : Kˣ →* Kˣ).range

/-- The actual Kummer quotient `Kˣ/(Kˣ)^n`, canonically isomorphic to
`H¹(K, μ_n)` by the Kummer exact sequence. -/
abbrev H1Kummer (K : Type*) [Field K] (n : ℕ) :=
  Kˣ ⧸ nthPowers K n

/-- The field norm on nonzero elements. -/
noncomputable def unitsNorm (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    Lˣ →* Kˣ :=
  Units.map (Algebra.norm K (S := L))

/-- Corestriction on Kummer cohomology, identified with the field norm
`Lˣ/(Lˣ)^n → Kˣ/(Kˣ)^n`. -/
noncomputable def kummerNorm (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    (n : ℕ) : H1Kummer L n →* H1Kummer K n := by
  let f := unitsNorm K L
  exact QuotientGroup.map (nthPowers L n) (nthPowers K n) f (by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨f y, by simp [f]⟩)

end LeanNTBench.LocalField
