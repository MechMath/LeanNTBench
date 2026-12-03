import Common.PAdicHodge.DeRhamGeneratorFiltration
import Common.PAdicHodge.FinitePadicGeneratorAction
import Common.PAdicHodge.PeriodComparison

/-! The de Rham invariant and comparison objects for an actual finite p-adic
base field (a special case, not the full scope of NT-0133). No period ring, filtration, or Galois action is a free parameter. -/
namespace LeanNTBench.PAdicHodge.Fontaine
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

/-- The actual localized Galois action as K-algebra automorphisms. -/
def generatorDeRhamGaloisAlgHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
      (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p ≃ₐ[K]
        ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p) where
  toFun σ :=
    { PAdicHodge.fontaineGeneratorDeRhamGaloisHom p K σ with
      commutes' := by
        intro x
        exact galois_finitePadicGeneratorScalar p K σ x }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x)
      (PAdicHodge.fontaineGeneratorDeRhamGaloisHom p K).map_one
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x)
      ((PAdicHodge.fontaineGeneratorDeRhamGaloisHom p K).map_mul σ τ)

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
variable (ρ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (V ≃ₗ[ℚ_[p]] V))

/-- Actual de Rham invariant subspace. -/
abbrev concreteDeRhamInvariants :=
  PeriodComparison.invariants (generatorDeRhamGaloisAlgHom p K) ρ

/-- Actual de Rham comparison map, without a comparison theorem as input. -/
abbrev concreteDeRhamComparison :=
  PeriodComparison.comparison (generatorDeRhamGaloisAlgHom p K) ρ

/-- Admissibility for the actual de Rham period ring. -/
abbrev IsConcreteDeRham :=
  PeriodComparison.IsAdmissible (generatorDeRhamGaloisAlgHom p K) ρ

/-- Target filtration from the actual theta-generator filtration. -/
abbrev concreteDeRhamAmbientFiltration :=
  PeriodComparison.ambientFiltration (F := ℚ_[p]) (V := V) (generatorFiltrationK p K)

/-- Source convolution filtration with the induced invariant filtration. -/
abbrev concreteDeRhamSourceFiltration :=
  PeriodComparison.sourceFiltration (generatorDeRhamGaloisAlgHom p K) ρ
    (generatorFiltrationK p K)

end
end LeanNTBench.PAdicHodge.Fontaine
