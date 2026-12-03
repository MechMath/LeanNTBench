import Common.LocalClassField.ConcreteFiniteArtin
import Common.LocalClassField.ConcreteLocalHenselianValuation
import Common.LocalClassField.ConcreteLocalClassFieldAxiom

set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation

noncomputable section

/-- Finite local reciprocity on an actual abelian Galois extension. The map
is built from the residue degree, normalized valuation, and local
class-field axiom of the field's separable-closure units. -/
def concreteLocalAbelianArtinHom
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsMulCommutative (L ≃ₐ[K] L)]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (i : L →ₐ[K] SeparableClosure K) :
    Kˣ →* (L ≃ₐ[K] L) :=
  concreteAbelianArtinHom K L i
    (localResidueDatum K)
    (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)

/-- Local Artin reciprocity on an abelian extension does not depend on the
embedding used to realize that extension in the separable closure. -/
theorem concreteLocalAbelianArtinHom_embedding_independent
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsMulCommutative (L ≃ₐ[K] L)]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (i j : L →ₐ[K] SeparableClosure K) :
    concreteLocalAbelianArtinHom K L i =
      concreteLocalAbelianArtinHom K L j :=
  concreteAbelianArtinHom_embedding_independent K L i j
    (localResidueDatum K)
    (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)

end

end LocalClassFieldTheory
