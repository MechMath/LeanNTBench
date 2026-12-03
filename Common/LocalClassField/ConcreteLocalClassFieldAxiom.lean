import Common.LocalClassField.ConcreteFiniteTowerCohomology
import Common.LocalClassField.AbstractClassFieldAxiom

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology CategoryTheory LeanNTBench.LocalClassField

noncomputable section

/-- The actual units in a separable closure satisfy the finite cyclic
class-field axiom for every finite abstract fixed-field tower. -/
theorem concreteAbsoluteUnits_satisfiesClassFieldAxiom
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    SatisfiesClassFieldAxiom (concreteAbsoluteUnits k) := by
  intro K E
  let H := K.field
  let J := E.field
  let hJH := E.below
  let hnormal := E.normal
  let hfinite := E.finite
  let Q := H.toSubgroup ⧸ extensionSubgroup H J hJH
  let : (extensionSubgroup H J hJH).Normal := hnormal
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  let F := concreteAbstractFixedField k H
  let L := concreteRelativeFixedField k hJH
  let : FiniteDimensional k F :=
    concreteAbstractFixedField_finiteDimensional k H K.finite
  let : FiniteDimensional F L :=
    concreteRelativeFixedField_finiteDimensional k H J hJH hfinite
  let : IsGalois F L :=
    concreteRelativeFixedField_isGalois k H J hJH hnormal
  let eQ : Q ≃* Gal(L / F) :=
    concreteExtensionQuotientEquivGaloisGroup k H J hJH hnormal
  let g' : Gal(L / F) := eQ E.generator
  have hg' : ∀ σ : Gal(L / F), σ ∈ Subgroup.zpowers g' :=
    map_cyclicGenerator eQ E.generator E.generates
  let : IsCyclic Q := CyclicCohomology.isCyclic_of_generator E.generator E.generates
  let : CommGroup Q := IsCyclic.commGroup
  let : IsCyclic (Gal(L / F)) :=
    CyclicCohomology.isCyclic_of_generator g' hg'
  let : CommGroup (Gal(L / F)) := IsCyclic.commGroup
  let U := Rep.ofAlgebraAutOnUnits F L
  let M := E.fixedRepresentation (concreteAbsoluteUnits k)
  let eM : M ≅ Rep.res eQ.toMonoidHom U :=
    concreteExtensionFixedRepresentationIsoUnitsRes k H J hJH hnormal
  let eH0 :
      (generalNormHomCompSub M E.generator).homology ≅
        (generalNormHomCompSub U g').homology :=
    (generalNormHomCompSubHomologyIsoOfRepIso eM E.generator) ≪≫
      generalNormHomCompSubHomologyResEquivIso eQ U E.generator
  let eHm1 :
      (generalSubCompNormHom M E.generator).homology ≅
        (generalSubCompNormHom U g').homology :=
    (generalSubCompNormHomHomologyIsoOfRepIso eM E.generator) ≪≫
      generalSubCompNormHomHomologyResEquivIso eQ U E.generator
  have hUnits := concreteFiniteTowerUnitsCohomology k F L g' hg'
  let : Finite (generalNormHomCompSub U g').homology := hUnits.finiteHZero
  let : Finite (generalSubCompNormHom U g').homology := hUnits.finiteHMinusOne
  let : Finite (generalNormHomCompSub M E.generator).homology :=
    Finite.of_equiv _ eH0.symm.toLinearEquiv.toEquiv
  let : Finite (generalSubCompNormHom M E.generator).homology :=
    Finite.of_equiv _ eHm1.symm.toLinearEquiv.toEquiv
  refine
    { finiteTateHZero := inferInstance
      finiteTateHMinusOne := inferInstance
      tateHZero_card := ?_
      tateHMinusOne_card := ?_ }
  · change Nat.card (generalNormHomCompSub M E.generator).homology =
        (E.toFiniteAbstractExtension.degree : ℕ)
    calc
      Nat.card (generalNormHomCompSub M E.generator).homology =
          Nat.card (generalNormHomCompSub U g').homology :=
        Nat.card_congr eH0.toLinearEquiv.toEquiv
      _ = Module.finrank F L := hUnits.cardHZero
      _ = (E.toFiniteAbstractExtension.degree : ℕ) :=
        (concreteFiniteAbstractExtension_degree_eq_finrank
          k H J hJH hnormal hfinite).symm
  · change Nat.card (generalSubCompNormHom M E.generator).homology = 1
    calc
      Nat.card (generalSubCompNormHom M E.generator).homology =
          Nat.card (generalSubCompNormHom U g').homology :=
        Nat.card_congr eHm1.toLinearEquiv.toEquiv
      _ = 1 := hUnits.cardHMinusOne

end

end LocalClassFieldTheory
