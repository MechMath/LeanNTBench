import Common.LocalClassField.ConcreteAbstractFixedNorm

set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology

noncomputable section

variable (K : Type) [Field K]

/-- Finiteness of the abstract quotient gives finiteness of the ordinary
absolute Galois quotient by the same closed subgroup. -/
theorem concreteAmbientQuotientFinite
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    (hfinite : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))) :
    Finite (concreteAbsoluteGalois K ⧸ H.toSubgroup) := by
  apply Nat.finite_of_card_ne_zero
  change H.toSubgroup.index ≠ 0
  rw [← Subgroup.relIndex_top_right]
  change (extensionSubgroup (baseField (concreteAbsoluteGalois K)) H
    (le_baseField H)).index ≠ 0
  exact @Subgroup.index_ne_zero_of_finite
    (baseField (concreteAbsoluteGalois K)).toSubgroup _
    (extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))
    hfinite

/-- A finite abstract field is a finite concrete fixed-field extension. -/
theorem concreteAbstractFixedField_finiteDimensional
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    (hfinite : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))) :
    FiniteDimensional K (concreteAbstractFixedField K H) := by
  let : Finite (concreteAbsoluteGalois K ⧸ H.toSubgroup) :=
    concreteAmbientQuotientFinite K H hfinite
  let : Subgroup.FiniteIndex H.toSubgroup :=
    H.toSubgroup.finiteIndex_of_finite_quotient
  apply (InfiniteGalois.isOpen_iff_finite
    (K := SeparableClosure K) (concreteAbstractFixedField K H)).1
  change IsOpen (IntermediateField.fixedField H.toSubgroup).fixingSubgroup.carrier
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H.toSubgroup H.isClosed'

/-- Automorphisms over a concrete fixed field are the original subgroup. -/
def concreteSubgroupEquivGaloisGroup
    (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    H.toSubgroup ≃* Gal(SeparableClosure K / concreteAbstractFixedField K H) :=
  (MulEquiv.subgroupCongr
    (InfiniteGalois.fixingSubgroup_fixedField H).symm).trans
      (IntermediateField.fixingSubgroupEquiv (concreteAbstractFixedField K H))

end

end LocalClassFieldTheory
