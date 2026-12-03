import Common.LocalClassField.ConcreteAbstractTower
import Common.LocalClassField.AbstractFieldRepresentation

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology KummerTheory
open CategoryTheory

noncomputable section

variable (K : Type) [Field K]

/-- Descended fixed coefficients are the units of the upper concrete field. -/
def concreteExtensionFixedRepresentationUnitsEquiv
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    (extensionFixedRepresentation (concreteAbsoluteUnits K)
        H J hJH hnormal).V ≃+
      Additive (concreteRelativeFixedField K hJH)ˣ := by
  let e := extensionFixedRepresentationEquiv
    (concreteAbsoluteUnits K) H J hJH hnormal
  let u : Additive (concreteRelativeFixedField K hJH)ˣ ≃+
      ambientFixedAddSubgroup (concreteAbsoluteUnits K) J := by
    change Additive (concreteAbstractFixedField K J)ˣ ≃+ _
    exact concreteAbstractFixedUnits K J
  exact e.trans u.symm

@[simp]
theorem concreteExtensionFixedRepresentationUnitsEquiv_coe
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    (x : (extensionFixedRepresentation (concreteAbsoluteUnits K)
      H J hJH hnormal).V) :
    ((Additive.toMul
      (concreteExtensionFixedRepresentationUnitsEquiv K H J hJH hnormal x) :
        (concreteRelativeFixedField K hJH)ˣ) : SeparableClosure K) =
      ((Additive.toMul x.1 : (SeparableClosure K)ˣ) : SeparableClosure K) := by
  rfl

theorem concreteExtensionFixedRepresentationUnitsEquiv_action
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    (q : H.toSubgroup ⧸ extensionSubgroup H J hJH)
    (x : (extensionFixedRepresentation (concreteAbsoluteUnits K)
      H J hJH hnormal).V) :
    letI := hnormal
    concreteExtensionFixedRepresentationUnitsEquiv K H J hJH hnormal
        ((extensionFixedRepresentation (concreteAbsoluteUnits K)
          H J hJH hnormal).ρ q x) =
      (Rep.ofAlgebraAutOnUnits (concreteAbstractFixedField K H)
        (concreteRelativeFixedField K hJH)).ρ
          (concreteExtensionQuotientEquivGaloisGroup K H J hJH hnormal q)
          (concreteExtensionFixedRepresentationUnitsEquiv
            K H J hJH hnormal x) := by
  let := hnormal
  refine Quotient.inductionOn' q ?_
  intro σ
  apply Additive.ext
  apply Units.ext
  apply Subtype.ext
  have haction := extensionFixedRepresentation_action_coe
    (concreteAbsoluteUnits K) H J hJH hnormal
    (QuotientGroup.mk' (extensionSubgroup H J hJH) σ) x
  rw [concreteExtensionFixedRepresentationUnitsEquiv_coe]
  change
    ((Additive.toMul
      ((extensionFixedRepresentation (concreteAbsoluteUnits K)
        H J hJH hnormal).ρ
          (QuotientGroup.mk' (extensionSubgroup H J hJH) σ) x).1 :
          (SeparableClosure K)ˣ) : SeparableClosure K) = _
  rw [haction]
  change σ.1 (((Additive.toMul
    (concreteExtensionFixedRepresentationUnitsEquiv K H J hJH hnormal x) :
      (concreteRelativeFixedField K hJH)ˣ) : SeparableClosure K)) = _
  exact concreteExtensionQuotientEquivGaloisGroup_mk_apply_val
    K H J hJH hnormal σ
      (Additive.toMul
        (concreteExtensionFixedRepresentationUnitsEquiv K H J hJH hnormal x) :
          (concreteRelativeFixedField K hJH)ˣ)

/-- The descended abstract unit representation is the concrete upper-field
unit representation, reindexed along the quotient/Galois equivalence. -/
def concreteExtensionFixedRepresentationIsoUnitsRes
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := hnormal
    extensionFixedRepresentation (concreteAbsoluteUnits K)
        H J hJH hnormal ≅
      Rep.res
        (concreteExtensionQuotientEquivGaloisGroup K H J hJH hnormal).toMonoidHom
        (Rep.ofAlgebraAutOnUnits (concreteAbstractFixedField K H)
          (concreteRelativeFixedField K hJH)) := by
  letI := hnormal
  let e := concreteExtensionFixedRepresentationUnitsEquiv K H J hJH hnormal
  refine Rep.mkIso (Representation.Equiv.mk e.toIntLinearEquiv ?_)
  intro q
  apply LinearMap.ext
  intro x
  exact concreteExtensionFixedRepresentationUnitsEquiv_action
    K H J hJH hnormal q x

end

end LocalClassFieldTheory
