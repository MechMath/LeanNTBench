import Common.EllipticCurve.RegularCurveMap
import Common.EllipticCurve.FunctionFieldPullback

/-! A generic function-field degree attached to the local formulas of a regular curve map. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarCurveMorphismDegree : DecidableEq Kbar := Classical.decEq Kbar

/-- A nonempty affine chart of a regular map, together with the actual finite
extension induced by its rational coordinate functions. Chart agreement ties
the function-field degree to the given point map. No fiber or kernel property
is included. -/
structure CurveMorphismDegreeData
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) where
  genericOpenForm : MvPolynomial (Fin 3) K
  genericOpenDegree : ℕ
  genericOpenHomogeneous : genericOpenForm.IsHomogeneous genericOpenDegree
  genericForms : Fin 3 → MvPolynomial (Fin 3) K
  genericFormDegree : ℕ
  genericFormsHomogeneous : ∀ i, (genericForms i).IsHomogeneous genericFormDegree
  genericOpenNonempty : ∃ P : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ P) genericOpenForm ≠ 0
  genericAgreement : ∀ Q : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) genericOpenForm ≠ 0 →
    (E₂.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms genericForms (pointCoordinates E₁ Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (φ.toFun Q)).point =
      (⟦evaluateForms genericForms (pointCoordinates E₁ Q)⟧ :
        WeierstrassCurve.Projective.PointClass Kbar)
  genericDenominatorNonzero :
    algebraMap E₁.toAffine.CoordinateRing E₁.toAffine.FunctionField
      (dehomogenize E₁ (genericForms 2)) ≠ 0
  genericEquation :
    (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation
      (rationalCoordinatesOfForms E₁ genericForms).1
      (rationalCoordinatesOfForms E₁ genericForms).2
  genericInjective : Function.Injective
    (coordinateRingPullback E₁ E₂
      (rationalCoordinatesOfForms E₁ genericForms).1
      (rationalCoordinatesOfForms E₁ genericForms).2 genericEquation)
  genericFinite : FunctionFieldFinite E₁ E₂
    (rationalCoordinatesOfForms E₁ genericForms).1
    (rationalCoordinatesOfForms E₁ genericForms).2
    genericEquation genericInjective

/-- Degree computed from the induced finite extension of function fields. -/
noncomputable def CurveMorphismDegreeData.degree
    {φ : RegularCurveMap (Kbar := Kbar) E₁ E₂}
    (d : CurveMorphismDegreeData E₁ E₂ φ) : ℕ :=
  functionFieldDegree E₁ E₂
    (rationalCoordinatesOfForms E₁ d.genericForms).1
    (rationalCoordinatesOfForms E₁ d.genericForms).2
    d.genericEquation d.genericInjective d.genericFinite

end LeanNTBench.EllipticCurve
