import Common.EllipticCurve.PolynomialMorphism
import Common.EllipticCurve.FunctionFieldPullback

set_option maxHeartbeats 800000

/-! Algebraic degree of a regular isogeny from its generic coordinate map. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarIsogenyDegree : DecidableEq Kbar := Classical.decEq Kbar

/-- A regular isogeny together with one nonempty affine chart from which its
generic rational coordinates are calculated. Agreement on the chart pins the
function-field map to the given regular morphism. The degree is derived from
the resulting finite extension, rather than supplied or counted from the
geometric kernel. -/
structure FiniteRegularIsogeny where
  toRegular : RegularIsogeny (Kbar := Kbar) E₁ E₂
  genericOpenForm : MvPolynomial (Fin 3) K
  genericOpenDegree : ℕ
  genericOpenHomogeneous : genericOpenForm.IsHomogeneous genericOpenDegree
  genericForms : Fin 3 → MvPolynomial (Fin 3) K
  genericFormDegree : ℕ
  genericFormsHomogeneous : ∀ i, (genericForms i).IsHomogeneous genericFormDegree
  genericOpenNonempty : ∃ P : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ P) genericOpenForm ≠ 0 ∧
    toRegular.toPointHom P ≠ 0
  genericAgreement : ∀ Q : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) genericOpenForm ≠ 0 →
    (E₂.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms genericForms (pointCoordinates E₁ Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (toRegular.toPointHom Q)).point =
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

/-- Degree of a finite regular isogeny as the function-field extension degree. -/
noncomputable def FiniteRegularIsogeny.degree
    (φ : FiniteRegularIsogeny (Kbar := Kbar) E₁ E₂) : ℕ :=
  functionFieldDegree E₁ E₂
    (rationalCoordinatesOfForms E₁ φ.genericForms).1
    (rationalCoordinatesOfForms E₁ φ.genericForms).2
    φ.genericEquation φ.genericInjective φ.genericFinite

end LeanNTBench.EllipticCurve
