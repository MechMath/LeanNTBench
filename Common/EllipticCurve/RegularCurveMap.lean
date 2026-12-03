import Common.EllipticCurve.PolynomialMorphism

/-! Locally polynomial maps between smooth projective Weierstrass cubics. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarRegularCurveMap : DecidableEq Kbar := Classical.decEq Kbar

/-- A regular map given locally by homogeneous coordinate forms over the base field.
No group law preservation or kernel finiteness is included. -/
structure RegularCurveMap where
  toFun : E₁⟮Kbar⟯ → E₂⟮Kbar⟯
  localFormula : ∀ P : E₁⟮Kbar⟯,
    ∃ (openForm : MvPolynomial (Fin 3) K) (openDegree formDegree : ℕ)
      (forms : Fin 3 → MvPolynomial (Fin 3) K),
      openForm.IsHomogeneous openDegree ∧
      (∀ i, (forms i).IsHomogeneous formDegree) ∧
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ P) openForm ≠ 0 ∧
      ∀ Q : E₁⟮Kbar⟯,
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) openForm ≠ 0 →
        (E₂.baseChange Kbar).toProjective.Nonsingular
          (evaluateForms forms (pointCoordinates E₁ Q)) ∧
        (WeierstrassCurve.Projective.Point.fromAffine (toFun Q)).point =
          (⟦evaluateForms forms (pointCoordinates E₁ Q)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar)

end LeanNTBench.EllipticCurve
