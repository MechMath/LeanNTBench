import Common.EllipticCurve.CurveMorphismDegree

/-! Intrinsic extension degrees attached to a regular curve map. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]
    {φ : RegularCurveMap (Kbar := Kbar) E₁ E₂}

/-- The function-field homomorphism computed from the map's generic formulas. -/
noncomputable def CurveMorphismDegreeData.pullback
    (d : CurveMorphismDegreeData E₁ E₂ φ) :
    E₂.toAffine.FunctionField →+* E₁.toAffine.FunctionField :=
  functionFieldPullback E₁ E₂
    (rationalCoordinatesOfForms E₁ d.genericForms).1
    (rationalCoordinatesOfForms E₁ d.genericForms).2
    d.genericEquation d.genericInjective

/-- The concrete pullback subfield of the source's function field. -/
noncomputable def CurveMorphismDegreeData.pullbackField
    (d : CurveMorphismDegreeData E₁ E₂ φ) :
    Subfield E₁.toAffine.FunctionField :=
  (d.pullback E₁ E₂).fieldRange

/-- Separable degree of the extension induced by the curve morphism. -/
noncomputable def CurveMorphismDegreeData.separableDegree
    (d : CurveMorphismDegreeData E₁ E₂ φ) : ℕ :=
  Field.finSepDegree (d.pullbackField E₁ E₂) E₁.toAffine.FunctionField

/-- Inseparable degree of the extension induced by the curve morphism. -/
noncomputable def CurveMorphismDegreeData.inseparableDegree
    (d : CurveMorphismDegreeData E₁ E₂ φ) : ℕ :=
  Field.finInsepDegree (d.pullbackField E₁ E₂) E₁.toAffine.FunctionField

end LeanNTBench.EllipticCurve
