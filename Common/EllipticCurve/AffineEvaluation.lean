import Common.EllipticCurve.MillerIdeal

/-! Evaluation of regular functions on a geometric Weierstrass point. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (E : WeierstrassCurve K)

/-- Evaluation of the affine coordinate ring at a genuine point `(x,y)` of
the base-changed curve. The equation proof makes this descend through the
Weierstrass polynomial quotient. -/
noncomputable def coordinateRingEval (x y : Kbar)
    (hxy : (E.baseChange Kbar).toAffine.Equation x y) :
    (E.baseChange Kbar).toAffine.CoordinateRing →+* Kbar :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (RingHom.id Kbar) x) y (by
      have hh := hxy
      rw [WeierstrassCurve.Affine.Equation] at hh
      simpa [Polynomial.eval₂_eval₂RingHom_apply] using hh)

/-- Evaluation after quotienting the Weierstrass polynomial agrees with
ordinary two-variable polynomial evaluation. -/
theorem coordinateRingEval_mk (x y : Kbar)
    (hxy : (E.baseChange Kbar).toAffine.Equation x y)
    (g : Polynomial (Polynomial Kbar)) :
    coordinateRingEval E x y hxy
      (WeierstrassCurve.Affine.CoordinateRing.mk
        (E.baseChange Kbar).toAffine g) = g.evalEval x y := by
  simp [coordinateRingEval, Polynomial.eval₂_eval₂RingHom_apply]

/-- Evaluation of an affine regular function on geometric points. The point
at infinity is outside the affine chart and therefore has no value here. -/
noncomputable def evalAtGeometricPoint
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) :
    E⟮Kbar⟯ → Option Kbar
  | .zero => none
  | .some x y h => some (coordinateRingEval E x y h.1 f)

/-- Evaluation of the integral Miller generator at a geometric point, when
the point lies in the affine chart. -/
noncomputable def evalMillerAtPoint [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    [E.IsElliptic] (m : ℕ) (P : torsionBy (Kbar := Kbar) E m) :
    E⟮Kbar⟯ → Option Kbar :=
  evalAtGeometricPoint E (integralMillerGenerator E m P)

end LeanNTBench.EllipticCurve
