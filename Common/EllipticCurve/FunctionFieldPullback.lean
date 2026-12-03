import Mathlib

/-! Function-field pullback from the rational coordinates of a curve map. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (E₁ E₂ : WeierstrassCurve K)
    [E₁.IsElliptic] [E₂.IsElliptic]

/-- Restrict a homogeneous form on the projective plane to the affine chart
`Z = 1` of the source Weierstrass curve. -/
noncomputable def dehomogenize :
    MvPolynomial (Fin 3) K →ₐ[K] E₁.toAffine.CoordinateRing :=
  MvPolynomial.aeval ![
    WeierstrassCurve.Affine.CoordinateRing.mk E₁.toAffine (Polynomial.C Polynomial.X),
    WeierstrassCurve.Affine.CoordinateRing.mk E₁.toAffine Polynomial.X,
    1]

/-- The generic affine coordinates of a projective polynomial triple on a
chart where its third coordinate does not vanish. -/
noncomputable def rationalCoordinatesOfForms
    (forms : Fin 3 → MvPolynomial (Fin 3) K) :
    E₁.toAffine.FunctionField × E₁.toAffine.FunctionField :=
  let f i : E₁.toAffine.FunctionField :=
    algebraMap E₁.toAffine.CoordinateRing E₁.toAffine.FunctionField
      (dehomogenize E₁ (forms i))
  (f 0 / f 2, f 1 / f 2)

/-- The pullback on affine coordinate rings determined by rational functions
`x'` and `y'` on the source satisfying the target Weierstrass equation. -/
noncomputable def coordinateRingPullback
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y') :
    E₂.toAffine.CoordinateRing →+* E₁.toAffine.FunctionField :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap K E₁.toAffine.FunctionField) x') y' (by
      have hh := hxy
      rw [WeierstrassCurve.Affine.Equation] at hh
      simpa [Polynomial.eval₂_eval₂RingHom_apply,
        WeierstrassCurve.Affine.map_polynomial] using hh)

/-- A nonconstant rational curve map induces an embedding of the target
function field into the source function field once the coordinate-ring
pullback is known to be injective. -/
noncomputable def functionFieldPullback
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy)) :
    E₂.toAffine.FunctionField →+* E₁.toAffine.FunctionField :=
  IsFractionRing.lift hinj

/-- Finiteness of the function-field extension induced by the rational
coordinate map. -/
def FunctionFieldFinite
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy)) : Prop :=
  letI : Algebra E₂.toAffine.FunctionField E₁.toAffine.FunctionField :=
    (functionFieldPullback E₁ E₂ x' y' hxy hinj).toAlgebra
  Module.Finite E₂.toAffine.FunctionField E₁.toAffine.FunctionField

/-- The algebraic degree of a finite curve map, computed as the degree of
its induced extension of function fields. -/
noncomputable def functionFieldDegree
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy))
    (_hfinite : FunctionFieldFinite E₁ E₂ x' y' hxy hinj) : ℕ := by
  letI : Algebra E₂.toAffine.FunctionField E₁.toAffine.FunctionField :=
    (functionFieldPullback E₁ E₂ x' y' hxy hinj).toAlgebra
  exact Module.finrank E₂.toAffine.FunctionField E₁.toAffine.FunctionField

end LeanNTBench.EllipticCurve
