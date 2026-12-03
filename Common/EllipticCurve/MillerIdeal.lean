import Common.EllipticCurve.GaloisTorsion

/-! The affine point ideal underlying a Miller function. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

private abbrev W := (E.baseChange Kbar).toAffine

noncomputable local instance millerIdealDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

/-- The invertible fractional ideal of an affine geometric point; the origin
corresponds to the unit ideal in the affine coordinate ring. -/
noncomputable def pointFractionalIdeal (P : E⟮Kbar⟯) :
    (FractionalIdeal (nonZeroDivisors (E.baseChange Kbar).toAffine.CoordinateRing)
      (E.baseChange Kbar).toAffine.FunctionField)ˣ :=
  match P with
  | .zero => 1
  | .some _ _ h => WeierstrassCurve.Affine.CoordinateRing.XYIdeal' h

/-- The integral ideal of a finite geometric point; the origin gives the
unit ideal because it lies outside the affine chart. -/
noncomputable def pointIdeal (P : E⟮Kbar⟯) :
    Ideal (E.baseChange Kbar).toAffine.CoordinateRing :=
  match P with
  | .zero => ⊤
  | .some x y _ => WeierstrassCurve.Affine.CoordinateRing.XYIdeal
      (E.baseChange Kbar).toAffine x (Polynomial.C y)

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
theorem pointIdeal_coe (P : E⟮Kbar⟯) :
    ((pointIdeal E P : Ideal (E.baseChange Kbar).toAffine.CoordinateRing) :
      FractionalIdeal (nonZeroDivisors (E.baseChange Kbar).toAffine.CoordinateRing)
        (E.baseChange Kbar).toAffine.FunctionField) =
    pointFractionalIdeal E P := by
  cases P with
  | zero => simp [pointIdeal, pointFractionalIdeal, FractionalIdeal.coeIdeal_top]
  | some x y h => exact (WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq h).symm

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
/-- Mathlib's point-to-class-group map is induced by this concrete ideal. -/
theorem pointFractionalIdeal_class (P : E⟮Kbar⟯) :
    ClassGroup.mk (pointFractionalIdeal E P) =
      (WeierstrassCurve.Affine.Point.toClass P).toMul := by
  cases P with
  | zero => simp [pointFractionalIdeal]
  | some x y h => rfl

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
/-- The `m`-th power of a torsion point ideal has trivial ideal class. -/
theorem torsionIdeal_pow_class (m : ℕ) (P : torsionBy (Kbar := Kbar) E m) :
    ClassGroup.mk ((pointFractionalIdeal E P.1) ^ m) = 1 := by
  rw [map_pow, pointFractionalIdeal_class]
  have h : m • WeierstrassCurve.Affine.Point.toClass P.1 = 0 := by
    rw [← map_nsmul]
    simp
  exact_mod_cast h

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
/-- A torsion point's affine ideal power is principal. This is the ideal
class step needed to construct the Miller function; it uses the actual point
ideal and the actual torsion equation. -/
theorem torsionIdeal_isPrincipal (m : ℕ) (P : torsionBy (Kbar := Kbar) E m) :
    ((pointFractionalIdeal E P.1 ^ m :
      FractionalIdeal (nonZeroDivisors (E.baseChange Kbar).toAffine.CoordinateRing)
        (E.baseChange Kbar).toAffine.FunctionField) :
      Submodule (E.baseChange Kbar).toAffine.CoordinateRing
        (E.baseChange Kbar).toAffine.FunctionField).IsPrincipal :=
  ClassGroup.mk_eq_one_iff.mp (torsionIdeal_pow_class E m P)

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
/-- The ideal power of a torsion point has a nonzero generator in the affine
coordinate ring. This is the finite-point part of the Miller function. -/
theorem exists_integralMillerGenerator (m : ℕ)
    (P : torsionBy (Kbar := Kbar) E m) :
    ∃ f : (E.baseChange Kbar).toAffine.CoordinateRing,
      f ≠ 0 ∧ (pointIdeal E P.1) ^ m = Ideal.span {f} := by
  apply (ClassGroup.mk_eq_one_of_coe_ideal ?_).mp
    (torsionIdeal_pow_class E m P)
  rw [FractionalIdeal.coeIdeal_pow, pointIdeal_coe]
  rfl

/-- A chosen regular function with affine zero ideal equal to the `m`-th
power of the point ideal. Multiplication by a unit does not change that ideal. -/
noncomputable def integralMillerGenerator (m : ℕ)
    (P : torsionBy (Kbar := Kbar) E m) :
    (E.baseChange Kbar).toAffine.CoordinateRing :=
  (exists_integralMillerGenerator E m P).choose

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
theorem integralMillerGenerator_ne_zero (m : ℕ)
    (P : torsionBy (Kbar := Kbar) E m) :
    integralMillerGenerator E m P ≠ 0 :=
  (exists_integralMillerGenerator E m P).choose_spec.1

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
theorem integralMillerGenerator_ideal (m : ℕ)
    (P : torsionBy (Kbar := Kbar) E m) :
    (pointIdeal E P.1) ^ m = Ideal.span {integralMillerGenerator E m P} :=
  (exists_integralMillerGenerator E m P).choose_spec.2

end LeanNTBench.EllipticCurve
