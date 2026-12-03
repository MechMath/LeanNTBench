import Common.EllipticCurve.MillerCrossRatio

/-! Geometric points with a prescribed affine x-coordinate. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] (E : WeierstrassCurve K) [E.IsElliptic]

noncomputable local instance geometricPointExistenceDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

omit [E.IsElliptic] in
/-- Every geometric x-coordinate occurs on the elliptic curve over an
algebraically closed field. -/
theorem exists_geometric_point_with_x (x : Kbar) :
    ∃ y : Kbar, (E.baseChange Kbar).toAffine.Equation x y := by
  let W := (E.baseChange Kbar).toAffine
  let p : Polynomial Kbar := W.polynomial.map (Polynomial.evalRingHom x)
  have hpdeg : p.degree = 2 := by
    exact (W.monic_polynomial.degree_map (Polynomial.evalRingHom x)).trans
      W.degree_polynomial
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (by rw [hpdeg]; decide)
  refine ⟨y, ?_⟩
  change W.polynomial.evalEval x y = 0
  simpa [p, Polynomial.IsRoot, Polynomial.eval_map,
    Polynomial.eval₂_evalRingHom] using hy

omit [IsAlgClosed Kbar] [E.IsElliptic] in
/-- For a fixed x-coordinate, only finitely many y-coordinates lie on the
Weierstrass curve. -/
theorem finite_geometric_y_for_x (x : Kbar) :
    Set.Finite {y : Kbar | (E.baseChange Kbar).toAffine.Equation x y} := by
  let W := (E.baseChange Kbar).toAffine
  let p : Polynomial Kbar := W.polynomial.map (Polynomial.evalRingHom x)
  have hpdeg : p.degree = 2 := by
    exact (W.monic_polynomial.degree_map (Polynomial.evalRingHom x)).trans
      W.degree_polynomial
  have hp : p ≠ 0 := by
    intro hzero
    have := congrArg Polynomial.degree hzero
    simp [hpdeg] at this
  apply (Polynomial.finite_setOf_isRoot hp).subset
  intro y hy
  change W.polynomial.evalEval x y = 0 at hy
  simpa [p, Polynomial.IsRoot, Polynomial.eval_map,
    Polynomial.eval₂_evalRingHom] using hy

/-- Choose one geometric point over each x-coordinate. -/
noncomputable def pointWithX (x : Kbar) : E⟮Kbar⟯ :=
  let h := exists_geometric_point_with_x (Kbar := Kbar) E x
  WeierstrassCurve.Affine.Point.mk h.choose_spec

/-- Distinct x-coordinates give distinct geometric points. -/
theorem pointWithX_injective :
    Function.Injective (pointWithX (Kbar := Kbar) E) := by
  intro x x' h
  change WeierstrassCurve.Affine.Point.some x _ _ =
    WeierstrassCurve.Affine.Point.some x' _ _ at h
  exact (WeierstrassCurve.Affine.Point.some.inj h).1

noncomputable instance : Infinite (E⟮Kbar⟯) :=
  Infinite.of_injective (pointWithX (Kbar := Kbar) E)
    (pointWithX_injective (Kbar := Kbar) E)

end LeanNTBench.EllipticCurve
