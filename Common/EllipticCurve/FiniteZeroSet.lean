import Common.EllipticCurve.GeometricPointExistence

/-! Nonzero affine functions have finitely many geometric zero x-coordinates. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

omit [E.IsElliptic] in
/-- A zero of an affine regular function on the elliptic curve gives a root
of its polynomial norm at the same x-coordinate. -/
theorem norm_eval_zero_of_coordinate_eval_zero
    (x y : Kbar) (hxy : (E.baseChange Kbar).toAffine.Equation x y)
    (f : (E.baseChange Kbar).toAffine.CoordinateRing)
    (hzero : coordinateRingEval E x y hxy f = 0) :
    (Algebra.norm (Polynomial Kbar) f).eval x = 0 := by
  let W := (E.baseChange Kbar).toAffine
  obtain ⟨p, q, hpq⟩ :=
    WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq (W' := W) f
  have hval : p.eval x + q.eval x * y = 0 := by
    rw [← hpq] at hzero
    have hp : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W (Polynomial.C p)) =
        p.eval x := by
      simpa [W, Polynomial.evalEval_C] using
        coordinateRingEval_mk E x y hxy (Polynomial.C p)
    have hq : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W (Polynomial.C q)) =
        q.eval x := by
      simpa [W, Polynomial.evalEval_C] using
        coordinateRingEval_mk E x y hxy (Polynomial.C q)
    have hy : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) = y := by
      simpa [W] using coordinateRingEval_mk E x y hxy Polynomial.X
    simp only [WeierstrassCurve.Affine.CoordinateRing.smul,
      map_add, map_mul, mul_one] at hzero
    simpa only [hp, hq, hy] using hzero
  rw [← hpq, WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hcurve := (W.equation_iff x y).mp hxy
  have hpx : p.eval x = -(q.eval x * y) := by linear_combination hval
  rw [hpx]
  have hmul := congrArg (fun z : Kbar => (q.eval x) ^ 2 * z)
    (sub_eq_zero.mpr hcurve)
  convert hmul using 1 <;> ring

omit [E.IsElliptic] in
/-- A nonzero regular function can vanish only above finitely many affine
x-coordinates. -/
theorem finite_zero_x_coordinates
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    Set.Finite {x : Kbar | ∃ y : Kbar,
      ∃ hxy : (E.baseChange Kbar).toAffine.Equation x y,
        coordinateRingEval E x y hxy f = 0} := by
  let W := (E.baseChange Kbar).toAffine
  have hnorm : Algebra.norm (Polynomial Kbar) f ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis
      (WeierstrassCurve.Affine.CoordinateRing.basis W)).mpr hf
  apply (Polynomial.finite_setOf_isRoot hnorm).subset
  rintro x ⟨y, hxy, hzero⟩
  exact norm_eval_zero_of_coordinate_eval_zero E x y hxy f hzero

/-- Finite affine zero pairs of a nonzero regular function. -/
def affineZeroPairs
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) : Set (Kbar × Kbar) :=
  {xy | ∃ hxy : (E.baseChange Kbar).toAffine.Equation xy.1 xy.2,
    coordinateRingEval E xy.1 xy.2 hxy f = 0}

omit [E.IsElliptic] in
theorem finite_affineZeroPairs
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    (affineZeroPairs E f).Finite := by
  let Z := affineZeroPairs E f
  have hX : ((Prod.fst : Kbar × Kbar → Kbar) '' Z).Finite := by
    apply (finite_zero_x_coordinates E f hf).subset
    rintro x ⟨⟨x', y⟩, hz, rfl⟩
    exact ⟨y, hz⟩
  apply Set.Finite.of_finite_fibers (Prod.fst : Kbar × Kbar → Kbar) hX
  intro x hx
  let F := Z ∩ (Prod.fst : Kbar × Kbar → Kbar) ⁻¹' {x}
  have hY : ((Prod.snd : Kbar × Kbar → Kbar) '' F).Finite := by
    apply (finite_geometric_y_for_x (K := K) E x).subset
    rintro y ⟨⟨x', y'⟩, ⟨hz, hx'⟩, rfl⟩
    have hxx : x' = x := hx'
    rcases hz with ⟨hxy, _⟩
    exact hxx ▸ hxy
  apply Set.Finite.of_finite_fibers (Prod.snd : Kbar × Kbar → Kbar) hY
  intro y hy
  apply (Set.finite_singleton (x, y)).subset
  rintro ⟨x', y'⟩ ⟨⟨_, hx'⟩, hy'⟩
  change x' = x at hx'
  change y' = y at hy'
  simp [hx', hy']

/-- A nonzero affine regular function has finitely many zeros among the
geometric points of the curve. -/
theorem finite_zero_geometric_points
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    Set.Finite {P : E⟮Kbar⟯ | evalAtGeometricPoint E f P = some 0} := by
  classical
  let Z := affineZeroPairs E f
  let toPoint : Z → E⟮Kbar⟯ := fun z =>
    WeierstrassCurve.Affine.Point.mk (Classical.choose z.2)
  haveI : Finite Z := (finite_affineZeroPairs E f hf).to_subtype
  apply (Set.finite_range toPoint).subset
  intro P hP
  cases P with
  | zero => simp [evalAtGeometricPoint] at hP
  | some x y h =>
      have hz : coordinateRingEval E x y h.1 f = 0 := by
        simpa [evalAtGeometricPoint] using hP
      refine ⟨⟨(x, y), ⟨h.1, hz⟩⟩, ?_⟩
      simp [toPoint, WeierstrassCurve.Affine.Point.mk]

end LeanNTBench.EllipticCurve
