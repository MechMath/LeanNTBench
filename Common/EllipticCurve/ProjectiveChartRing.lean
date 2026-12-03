import Common.EllipticCurve.RegularCurveMap

/-! Coordinate rings of the standard affine charts of a projective Weierstrass cubic. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Projective

variable {F : Type*} [Field F] (E : WeierstrassCurve F)

/-- The dehomogenized equation on the projective chart where coordinate `i` is one. -/
noncomputable def projectiveChartRelation (i : Fin 3) :
    Ideal (MvPolynomial (Fin 3) F) :=
  Ideal.span {E.toProjective.polynomial, MvPolynomial.X i - 1}

/-- The actual coordinate ring of a standard affine chart of a projective
Weierstrass cubic. The chart `i = 1` contains the origin `[0:1:0]`. -/
abbrev projectiveChartRing (i : Fin 3) : Type _ :=
  (MvPolynomial (Fin 3) F) ⧸ projectiveChartRelation E i

/-- Choose the `Y = 1` chart at infinity and the `Z = 1` chart elsewhere. -/
def pointChartIndex (P : E.toAffine.Point) : Fin 3 :=
  match P with
  | .zero => 1
  | .some _ _ _ => 2

/-- A normalized projective representative in the chosen chart. -/
def pointChartCoordinates (P : E.toAffine.Point) : Fin 3 → F :=
  match P with
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

theorem pointChartCoordinates_index (P : E.toAffine.Point) :
    pointChartCoordinates E P (pointChartIndex E P) = 1 := by
  cases P <;> rfl

theorem pointChartCoordinates_equation (P : E.toAffine.Point) :
    E.toProjective.Equation (pointChartCoordinates E P) := by
  cases P with
  | zero => exact WeierstrassCurve.Projective.equation_zero
  | some x y h =>
      exact (WeierstrassCurve.Projective.equation_some x y).mpr h.1

/-- Evaluation at a point, from the coordinate ring of its chosen projective chart. -/
noncomputable def pointChartEval (P : E.toAffine.Point) :
    projectiveChartRing E (pointChartIndex E P) →+* F :=
  Ideal.Quotient.lift (projectiveChartRelation E (pointChartIndex E P))
    (MvPolynomial.eval₂Hom (RingHom.id F) (pointChartCoordinates E P)) (by
      intro p hp
      have hker : projectiveChartRelation E (pointChartIndex E P) ≤
          RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F)
            (pointChartCoordinates E P)) := by
        apply Ideal.span_le.mpr
        intro q hq
        rcases hq with rfl | rfl
        · simpa [RingHom.mem_ker, WeierstrassCurve.Projective.Equation] using
            pointChartCoordinates_equation E P
        · simp [RingHom.mem_ker, pointChartCoordinates_index E P]
      exact RingHom.mem_ker.mp (hker hp))

/-- The actual maximal ideal corresponding to a projective curve point. -/
noncomputable def pointChartIdeal (P : E.toAffine.Point) :
    Ideal (projectiveChartRing E (pointChartIndex E P)) :=
  RingHom.ker (pointChartEval E P)

theorem pointChartEval_surjective (P : E.toAffine.Point) :
    Function.Surjective (pointChartEval E P) := by
  intro a
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C a), ?_⟩
  simp [pointChartEval]

instance pointChartIdeal_isMaximal (P : E.toAffine.Point) :
    (pointChartIdeal E P).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (pointChartEval E P)
    (pointChartEval_surjective E P)

instance pointChartIdeal_isPrime (P : E.toAffine.Point) :
    (pointChartIdeal E P).IsPrime := RingHom.ker_isPrime (pointChartEval E P)

/-- Local ring of an elliptic curve at a point, including the origin. -/
abbrev pointLocalRing (P : E.toAffine.Point) : Type _ :=
  Localization.AtPrime (pointChartIdeal E P)

end LeanNTBench.EllipticCurve
