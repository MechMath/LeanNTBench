import Common.EllipticCurve.ProjectiveChartRing

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-! Local fiber ideals of regular maps of projective Weierstrass curves. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

/-- A selected instance of the local homogeneous presentation already guaranteed
by a regular curve map. No property of a fiber or ramification is added. -/
structure LocalFormulaAt (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂)
    (P : E₁⟮Kbar⟯) where
  openForm : MvPolynomial (Fin 3) K
  openDegree : ℕ
  formDegree : ℕ
  forms : Fin 3 → MvPolynomial (Fin 3) K
  openHomogeneous : openForm.IsHomogeneous openDegree
  formsHomogeneous : ∀ i, (forms i).IsHomogeneous formDegree
  openAtPoint : MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates E₁ P) openForm ≠ 0
  agreement : ∀ Q : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) openForm ≠ 0 →
    (E₂.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms forms (pointCoordinates E₁ Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (φ.toFun Q)).point =
      (⟦evaluateForms forms (pointCoordinates E₁ Q)⟧ :
        WeierstrassCurve.Projective.PointClass Kbar)

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    [E₁.IsElliptic] [E₂.IsElliptic] in
private theorem exists_localFormulaAt
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) (P : E₁⟮Kbar⟯) :
    Nonempty (LocalFormulaAt E₁ E₂ φ P) := by
  obtain ⟨u, du, df, F, hu, hF, huP, hagree⟩ := φ.localFormula P
  exact ⟨⟨u, du, df, F, hu, hF, huP, hagree⟩⟩

noncomputable def RegularCurveMap.localFormulaAt
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) (P : E₁⟮Kbar⟯) :
    LocalFormulaAt E₁ E₂ φ P :=
  Classical.choice (exists_localFormulaAt E₁ E₂ φ P)

/-- Evaluate a homogeneous form in the source's point-local chart ring. -/
noncomputable def localFormValue (P : E₁⟮Kbar⟯)
    (F : MvPolynomial (Fin 3) K) :
    pointLocalRing (E₁.baseChange Kbar) P :=
  algebraMap
    (projectiveChartRing (E₁.baseChange Kbar)
      (pointChartIndex (E₁.baseChange Kbar) P))
    (pointLocalRing (E₁.baseChange Kbar) P)
    (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K Kbar) F))

/-- The ideal of the scheme-theoretic fiber at `P`. In the target chart of
`φ(P)`, its generators are the homogeneous coordinate differences
`Fᵢ - qᵢ Fⱼ`, evaluated in the actual source local ring. -/
noncomputable def localFiberIdeal
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) (P : E₁⟮Kbar⟯) :
    Ideal (pointLocalRing (E₁.baseChange Kbar) P) :=
  let F := φ.localFormulaAt E₁ E₂ P
  let Q := φ.toFun P
  let j := pointChartIndex (E₂.baseChange Kbar) Q
  let q := pointChartCoordinates (E₂.baseChange Kbar) Q
  Ideal.span (Set.range fun i : Fin 3 =>
    localFormValue E₁ P (F.forms i) -
      algebraMap Kbar (pointLocalRing (E₁.baseChange Kbar) P) (q i) *
        localFormValue E₁ P (F.forms j))

/-- The multiplicity of the local fiber ideal in the maximal ideal of the
source point-local ring. This is the local definition of the ramification
index on a smooth curve; equality with the inseparable degree remains a
theorem obligation. -/
noncomputable def localRamificationIndex
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) (P : E₁⟮Kbar⟯) : ℕ :=
  let R := pointLocalRing (E₁.baseChange Kbar) P
  sSup {n : ℕ | localFiberIdeal E₁ E₂ φ P ≤
    (IsLocalRing.maximalIdeal R) ^ n}

end LeanNTBench.EllipticCurve
