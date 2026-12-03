import Common.EllipticCurve.FiniteZeroSet

/-! The evaluation points needed for a two-function Miller quotient exist. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

/-- Points where a regular affine function cannot be evaluated to a nonzero value. -/
def badEvaluationPoints
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) : Set E⟮Kbar⟯ :=
  {P | evalAtGeometricPoint E f P = none ∨
    evalAtGeometricPoint E f P = some 0}

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] in
theorem finite_badEvaluationPoints
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    (badEvaluationPoints E f).Finite := by
  apply ((Set.finite_singleton (0 : E⟮Kbar⟯)).union
    (finite_zero_geometric_points E f hf)).subset
  intro P hP
  rcases hP with hnone | hzero
  · left
    cases P with
    | zero => rfl
    | some x y h => simp [evalAtGeometricPoint] at hnone
  · exact Or.inr hzero

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
/-- Every point outside the bad set has a finite, nonzero evaluation. -/
theorem exists_nonzero_eval_of_not_bad
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (P : E⟮Kbar⟯)
    (hP : P ∉ badEvaluationPoints E f) :
    ∃ v : Kbar, evalAtGeometricPoint E f P = some v ∧ v ≠ 0 := by
  unfold badEvaluationPoints at hP
  cases h : evalAtGeometricPoint E f P with
  | none => exact False.elim (hP (Or.inl h))
  | some v =>
      refine ⟨v, rfl, ?_⟩
      intro hv
      exact hP (Or.inr (by simp [h, hv]))

/-- Some geometric point avoids the four evaluations in the Miller quotient. -/
theorem exists_millerAuxiliary (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m) :
    Nonempty (MillerAuxiliary E m S T) := by
  classical
  let BS := badEvaluationPoints E (integralMillerGenerator E m S)
  let BT := badEvaluationPoints E (integralMillerGenerator E m T)
  have hBS : BS.Finite :=
    finite_badEvaluationPoints E _ (integralMillerGenerator_ne_zero E m S)
  have hBT : BT.Finite :=
    finite_badEvaluationPoints E _ (integralMillerGenerator_ne_zero E m T)
  have h1 : ((fun R : E⟮Kbar⟯ => T.1 + R) ⁻¹' BS).Finite :=
    hBS.preimage (fun a ha b hb hab => add_left_cancel hab)
  have h3 : ((fun R : E⟮Kbar⟯ => -R) ⁻¹' BT).Finite :=
    hBT.preimage (fun a ha b hb hab => neg_injective hab)
  have h4 : ((fun R : E⟮Kbar⟯ => S.1 - R) ⁻¹' BT).Finite :=
    hBT.preimage (fun a ha b hb hab => sub_right_inj.mp hab)
  let bad := ((fun R : E⟮Kbar⟯ => T.1 + R) ⁻¹' BS) ∪ BS ∪
    ((fun R : E⟮Kbar⟯ => -R) ⁻¹' BT) ∪
    ((fun R : E⟮Kbar⟯ => S.1 - R) ⁻¹' BT)
  have hbad : bad.Finite := ((h1.union hBS).union h3).union h4
  obtain ⟨R, hR⟩ := hbad.exists_notMem
  have hR' : T.1 + R ∉ BS ∧ R ∉ BS ∧ -R ∉ BT ∧ S.1 - R ∉ BT := by
    simp only [bad, Set.mem_union, Set.mem_preimage, not_or] at hR
    exact ⟨hR.1.1.1, hR.1.1.2, hR.1.2, hR.2⟩
  obtain ⟨vS1, hS1, hvS1⟩ :=
    exists_nonzero_eval_of_not_bad E _ _ hR'.1
  obtain ⟨vS0, hS0, hvS0⟩ :=
    exists_nonzero_eval_of_not_bad E _ _ hR'.2.1
  obtain ⟨vT1, hT1, hvT1⟩ :=
    exists_nonzero_eval_of_not_bad E _ _ hR'.2.2.1
  obtain ⟨vT0, hT0, hvT0⟩ :=
    exists_nonzero_eval_of_not_bad E _ _ hR'.2.2.2
  exact ⟨{
    R := R
    fS_at_T_add_R := vS1
    fS_at_R := vS0
    fT_at_neg_R := vT1
    fT_at_S_sub_R := vT0
    hS1 := hS1
    hS0 := hS0
    hT1 := hT1
    hT0 := hT0
    hS1_ne := hvS1
    hS0_ne := hvS0
    hT1_ne := hvT1
    hT0_ne := hvT0
  }⟩

end LeanNTBench.EllipticCurve
