import Mathlib

/-! Counterexample to the literal NT-0394 statement, at D = -4.
No exercise theorem is imported or assumed. -/
namespace NT0394Counterexample
open WeierstrassCurve

def curve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -4
  a₆ := 0

private theorem nonsingular_zero : curve.toAffine.Nonsingular 0 0 := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve]

private theorem nonsingular_two : curve.toAffine.Nonsingular 2 0 := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve]

noncomputable def p : curve.toAffine.Point := .some 0 0 nonsingular_zero
noncomputable def q : curve.toAffine.Point := .some 2 0 nonsingular_two

private theorem p_torsion : p ∈ AddCommGroup.torsion curve.toAffine.Point := by
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2, by omega, ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, curve])

private theorem q_torsion : q ∈ AddCommGroup.torsion curve.toAffine.Point := by
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2, by omega, ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, curve])

noncomputable def threePoints : Fin 3 → AddCommGroup.torsion curve.toAffine.Point :=
  ![0, ⟨p, p_torsion⟩, ⟨q, q_torsion⟩]

private theorem threePoints_injective : Function.Injective threePoints := by
  intro i j h
  have hv := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;>
    simp_all [threePoints, p, q, Affine.Point.zero_def]
  all_goals
    have hv := congrArg Subtype.val h
    change Affine.Point.zero = Affine.Point.some _ _ _ at hv
    cases hv

/-- The torsion group cannot be cyclic of order two: it contains three distinct points. -/
theorem not_cyclic_two :
    ¬ Nonempty (AddCommGroup.torsion curve.toAffine.Point ≃+ ZMod 2) := by
  rintro ⟨e⟩
  have h := Fintype.card_le_of_injective (e ∘ threePoints)
    (e.injective.comp threePoints_injective)
  norm_num at h

/-- D=-4 belongs to the original statement's otherwise branch. -/
theorem otherwise_case :
    (¬ ∃ d : ℤ, (-4 : ℤ) = 4 * d ^ 4) ∧
    (¬ ∃ d : ℤ, (-4 : ℤ) = -d ^ 4) := by
  constructor
  · rintro ⟨d, hd⟩
    have := pow_nonneg (sq_nonneg d) 2
    nlinarith [sq_nonneg (d^2)]
  · rintro ⟨d, hd⟩
    have hsq : d ^ 2 = 2 := by nlinarith [sq_nonneg (d ^ 2 - 2)]
    have hlt : -2 < d ∧ d < 2 := by constructor <;> nlinarith
    obtain ⟨hl, hu⟩ := hlt
    interval_cases d <;> norm_num at hsq

end NT0394Counterexample
#print axioms NT0394Counterexample.not_cyclic_two
#print axioms NT0394Counterexample.otherwise_case
