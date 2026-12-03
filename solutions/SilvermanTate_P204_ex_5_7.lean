import Mathlib

/- ═══════════════ P204, Exercise 5.7 — Dirichlet-type approximation ═══════════════ -/

namespace P204_ex_5_7

/-- **Silverman–Tate, Exercise 5.7(a).** Let `β ∈ ℝ`. For every integer `q ≥ 1` there is an
integer `p` so that the rational number `p/q` satisfies `|p/q − β| ≤ 1/(2q)`. -/
theorem statement_a (β : ℝ) (q : ℤ) (hq : 1 ≤ q) :
    ∃ p : ℤ, |(p : ℝ) / (q : ℝ) - β| ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hq)
  let p : ℤ := round (β * (q : ℝ))
  have hp : |(p : ℝ) - β * (q : ℝ)| ≤ (1 : ℝ) / 2 := by
    simpa [p, abs_sub_comm] using abs_sub_round (β * (q : ℝ))
  refine ⟨p, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hp hqR.le
  have hleft : (p : ℝ) / (q : ℝ) - β = ((p : ℝ) - β * (q : ℝ)) / (q : ℝ) := by
    field_simp
  rw [hleft, abs_div, abs_of_pos hqR]
  have hright : (1 : ℝ) / (2 * (q : ℝ)) = ((1 : ℝ) / 2) / (q : ℝ) := by ring
  rw [hright]
  exact hdiv

/-- **Silverman–Tate, Exercise 5.7(b).** Let `β ∈ ℝ` with `β ∉ ℚ`. Then there are infinitely many
rational numbers `p/q` satisfying `|p/q − β| < 1/q²`.

FIDELITY: "infinitely many rational numbers `p/q`" is encoded as the infinitude of the set of
rationals `r` with `|r − β| < 1/r.den²`, i.e. `q` is the denominator of `r = p/q` in lowest
terms (the standard convention for such statements). -/
theorem statement_b (β : ℝ) (hβ : Irrational β) :
    {r : ℚ | |(r : ℝ) - β| < 1 / (r.den : ℝ) ^ 2}.Infinite := by
  simpa only [abs_sub_comm] using
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hβ)

end P204_ex_5_7
