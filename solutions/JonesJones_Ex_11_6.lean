/- @problem
id:          NT-0225
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_11_6.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/235
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

open Filter Topology


/-! ### Exercise 11.6 -/
namespace ENT_11_ex6

/-- **J&J Exercise 11.6 (first part).** "Use Fermat's method of descent to show
that there is no Pythagorean triple `(a, b, c)` in which `c = 2b`."

(A Pythagorean triple is a triple of positive integers with `a² + b² = c²`.
The proof method — descent — is not formal content.) -/
theorem statement_a :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ 2 + b ^ 2 = c ^ 2 ∧ c = 2 * b := by
  rintro ⟨a, b, c, ha, hb, _, hpy, rfl⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hsq : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by
    have hpyR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = ((2 * b : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hpy
    push_cast at hpyR
    nlinarith
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  have heq : Real.sqrt 3 * (b : ℝ) = (a : ℝ) := by
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    have hpow : (Real.sqrt 3 * (b : ℝ)) ^ 2 = (a : ℝ) ^ 2 := by
      calc
        (Real.sqrt 3 * (b : ℝ)) ^ 2 = (Real.sqrt 3) ^ 2 * (b : ℝ) ^ 2 := by ring
        _ = (a : ℝ) ^ 2 := by rw [hsqrt]; exact hsq.symm
    nlinarith [mul_nonneg hsqrt_nonneg (le_of_lt hbR)]
  have hrat : Real.sqrt 3 = (a : ℝ) / (b : ℝ) := by
    apply (eq_div_iff (ne_of_gt hbR)).2
    simpa [mul_comm] using heq
  have hIrr : Irrational (Real.sqrt 3) := by norm_num
  have hrat' : Real.sqrt 3 = ((a : ℤ) : ℝ) / ((b : ℤ) : ℝ) := by
    simpa using hrat
  exact (hIrr.ne_rational (a : ℤ) (b : ℤ)) hrat' 

/-- **J&J Exercise 11.6 (second part).** "… and deduce that `√3` is irrational."

The remaining instruction, "Draw the sequence of Pythagorean triangles which
play the role of Figure 11.2 in this situation", is a drawing task with no
formal mathematical content beyond the descent itself; it is skipped (recorded
here and in the report). -/
theorem statement_b : Irrational (Real.sqrt 3) := by
  norm_num

end ENT_11_ex6
