/- @problem
id:          NT-0046
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex6.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/55
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 6 -/

namespace Apostol_Ch9_Ex6

/-- **Exercise 6** (Apostol Ch.9, Ex. 6).
Use Exercise 5 to show that for every prime `p` there exist integers `x` and `y`
such that `x² + y² + 1 ≡ 0 (mod p)`. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ, (x ^ 2 + y ^ 2 + 1) ≡ 0 [ZMOD (p : ℤ)] := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst p
    refine ⟨0, 1, ?_⟩
    norm_num [Int.ModEq]
  · have hpodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with h | h
      · exact (hp2 h).elim
      · exact h
    let f : Polynomial (ZMod p) := Polynomial.X ^ 2 + 1
    let g : Polynomial (ZMod p) := Polynomial.X ^ 2
    have hf : f.degree = 2 := by
      simpa [f] using (Polynomial.degree_X_pow_add_C (n := 2) (by decide) (1 : ZMod p))
    have hg : g.degree = 2 := by simp [g]
    obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg (by simpa [ZMod.card] using hpodd)
    obtain ⟨xn, hx⟩ := ZMod.natCast_zmod_surjective a
    obtain ⟨yn, hy⟩ := ZMod.natCast_zmod_surjective b
    refine ⟨(xn : ℤ), (yn : ℤ), ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [← hx, ← hy] at hab
    have heq : (xn : ZMod p) ^ 2 + 1 + (yn : ZMod p) ^ 2 = 0 := by
      simpa [f, g, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X_pow] using hab
    have hval : (xn : ZMod p) ^ 2 + (yn : ZMod p) ^ 2 + 1 = 0 := by
      linear_combination heq
    have hz : (((xn : ℤ) ^ 2 + (yn : ℤ) ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      exact hval
    simpa using hz

end Apostol_Ch9_Ex6
