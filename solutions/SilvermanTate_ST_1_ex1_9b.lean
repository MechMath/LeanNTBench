import Mathlib

namespace ST_1_ex1_9b

open MvPolynomial

noncomputable def C1 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 3 + 2 * X 1 ^ 3 - X 0 - 2 * X 1

noncomputable def C2 : MvPolynomial (Fin 2) ℝ :=
  2 * X 0 ^ 3 - X 1 ^ 3 - 2 * X 0 + X 1

def intersectionSet : Set (ℝ × ℝ) :=
  {P | eval ![P.1, P.2] C1 = 0 ∧ eval ![P.1, P.2] C2 = 0}

private lemma eval_C1 (x y : ℝ) : eval ![x, y] C1 = (x ^ 3 - x) + 2 * (y ^ 3 - y) := by
  simp [C1]
  ring

private lemma eval_C2 (x y : ℝ) : eval ![x, y] C2 = 2 * (x ^ 3 - x) - (y ^ 3 - y) := by
  simp [C2]
  ring

private lemma intersectionSet_eq :
    intersectionSet = {P : ℝ × ℝ | P.1 ∈ ({-1, 0, 1} : Finset ℝ) ∧ P.2 ∈ ({-1, 0, 1} : Finset ℝ)} := by
  ext P
  constructor
  · rintro ⟨h1, h2⟩
    rw [eval_C1] at h1
    rw [eval_C2] at h2
    have hx : P.1 ^ 3 - P.1 = 0 := by nlinarith
    have hy : P.2 ^ 3 - P.2 = 0 := by nlinarith
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp (show P.1 * (P.1 - 1) * (P.1 + 1) = 0 by nlinarith) with h | h
      · rcases mul_eq_zero.mp h with h | h
        · right; left; exact h
        · right; right; linarith
      · left; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp (show P.2 * (P.2 - 1) * (P.2 + 1) = 0 by nlinarith) with h | h
      · rcases mul_eq_zero.mp h with h | h
        · right; left; exact h
        · right; right; linarith
      · left; linarith
  · intro h
    rcases h with ⟨hx, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    change eval ![P.1, P.2] C1 = 0 ∧ eval ![P.1, P.2] C2 = 0
    rw [eval_C1, eval_C2]
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      simp [hx, hy] <;> norm_num

theorem statement_nine_points :
    ((0, 0) : ℝ × ℝ) ∈ intersectionSet ∧ intersectionSet.ncard = 9 := by
  rw [intersectionSet_eq]
  constructor
  · simp
  · let A : Finset ℝ := {-1, 0, 1}
    have hset : ({P : ℝ × ℝ | P.1 ∈ A ∧ P.2 ∈ A} : Set (ℝ × ℝ)) =
        (↑A : Set ℝ) ×ˢ (↑A : Set ℝ) := by
      ext P
      simp [Set.mem_prod]
    rw [hset, Set.ncard_prod, Set.ncard_coe_finset]
    norm_num [A]

private noncomputable def weightedEval (p : MvPolynomial (Fin 2) ℝ) : ℝ :=
  eval ![(-1 : ℝ), -1] p - 2 * eval ![(0 : ℝ), -1] p + eval ![(1 : ℝ), -1] p
    - 2 * eval ![(-1 : ℝ), 0] p + 4 * eval ![(0 : ℝ), 0] p - 2 * eval ![(1 : ℝ), 0] p
    + eval ![(-1 : ℝ), 1] p - 2 * eval ![(0 : ℝ), 1] p + eval ![(1 : ℝ), 1] p

private def oneDimWeight (n : ℕ) : ℝ := (-1 : ℝ) ^ n - 2 * (0 : ℝ) ^ n + 1 ^ n

private lemma oneDimWeight_zero (n : ℕ) (hn : n ≤ 1) : oneDimWeight n = 0 := by
  interval_cases n <;> norm_num [oneDimWeight]

private lemma weightedEval_monomial (e : Fin 2 →₀ ℕ) (c : ℝ)
    (he : e 0 + e 1 ≤ 3) : weightedEval (monomial e c) = 0 := by
  have hev (x y : ℝ) : eval ![x, y] (monomial e c) = c * x ^ e 0 * y ^ e 1 := by
    rw [eval_monomial]
    simp [Finsupp.prod_fintype]; ring
  have hfactor :
      weightedEval (monomial e c) = c * oneDimWeight (e 0) * oneDimWeight (e 1) := by
    simp only [weightedEval, hev, oneDimWeight]
    ring
  rw [hfactor]
  rcases (show e 0 ≤ 1 ∨ e 1 ≤ 1 by omega) with h | h
  · rw [oneDimWeight_zero _ h]
    ring
  · rw [oneDimWeight_zero _ h]
    ring

private lemma weightedEval_eq_zero_of_degree_le (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 3) : weightedEval p = 0 := by
  classical
  let W : AddMonoidHom (MvPolynomial (Fin 2) ℝ) ℝ := {
    toFun := weightedEval
    map_zero' := by simp [weightedEval]
    map_add' := by
      intro q r
      simp [weightedEval]
      ring
  }
  change W p = 0
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  apply weightedEval_monomial
  have h := MvPolynomial.le_totalDegree he
  have h' : e 0 + e 1 ≤ p.totalDegree := by
    simpa [Finsupp.sum_fintype] using h
  exact h'.trans hp

theorem statement (g : MvPolynomial (Fin 2) ℝ) (hg : g ≠ 0)
    (hdeg : g.totalDegree ≤ 3)
    (hvanish : ∀ P ∈ intersectionSet, P ≠ (0, 0) → eval ![P.1, P.2] g = 0) :
    eval ![(0 : ℝ), 0] g = 0 := by
  have _hg := hg
  have hW := weightedEval_eq_zero_of_degree_le g hdeg
  have hvals (x y : ℝ) (hx : x ∈ ({-1, 0, 1} : Finset ℝ))
      (hy : y ∈ ({-1, 0, 1} : Finset ℝ)) (hne : (x, y) ≠ (0, 0)) :
      eval ![x, y] g = 0 := by
    apply hvanish (x, y)
    · rw [intersectionSet_eq]
      exact ⟨hx, hy⟩
    · exact hne
  have h00 : eval ![(0 : ℝ), 0] g = 0 := by
    have hgrid :
        eval ![(-1 : ℝ), -1] g - 2 * eval ![(0 : ℝ), -1] g + eval ![(1 : ℝ), -1] g
          - 2 * eval ![(-1 : ℝ), 0] g + 4 * eval ![(0 : ℝ), 0] g
          - 2 * eval ![(1 : ℝ), 0] g + eval ![(-1 : ℝ), 1] g
          - 2 * eval ![(0 : ℝ), 1] g + eval ![(1 : ℝ), 1] g = 0 := hW
    have h1 := hvals (-1) (-1) (by simp) (by simp) (by norm_num)
    have h2 := hvals 0 (-1) (by simp) (by simp) (by norm_num)
    have h3 := hvals 1 (-1) (by simp) (by simp) (by norm_num)
    have h4 := hvals (-1) 0 (by simp) (by simp) (by norm_num)
    have h5 := hvals 1 0 (by simp) (by simp) (by norm_num)
    have h6 := hvals (-1) 1 (by simp) (by simp) (by norm_num)
    have h7 := hvals 0 1 (by simp) (by simp) (by norm_num)
    have h8 := hvals 1 1 (by simp) (by simp) (by norm_num)
    rw [h1, h2, h3, h4, h5, h6, h7, h8] at hgrid
    nlinarith
  exact h00

end ST_1_ex1_9b
