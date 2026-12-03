/- @problem
id:          NT-0248
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.11
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_9_11.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/258
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.11 -/
namespace ENT_9_ex11

/-- **J&J Exercise 9.11.** "Express $\sum_{n=1}^{\infty}\sigma_{k}(n)/n^{s}$ in
terms of the Riemann zeta function, where $\sigma_{k}(n)=\sum_{d\mid n}d^{k}$."

The exercise is open-ended ("express …"); the canonical answer is
$\sum_{n\ge 1}\sigma_{k}(n)/n^{s}=\zeta(s)\,\zeta(s-k)$, valid for real
`s > k + 1`, which is what we state as the formal content. -/
theorem statement (k : ℕ) (s : ℝ) (hs : (k : ℝ) + 1 < s) :
    LSeries (fun n => (ArithmeticFunction.sigma k n : ℂ)) s
      = riemannZeta s * riemannZeta ((s : ℂ) - (k : ℂ)) := by
  let zetaC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.zeta n : ℂ), by simp⟩
  let powC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.pow k n : ℂ), by simp⟩
  let sigmaC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.sigma k n : ℂ), by simp⟩
  have hprod : zetaC * powC = sigmaC := by
    ext n
    simp [zetaC, powC, sigmaC, ← ArithmeticFunction.zeta_mul_pow_eq_sigma]
  have hs' : 1 < ((s : ℂ) - (k : ℂ)).re := by
    simp
    exact by linarith
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) (s : ℂ) := by
    apply (LSeriesSummable_congr (s := (s : ℂ)) ?_).mpr
    · exact LSeriesSummable_one_iff.mpr (by simp; linarith)
    · intro n hn
      simp [ArithmeticFunction.zeta_apply, hn]
  have hp : LSeriesSummable (fun n => (ArithmeticFunction.pow k n : ℂ)) (s : ℂ) := by
    change Summable (LSeries.term (fun n => (ArithmeticFunction.pow k n : ℂ)) (s : ℂ))
    have hbase : Summable (LSeries.term (fun _ : ℕ => (1 : ℂ)) ((s : ℂ) - (k : ℂ))) :=
      LSeriesSummable_one_iff.mpr hs'
    apply hbase.congr
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [ArithmeticFunction.pow_apply, if_neg (by simp [hn] : ¬(k = 0 ∧ n = 0)), Nat.cast_pow]
      rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
      field_simp
      rw [Complex.cpow_natCast]
  have hLpow : LSeries (fun n => (ArithmeticFunction.pow k n : ℂ)) (s : ℂ)
      = LSeries (fun _ : ℕ => (1 : ℂ)) ((s : ℂ) - (k : ℂ)) := by
    change (∑' n, LSeries.term (fun n => (ArithmeticFunction.pow k n : ℂ)) (s : ℂ) n) = _
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [ArithmeticFunction.pow_apply, if_neg (by simp [hn] : ¬(k = 0 ∧ n = 0)), Nat.cast_pow]
      rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
      field_simp
      rw [Complex.cpow_natCast]
  have hmult : LSeries (fun n => (ArithmeticFunction.sigma k n : ℂ)) (s : ℂ)
      = LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) (s : ℂ) *
        LSeries (fun n => (ArithmeticFunction.pow k n : ℂ)) (s : ℂ) := by
    change LSeries (fun n => sigmaC n) (s : ℂ) = _
    rw [← hprod]
    exact ArithmeticFunction.LSeries_mul' hz hp
  calc
    LSeries (fun n => (ArithmeticFunction.sigma k n : ℂ)) s = _ := by
      exact hmult
    _ = riemannZeta s * riemannZeta ((s : ℂ) - (k : ℂ)) := by
      rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (s := (s : ℂ)) (by simp; linarith), hLpow]
      exact congrArg (fun z : ℂ => riemannZeta (s : ℂ) * z)
        (LSeries_one_eq_riemannZeta hs')

end ENT_9_ex11
