/- @problem
id:          NT-0270
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_9_13.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/280
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open scoped LSeries.notation

open Filter Topology


/-! ### Exercise 9.13 -/
namespace ENT_9_ex13

/-- **J&J Exercise 9.13.** "Let `ν(n)` denote the number of distinct primes
dividing `n` (for instance `ν(60) = 3`).  Show that
$\sum_{n=1}^{\infty}\nu(n)/n^{s}=\zeta(s)\sum_{p}1/p^{s}$, where `p` ranges over
the set of primes.  For which real `s` is this valid?"

`ν` is `ArithmeticFunction.cardDistinctFactors` (ω) in Mathlib.  The trailing
open-ended question has canonical answer: the identity is valid exactly on the
common half-line of convergence, real `s > 1`; we state validity for `1 < s` as
the formal content. -/
theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.cardDistinctFactors n : ℂ)) s
      = riemannZeta s * ∑' p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) := by
  let sC : ℂ := s
  have hsC : 1 < sC.re := by simpa [sC] using hs
  let q : ArithmeticFunction ℂ := ⟨fun n => if n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩
  let qf : ℕ → ℂ := q
  let oneSeq : ℕ → ℂ := fun _ => 1
  let zetaC : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let omegaC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.cardDistinctFactors n : ℂ), by simp⟩
  have hqf : toArithmeticFunction qf = q := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp [toArithmeticFunction, q]
    · simp [toArithmeticFunction, qf, hn]
  have honef : toArithmeticFunction oneSeq = zetaC := by
    ext n
    by_cases hn : n = 0 <;> simp [toArithmeticFunction, oneSeq, zetaC, hn,
      ArithmeticFunction.zeta]
  have hqzeta : q * zetaC = omegaC := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simp only [q, omegaC, ArithmeticFunction.coe_mk]
    have hcard : (ArithmeticFunction.cardDistinctFactors n : ℂ) = n.primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_apply]
      change (n.primeFactorsList.dedup.length : ℂ) = n.primeFactorsList.toFinset.card
      exact_mod_cast (List.card_toFinset n.primeFactorsList).symm
    rw [← Finset.sum_filter]
    rw [← Nat.primeFactors_eq_to_filter_divisors_prime]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard.symm
  have hcoef : qf ⍟ oneSeq = fun n => (ArithmeticFunction.cardDistinctFactors n : ℂ) := by
    ext n
    change (toArithmeticFunction qf * toArithmeticFunction oneSeq) n = omegaC n
    rw [hqf, honef, hqzeta]
  have hqsum : LSeries qf sC = ∑' p : Nat.Primes, (p : ℂ) ^ (-sC) := by
    rw [LSeries]
    have hterms : (fun n => LSeries.term qf sC n) =
        {n : ℕ | n.Prime}.indicator (fun n => (n : ℂ) ^ (-sC)) := by
      ext n
      by_cases hn : n.Prime
      · simp [LSeries.term, qf, q, hn, hn.ne_zero, ← Complex.cpow_neg]
      · simp [LSeries.term, qf, q, hn]
    rw [hterms, ← tsum_subtype]
    apply tsum_congr
    intro p
    simp
  have hqSummable : LSeriesSummable qf sC := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hsC
    intro n hn
    by_cases hp : n.Prime <;> simp [qf, q, hp]
  have honeSummable : LSeriesSummable oneSeq sC := LSeriesSummable_one_iff.mpr hsC
  have hone : LSeries oneSeq sC = riemannZeta sC := by
    simpa [oneSeq] using LSeries_one_eq_riemannZeta hsC
  calc
    LSeries (fun n => (ArithmeticFunction.cardDistinctFactors n : ℂ)) s =
        LSeries qf sC * LSeries oneSeq sC := by
          rw [← hcoef]
          exact LSeries_convolution' hqSummable honeSummable
    _ = riemannZeta s * ∑' p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) := by
          rw [hqsum, hone]
          simp [sC, mul_comm]

end ENT_9_ex13
