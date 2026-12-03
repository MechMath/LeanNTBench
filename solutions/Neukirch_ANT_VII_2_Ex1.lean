/- @problem
id:          NT-0364
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 2.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_2_Ex1.lean
status:      staging
targets:     exercise_2_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/373
upstream:
reviewed_by:
defects:
-/
import Mathlib



namespace Neukirch.Chapter7.Section2

open scoped Classical Real Complex
open Complex DirichletCharacter

/-- (Notation) A Dirichlet character `χ mod m` with complex values, identified
with Mathlib's `DirichletCharacter ℂ m = MulChar (ZMod m) ℂ`.  Its values on
units lie on the unit circle and `χ 0 = 0` for `m ≠ 1`, matching Neukirch's
`χ : (ℤ/mℤ)* → S¹` extended by `0`. -/
abbrev DirichletChar (m : ℕ) := DirichletCharacter ℂ m

/-- The denominator-stem `D̄ = (e^{mt}-1)/t` as a power series: its `n`-th
coefficient is `[tⁿ⁺¹](e^{mt}-1)`.  Its constant term is `m ≠ 0`, so `D̄` is a
unit in `PowerSeries ℂ`. -/
noncomputable def def_2_8_denomStem (m : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff (n + 1) (PowerSeries.rescale (m : ℂ) (PowerSeries.exp ℂ) - 1)

/-- The generating power series `Fχ(t) = ∑_{a=1}^{m} χ(a) t e^{at}/(e^{mt}-1)`,
realized as `∑_{a∈range m} χ(a) · e^{at} · D̄⁻¹` (indices `a = 0,…,m-1`; the
`a = 0` summand uses `χ(0) = 0` for `m ≠ 1`, so this matches `∑_{a=1}^{m}`). -/
noncomputable def def_2_8_genBernoulliSeries {m : ℕ} (χ : DirichletChar m) : PowerSeries ℂ :=
  ∑ a ∈ Finset.range m,
    χ ((a : ℕ) : ZMod m) •
      (PowerSeries.rescale (a : ℂ) (PowerSeries.exp ℂ) * (def_2_8_denomStem m)⁻¹)

/-- (p.441 / 2.9) The **generalized Bernoulli numbers** `B_{k,χ}` of a Dirichlet
character `χ mod m`, defined by the generating function
`Fχ(t) = ∑_{a=1}^{m} χ(a) t e^{at}/(e^{mt}-1) = ∑_{k≥0} B_{k,χ} tᵏ/k!`.
We set `B_{k,χ} = k! · [tᵏ] Fχ`. -/
noncomputable def def_2_8_generalizedBernoulli {m : ℕ} (χ : DirichletChar m) (k : ℕ) : ℂ :=
  (k.factorial : ℂ) * PowerSeries.coeff k (def_2_8_genBernoulliSeries χ)

/-- Generating function `Fχ(t,x) = ∑_{a=1}^{m} χ(a) t e^{(a+x)t}/(e^{mt}-1)` for
the Bernoulli polynomials; `x ∈ ℂ` is an extra evaluation point.  Realized as a
`PowerSeries ℂ` in `t` by the same cancellation as for `B_{k,χ}`:
`= ∑_a χ(a) e^{(a+x)t} · D̄⁻¹` with `D̄ = (e^{mt}-1)/t`. -/
noncomputable def def_ex1_bernoulliPolySeries {m : ℕ} (χ : DirichletChar m) (x : ℂ) :
    PowerSeries ℂ :=
  ∑ a ∈ Finset.range m,
    χ ((a : ℕ) : ZMod m) •
      (PowerSeries.rescale ((a : ℂ) + x) (PowerSeries.exp ℂ) * (def_2_8_denomStem m)⁻¹)

/-- (Exercise 1) The **Bernoulli polynomials** `B_{k,χ}(x)` of `χ`, defined by
`Fχ(t,x) = ∑_{a=1}^{m} χ(a) t e^{(a+x)t}/(e^{mt}-1) = ∑_{k≥0} B_{k,χ}(x) tᵏ/k!`,
evaluated at `x ∈ ℂ`.  We set `B_{k,χ}(x) = k! · [tᵏ] Fχ(·,x)`. -/
noncomputable def def_ex1_bernoulliPoly {m : ℕ} (χ : DirichletChar m)
    (k : ℕ) (x : ℂ) : ℂ :=
  (k.factorial : ℂ) * PowerSeries.coeff k (def_ex1_bernoulliPolySeries χ x)

/-- (Exercise 1) `B_{k,χ}(0) = B_{k,χ}` and the binomial expansion
`B_{k,χ}(x) = ∑_{i=0}^{k} (k choose i) B_{i,χ} x^{k-i}`. -/
theorem exercise_2_1 {m : ℕ} [NeZero m] (χ : DirichletChar m) (k : ℕ) (x : ℂ) :
    def_ex1_bernoulliPoly χ k 0 = def_2_8_generalizedBernoulli χ k ∧
      def_ex1_bernoulliPoly χ k x =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * def_2_8_generalizedBernoulli χ i * x ^ (k - i) := by
  constructor
  · simp [def_ex1_bernoulliPoly, def_ex1_bernoulliPolySeries,
      def_2_8_generalizedBernoulli, def_2_8_genBernoulliSeries]
  · have hseries : def_ex1_bernoulliPolySeries χ x =
        def_2_8_genBernoulliSeries χ * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
      unfold def_ex1_bernoulliPolySeries def_2_8_genBernoulliSeries
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← PowerSeries.exp_mul_exp_eq_exp_add]
      simp only [PowerSeries.smul_eq_C_mul]
      ring
    have hcoeff := congrArg (PowerSeries.coeff k) hseries
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_inv₀,
      map_natCast, one_div] at hcoeff
    rw [def_ex1_bernoulliPoly, hcoeff]
    unfold def_2_8_generalizedBernoulli
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
    have hf : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hj : ((k - i).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k - i)
    have hrel : (k.factorial : ℂ) * ((k - i).factorial : ℂ)⁻¹ =
        (k.choose i : ℂ) * (i.factorial : ℂ) := by
      calc
        (k.factorial : ℂ) * ((k - i).factorial : ℂ)⁻¹ =
            ((k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ)) *
              ((k - i).factorial : ℂ)⁻¹ := by rw [hf]
        _ = (k.choose i : ℂ) * (i.factorial : ℂ) := by field_simp
    calc
      _ = ((PowerSeries.coeff i (def_2_8_genBernoulliSeries χ)) * x ^ (k - i)) *
          ((k.factorial : ℂ) * ((k - i).factorial : ℂ)⁻¹) := by ring
      _ = ((PowerSeries.coeff i (def_2_8_genBernoulliSeries χ)) * x ^ (k - i)) *
          ((k.choose i : ℂ) * (i.factorial : ℂ)) := by rw [hrel]
      _ = (k.choose i : ℂ) * ((i.factorial : ℂ) *
          PowerSeries.coeff i (def_2_8_genBernoulliSeries χ)) * x ^ (k - i) := by ring

end Neukirch.Chapter7.Section2
