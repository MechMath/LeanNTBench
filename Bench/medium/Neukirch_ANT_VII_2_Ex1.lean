/- @problem
id:          NT-0364
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 2.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_2_Ex1.lean
status:      in-review
targets:     exercise_2_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/373
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_2_Ex1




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
          (k.choose i : ℂ) * def_2_8_generalizedBernoulli χ i * x ^ (k - i) := by sorry

end Neukirch.Chapter7.Section2

end Neukirch_ANT_VII_2_Ex1
