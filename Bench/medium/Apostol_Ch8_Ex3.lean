/- @problem
id:          NT-0043
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/52
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.3 -/
namespace Apostol_Ch8_Ex3

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

/-- Ramanujan's sum
`c_k(n) = ∑_{m mod k, (m,k)=1} e^{2πi m n / k}`. -/
noncomputable def ramanujan (k : ℕ) (n : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range k).filter (fun m => Nat.gcd m k = 1), e ((m * n : ℝ) / k)

/-- The Mertens / Möbius partial sum `M(x) = ∑_{n ≤ x} μ(n)`, here for a natural bound. -/
noncomputable def M (x : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius j : ℂ)

/-- Exercise 8.3(a).  With `c_k(m)` Ramanujan's sum and `M(x) = ∑_{n ≤ x} μ(n)`,
`∑_{k=1}^{n} c_k(m) = ∑_{d ∣ m} d · M(n/d)`.

In LaTeX: `\sum_{k=1}^{n} c_k(m) = \sum_{d\mid m} d\,M\!\left(\dfrac{n}{d}\right)`.

(Apostol Ch.8, Ex. 3a) -/
theorem statement_a (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, ramanujan k (m : ℤ))
      = ∑ d ∈ Nat.divisors m, (d : ℂ) * M (n / d) := by
  sorry

/-- Exercise 8.3(b).  Using (a), `M(m) = m ∑_{d ∣ m} (μ(m/d)/d) ∑_{k=1}^{d} c_k(d)`.

In LaTeX:
`M(m) = m\sum_{d\mid m}\dfrac{\mu(m/d)}{d}\sum_{k=1}^{d} c_k(d)`.

(Apostol Ch.8, Ex. 3b) -/
theorem statement_b (m : ℕ) (hm : 1 ≤ m) :
    M m
      = (m : ℂ) *
          ∑ d ∈ Nat.divisors m,
            ((ArithmeticFunction.moebius (m / d) : ℂ) / (d : ℂ)) *
              ∑ k ∈ Finset.Icc 1 d, ramanujan k (d : ℤ) := by
  sorry

/-- Exercise 8.3(c).  `∑_{m=1}^{n} c_k(m) = ∑_{d ∣ k} d · μ(k/d) · ⌊n/d⌋`.

In LaTeX:
`\sum_{m=1}^{n} c_k(m) = \sum_{d\mid k} d\,\mu\!\left(\dfrac{k}{d}\right)
   \left\lfloor\dfrac{n}{d}\right\rfloor`.

(Apostol Ch.8, Ex. 3c) -/
theorem statement_c (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, ramanujan k (m : ℤ))
      = ∑ d ∈ Nat.divisors k,
          (d : ℂ) * (ArithmeticFunction.moebius (k / d) : ℂ) * ((n / d : ℕ) : ℂ) := by
  sorry

end Apostol_Ch8_Ex3
