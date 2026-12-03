/- @problem
id:          NT-0257
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 5.13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_5_13.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/267
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 5.13 -/
namespace ENT_5_ex13

/-- (J&J, Ex 5.13)
"What form does the equation $\sum_{d \mid n} \phi(d) = n$ take if $n$ is a
prime-power $p^e$?"

Canonical answer: the divisors of $p^e$ are $1, p, p^2, \ldots, p^e$ and
$\phi(p^i) = p^{i-1}(p-1)$ for $i \ge 1$, so the equation takes the form
$$1 + (p-1) + p(p-1) + p^2(p-1) + \cdots + p^{e-1}(p-1) = p^e ,$$
i.e. the geometric telescoping identity.  Both conjuncts are stated: the
divisor sum equals the expanded form, and the expanded form equals $p^e$. -/
theorem statement (p e : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ (p ^ e).divisors, Nat.totient d
        = 1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1)) ∧
      1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1) = p ^ e := by
  have hsum : ∀ e : ℕ, 1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1) = p ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ e + 1)]
      have hsub : e + 1 - 1 = e := by omega
      rw [hsub]
      have hp1 : 1 ≤ p := by exact hp.one_le
      calc
        1 + (∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1) + p ^ e * (p - 1)) =
            (1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1)) + p ^ e * (p - 1) := by omega
        _ = p ^ e + p ^ e * (p - 1) := by rw [ih]
        _ = p ^ (e + 1) := by
          rw [pow_succ]
          calc
            p ^ e + p ^ e * (p - 1) = p ^ e * (1 + (p - 1)) := by ring
            _ = p ^ e * p := by congr 1; omega
  constructor
  · rw [Nat.sum_totient]
    exact (hsum e).symm
  · exact hsum e

end ENT_5_ex13
