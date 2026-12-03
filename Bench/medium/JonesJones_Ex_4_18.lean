/- @problem
id:          NT-0255
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.18
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_4_18.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/265
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_4_18



open scoped BigOperators


/-! ### Exercise 4.18 -/
namespace ENT_4_ex18

/-- The number of roots of the cyclotomic polynomial
$\Phi_q(x) = 1 + x + \cdots + x^{q-1}$ in `ZMod p` (distinct elements, i.e.
distinct congruence classes mod $p$). -/
noncomputable def numRoots (p q : ℕ) [Fact (Nat.Prime p)] : ℕ :=
  (Finset.univ.filter fun a : ZMod p => ∑ i ∈ Finset.range q, a ^ i = 0).card

/-- (J&J, Ex 4.18, case 1)
"Show that if $p$ and $q$ are primes, then the cyclotomic polynomial
$\Phi_q(x) = 1 + x + \cdots + x^{q-1}$ has $q - 1$ roots in $\mathbb{Z}_p$ if
$p \equiv 1$ mod $(q)$ …" -/
theorem statement_a (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h : p % q = 1) :
    numRoots p q = q - 1 := by
  sorry

/-- (J&J, Ex 4.18, case 2) "… has one if $p = q$ …" -/
theorem statement_b (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h : p = q) :
    numRoots p q = 1 := by
  sorry

/-- (J&J, Ex 4.18, case 3) "… and has none otherwise." -/
theorem statement_c (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h1 : p % q ≠ 1) (h2 : p ≠ q) :
    numRoots p q = 0 := by
  sorry

end ENT_4_ex18

end JonesJones_Ex_4_18
