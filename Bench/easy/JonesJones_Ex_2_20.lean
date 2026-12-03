/- @problem
id:          NT-0228
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 2.20
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_2_20.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/238
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_2_20



open scoped BigOperators


/-! ### Exercise 2.20 -/
namespace ENT_2_ex20

/-- (J&J, Ex 2.20, first part)
"Show that if $n, q \ge 1$ then the number of multiples of $q$ among
$1, 2, \ldots, n$ is $\lfloor n/q \rfloor$."

`n / q` is `ℕ`-division, which is exactly $\lfloor n/q \rfloor$. -/
theorem statement_a (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((Finset.Icc 1 n).filter fun m => q ∣ m).card = n / q := by
  sorry

/-- (J&J, Ex 2.20, second part)
"Hence show that if $p$ is prime and $p^e \,\Vert\, n!$, then
$e = \lfloor n/p \rfloor + \lfloor n/p^2 \rfloor + \lfloor n/p^3 \rfloor + \cdots$"
(Legendre's formula).  Here $p^e \Vert m$ means $p^e \mid m$ and
$p^{e+1} \nmid m$ (J&J §2.2).

The infinite sum has only finitely many non-zero terms; it is truncated at
$i = n$, which is safe since $p^i > n$ (hence $\lfloor n/p^i \rfloor = 0$)
for all $i > n$. -/
theorem statement_b (n p e : ℕ) (hp : Nat.Prime p)
    (hdvd : p ^ e ∣ Nat.factorial n) (hndvd : ¬ p ^ (e + 1) ∣ Nat.factorial n) :
    e = ∑ i ∈ Finset.Icc 1 n, n / p ^ i := by
  sorry

end ENT_2_ex20

end JonesJones_Ex_2_20
