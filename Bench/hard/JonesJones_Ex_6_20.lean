/- @problem
id:          NT-0265
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.20
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_20.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/275
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_20



open scoped BigOperators


/-! ### Exercise 6.20 -/
namespace ENT_6_ex20

/-- A *Carmichael number* (book definition, quoted with Ex 6.20): a composite
integer `n` such that `a^(n-1) ≡ 1 (mod n)` for every `a ∈ U_n`, i.e. for
every integer `a` coprime to `n`. "Composite" = `1 < n` and `n` not prime. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : (ZMod n)ˣ, a ^ (n - 1) = 1

/-- (J&J Ex 6.20)
"Show that a Carmichael number must be a product of at least three distinct
primes." — i.e. `n` is squarefree with at least 3 distinct prime factors. -/
theorem statement (n : ℕ) (hn : IsCarmichael n) :
    Squarefree n ∧ 3 ≤ n.primeFactors.card := by
  sorry

end ENT_6_ex20

end JonesJones_Ex_6_20
