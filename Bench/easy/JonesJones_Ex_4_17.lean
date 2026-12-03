/- @problem
id:          NT-0232
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.17
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_4_17.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/242
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_4_17



open scoped BigOperators


/-! ### Exercise 4.17 -/
namespace ENT_4_ex17

/-- A function $f : \mathbb{Z}_p \to \mathbb{Z}_p$ is a *polynomial function*
if there is a polynomial $g(x)$ with integer coefficients such that
$f(x) = g(x)$ in $\mathbb{Z}_p$ for all $x \in \mathbb{Z}_p$ (J&J, Ex 4.17;
$\mathbb{Z}_p$ is the book's notation for the ring `ZMod p` of integers
mod $(p)$, not the p-adic integers). -/
def IsPolynomialFunction (p : ℕ) (f : ZMod p → ZMod p) : Prop :=
  ∃ g : Polynomial ℤ, ∀ x : ZMod p, f x = Polynomial.eval₂ (Int.castRingHom (ZMod p)) x g

/-- (J&J, Ex 4.17, first part)
"Show that there are exactly $p^p$ polynomial functions
$\mathbb{Z}_p \to \mathbb{Z}_p$."  ($p$ prime.) -/
theorem statement_a (p : ℕ) (hp : Nat.Prime p) :
    Nat.card {f : ZMod p → ZMod p // IsPolynomialFunction p f} = p ^ p := by
  sorry

/-- (J&J, Ex 4.17, second part)
"…and deduce that every function $\mathbb{Z}_p \to \mathbb{Z}_p$ is a
polynomial function." -/
theorem statement_b (p : ℕ) (hp : Nat.Prime p) (f : ZMod p → ZMod p) :
    IsPolynomialFunction p f := by
  sorry

end ENT_4_ex17

end JonesJones_Ex_4_17
