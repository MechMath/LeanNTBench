/- @problem
id:          NT-0232
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.17
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_4_17.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/242
upstream:
reviewed_by:
defects:
-/
import Mathlib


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

private theorem every_function_polynomial (p : ℕ) (hp : Nat.Prime p)
    (f : ZMod p → ZMod p) : IsPolynomialFunction p f := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨Nat.ne_of_gt hp.pos⟩
  let P : Polynomial (ZMod p) := Lagrange.interpolate Finset.univ id f
  have hinj : Set.InjOn (id : ZMod p → ZMod p) (↑(Finset.univ : Finset (ZMod p))) := by
    intro x y _ _ h
    exact h
  have hP : ∀ x : ZMod p, P.eval x = f x := by
    intro x
    exact Lagrange.eval_interpolate_at_node (r := f) hinj (Finset.mem_univ x)
  obtain ⟨g, hg⟩ := Polynomial.map_surjective
    (f := Int.castRingHom (ZMod p)) ZMod.intCast_surjective P
  refine ⟨g, ?_⟩
  intro x
  rw [Polynomial.eval₂_eq_eval_map, hg, hP]

/-- (J&J, Ex 4.17, first part)
"Show that there are exactly $p^p$ polynomial functions
$\mathbb{Z}_p \to \mathbb{Z}_p$."  ($p$ prime.) -/
theorem statement_a (p : ℕ) (hp : Nat.Prime p) :
    Nat.card {f : ZMod p → ZMod p // IsPolynomialFunction p f} = p ^ p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨Nat.ne_of_gt hp.pos⟩
  let e : {f : ZMod p → ZMod p // IsPolynomialFunction p f} ≃ (ZMod p → ZMod p) :=
    Equiv.ofBijective Subtype.val ⟨
      (fun a b h => Subtype.ext h),
      (fun f => ⟨⟨f, every_function_polynomial p hp f⟩, rfl⟩)⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod]

/-- (J&J, Ex 4.17, second part)
"…and deduce that every function $\mathbb{Z}_p \to \mathbb{Z}_p$ is a
polynomial function." -/
theorem statement_b (p : ℕ) (hp : Nat.Prime p) (f : ZMod p → ZMod p) :
    IsPolynomialFunction p f := by
  exact every_function_polynomial p hp f

end ENT_4_ex17
