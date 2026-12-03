/- @problem
id:          NT-0037
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex18
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex18.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/46
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex18

/-- The value of a Dirichlet character `χ` mod `k` at a natural number `n`. -/
noncomputable def chiVal {k : ℕ} (χ : DirichletCharacter ℂ k) (n : ℕ) : ℂ :=
  χ (n : ZMod k)

/-- Exercise 6.18 (a). Let `f` be a Dirichlet character mod `k`. If `k` is
squarefree, then `k` is the smallest positive period of `f`: `f` is periodic
mod `k`, and `k ∣ k'` for every period `k'`.

(Apostol Ch.6, Ex. 18a) -/
theorem statement_a {k : ℕ} (hk : 0 < k) (hsqfree : Squarefree k)
    (χ : DirichletCharacter ℂ k) :
    (∀ m n : ℕ, m ≡ n [MOD k] → chiVal χ m = chiVal χ n) ∧
      (∀ k' : ℕ, 0 < k' →
        (∀ m n : ℕ, m ≡ n [MOD k'] → chiVal χ m = chiVal χ n) →
        k ∣ k') := by
  sorry

/-- Exercise 6.18 (b). Give an example of a Dirichlet character mod `k` for which
`k` is not the smallest positive period. (Existence: some modulus `k`, some
character `χ` mod `k`, and a smaller period `0 < k' < k` that is also a period
of `χ`.)

(Apostol Ch.6, Ex. 18b) -/
theorem statement_b :
    ∃ (k : ℕ) (_ : 0 < k) (χ : DirichletCharacter ℂ k) (k' : ℕ),
      0 < k' ∧ k' < k ∧
      (∀ m n : ℕ, m ≡ n [MOD k'] → chiVal χ m = chiVal χ n) := by
  sorry

end Apostol_Ch6_Ex18
