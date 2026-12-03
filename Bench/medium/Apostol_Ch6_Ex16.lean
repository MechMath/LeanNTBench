/- @problem
id:          NT-0035
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex16
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex16.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/44
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex16

/-- The value of a Dirichlet character `χ` mod `k` at a natural number `n`,
i.e. `χ` evaluated at the residue class of `n`. -/
noncomputable def chiVal {k : ℕ} (χ : DirichletCharacter ℂ k) (n : ℕ) : ℂ :=
  χ (n : ZMod k)

/-- Exercise 6.16. If `χ` is a real-valued character mod `k` then `χ(n) = ±1`
or `0` for each `n`, so `S = ∑_{n=1}^{k} n χ(n)` is an integer. This exercise
shows `12 S ≡ 0 (mod k)`.

(a) If `(a,k) = 1` then `a χ(a) S ≡ S (mod k)`.
(b) Hence `12 S ≡ 0 (mod k)`.

Encoding: the real-integer values of `χ` are carried by `t : ℕ → ℤ` with
`(t n : ℂ) = χ(n)` (each `t n ∈ {-1,0,1}`); `S = ∑_{n=1}^{k} n · t n`.

(Apostol Ch.6, Ex. 16) -/
theorem statement {k : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ k)
    (t : ℕ → ℤ) (ht : ∀ n : ℕ, (t n : ℂ) = chiVal χ n)
    (S : ℤ) (hS : S = ∑ n ∈ Finset.Icc 1 k, (n : ℤ) * t n) :
    (∀ a : ℕ, Nat.Coprime a k → (a : ℤ) * t a * S ≡ S [ZMOD k]) ∧
      (12 * S ≡ 0 [ZMOD (k : ℤ)]) := by
  sorry

end Apostol_Ch6_Ex16
