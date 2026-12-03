/- @problem
id:          NT-0036
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex17.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/45
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex17

/-- Exercise 6.17 (a). An arithmetical function `f` is periodic mod `k` if
`k > 0` and `f(m) = f(n)` whenever `m ≡ n (mod k)`; `k` is then a period of `f`.
If `f` is periodic mod `k`, then `f` has a smallest positive period `k₀`, and
`k₀ ∣ k'` for every period `k'`.

(Apostol Ch.6, Ex. 17a) -/
theorem statement_a (f : ℕ → ℂ) (k : ℕ) (hk : 0 < k)
    (hper : ∀ m n : ℕ, m ≡ n [MOD k] → f m = f n) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ (∀ m n : ℕ, m ≡ n [MOD k₀] → f m = f n) ∧
      (∀ k' : ℕ, 0 < k' → (∀ m n : ℕ, m ≡ n [MOD k'] → f m = f n) → k₀ ∣ k') := by
  sorry

/-- Exercise 6.17 (b). Let `f` be periodic and completely multiplicative, and
let `k` be the smallest positive period of `f`. Then `f(n) = 0` whenever
`(n,k) > 1`. (This shows that `f` is a Dirichlet character mod `k`.)

(Apostol Ch.6, Ex. 17b) -/
theorem statement_b (f : ℕ → ℂ) (k : ℕ) (hk : 0 < k)
    (hmul : ∀ m n : ℕ, f (m * n) = f m * f n)
    (hper : ∀ m n : ℕ, m ≡ n [MOD k] → f m = f n)
    (hmin : ∀ k' : ℕ, 0 < k' → (∀ m n : ℕ, m ≡ n [MOD k'] → f m = f n) → k ∣ k') :
    ∀ n : ℕ, 1 < Nat.gcd n k → f n = 0 := by
  sorry

end Apostol_Ch6_Ex17
