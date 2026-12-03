/- @problem
id:          NT-0040
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex15.lean
status:      in-review
targets:     statement_intro, statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/49
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.15 -/
namespace Apostol_Ch8_Ex15

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

/-- Ramanujan's sum `c_k(m) = ∑_{h mod k, (h,k)=1} e^{2πi m h / k}`. -/
noncomputable def ramanujan (k : ℕ) (m : ℤ) : ℂ :=
  ∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1), e ((h * m : ℝ) / k)

/-- The Kloosterman sum
`K(m, n; k) = ∑_{h mod k, (h,k)=1} e^{2πi (m·h + n·h') / k}`, where `h'` is the
reciprocal of `h` mod `k`.  The reciprocal data is supplied as a function
`hinv : ℕ → ℤ` with `h · (hinv h) ≡ 1 (mod k)` for `(h, k) = 1`. -/
noncomputable def kloosterman (k : ℕ) (m n : ℤ) (hinv : ℕ → ℤ) : ℂ :=
  ∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1),
    e (((m * h + n * hinv h : ℤ) : ℝ) / k)

/-- Exercise 8.15 (intro).  When `k ∣ n` the Kloosterman sum reduces to Ramanujan's
sum `c_k(m)`.

In LaTeX: if `k \mid n` then `K(m,n;k) = c_k(m)`.

(Apostol Ch.8, Ex. 15 intro) -/
theorem statement_intro (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hkn : (k : ℤ) ∣ n)
    (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = ramanujan k m := by
  sorry

/-- Exercise 8.15(a).  Symmetry of the Kloosterman sum: `K(m, n; k) = K(n, m; k)`.

In LaTeX: `K(m,n;k) = K(n,m;k)`.

(Apostol Ch.8, Ex. 15a) -/
theorem statement_a (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = kloosterman k n m hinv := by
  sorry

/-- Exercise 8.15(b).  `K(m, n; k) = K(1, m·n; k)` whenever `(m, k) = 1`.

In LaTeX: `K(m,n;k) = K(1,mn;k)` when `(m,k)=1`.

(Apostol Ch.8, Ex. 15b) -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hm : Int.gcd m k = 1)
    (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = kloosterman k 1 (m * n) hinv := by
  sorry

/-- Exercise 8.15(c).  Given `n, k₁, k₂` with `(k₁, k₂) = 1`, there exist integers
`n₁, n₂` with `n ≡ n₁ k₂² + n₂ k₁² (mod k₁ k₂)`, and then
`K(m, n; k₁ k₂) = K(m, n₁; k₁) · K(m, n₂; k₂)`.

In LaTeX: there exist `n_1, n_2` with `n \equiv n_1 k_2^2 + n_2 k_1^2 \pmod{k_1 k_2}`
and `K(m,n;k_1 k_2) = K(m,n_1;k_1)\,K(m,n_2;k_2)`.

(Apostol Ch.8, Ex. 15c) -/
theorem statement_c (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcop : Nat.Coprime k₁ k₂) (m n : ℤ)
    (hinv : ℕ → ℤ) (hinv₁ : ℕ → ℤ) (hinv₂ : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h (k₁ * k₂) = 1 →
        (h : ℤ) * hinv h ≡ 1 [ZMOD ((k₁ * k₂ : ℕ) : ℤ)])
    (hinv₁_spec : ∀ h, Nat.gcd h k₁ = 1 → (h : ℤ) * hinv₁ h ≡ 1 [ZMOD (k₁ : ℤ)])
    (hinv₂_spec : ∀ h, Nat.gcd h k₂ = 1 → (h : ℤ) * hinv₂ h ≡ 1 [ZMOD (k₂ : ℤ)]) :
    ∃ n₁ n₂ : ℤ,
      n ≡ n₁ * (k₂ : ℤ) ^ 2 + n₂ * (k₁ : ℤ) ^ 2 [ZMOD ((k₁ * k₂ : ℕ) : ℤ)] ∧
      kloosterman (k₁ * k₂) m n hinv
        = kloosterman k₁ m n₁ hinv₁ * kloosterman k₂ m n₂ hinv₂ := by
  sorry

end Apostol_Ch8_Ex15
