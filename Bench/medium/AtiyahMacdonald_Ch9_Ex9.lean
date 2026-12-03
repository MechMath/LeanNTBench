/- @problem
id:          NT-0096
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/AtiyahMacdonald_Ch9_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/105
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch9_Ex9



universe u


/- ═══════════════ AM 9.9 — Chinese Remainder Theorem in a Dedekind domain ═══════════════ -/

namespace AM_9_ex9

/-- **A&M, Chapter 9, Exercise 9 (Chinese Remainder Theorem).** "Let
`𝔞₁, …, 𝔞ₙ` be ideals and let `x₁, …, xₙ` be elements in a Dedekind domain
`A`. Then the system of congruences `x ≡ xᵢ (mod 𝔞ᵢ)` (`1 ≤ i ≤ n`) has a
solution `x` in `A` ⟺ `xᵢ ≡ xⱼ (mod 𝔞ᵢ + 𝔞ⱼ)` whenever `i ≠ j`."

Congruence `x ≡ y (mod 𝔞)` is rendered as `x - y ∈ 𝔞`. -/
theorem statement (A : Type u) [CommRing A] [IsDedekindDomain A]
    (n : ℕ) (a : Fin n → Ideal A) (x : Fin n → A) :
    (∃ z : A, ∀ i, z - x i ∈ a i) ↔
      ∀ i j, i ≠ j → x i - x j ∈ a i + a j := by
  sorry

end AM_9_ex9

end AtiyahMacdonald_Ch9_Ex9
