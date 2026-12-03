/- @problem
id:          NT-0053
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex22
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch12_Ex22.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/62
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Complex HurwitzZeta
open scoped Real

/-! ## Exercise 22 (Apostol Ch. 12, Ex. 22) -/

namespace Apostol_Ch12_Ex22

noncomputable section

/-- **Apostol Ch. 12, Ex. 22 (a).**
Let `χ` be any nonprincipal character mod `k` and `S(x) = ∑_{n ≤ x} χ(n)`.
If `N ≥ 1` and `σ > 0`, then
`L(s,χ) = ∑_{n=1}^{N} χ(n)/nˢ + s ∫_N^∞ (S(x) - S(N))/x^{s+1} dx`.

`S` is fixed to be the partial-sum function of `χ` by hypothesis `hS`. -/
theorem statement_a {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ) (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s) +
        s * ∫ x in Set.Ioi (N : ℝ), (S x - S N) / (x : ℂ) ^ (s + 1) := by
  sorry

/-- **Apostol Ch. 12, Ex. 22 (b).**
If `s = σ + it` with `σ ≥ δ > 0` and `|t| ≥ 0`, then (using part (a)) there is a
constant `A(δ)`, depending only on `δ`, such that, if `δ < 1`,
`|L(s,χ)| ≤ A(δ) · B(k) · (|t| + 1)^{1-δ}`,
where `B(k)` is an upper bound for `|S(x)|`.

The constant `A` is uniform (chosen first, valid for every modulus `k`, every
nonprincipal character `χ`, every bound `B` for `|S|`, and every `s` with
`σ ≥ δ`); the partial-sum function `S` and its bound `B` are quantified after `A`
so that no spurious `∀ → ∃` scoping weakens the statement. -/
theorem statement_b (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ (B : ℝ) (S : ℝ → ℂ),
        (∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) →
        (∀ x : ℝ, ‖S x‖ ≤ B) →
        ∀ s : ℂ, δ ≤ s.re →
          ‖DirichletCharacter.LFunction χ s‖ ≤
            A * B * (|s.im| + 1) ^ (1 - δ) := by
  sorry

/-- **Apostol Ch. 12, Ex. 22 (c).**
For some constant `A > 0` we have
`|L(s,χ)| ≤ A log k`   if   `σ ≥ 1 - 1/log k`   and   `0 ≤ |t| ≤ 2`.

The constant `A` is uniform across all moduli `k ≥ 2` and all nonprincipal
characters `χ` mod `k`. -/
theorem statement_c :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 → 2 ≤ k →
      ∀ s : ℂ, 1 - 1 / Real.log k ≤ s.re → |s.im| ≤ 2 →
        ‖DirichletCharacter.LFunction χ s‖ ≤ A * Real.log k := by
  sorry

end

end Apostol_Ch12_Ex22
