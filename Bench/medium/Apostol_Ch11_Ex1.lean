/- @problem
id:          NT-0006
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex1.lean
status:      in-review
targets:     statement, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/15
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.1 -/
namespace Apostol_Ch11_Ex1

/-- Exercise 1. Derive the following identities, valid for `σ > 1`.

* (a) `ζ(s) = s ∫₁^∞ ⌊x⌋ · x^{-s-1} dx`.
* (b) `∑_p p^{-s} = s ∫₁^∞ π(x) · x^{-s-1} dx`, the sum extended over all primes,
  where `π(x)` is the number of primes `≤ x`.
* (c) `1/ζ(s) = s ∫₁^∞ M(x) · x^{-s-1} dx`, where `M(x) = ∑_{n≤x} μ(n)`.
* (d) `-ζ'(s)/ζ(s) = s ∫₁^∞ ψ(x) · x^{-s-1} dx`, where `ψ(x) = ∑_{n≤x} Λ(n)`.

In LaTeX, for `\sigma > 1`:
`\zeta(s)=s\int_{1}^{\infty}\lfloor x\rfloor\,x^{-s-1}\,dx`,
`\sum_{p}p^{-s}=s\int_{1}^{\infty}\pi(x)\,x^{-s-1}\,dx`,
`\zeta(s)^{-1}=s\int_{1}^{\infty}M(x)\,x^{-s-1}\,dx`,
`-\zeta'(s)/\zeta(s)=s\int_{1}^{\infty}\psi(x)\,x^{-s-1}\,dx`.

Part (e) (Dirichlet `L`-function) is stated separately as `statement_e`.

(Apostol Ch.11, Ex. 1) -/
theorem statement {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s
        = s * ∫ x in Set.Ici (1 : ℝ), (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) ∧
    ((∑' p : Nat.Primes, (p : ℂ) ^ (-s))
        = s * ∫ x in Set.Ici (1 : ℝ),
            (Nat.primeCounting ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) ∧
    ((riemannZeta s)⁻¹
        = s * ∫ x in Set.Ici (1 : ℝ),
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ))
              * (x : ℂ) ^ (-s - 1)) ∧
    (-deriv riemannZeta s / riemannZeta s
        = s * ∫ x in Set.Ici (1 : ℝ),
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ))
              * (x : ℂ) ^ (-s - 1)) := by
  sorry

/-- Exercise 1(e). For a Dirichlet character `χ mod k`:
`L(s, χ) = s ∫₁^∞ A(x) · x^{-s-1} dx`, where `A(x) = ∑_{n≤x} χ(n)`. The identity
holds for `σ > 1`, and is also valid for `σ > 0` when `χ` is nonprincipal.

In LaTeX: `L(s,\chi)=s\int_{1}^{\infty}A(x)\,x^{-s-1}\,dx`, `A(x)=\sum_{n\le x}\chi(n)`,
valid for `\sigma>1`, and for `\sigma>0` if `\chi` is nonprincipal.

(Apostol Ch.11, Ex. 1(e)) -/
theorem statement_e {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    (∀ s : ℂ, 1 < s.re →
        DirichletCharacter.LFunction χ s
          = s * ∫ x in Set.Ici (1 : ℝ),
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x : ℂ) ^ (-s - 1)) ∧
    (χ ≠ 1 → ∀ s : ℂ, 0 < s.re →
        DirichletCharacter.LFunction χ s
          = s * ∫ x in Set.Ici (1 : ℝ),
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x : ℂ) ^ (-s - 1)) := by
  sorry

end Apostol_Ch11_Ex1
