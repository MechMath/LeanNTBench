/- @problem
id:          NT-0101
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/110
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch10_Ex9



universe u


/- ═══════════════ AM 10.9 — Hensel's lemma for a complete local ring ═══════════════ -/

namespace AM_10_ex9

open IsLocalRing Polynomial

/-- **A&M, Chapter 10, Exercise 9 (Hensel's lemma).** "Let `A` be a local ring,
`𝔪` its maximal ideal. Assume that `A` is `𝔪`-adically complete. For any
polynomial `f(x) ∈ A[x]`, let `f̄(x) ∈ (A/𝔪)[x]` denote its reduction mod `𝔪`.
Prove Hensel's lemma: if `f(x)` is monic of degree `n` and if there exist
coprime monic polynomials `ḡ(x), h̄(x) ∈ (A/𝔪)[x]` of degrees `r`, `n − r` with
`f̄(x) = ḡ(x)h̄(x)`, then we can lift `ḡ(x), h̄(x)` back to monic polynomials
`g(x), h(x) ∈ A[x]` such that `f(x) = g(x)h(x)`."

`𝔪`-adic completeness is `IsAdicComplete (maximalIdeal A) A` (Hausdorff and
complete, matching A&M's `A ≅ Â`); `A/𝔪` is `ResidueField A`; reduction mod
`𝔪` is `Polynomial.map (residue A)`; coprimality of `ḡ, h̄` is `IsCoprime`
(a Bézout identity in `(A/𝔪)[x]`, equivalent over the field `A/𝔪` to having
no common factor). The book's approximating sequences `g_k, h_k` with
`g_k h_k − f ∈ 𝔪^k A[x]` and `x^p = ā_p ḡ_k + b̄_p h̄_k` are its proof hint,
not part of the statement. -/
theorem statement (A : Type u) [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (f : Polynomial A) (n : ℕ) (hf : f.Monic) (hfdeg : f.natDegree = n)
    (r : ℕ) (hr : r ≤ n)
    (g₀ h₀ : Polynomial (ResidueField A))
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hg₀deg : g₀.natDegree = r) (hh₀deg : h₀.natDegree = n - r)
    (hcop : IsCoprime g₀ h₀)
    (hfac : f.map (residue A) = g₀ * h₀) :
    ∃ g h : Polynomial A, g.Monic ∧ h.Monic ∧
      g.map (residue A) = g₀ ∧ h.map (residue A) = h₀ ∧ f = g * h := by
  sorry

end AM_10_ex9

end AtiyahMacdonald_Ch10_Ex9
