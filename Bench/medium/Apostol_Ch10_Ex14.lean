/- @problem
id:          NT-0002
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex14
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/11
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.14 -/
namespace Apostol_Ch10_Ex14

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 14.  Let `m > 1` and let `p₁, …, p_k` be the distinct prime divisors
of `φ(m)`.  If `(g, m) = 1` then `g` is a primitive root of `m` if, and only if,
`g` does not satisfy any of the congruences `g^{φ(m)/pᵢ} ≡ 1 (mod m)`
(`i = 1, …, k`).

The set of distinct prime divisors of `φ(m)` is `(Nat.totient m).primeFactors`.

In LaTeX: for `(g,m)=1`, `g` is a primitive root of `m` `\iff`
`g^{\varphi(m)/p} \not\equiv 1 \pmod m` for every prime `p \mid \varphi(m)`.

(Apostol Ch.10, Ex. 14) -/
theorem statement (m : ℕ) (hm : 1 < m) (g : ℕ) (hcop : Nat.Coprime g m) :
    IsPrimitiveRootMod m g hcop ↔
      ∀ p ∈ (Nat.totient m).primeFactors,
        ¬ (g ^ (Nat.totient m / p) ≡ 1 [MOD m]) := by
  sorry

end Apostol_Ch10_Ex14
