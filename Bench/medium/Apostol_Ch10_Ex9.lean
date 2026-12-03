/- @problem
id:          NT-0005
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/14
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.9 -/
namespace Apostol_Ch10_Ex9

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 9.  If `p` is an odd prime `> 3` then the product of the primitive
roots mod `p` is congruent to `1 (mod p)`.  We take the product over residue
representatives `1 ≤ a ≤ p - 1` that are primitive roots.

In LaTeX: `\prod_{\substack{1\le a\le p-1\\ a \text{ a primitive root}}} a
\equiv 1 \pmod p` for an odd prime `p > 3`.

(Apostol Ch.10, Ex. 9) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hp3 : 3 < p) :
    (∏ a ∈ (Finset.filter
        (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
        (Finset.Icc 1 (p - 1))), (a : ℤ)) ≡ 1 [ZMOD p] := by
  sorry

end Apostol_Ch10_Ex9
