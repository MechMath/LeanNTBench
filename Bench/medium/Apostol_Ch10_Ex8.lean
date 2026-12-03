/- @problem
id:          NT-0004
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/13
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.8 -/
namespace Apostol_Ch10_Ex8

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`, i.e. the least positive `f`
with `a ^ f ≡ 1 (mod m)`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 8.  The sum of the primitive roots mod `p` is congruent to
`μ(p-1) (mod p)`.  We sum the residue representatives `1 ≤ a ≤ p - 1` that are
primitive roots, and `μ` is the Möbius function.

In LaTeX: `\sum_{\substack{1\le a\le p-1\\ a \text{ a primitive root}}} a
\equiv \mu(p-1) \pmod p`.

(Apostol Ch.10, Ex. 8) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∑ a ∈ (Finset.filter
        (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
        (Finset.Icc 1 (p - 1))), (a : ℤ)) ≡
      ArithmeticFunction.moebius (p - 1) [ZMOD p] := by
  sorry

end Apostol_Ch10_Ex8
