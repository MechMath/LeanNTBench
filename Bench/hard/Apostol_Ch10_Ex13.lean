/- @problem
id:          NT-0050
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch10_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/59
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.13 -/
namespace Apostol_Ch10_Ex13

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 13.  Let `p` be an odd prime.  For `(h, p) = 1` put
`S(h) = {hⁿ : 1 ≤ n ≤ p-1, (n, p-1) = 1}`.  (If `h` is a primitive root of `p`
the numbers in `S(h)` are distinct mod `p` — they are in fact the primitive
roots of `p`.)  Then there exists an integer `h`, *not* a primitive root of `p`,
such that the numbers in `S(h)` are distinct mod `p` if, and only if,
`p ≡ 3 (mod 4)`.

The distinctness of `S(h)` is expressed as: for exponents `n₁, n₂` in the index
set `{1 ≤ n ≤ p-1 : (n, p-1) = 1}`, `h^{n₁} ≡ h^{n₂} (mod p)` forces `n₁ = n₂`.

In LaTeX: `\bigl(\exists h,\ (h,p)=1,\ h \text{ not a primitive root of } p,\
S(h) \text{ distinct mod } p\bigr) \iff p \equiv 3 \pmod 4`.

(Apostol Ch.10, Ex. 13) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ (h : ℕ) (hcop : Nat.Coprime h p),
        (¬ IsPrimitiveRootMod p h hcop) ∧
        (∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ p - 1 → Nat.Coprime n₁ (p - 1) →
          1 ≤ n₂ → n₂ ≤ p - 1 → Nat.Coprime n₂ (p - 1) →
          h ^ n₁ ≡ h ^ n₂ [MOD p] → n₁ = n₂)) ↔
      p ≡ 3 [MOD 4] := by
  sorry

end Apostol_Ch10_Ex13
