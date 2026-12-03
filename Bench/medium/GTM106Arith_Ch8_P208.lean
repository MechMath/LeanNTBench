/- @problem
id:          NT-0175
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P208
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch8_P208.lean
status:      in-review
targets:     lem_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/185
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch8_P208


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## Notation and basic objects

`K` is a field (a number field where the book requires one) and `E = W` an
elliptic curve `W : WeierstrassCurve K` with `[W.IsElliptic]`.  We record the
group of `K`-rational points, the multiplication-by-`m` image `mE(K)`, and the
quotient `E(K)/mE(K)`. -/

section Setup

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- `E(K)`: the group of `K`-rational points of `E = W` (the nonsingular affine
points together with the point at infinity `O = 0`), an `AddCommGroup`. -/
abbrev PointK : Type _ := W.toAffine.Point

/-- `mE(K)`: the image of the multiplication-by-`m` endomorphism on `E(K)`. -/
noncomputable def mulImage (m : ℤ) : AddSubgroup (PointK W) :=
  (zsmulAddGroupHom (α := PointK W) m).range

/-- `E(K)/mE(K)`, the principal object of the weak Mordell–Weil theorem. -/
abbrev QuotMul (m : ℤ) : Type _ := PointK W ⧸ mulImage W m

end Setup

/-! ## §VIII.1 The Weak Mordell–Weil Theorem -/

/-- (P208, Lemma 1.1, **Weak Mordell–Weil Theorem** / reduction lemma).
*Let `L/K` be a finite Galois extension of number fields.  If `E(L)/mE(L)` is
finite, then `E(K)/mE(K)` is also finite.*

Here `E(L)` is the point group over the intermediate field `L` (a `K`-algebra,
with the curve base-changed), `mE(L)` is the image of multiplication by `m`, and
the quotient `E(K)/mE(K) = QuotMul W m` is the genuine cokernel of `[m]`.

FIDELITY (2026-10-19): Silverman VIII.1, printed p.208 (PDF p.226),
Theorem 1.1 fixes E/K to be an elliptic curve, and the following sentence
retains this standing hypothesis for Lemma 1.1.1. The explicit IsElliptic
binder below restores that source assumption omitted in the previous encoding.

FIDELITY (audit / correction): the chapter file's `lem_1_1_1` stated this for an
arbitrary `Field K` (no `NumberField K`), whereas the book's Lemma 1.1 is about a
finite Galois extension *of number fields*; we restore `[NumberField K]` so the
hypothesis matches the book exactly (`L`, being a finite extension of the number
field `K`, is then automatically a number field). -/
theorem lem_1_1
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {m : ℤ}
    (hL : Finite ((W.baseChange L).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (W.baseChange L).toAffine.Point) m).range)) :
    Finite (QuotMul W m) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P208
