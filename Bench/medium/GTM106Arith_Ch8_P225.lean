/- @problem
id:          NT-0177
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P225
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch8_P225.lean
status:      in-review
targets:     ext_formula_5_2, ext_formula_5_2_finite
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/187
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch8_P225


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## §VIII.5 Heights on Projective Space -/

/-- (P225, Formula 5.2, **Extension Formula**).  *Let `L/K/ℚ` be a tower of number
fields, and let `M_K`, `M_L` be complete sets of inequivalent absolute values on
`K`, `L`.  For `v ∈ M_K` with local degree `n_v = [K_v : ℚ_v]`,*
`∑_{w ∈ M_L, w | v} n_w = [L : K] · n_v`,
*where `w | v` means `w` restricted to `K` equals `v`.*

FIDELITY (audit / correction): the book's `M_K`, `M_L` are complete sets of
**all** places — finite *and* infinite — so Formula 5.2 ranges over both kinds.
We split it into two faithful companion theorems:

* `ext_formula_5_2` (this one) handles the **infinite** places: `n_v = mult v`
  via `InfinitePlace.mult`, `w | v` is `w.comap (algebraMap K L) = v`, and
  `[L:K]` is `Module.finrank K L`.
* `ext_formula_5_2_finite` (below) handles the **finite** places: a finite
  place of `K` is a nonzero prime (maximal) ideal `p` of `𝓞 K`, and the local
  degree of a place `P | p` is `e_P · f_P` (ramification × inertia), so the
  formula reads `∑_{P | p} e_P f_P = [L:K]` via `Ideal.sum_ramification_inertia`.

Together the two theorems state Formula 5.2 over all of `M_K`. -/
theorem ext_formula_5_2 (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : InfinitePlace K) :
    (∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, (w.mult : ℕ))
      = Module.finrank K L * v.mult := by
  sorry

/-- (P225, Formula 5.2, **Extension Formula** — finite-place analogue).  Companion
to `ext_formula_5_2` covering the **finite** places of the tower `L/K` of number
fields.  A finite place of `K` is a nonzero prime (maximal) ideal `p` of the ring
of integers `𝓞 K`; the places `P ∈ M_L` lying over it are the primes of `𝓞 L`
dividing `p` (`primesOverFinset p (𝓞 L)`), and the local degree of `P` is
`e_P · f_P` (ramification index times inertia degree).  Then
`∑_{P | p} e_P · f_P = [L : K]`, the finite-place form of Formula 5.2.

FIDELITY: this is Mathlib's fundamental identity `Ideal.sum_ramification_inertia`;
`e_P = p.ramificationIdx P`, `f_P = p.inertiaDeg P`, and `[L:K]` is
`Module.finrank K L`.  See the note on `ext_formula_5_2` for the split. -/
theorem ext_formula_5_2_finite (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ ⊥) :
    (∑ P ∈ primesOverFinset p (𝓞 L),
        p.ramificationIdx P * p.inertiaDeg P)
      = Module.finrank K L := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P225
