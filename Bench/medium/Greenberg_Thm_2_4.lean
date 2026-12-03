/- @problem
id:          NT-0220
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Thm.2.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Thm_2_4.lean
status:      in-review
targets:     thm_2_4_i, thm_2_4_ii, thm_2_4_im_kappa
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/230
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Thm_2_4


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

section Greenberg_2_4

/-- **Theorem 2.4 (i).** If `E` is an elliptic curve over an algebraic extension
`K_v` of `ℚ_l` with `l` a prime, `l ≠ p`, then `E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`.

We model `E(K_v) ⊗ (ℚ_p/ℤ_p)` as a `p`-primary abelian group equipped with the
hypothesis that it is the `ℤ_p`-tensor of the Mordell–Weil group of a curve over
an `l`-adic field (`l ≠ p`); the conclusion is that it is the trivial group. -/
theorem thm_2_4_i {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hlp : l ≠ p)
    (Kv : Type) [Field Kv] [Algebra ℚ_[l] Kv] [Algebra.IsAlgebraic ℚ_[l] Kv]
    (W : WeierstrassCurve.Affine Kv)
    [W.IsElliptic]
    (EKvQZp : Type) [AddCommGroup EKvQZp]
    -- `EKvQZp = E(K_v) ⊗_ℤ (ℚ_p/ℤ_p)`:
    (hiso : Nonempty (EKvQZp ≃+ (W.Point ⊗[ℤ] QpZp p))) :
    Subsingleton EKvQZp := by
  sorry

/-- **Theorem 2.4 (ii).** If `E` is an elliptic curve over `K_v = ℝ` or
`K_v = ℂ`, then `E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`. -/
theorem thm_2_4_ii {p : ℕ} [Fact p.Prime]
    (Kv : Type) [Field Kv] (hKv : Nonempty (Kv ≃+* ℝ) ∨ Nonempty (Kv ≃+* ℂ))
    (W : WeierstrassCurve.Affine Kv) [W.IsElliptic]
    (EKvQZp : Type) [AddCommGroup EKvQZp]
    (hiso : Nonempty (EKvQZp ≃+ (W.Point ⊗[ℤ] QpZp p))) :
    Subsingleton EKvQZp := by
  sorry

/-- **Theorem 2.4 (consequence).** Whenever `v ∤ p`, `im(κ_v) = 0`: since
`E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`, the local condition at such `v` is that the
restriction `[φ]|_{G_{K_v}}` is trivial in `H¹(K_v, E[p^∞])`. -/
theorem thm_2_4_im_kappa {p : ℕ} [Fact p.Prime] {EKvQZp H1E : Type}
    [AddCommGroup EKvQZp] [AddCommGroup H1E] (kappaLoc : EKvQZp →+ H1E)
    (hvanish : Subsingleton EKvQZp) :
    kappaLoc.range = (⊥ : AddSubgroup H1E) := by
  sorry

end Greenberg_2_4

end Greenberg.IwasawaBenchmark

end Greenberg_Thm_2_4
