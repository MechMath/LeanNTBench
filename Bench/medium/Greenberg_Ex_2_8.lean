/- @problem
id:          NT-0218
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_2_8.lean
status:      in-review
targets:     ex_2_8
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/228
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_2_8


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- Interface for the global-to-local Kummer setup of Exercise 2.8, for `E/ℚ`
with `EQrank = rank_ℤ E(ℚ)`.  `H1Q` models `H¹(ℚ, E[p^∞])`, `H1loc v` models
`H¹(ℚ_l, E[p^∞])` for the primes `l` indexed by `ι`, and `res v` the restriction
maps; `MWQp` models `E(ℚ) ⊗ (ℚ_p/ℤ_p)`, `kappa` the global Kummer map, and `v0`
the index of the prime `p` itself.  The fields axiomatize the standard facts the
book's hint invokes (continuous Galois cohomology and Kummer theory for `E` are
absent from Mathlib v4.29.1):

* `mw_iso` — `E(ℚ) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{rank_ℤ E(ℚ)}` (Mordell–Weil
  theorem plus right-exactness of `⊗`: torsion dies in the tensor product);
* `kappa_inj` — the global Kummer map
  `κ : E(ℚ) ⊗ (ℚ_p/ℤ_p) → H¹(ℚ, E[p^∞])` is injective (exactness of the
  Kummer sequence (2.2));
* `res_vanish` — for every prime `l ≠ p`, the composite `res_l ∘ κ` vanishes:
  it factors through the local Kummer image `im(κ_l)`, which is `0` by
  Theorem 2.4;
* `res_p_bounded` — at `v0 = p`, the composite `res_p ∘ κ` lands in a subgroup
  `D ≅ ℚ_p/ℤ_p` of `H¹(ℚ_p, E[p^∞])`: it factors through
  `im(κ_p) ≅ E(ℚ_p) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{[ℚ_p:ℚ_p]} = ℚ_p/ℤ_p`
  (Lutz's theorem, (2.5)).

The conclusion of the exercise is derivable from these fields: composing `κ`
with `res_{v0}` gives, through `D ≅ ℚ_p/ℤ_p`, a homomorphism
`(ℚ_p/ℤ_p)^{EQrank} → ℚ_p/ℤ_p` with `EQrank ≥ 3`, whose kernel is infinite
(corank ≥ 2); `κ` embeds that kernel into
`ker(H¹(ℚ, E[p^∞]) → ∏_l H¹(ℚ_l, E[p^∞]))` by `res_vanish`.  It is not itself
a field. -/
structure GlobalLocalKummerData (p : ℕ) [Fact p.Prime] (EQrank : ℕ) {ι : Type}
    (H1Q : Type) [AddCommGroup H1Q] (H1loc : ι → Type)
    [∀ l, AddCommGroup (H1loc l)] (res : ∀ l, H1Q →+ H1loc l)
    (MWQp : Type) [AddCommGroup MWQp] (kappa : MWQp →+ H1Q) (v0 : ι) : Prop where
  mw_iso : Nonempty (MWQp ≃+ (Fin EQrank → QpZp p))
  kappa_inj : Function.Injective kappa
  res_vanish : ∀ v : ι, v ≠ v0 → ∀ x : MWQp, res v (kappa x) = 0
  res_p_bounded : ∃ D : AddSubgroup (H1loc v0),
    Nonempty (D ≃+ QpZp p) ∧ ∀ x : MWQp, res v0 (kappa x) ∈ D

section Greenberg_2_8

/-- **Exercise 2.8 (infinite kernel when rank ≥ 3).** If `E/ℚ` has
`rank_ℤ E(ℚ) ≥ 3`, then for every prime `p`,
`ker( H¹(ℚ, E[p^∞]) → ∏_l H¹(ℚ_l, E[p^∞]) )` is infinite.

Conditional formalization.  `H1Q`, `H1loc l`, `res l` model the global group,
local groups and restriction maps; `EQrank` is `rank_ℤ E(ℚ)`; `MWQp`, `kappa`,
`v0` model `E(ℚ) ⊗ (ℚ_p/ℤ_p)`, the global Kummer map, and the index of the
prime `p`.  The setup — Mordell–Weil structure, injectivity of the Kummer map,
vanishing of the local images at `l ≠ p` (Theorem 2.4), and the corank-1 bound
at `p` (Lutz) — is supplied by the interface `GlobalLocalKummerData` (see its
docstring for the standard facts each field encodes). -/
theorem ex_2_8 {p : ℕ} [Fact p.Prime] (EQrank : ℕ) (hrank : 3 ≤ EQrank)
    {ι : Type} (H1Q : Type) [AddCommGroup H1Q] (H1loc : ι → Type)
    [∀ l, AddCommGroup (H1loc l)] (res : ∀ l, H1Q →+ H1loc l)
    (MWQp : Type) [AddCommGroup MWQp] (kappa : MWQp →+ H1Q) (v0 : ι)
    (hsetup : GlobalLocalKummerData p EQrank H1Q H1loc res MWQp kappa v0) :
    Infinite (Pi.addMonoidHom res).ker := by
  sorry

end Greenberg_2_8

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_2_8
