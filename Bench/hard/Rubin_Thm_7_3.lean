/- @problem
id:          NT-0388
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Thm.7.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Rubin_Thm_7_3.lean
status:      in-review
targets:     thm_7_3
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/9
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Rubin_Thm_7_3


set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_7_3

/-- Interface axiomatizing the standard inputs of the global-duality argument behind
Rubin, *Euler Systems*, Theorem 1.7.3. The Selmer groups, local cohomology groups, and
Poitou–Tate machinery are absent from Mathlib, so they are axiomatized here as bound data
with the properties actually used in the proof; the theorem below is conditional on this
interface.

Intended model: `SSig0WM = S_{Σ₀}(K,W_M)` and `SupWM = S^Σ(K,W_M)` sit inside the ambient
global cohomology `H = H^1(K_Σ/K, W_M)` via `incl₀`, `incl₁` (with `j` the inclusion between
them); `locSing` is the total singular localization `⊕_{v∈Σ−Σ₀} loc^s_v` on `H`, restricting
to `locs` on `S^Σ`; `Fstar = ⊕_{v∈Σ−Σ₀} H^1_f(K_v, W*_M)`; `pairing` is the sum of local Tate
pairings with values in `O/M·O`; `lstar` is the (injective) localization of the dual Selmer
quotient `QuotStar = S_{Σ₀}(K,W*_M)/S_Σ(K,W*_M)`; `eval` identifies `dualQuot` with a subgroup
of `Hom_O(QuotStar, O/M·O)` through which `d` is evaluation of the pairing; `proj` is the
projection onto `cokerLoc = coker(loc^s)`, through which `iso` is likewise induced by the
pairing.

Field provenance:
* `incl₀_injective`, `incl₁_injective`, `incl_comm`, `loc_compat` — the Selmer groups are
  subgroups of the ambient `H^1` and `j`, `locs` are the induced maps;
* `loc_finite`, `selmer_of_locSing_eq_zero` — the defining local conditions: classes of
  `S_{Σ₀}` are finite (unramified) at every `v ∈ Σ−Σ₀`, and a `Σ`-relaxed class finite at
  all `v ∈ Σ−Σ₀` satisfies the stricter conditions;
* `reciprocity` — the global reciprocity sum formula `Σ_v inv_v(x ∪ y) = 0`;
* `global_duality_mem`, `global_duality_repr` — Poitou–Tate global duality (exactness of the
  nine-term sequence at the local term), in membership and representability form;
* `local_duality_perfect`, `local_duality_nondeg` — perfectness of the local Tate pairing
  `H^1_s(K_v,W_M) × H^1_f(K_v,W*_M) → O/M·O`;
* `hom_extend` — self-injectivity of `O/M·O` (extension of functionals along `lstar`);
* `proj_*`, `eval_*`, `d_pairing`, `iso_pairing` — definitional glue tying the abstract
  carriers `cokerLoc`, `dualQuot` and the maps `d`, `iso` to the pairing.

No single field restates a conjunct of the conclusion of `thm_7_3`; each conjunct follows
only by combining several fields (e.g. exactness at `LocSum` needs `d_pairing`,
`eval_injective`, `reciprocity`, and `global_duality_mem`; surjectivity of `d` needs
`hom_extend`, `local_duality_perfect`, `d_pairing`, and `eval_injective`). -/
structure Thm73GlobalDualityInputs
    {O : Type*} [CommRing O] (M : O)
    {SSig0WM SupWM LocSum dualQuot : Type*}
    [AddCommGroup SSig0WM] [AddCommGroup SupWM] [AddCommGroup LocSum] [AddCommGroup dualQuot]
    (j : SSig0WM →+ SupWM) (locs : SupWM →+ LocSum) (d : LocSum →+ dualQuot)
    {QuotStar cokerLoc : Type*}
    [AddCommGroup QuotStar] [Module O QuotStar] [AddCommGroup cokerLoc] [Module O cokerLoc]
    (iso : QuotStar →ₗ[O] (cokerLoc →ₗ[O] (O ⧸ Ideal.span {M}))) where
  /-- Ambient global cohomology `H^1(K_Σ/K, W_M)`. -/
  H : Type*
  [instAddCommGroupH : AddCommGroup H]
  /-- Inclusion of the smaller Selmer group into the ambient global `H^1`. -/
  incl₀ : SSig0WM →+ H
  /-- Inclusion of the `Σ`-relaxed Selmer group into the ambient global `H^1`. -/
  incl₁ : SupWM →+ H
  incl₀_injective : Function.Injective incl₀
  incl₁_injective : Function.Injective incl₁
  /-- `j` is the inclusion between the two Selmer subgroups. -/
  incl_comm : ∀ x, incl₁ (j x) = incl₀ x
  /-- Total singular localization `⊕_{v ∈ Σ−Σ₀} loc^s_v` on the ambient group. -/
  locSing : H →+ LocSum
  /-- `locs` is the restriction of the singular localization to `S^Σ`. -/
  loc_compat : ∀ x, locSing (incl₁ x) = locs x
  /-- Classes of the smaller Selmer group are finite (unramified) at every `v ∈ Σ−Σ₀`. -/
  loc_finite : ∀ y, locSing (incl₀ y) = 0
  /-- Selmer condition: a `Σ`-relaxed class that is finite at every `v ∈ Σ−Σ₀` satisfies
  the stricter local conditions. -/
  selmer_of_locSing_eq_zero : ∀ x : SupWM, locSing (incl₁ x) = 0 → ∃ y, incl₀ y = incl₁ x
  /-- Dual local finite parts `⊕_{v ∈ Σ−Σ₀} H^1_f(K_v, W*_M)`. -/
  Fstar : Type*
  [instAddCommGroupFstar : AddCommGroup Fstar]
  [instModuleOFstar : Module O Fstar]
  [instModuleOLocSum : Module O LocSum]
  /-- Sum of the local Tate pairings, valued in `O/M·O`. -/
  pairing : LocSum →+ Fstar →+ (O ⧸ Ideal.span {M})
  /-- Localization of the dual Selmer quotient into the local finite parts. -/
  lstar : QuotStar →ₗ[O] Fstar
  /-- `S_Σ(K,W*_M)` is exactly the kernel of localization on `S_{Σ₀}(K,W*_M)`. -/
  lstar_injective : Function.Injective lstar
  /-- Global reciprocity: the sum of local invariants of a pair of global classes vanishes. -/
  reciprocity : ∀ (x : SupWM) (y : QuotStar), pairing (locs x) (lstar y) = 0
  /-- Poitou–Tate global duality, membership form: a local vector orthogonal to the whole
  dual Selmer quotient is the singular localization of a global class. -/
  global_duality_mem : ∀ z : LocSum,
      (∀ y : QuotStar, pairing z (lstar y) = 0) → z ∈ Set.range locs
  /-- Poitou–Tate global duality, representability form: an `O`-linear functional killing
  the image of `loc^s` is represented by pairing against a dual Selmer class. -/
  global_duality_repr : ∀ g : LocSum →ₗ[O] (O ⧸ Ideal.span {M}),
      (∀ x : SupWM, g (locs x) = 0) → ∃ y : QuotStar, ∀ z, g z = pairing z (lstar y)
  /-- Local Tate duality, perfectness: every `O`-linear functional on the local finite
  parts is represented by an element of the singular parts. -/
  local_duality_perfect : ∀ Φ : Fstar →ₗ[O] (O ⧸ Ideal.span {M}),
      ∃ z : LocSum, ∀ w, pairing z w = Φ w
  /-- Local Tate duality, nondegeneracy on the finite side. -/
  local_duality_nondeg : ∀ w : Fstar, (∀ z : LocSum, pairing z w = 0) → w = 0
  /-- Self-injectivity of `O/M·O`: functionals extend along the injection `lstar`. -/
  hom_extend : ∀ φ : QuotStar →ₗ[O] (O ⧸ Ideal.span {M}),
      ∃ Φ : Fstar →ₗ[O] (O ⧸ Ideal.span {M}), ∀ y, Φ (lstar y) = φ y
  /-- `dualQuot` is (a subgroup of) the `O/M`-dual of the dual Selmer quotient. -/
  eval : dualQuot →+ (QuotStar →ₗ[O] (O ⧸ Ideal.span {M}))
  eval_injective : Function.Injective eval
  /-- The connecting map `d` is evaluation of the sum of local pairings. -/
  d_pairing : ∀ (z : LocSum) (y : QuotStar), eval (d z) y = pairing z (lstar y)
  /-- Projection onto the cokernel of `loc^s`. -/
  proj : LocSum →+ cokerLoc
  proj_surjective : Function.Surjective proj
  /-- The projection kills the image of `loc^s`. -/
  proj_locs : ∀ x : SupWM, proj (locs x) = 0
  /-- The projection is `O`-linear for the given module structures. -/
  proj_smul : ∀ (a : O) (z : LocSum), proj (a • z) = a • proj z
  /-- The map of part (iii) is induced by the sum of local pairings. -/
  iso_pairing : ∀ (y : QuotStar) (z : LocSum), iso y (proj z) = pairing z (lstar y)

/-- Conditional formalization of:

[thm:7.3] (RECONSTRUCTED head; OCR-corrupted, part (iii) intact.) *Let `Σ₀ ⊆ Σ` be finite sets
of primes, `M ∈ O` nonzero, and*
`loc^s_{Σ,Σ₀} : S^Σ(K,W_M) → ⊕_{v∈Σ-Σ₀} H^1_s(K_v,W_M)`.
(i) *There is an exact sequence*
`0 → S_{Σ₀}(K,W_M) → S^Σ(K,W_M) →^{loc^s} ⊕_{v∈Σ-Σ₀} H^1_s(K_v,W_M) → (S_{Σ₀}(K,W*_M)/S_Σ(K,W*_M))^∨ → 0`.
(iii) *There is an isomorphism*
`S_{Σ₀}(K,W*_M) / S_Σ(K,W*_M) ≅ Hom_O(coker(loc^s_{Σ,Σ₀}), O/M·O)`.

Part (ii) of the source is exactness in the centre of (i) (equivalently: `coker(loc^s)` is dual
to `S_{Σ₀}(K,W*_M)/S_Σ(K,W*_M)`); it is captured by the `Function.Exact locs d` clause.

The hypothesis `hset : Thm73GlobalDualityInputs M j locs d iso` supplies the standard inputs
of Rubin's proof — the defining local conditions of the Selmer groups, the global reciprocity
sum formula, Poitou–Tate global duality, perfectness of the local Tate pairing, and
self-injectivity of `O/M·O` — for abstract carriers bound in the statement. The conclusion
(injectivity, four-term exactness, surjectivity, and the duality isomorphism) follows from
these fields combined; no field states any conjunct of the conclusion directly. -/
theorem thm_7_3
    {O : Type*} [CommRing O] {M : O} (hM : M ≠ 0)
    {SSig0WM SupWM LocSum dualQuot : Type*}
    [AddCommGroup SSig0WM] [AddCommGroup SupWM] [AddCommGroup LocSum] [AddCommGroup dualQuot]
    (j : SSig0WM →+ SupWM) (locs : SupWM →+ LocSum) (d : LocSum →+ dualQuot)
    {QuotStar cokerLoc : Type*}
    [AddCommGroup QuotStar] [Module O QuotStar] [AddCommGroup cokerLoc] [Module O cokerLoc]
    (iso : QuotStar →ₗ[O] (cokerLoc →ₗ[O] (O ⧸ Ideal.span {M})))
    (hset : Thm73GlobalDualityInputs M j locs d iso) :
    (Function.Injective j ∧ Function.Exact j locs ∧ Function.Exact locs d ∧
      Function.Surjective d) ∧ Function.Bijective iso := by
  sorry

end Rubin_7_3

end Rubin.EulerSystemsBenchmark

end Rubin_Thm_7_3
