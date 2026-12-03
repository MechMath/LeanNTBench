/- @problem
id:          NT-0150
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.7.1.11
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_7_1_11.lean
status:      in-review
targets:     prop_7_1_11
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/160
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_7_1_11


namespace PAdicHodge.Section07

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

section BrinonConrad_7_1_11

/-- [prop:7.1.11] The functor `𝒳 ↦ 𝒳_K` from finite étale `𝒪_K`-schemes to finite étale
`K`-schemes is an equivalence onto the full subcategory of finite étale `K`-schemes `X` for
which `X(\overline K)` has *unramified* `G_K`-action.  In particular, a finite `G_K`-module of
size prime to `p` admits an integral model iff it is unramified, in which case the model is
finite étale and *unique*.

Modeling.  We encode the "in particular" statement for a finite `G_K`-module `M` of size prime
to `p`, with unramifiedness as "the inertia subgroup `I` acts trivially".  The category of
finite étale `𝒪_K`-(group) schemes is carried abstractly: a type `FinEtO` of objects with
geometric generic-fibre points `fiberPts X` (finite `G_K`-modules), subject to the facts the
book's proof uses about this category, none of which mentions `M`'s own action:
* `hunramFiber` — the fibre of a finite étale `𝒪_K`-scheme is unramified (`I` acts trivially);
* `hrich` — for every `n` prime to `p` and every open normal `U ⊇ I`, the category contains the
  coinduced object with fibre `(G_K/U) → ℤ/n` and precomposition action (the constant scheme
  `(ℤ/n)_{𝒪_{K'}}`, Weil-restricted from the unramified extension `𝒪_{K'} = 𝒪_K^{U}`);
* `hprod` — closure under products (fiber products over the base);
* `hsub` — closure under `G_K`-stable subgroups of fibres (clopen étale subgroup schemes).
`Realizes X` ("`X` is an integral model of `M`") is pinned by `hRealizes`: the fibre of `X` is
`M` as a `G_K`-module.

Conclusion: `M` admits an integral model **iff** `M` is unramified, and any two integral
models have `G_K`-equivariantly isomorphic fibres (uniqueness; on fibres, as full faithfulness
of the generic-fibre functor identifies models with their fibres).  The forward implication is
the easy direction (from `hunramFiber`); the reverse is the genuine content: an unramified `M`
is equivariantly embedded into the coinduced module `(G_K/U) → M` for `U` the (open, normal,
`⊇ I`) kernel of the action, which is realized via `hrich` + `hprod` after splitting the
coefficient group `M` into cyclic factors (sizes prime to `p` by `hsize`), and `M` itself is
then carved out by `hsub`.  Note that none of `hrich`/`hprod`/`hsub` individually instantiates
to the conclusion: the richness axioms never mention the given action of `G_K` on `M`.

Scope: the first paragraph (the full equivalence of categories onto unramified objects) is
encoded only through its module-theoretic consequences (`hunramFiber`, the iff, and fibre-level
uniqueness); uniqueness of the model as a *scheme* is stated at the level of fibres. -/
theorem prop_7_1_11 (GK : Type*) [Group GK] (I : Subgroup GK)
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction GK M]
    (p : ℕ) (hp : p.Prime) (hsize : ¬ (p ∣ Nat.card M))
    -- the category of finite étale `𝒪_K`-group schemes, via geometric generic-fibre points
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    -- fibres of finite étale `𝒪_K`-schemes are unramified
    (hunramFiber : ∀ (X : FinEtO) (g : GK), g ∈ I → ∀ x : fiberPts X, g • x = x)
    -- `Realizes X` = "`X` is an integral model of `M`", pinned by its fibre
    (Realizes : FinEtO → Prop)
    (hRealizes : ∀ X, Realizes X ↔ Nonempty { e : fiberPts X ≃+ M //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x })
    -- richness: coinduced objects from unramified extensions (constant/Weil-restricted schemes)
    (hrich : ∀ n : ℕ, 0 < n → ¬ (p ∣ n) → ∀ U : Subgroup GK, I ≤ U → U.Normal →
      U.FiniteIndex → ∃ X : FinEtO, Nonempty
        { e : fiberPts X ≃+ ((GK ⧸ U) → ZMod n) //
          ∀ (g : GK) (x : fiberPts X) (q : GK ⧸ U), e (g • x) q = e x (g⁻¹ • q) })
    -- richness: closure under products
    (hprod : ∀ X Y : FinEtO, ∃ Z : FinEtO, Nonempty
        { e : fiberPts Z ≃+ fiberPts X × fiberPts Y //
          ∀ (g : GK) (z : fiberPts Z), e (g • z) = (g • (e z).1, g • (e z).2) })
    -- richness: closure under `G_K`-stable subgroups of fibres (clopen subgroup schemes)
    (hsub : ∀ (X : FinEtO) (S : AddSubgroup (fiberPts X)),
      (∀ (g : GK), ∀ x ∈ S, g • x ∈ S) → ∃ Y : FinEtO, Nonempty
        { e : fiberPts Y ≃+ S //
          ∀ (g : GK) (y : fiberPts Y), (e (g • y) : fiberPts X) = g • (e y : fiberPts X) }) :
    -- `M` has an integral model iff it is unramified …
    ((∃ X, Realizes X) ↔ (∀ g ∈ I, ∀ m : M, g • m = m)) ∧
    -- … and the model is unique (any two models have equivariantly isomorphic fibres)
    (∀ X Y, Realizes X → Realizes Y → Nonempty { e : fiberPts X ≃+ fiberPts Y //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x }) := by
  sorry

end BrinonConrad_7_1_11

end PAdicHodge.Section07

end BrinonConrad_Prop_7_1_11
