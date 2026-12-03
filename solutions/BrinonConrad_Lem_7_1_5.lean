/- @problem
id:          NT-0145
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.7.1.5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_7_1_5.lean
status:      staging
targets:     lem_7_1_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/155
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section07

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

/-! ## §7.1 Finite flat group schemes -/

/-- [def:7.1.1] A *group scheme over `S`* (an `S`-group) is a group object `G → S` in
`S`-schemes: morphisms `m : G ×_S G → G`, `i : G → G`, `e : S → G` over `S` satisfying the
group-law axioms; equivalently, the functor of points `T ↦ G(T) = Hom_S(T, G)` is
group-valued, functorially in `T`.

Mathlib has no scheme-theoretic group objects over a base.  We model an `S`-group scheme by
its **functor of points**: a (covariant) functor `pts` from the over-category `S`-schemes
(carried abstractly as a type `Sch` of `S`-schemes with morphism sets `mor`) to groups, with
the group structure functorial.  We package the essential data as a structure whose fields
record: a group structure on every `pts T` and naturality of the induced maps. -/
structure GroupScheme (Sch : Type*) (mor : Sch → Sch → Type*) (pts : Sch → Type*) where
  /-- each set of `T`-points is a group -/
  grp : ∀ T, Group (pts T)
  /-- a morphism `f : T' → T` induces a map of points `T`-points → `T'`-points -/
  map : ∀ {T T' : Sch}, mor T' T → pts T → pts T'
  /-- the induced maps are group homomorphisms -/
  map_mul : ∀ {T T' : Sch} (f : mor T' T) (x y : pts T),
    map f ((grp T).mul x y) = (grp T').mul (map f x) (map f y)

/-- [def:7.1.4] The *relative Frobenius morphism* `F_{X/S} : X → X^{(p)}` over an
`𝔽_p`-scheme `S` is the unique `S`-map fitting into the cartesian-square diagram defining
`X^{(p)} = S ×_{F_S, S} X` such that the composite `X → X^{(p)} → X` is the absolute Frobenius
`F_X` (`p`-power map on coordinates).

We model the relative Frobenius abstractly via its functor-of-points characterisation: for a
group scheme `X` (functor `ptsX`) over an `𝔽_p`-base, `X^{(p)}` is the Frobenius-twist functor
`ptsXp`, and `F_{X/S}` is a morphism `frob : ∀ T, ptsX T → ptsXp T` whose composite with the
projection `proj : ∀ T, ptsXp T → ptsX T` is the `p`-power (absolute Frobenius) map `frobAbs`.

By itself `IsRelativeFrobenius frob proj frobAbs` does *not* pin `frob` uniquely; in the
geometric situation the pinning comes from the cartesian square: a `T`-point of
`X^{(p)} = S ×_{F_S,S} X` over `S` is determined by its second component, i.e. `proj T` is
*injective*.  Statements below carry that injectivity (`hproj_inj`) as a separate hypothesis,
which together with `IsRelativeFrobenius` characterises `frob` uniquely. -/
def IsRelativeFrobenius {Sch : Type*} {ptsX ptsXp : Sch → Type*}
    (frob : ∀ T, ptsX T → ptsXp T)
    (proj : ∀ T, ptsXp T → ptsX T)
    (frobAbs : ∀ T, ptsX T → ptsX T) : Prop :=
  ∀ T (x : ptsX T), proj T (frob T x) = frobAbs T x

section BrinonConrad_7_1_5

/-- [lem:7.1.5] The formation of the relative Frobenius `F_{X/S}` is functorial in `X` and
compatible with arbitrary base change on `S` (`X' = S' ×_S X` gives `X'^{(p)} = S' ×_S X^{(p)}`
carrying `1_{S'} × F_{X/S}` to `F_{X'/S'}`).  In particular, if `X = G` is an `S`-group then
`F_{G/S} : G → G^{(p)}` is an `S`-group homomorphism.

Modeling.  On the unprimed side we carry the relative-Frobenius data `(frob, proj, frobAbs)`
together with the two facts that pin it in the geometric situation:
* `hproj_inj` — `proj T : X^{(p)}(T) → X(T)` is injective (a `T`-point of the fibre product
  `S ×_{F_S,S} X` over `S` is determined by its second component, the first being forced to be
  the structure map of `T`); this makes `frob` the *unique* map with
  `proj ∘ frob = frobAbs` and excludes spurious solutions such as translates of `frob`;
* `hproj_mul`, `habs_mul` — `proj` is induced by the group-scheme homomorphism
  `pr₂ : G^{(p)} → G`, and `frobAbs T = G.map (F_T)` is induced by the absolute Frobenius of
  `T`, hence both are levelwise group homomorphisms (instances of `GroupScheme.map_mul`).

The base change `X' = S' ×_S X` is carried as a second pair of points functors with its own
relative-Frobenius data `(frob', proj', frobAbs')` satisfying `hrel'`, the identification of
`T`-points `bcSrc : X'(T) → X(T)` (for `T` over `S'`), the twist identification
`bcTgt : X'^{(p)}(T) ≃ (S' ×_S X^{(p)})(T) = X^{(p)}(T)`, and the intertwining facts
`hbc_proj`, `hbc_abs` (the identifications commute with the projections and with the absolute
Frobenius).  Functoriality in `X` is carried via a second scheme `Y` with pinned relative
Frobenius and a homomorphism of points `f : X(T) → Y(T)` with twist `fp`, satisfying the
absolute-Frobenius naturality `hf_abs` and the projection intertwining `hfp_proj`.

Conclusions (none of them is among the hypotheses):
(i) base-change compatibility: under the identifications, `F_{X'/S'}` corresponds to
    `1_{S'} × F_{X/S}` (the square commutes);
(ii) `F_{G/S}` is a group homomorphism on `T`-points for every `T`;
(iii) functoriality in `X`: `F` is natural with respect to `f`.

Scope: the book's compatibility with products over `S` is not encoded separately (it is the
special case of functoriality applied to the two projections together with the product
identification `(X ×_S Y)^{(p)} ≅ X^{(p)} ×_S Y^{(p)}`); we record only (i)–(iii). -/
theorem lem_7_1_5 {Sch : Type*} {mor : Sch → Sch → Type*}
    {ptsG ptsGp : Sch → Type*}
    (G : GroupScheme Sch mor ptsG) (Gp : GroupScheme Sch mor ptsGp)
    (frob : ∀ T, ptsG T → ptsGp T)
    (proj : ∀ T, ptsGp T → ptsG T)
    (frobAbs : ∀ T, ptsG T → ptsG T)
    (hrel : IsRelativeFrobenius frob proj frobAbs)
    -- the cartesian-square pinning: a point of `G^{(p)}` is determined by its projection
    (hproj_inj : ∀ T, Function.Injective (proj T))
    -- `proj` comes from a group-scheme homomorphism, `frobAbs` from functoriality along `F_T`
    (hproj_mul : ∀ T (x y : ptsGp T),
      proj T ((Gp.grp T).mul x y) = (G.grp T).mul (proj T x) (proj T y))
    (habs_mul : ∀ T (x y : ptsG T),
      frobAbs T ((G.grp T).mul x y) = (G.grp T).mul (frobAbs T x) (frobAbs T y))
    -- base-change data: points functors of `X' = S' ×_S X` and its twist, with their own
    -- relative-Frobenius data
    {ptsG' ptsGp' : Sch → Type*}
    (frob' : ∀ T, ptsG' T → ptsGp' T)
    (proj' : ∀ T, ptsGp' T → ptsG' T)
    (frobAbs' : ∀ T, ptsG' T → ptsG' T)
    (hrel' : IsRelativeFrobenius frob' proj' frobAbs')
    -- the identifications `X'(T) → X(T)` and `X'^{(p)}(T) ≃ X^{(p)}(T)` …
    (bcSrc : ∀ T, ptsG' T → ptsG T) (bcTgt : ∀ T, ptsGp' T ≃ ptsGp T)
    -- … intertwine the projections and the absolute Frobenii
    (hbc_proj : ∀ T (x : ptsGp' T), proj T (bcTgt T x) = bcSrc T (proj' T x))
    (hbc_abs : ∀ T (x : ptsG' T), bcSrc T (frobAbs' T x) = frobAbs T (bcSrc T x))
    -- functoriality data: a second scheme `Y` with pinned relative Frobenius and a map `f : X → Y`
    {ptsY ptsYp : Sch → Type*}
    (frobY : ∀ T, ptsY T → ptsYp T)
    (projY : ∀ T, ptsYp T → ptsY T)
    (frobAbsY : ∀ T, ptsY T → ptsY T)
    (hrelY : IsRelativeFrobenius frobY projY frobAbsY)
    (hprojY_inj : ∀ T, Function.Injective (projY T))
    (f : ∀ T, ptsG T → ptsY T) (fp : ∀ T, ptsGp T → ptsYp T)
    -- `f` commutes with the absolute Frobenius (true for every map of `𝔽_p`-schemes) …
    (hf_abs : ∀ T (x : ptsG T), f T (frobAbs T x) = frobAbsY T (f T x))
    -- … and `fp` is the twist `f^{(p)}` of `f`, i.e. it intertwines the projections
    (hfp_proj : ∀ T (x : ptsGp T), projY T (fp T x) = f T (proj T x)) :
    -- (i) base-change compatibility: the square commutes
    (∀ T (x : ptsG' T), bcTgt T (frob' T x) = frob T (bcSrc T x)) ∧
    -- (ii) `F_{G/S}` is a group homomorphism on each `T`
    (∀ T (x y : ptsG T),
      frob T ((G.grp T).mul x y) = (Gp.grp T).mul (frob T x) (frob T y)) ∧
    -- (iii) functoriality in `X`: `f^{(p)} ∘ F_{X/S} = F_{Y/S} ∘ f`
    (∀ T (x : ptsG T), fp T (frob T x) = frobY T (f T x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T x
    apply hproj_inj T
    calc
      proj T (bcTgt T (frob' T x)) = bcSrc T (proj' T (frob' T x)) := hbc_proj T _
      _ = bcSrc T (frobAbs' T x) := by rw [hrel' T x]
      _ = frobAbs T (bcSrc T x) := hbc_abs T x
      _ = proj T (frob T (bcSrc T x)) := (hrel T (bcSrc T x)).symm
  · intro T x y
    apply hproj_inj T
    calc
      proj T (frob T ((G.grp T).mul x y)) =
          frobAbs T ((G.grp T).mul x y) := hrel T _
      _ = (G.grp T).mul (frobAbs T x) (frobAbs T y) := habs_mul T x y
      _ = proj T ((Gp.grp T).mul (frob T x) (frob T y)) := by
        rw [hproj_mul T, hrel T x, hrel T y]
  · intro T x
    apply hprojY_inj T
    calc
      projY T (fp T (frob T x)) = f T (proj T (frob T x)) := hfp_proj T _
      _ = f T (frobAbs T x) := by rw [hrel T x]
      _ = frobAbsY T (f T x) := hf_abs T x
      _ = projY T (frobY T (f T x)) := (hrelY T (f T x)).symm

end BrinonConrad_7_1_5

end PAdicHodge.Section07
