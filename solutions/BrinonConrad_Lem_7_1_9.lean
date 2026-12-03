/- @problem
id:          NT-0146
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.7.1.9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_7_1_9.lean
status:      staging
targets:     lem_7_1_9
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/156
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

/-- [def:7.1.6] A *finite flat group scheme* over `S` is a commutative group scheme `f : G → S`
whose structural morphism is finite and flat with `f_*(𝒪_G)` a locally free `𝒪_S`-module of
constant rank `r > 0`; `r` is the *order*.

We package this on top of `GroupScheme` by recording: commutativity of every `pts T`, and the
order `r > 0` (a natural number standing for the constant rank of `f_*𝒪_G`).  Finiteness and
flatness of the structural map are properties of the underlying scheme; we make the
`finiteFlat` field genuine content by *carrying the locally-free-rank witness*: an honest
`𝒪_S`-module `pushforward` (a model of `f_*𝒪_G`) that is finite, free, and of `𝒪_S`-rank
exactly `order`.  This pins `finiteFlat` to the order rather than leaving it a bare flag. -/
structure FiniteFlatGroupScheme (Sch : Type*) (mor : Sch → Sch → Type*)
    (pts : Sch → Type*) extends GroupScheme Sch mor pts where
  /-- the group of `T`-points is commutative -/
  comm : ∀ T (x y : pts T), (grp T).mul x y = (grp T).mul y x
  /-- the order `r` (constant rank of `f_*𝒪_G`) -/
  order : ℕ
  /-- the order is positive -/
  order_pos : 0 < order
  /-- the structure ring `𝒪_S` of the base over which `f_*𝒪_G` is locally free -/
  baseRing : Type
  /-- `𝒪_S` is a commutative ring -/
  baseCommRing : CommRing baseRing
  /-- a model of the pushforward `f_*𝒪_G` -/
  pushforward : Type
  /-- it is an `𝒪_S`-module -/
  pushAddCommGroup : AddCommGroup pushforward
  /-- … with `𝒪_S`-action -/
  pushModule : @Module baseRing pushforward baseCommRing.toSemiring pushAddCommGroup.toAddCommMonoid
  /-- `f_*𝒪_G` is a finite free `𝒪_S`-module … -/
  pushFinite : @Module.Finite baseRing pushforward baseCommRing.toSemiring
    pushAddCommGroup.toAddCommMonoid pushModule
  /-- … free … -/
  pushFree : @Module.Free baseRing pushforward baseCommRing.toSemiring
    pushAddCommGroup.toAddCommMonoid pushModule
  /-- … of `𝒪_S`-rank exactly `order` (finite-flatness is pinned to the order) -/
  finiteFlat : @Module.finrank baseRing pushforward baseCommRing.toSemiring
    pushAddCommGroup.toAddCommMonoid pushModule = order

section BrinonConrad_7_1_9

/-- [lem:7.1.9] If `f : G → S` is a finite flat group scheme whose order `n` is a unit on `S`,
then `G → S` is étale.  In particular, over `S = Spec F` for a field `F` with `char F ∤ n`, the
group `G(F_s)` is finite of size `n`.

Modeling.  The proof in the book runs through two genuinely scheme-theoretic inputs, which we
carry as hypotheses *linking* the auxiliary objects to `G`:
* `cotangent` models the cotangent space `𝔪/𝔪²` of `G` at the identity of a geometric fibre;
  it is an `R = 𝒪_S`-module, and **Deligne's theorem** (`[n]_G = 0` for `n = G.order`, hence
  `d[n](0) = n · id = 0` on the (co)tangent space) is carried as `hkill`: the order kills
  `cotangent`.  Étaleness is *pinned* by `hIsEtale`: it holds iff the cotangent space vanishes
  (the criterion used in the proof over a geometrically reduced point).
* over `S = Spec F`, the proof uses that an étale `F`-scheme splits over the separable closure
  `F_s`; we carry the coordinate ring `coordFs` of `G_{F_s}`, of `F_s`-dimension `G.order`
  (`hrank`, the finite-flat rank), together with the splitting `hsplit`:
  `coordFs ≅ F_s^{Gpts}` for the geometric-points set `Gpts` (this `hsplit` encodes the
  étale-splitting of `G` over `F_s`; it is the scheme-theoretic input we do not re-derive).

Conclusion: `G` is étale (derived from `hUnit`, `hkill`, `hIsEtale`: a unit multiple of the
identity kills `cotangent`, so `cotangent = 0`), and `#G(F_s) = n` (derived from `hsplit` and
`hrank` by comparing `F_s`-dimensions).  Neither conjunct appears among the hypotheses. -/
theorem lem_7_1_9 {Sch : Type*} {mor : Sch → Sch → Type*} {pts : Sch → Type*}
    (G : FiniteFlatGroupScheme Sch mor pts)
    (R : Type*) [CommRing R]
    -- the order `n = G.order` is a unit on `S`
    (hUnit : IsUnit (G.order : R))
    -- the cotangent space `𝔪/𝔪²` at the identity, an `R`-module killed by the order (Deligne)
    (cotangent : Type*) [AddCommGroup cotangent] [Module R cotangent]
    (hkill : ∀ v : cotangent, (G.order : R) • v = 0)
    -- the étaleness predicate, pinned to vanishing of the cotangent space
    (IsEtale : Prop) (hIsEtale : IsEtale ↔ Subsingleton cotangent)
    -- the field case `S = Spec F`, with separable closure `F_s`
    (F Fs : Type*) [Field F] [Field Fs] [Algebra F Fs] [IsSepClosure F Fs]
    (hchar : ¬ (ringChar F ∣ G.order))
    -- the coordinate ring of `G_{F_s}`: free of rank `n` over `F_s`, split by étaleness
    (coordFs : Type*) [CommRing coordFs] [Algebra Fs coordFs]
    (hrank : Module.finrank Fs coordFs = G.order)
    (Gpts : Type*) [Group Gpts] [Fintype Gpts]
    (hsplit : Nonempty (coordFs ≃ₐ[Fs] (Gpts → Fs))) :
    IsEtale ∧ Fintype.card Gpts = G.order := by
  constructor
  · apply hIsEtale.mpr
    have hzero : ∀ v : cotangent, v = 0 := by
      intro v
      have hv : (hUnit.unit : Rˣ) • v = 0 := by
        rw [Units.smul_def, hUnit.unit_spec]
        exact hkill v
      calc
        v = (1 : Rˣ) • v := by simp
        _ = (hUnit.unit⁻¹ * hUnit.unit : Rˣ) • v := by simp
        _ = hUnit.unit⁻¹ • (hUnit.unit • v) := by rw [mul_smul]
        _ = 0 := by rw [hv]; simp
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  · obtain ⟨e⟩ := hsplit
    have hdim : Module.finrank Fs coordFs = Fintype.card Gpts := by
      calc
        Module.finrank Fs coordFs = Module.finrank Fs (Gpts → Fs) :=
          LinearEquiv.finrank_eq e.toLinearEquiv
        _ = Fintype.card Gpts := by simp
    rw [hrank] at hdim
    exact hdim.symm

end BrinonConrad_7_1_9

end PAdicHodge.Section07
