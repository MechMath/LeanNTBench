/- @problem
id:          NT-0309
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/319
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex10



namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 10 — a G-module A extends to a G-modulation 𝐀 with 𝐀(G/G_K) = A^{G_K} ═══════════════ -/

namespace IV_6_ex10

open CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- An object of `B(G)` (see `IV_6_ex9.BSet`). -/
structure BSet : Type (u + 1) where
  carrier : Type u
  [fin : Finite carrier]
  [act : MulAction G carrier]
  cont : ∀ x : carrier, IsOpen {σ : G | σ • x = x}

instance (X : BSet G) : Finite X.carrier := X.fin
instance (X : BSet G) : MulAction G X.carrier := X.act

/-- The category `B(G)` (see `IV_6_ex9`). -/
instance : Category (BSet G) where
  Hom X Y := {φ : X.carrier → Y.carrier // ∀ (σ : G) (x : X.carrier), φ (σ • x) = σ • φ x}
  id X := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun σ x => by simp [f.2, g.2]⟩

/-- Disjoint-union diagram (see `IV_6_ex9.IsDisjointUnion`). -/
def IsDisjointUnion (X Y Z : BSet G) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  Function.Injective i.1 ∧ Function.Injective j.1 ∧
    (∀ z : Z.carrier, (∃ x, i.1 x = z) ∨ (∃ y, j.1 y = z)) ∧
    ∀ (x : X.carrier) (y : Y.carrier), i.1 x ≠ j.1 y

/-- Cartesian square (see `IV_6_ex9.IsCartesianSq`). -/
def IsCartesianSq (X Y X' Y' : BSet G) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop :=
  (∀ w : X'.carrier, f.1 (g'.1 w) = g.1 (f'.1 w)) ∧
    ∀ (a : X.carrier) (b : Y'.carrier), f.1 a = g.1 b →
      ∃! w : X'.carrier, g'.1 w = a ∧ f'.1 w = b

/-- `G`-modulation (see `IV_6_ex9.GModulation`). -/
structure GModulation : Type (u + 1) where
  obj : BSet G → AddCommGrpCat.{u}
  pull : ∀ {X Y : BSet G}, (X ⟶ Y) → (obj Y →+ obj X)
  push : ∀ {X Y : BSet G}, (X ⟶ Y) → (obj X →+ obj Y)
  pull_id : ∀ X : BSet G, pull (𝟙 X) = AddMonoidHom.id _
  push_id : ∀ X : BSet G, push (𝟙 X) = AddMonoidHom.id _
  pull_comp : ∀ {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z),
    pull (f ≫ g) = (pull f).comp (pull g)
  push_comp : ∀ {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z),
    push (f ≫ g) = (push g).comp (push f)
  additive : ∀ {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z),
    IsDisjointUnion G X Y Z i j →
    Function.Bijective (fun c : obj Z => (pull i c, pull j c))
  mackey : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
    (push f').comp (pull g') = (pull g).comp (push f)

variable (M : Type u) [AddCommGroup M] [DistribMulAction G M]

/-- `A^{G_K}`: the fixed-point subgroup of `U ≤ G` in the (additively
written) `G`-module `M`. -/
def fixedAddSub (U : Subgroup G) : AddSubgroup M where
  carrier := {m : M | ∀ σ ∈ U, σ • m = m}
  zero_mem' := fun σ _ => smul_zero σ
  add_mem' := fun {a b} ha hb σ hσ => by rw [smul_add, ha σ hσ, hb σ hσ]
  neg_mem' := fun {a} ha σ hσ => by rw [smul_neg, ha σ hσ]

/-- The norm `N_{L|K} : M → M` for `V ≤ U` (additive notation: the trace
`∑_{σ ∈ U/V} σ • m` over the `Quotient.out` representatives; on `V`-fixed
points it is representative-independent). -/
noncomputable def traceFun (U V : Subgroup G) (m : M) : M :=
  ∑ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : ↥U) : G) • m

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The object `G/G_K = G/U` of `B(G)` attached to an open subgroup `U`
(finite by compactness of `G`; stabilizers are conjugates of `U`, hence
open). -/
def quotObj (U : Subgroup G) (hU : IsOpen (U : Set G)) : BSet G where
  carrier := G ⧸ U
  fin := Subgroup.quotient_finite_of_isOpen U hU
  act := inferInstance
  cont := fun c => by
    refine QuotientGroup.induction_on c fun τ => ?_
    have hset : {σ : G | σ • (QuotientGroup.mk τ : G ⧸ U) = QuotientGroup.mk τ}
        = (fun σ : G => (σ * τ)⁻¹ * τ) ⁻¹' (U : Set G) := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
        MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    rw [hset]
    exact hU.preimage (by fun_prop)

/-- The projection `f : G/G_L → G/G_K` (`V = G_L ≤ U = G_K`, so `f` maps the
coset space `G/V` onto `G/U`), as a `B(G)`-morphism `quotObj V ⟶ quotObj U`. -/
def projMor (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (h : V ≤ U) : quotObj G V hV ⟶ quotObj G U hU :=
  ⟨fun c => Quotient.liftOn' c (fun g => (QuotientGroup.mk g : G ⧸ U)) fun a b hab =>
      QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hab)),
   fun σ c => by
     refine QuotientGroup.induction_on c fun g => ?_
     rfl⟩


noncomputable section
open scoped Classical
local instance (X : BSet G) : Fintype X.carrier := Fintype.ofFinite _
private def eqFuncs (X : BSet G) : AddSubgroup (X.carrier → M) where
  carrier := {a | ∀ (g : G) x, a (g • x) = g • a x}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb g x; simp [ha g x, hb g x, smul_add]
  neg_mem' := by intro a ha g x; simp [ha g x]
omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp] private lemma eqFuncs_smul {X : BSet G} (a : eqFuncs G M X) (g : G) (x : X.carrier) :
    a.1 (g • x) = g • a.1 x := a.2 g x
private def fpull {X Y : BSet G} (f : X ⟶ Y) : eqFuncs G M Y →+ eqFuncs G M X where
  toFun a := ⟨a.1 ∘ f.1, fun g x => by simp [f.2]⟩
  map_zero' := rfl
  map_add' _ _ := rfl
private def fpush {X Y : BSet G} (f : X ⟶ Y) : eqFuncs G M X →+ eqFuncs G M Y where
  toFun a := ⟨fun y => ∑ x : X.carrier, if f.1 x = y then a.1 x else 0, by
    intro g y
    rw [Finset.smul_sum]
    symm
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro x
    simp [MulAction.toPerm_apply, f.2]⟩
  map_zero' := by ext y; simp
  map_add' a b := by
    ext y
    change (∑ x, if f.1 x = y then a.1 x + b.1 x else 0) =
      (∑ x, if f.1 x = y then a.1 x else 0) + (∑ x, if f.1 x = y then b.1 x else 0)
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp

omit [IsTopologicalGroup G] [CompactSpace G] in
private lemma fpush_comp {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fpush G M (f ≫ g) = (fpush G M g).comp (fpush G M f) := by
  ext a z
  change (∑ x : X.carrier, if g.1 (f.1 x) = z then a.1 x else 0) =
    ∑ y : Y.carrier, if g.1 y = z then
      (∑ x : X.carrier, if f.1 x = y then a.1 x else 0) else 0
  have hi (y : Y.carrier) :
      (if g.1 y = z then (∑ x : X.carrier, if f.1 x = y then a.1 x else 0) else 0) =
      ∑ x : X.carrier, if g.1 y = z then (if f.1 x = y then a.1 x else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have heq (y : Y.carrier) :
      (if g.1 y = z then (if f.1 x = y then a.1 x else 0) else 0) =
      (if y = f.1 x then (if g.1 (f.1 x) = z then a.1 x else 0) else 0) := by
    by_cases h : y = f.1 x
    · subst y; simp
    · simp [h, Ne.symm h]
  simp_rw [heq]
  simp
omit [IsTopologicalGroup G] [CompactSpace G] in
private lemma fpush_mackey {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    (fpush G M f').comp (fpull G M g') = (fpull G M g).comp (fpush G M f) := by
  ext a y
  change (∑ w : X'.carrier, if f'.1 w = y then a.1 (g'.1 w) else 0) =
    ∑ x : X.carrier, if f.1 x = g.1 y then a.1 x else 0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun w _ => g'.1 w)
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.1 w, hw']
  · intro w hw w' hw' heq
    have hw1 := (Finset.mem_filter.mp hw).2
    have hw2 := (Finset.mem_filter.mp hw').2
    obtain ⟨t, ht, hu⟩ := h.2 (g'.1 w) y (by rw [h.1 w, hw1])
    exact (hu w ⟨rfl, hw1⟩).trans (hu w' ⟨heq.symm, hw2⟩).symm
  · intro x hx
    obtain ⟨w, hw, _⟩ := h.2 x y (Finset.mem_filter.mp hx).2
    exact ⟨w, by simp [hw.2], hw.1⟩
  · intro w hw
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
private lemma fpull_additive {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun c : eqFuncs G M Z => (fpull G M i c, fpull G M j c)) := by
  have hbij : Function.Bijective (Sum.elim i.1 j.1) := by
    constructor
    · intro x y heq
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (h.1 heq)
        | inr y => exact (h.2.2.2 x y heq).elim
      | inr x =>
        cases y with
        | inl y => exact (h.2.2.2 y x heq.symm).elim
        | inr y => exact congrArg Sum.inr (h.2.1 heq)
    · intro z
      rcases h.2.2.1 z with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨Sum.inl x, hx⟩
      · exact ⟨Sum.inr y, hy⟩
  let e := Equiv.ofBijective (Sum.elim i.1 j.1) hbij
  constructor
  · intro a b hab
    apply Subtype.ext
    funext z
    rcases h.2.2.1 z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun c => (c.1 : eqFuncs G M X).1 x) hab
    · exact congrArg (fun c => (c.2 : eqFuncs G M Y).1 y) hab
  · rintro ⟨a,b⟩
    let c : Z.carrier → M := fun z => Sum.elim a.1 b.1 (e.symm z)
    have hc1 (x : X.carrier) : c (i.1 x) = a.1 x := by
      change Sum.elim a.1 b.1 (e.symm (e (Sum.inl x))) = _
      rw [e.symm_apply_apply]; rfl
    have hc2 (y : Y.carrier) : c (j.1 y) = b.1 y := by
      change Sum.elim a.1 b.1 (e.symm (e (Sum.inr y))) = _
      rw [e.symm_apply_apply]; rfl
    have hc : c ∈ eqFuncs G M Z := by
      intro g z
      rcases h.2.2.1 z with ⟨x,rfl⟩ | ⟨y,rfl⟩
      · rw [← i.2, hc1, hc1, eqFuncs_smul]
      · rw [← j.2, hc2, hc2, eqFuncs_smul]
    refine ⟨⟨c,hc⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext; funext x; exact hc1 x
    · apply Subtype.ext; funext y; exact hc2 y

private def fixedModulation : GModulation G where
  obj X := AddCommGrpCat.of (eqFuncs G M X)
  pull f := fpull G M f
  push f := fpush G M f
  pull_id X := by ext a x; rfl
  push_id X := by
    ext a x
    change (∑ y : X.carrier, if y = x then a.1 y else 0) = a.1 x
    simp
  pull_comp f g := by ext a x; rfl
  push_comp f g := fpush_comp G M f g
  additive i j h := fpull_additive G M i j h
  mackey g' f' f g h := fpush_mackey G M g' f' f g h

private def extendFixed (U : Subgroup G) (hU : IsOpen (U : Set G))
    (m : fixedAddSub G M U) : eqFuncs G M (quotObj G U hU) := by
  let f : G ⧸ U → M := Quotient.lift (fun g : G => g • m.1) (by
    intro a b hab
    have ht := m.2 (a⁻¹*b) (QuotientGroup.leftRel_apply.mp hab)
    calc a • m.1 = a • ((a⁻¹*b) • m.1) := by rw [ht]
         _ = b • m.1 := by simp [smul_smul])
  refine ⟨f, ?_⟩
  intro g x
  refine QuotientGroup.induction_on x fun t => ?_
  change (g*t) • m.1 = g • t • m.1
  exact mul_smul g t m.1
@[simp] private lemma extendFixed_mk (U : Subgroup G) (hU : IsOpen (U : Set G))
    (m : fixedAddSub G M U) (g : G) :
    (extendFixed G M U hU m).1 (QuotientGroup.mk g) = g • m.1 := rfl
private def fixedEquiv (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    eqFuncs G M (quotObj G U hU) ≃+ fixedAddSub G M U where
  toFun a := ⟨a.1 (QuotientGroup.mk 1), by
    intro g hg
    rw [← eqFuncs_smul]
    change a.1 (QuotientGroup.mk (g*1)) = a.1 (QuotientGroup.mk 1)
    apply congrArg a.1
    apply QuotientGroup.eq.mpr
    simpa using U.inv_mem hg⟩
  invFun := extendFixed G M U hU
  left_inv a := by
    apply Subtype.ext
    funext x
    refine QuotientGroup.induction_on x fun g => ?_
    change g • a.1 (QuotientGroup.mk 1) = a.1 (QuotientGroup.mk g)
    rw [← eqFuncs_smul]
    change a.1 (QuotientGroup.mk (g*1)) = a.1 (QuotientGroup.mk g)
    rw [mul_one]
  right_inv m := by
    apply Subtype.ext
    change (1:G) • m.1 = m.1
    exact one_smul G m.1
  map_add' a b := rfl

private def fiberMap (U V : Subgroup G) (hU : IsOpen (U : Set G))
    (hV : IsOpen (V : Set G)) (h : V ≤ U) :
    (↥U ⧸ V.subgroupOf U) →
      {x : (quotObj G V hV).carrier // (projMor G U V hU hV h).1 x = QuotientGroup.mk 1} :=
  Quotient.lift (fun t : U => ⟨QuotientGroup.mk (t : G), by
    change QuotientGroup.mk (t : G) = (QuotientGroup.mk 1 : G ⧸ U)
    apply QuotientGroup.eq.mpr
    simp⟩) (by
      intro t t' ht
      apply Subtype.ext
      apply QuotientGroup.eq.mpr
      have ht' : t⁻¹ * t' ∈ V.subgroupOf U := QuotientGroup.leftRel_apply.mp ht
      exact ht')
private lemma fiberMap_bijective (U V : Subgroup G) (hU : IsOpen (U : Set G))
    (hV : IsOpen (V : Set G)) (h : V ≤ U) :
    Function.Bijective (fiberMap G U V hU hV h) := by
  constructor
  · intro c c'
    refine QuotientGroup.induction_on c fun t => ?_
    refine QuotientGroup.induction_on c' fun t' => ?_
    intro heq
    apply QuotientGroup.eq.mpr
    have heq' := congrArg Subtype.val heq
    change (QuotientGroup.mk (t : G) : G ⧸ V) = QuotientGroup.mk (t' : G) at heq'
    have hh : (t : G)⁻¹ * (t' : G) ∈ V := QuotientGroup.eq.mp heq'
    exact hh
  · rintro ⟨x,hx⟩
    revert hx
    refine QuotientGroup.induction_on x fun t => ?_
    intro ht
    have htm : t ∈ U := by
      have hi : t⁻¹ ∈ U := by
        have hh := QuotientGroup.eq.mp ht
        simpa using hh
      simpa using U.inv_mem hi
    exact ⟨QuotientGroup.mk (⟨t,htm⟩ : U), rfl⟩

private lemma fixedEquiv_push (U V : Subgroup G) (hU : IsOpen (U : Set G))
    (hV : IsOpen (V : Set G)) (h : V ≤ U) (a : eqFuncs G M (quotObj G V hV)) :
    (fixedEquiv G M U hU (fpush G M (projMor G U V hU hV h) a)).1 =
      traceFun G M U V (fixedEquiv G M V hV a).1 := by
  letI : Finite (↥U ⧸ V.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen' U (V.subgroupOf U) hU
      (Subgroup.subgroupOf_isOpen U V hV)
  letI : Fintype (↥U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  let pr := projMor G U V hU hV h
  letI : Fintype {x : (quotObj G V hV).carrier // pr.1 x = QuotientGroup.mk 1} :=
    Fintype.ofFinite _
  let e := Equiv.ofBijective (fiberMap G U V hU hV h)
    (fiberMap_bijective G U V hU hV h)
  change (∑ x : (quotObj G V hV).carrier,
    if pr.1 x = QuotientGroup.mk 1 then a.1 x else 0) =
    ∑ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : U) : G) • a.1 (QuotientGroup.mk 1)
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ x : {x : (quotObj G V hV).carrier // pr.1 x = QuotientGroup.mk 1}, a.1 x.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ c : ↥U ⧸ V.subgroupOf U, a.1 (e c).1 := (Equiv.sum_comp e _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      have hval : (e c).1 = (QuotientGroup.mk ((c.out : U) : G) : G ⧸ V) := by
        calc (e c).1 = (e (Quotient.mk _ c.out)).1 :=
          congrArg (fun t => (e t).1) (Quotient.out_eq c).symm
          _ = _ := rfl
      rw [hval]
      have hs := eqFuncs_smul G M a ((c.out : U) : G) (QuotientGroup.mk 1)
      change a.1 (QuotientGroup.mk (((c.out : U) : G) * 1)) = _ at hs
      simpa only [mul_one] using hs

end
/-- **Neukirch IV.§6, Exercise 10** (book p. 307).

"If `A` is a `G`-module, then the function `A(G/G_K) = A^{G_K}` extends to a
`G`-modulation `𝐀` in such a way that, for an extension `L|K`, the map
`f^* : A_K → A_L`, resp. `f_* : A_L → A_K`, induced by
`f : G/G_L → G/G_K`, is the inclusion, resp. the norm `N_{L|K}`.
[The text following this exercise adds: the rule `A ↦ 𝐀` is an equivalence
between the category of `G`-modules and the category of `G`-modulations with
'Galois descent', i.e., of those `G`-modulations `𝐀` such that
`f^* : 𝐀(Y) → 𝐀(X)^{G(X|Y)}` is an isomorphism for every Galois mapping
`f : X → Y`.  This addendum is quoted for completeness and is NOT
formalized.]"

Encoding.  The `G`-module is written additively (`M`, `DistribMulAction`),
so the norm is the trace `traceFun`; this matches the target category `(ab)`
of the modulations of Exercise 9 (deviation from the book's multiplicative
notation, recorded).  The extension is asserted existentially: a modulation
`Amod` together with identifications `ι U : Amod(G/U) ≃+ M^U` under which,
for `V ≤ U` and the projection `f : G/V → G/U`, `pull f` is the inclusion
`M^U ⊆ M^V` and `push f` is the trace `N_{V≤U}`. -/
theorem statement
    [TotallyDisconnectedSpace G] [T2Space G]
    (hMcont : ∀ m : M, IsOpen {σ : G | σ • m = m}) :
    ∃ (Amod : GModulation G)
      (ι : ∀ (U : Subgroup G) (hU : IsOpen (U : Set G)),
        (Amod.obj (quotObj G U hU)) ≃+ ↥(fixedAddSub G M U)),
      ∀ (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
        (h : V ≤ U),
        -- f^* is the inclusion A_K → A_L
        (∀ c : Amod.obj (quotObj G U hU),
          ((ι V hV (Amod.pull (projMor G U V hU hV h) c) : ↥(fixedAddSub G M V)) : M) =
            ((ι U hU c : ↥(fixedAddSub G M U)) : M)) ∧
        -- f_* is the norm (trace) N_{L|K} : A_L → A_K
        (∀ c : Amod.obj (quotObj G V hV),
          ((ι U hU (Amod.push (projMor G U V hU hV h) c) : ↥(fixedAddSub G M U)) : M) =
            traceFun G M U V ((ι V hV c : ↥(fixedAddSub G M V)) : M)) := by
  refine ⟨fixedModulation G M, fun U hU => fixedEquiv G M U hU, ?_⟩
  intro U V hU hV h
  constructor
  · intro c
    rfl
  · intro c
    exact fixedEquiv_push G M U V hU hV h c

end IV_6_ex10

end Sec6A

end Neukirch_ANT_IV_6_Ex10
