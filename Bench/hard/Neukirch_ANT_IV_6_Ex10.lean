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
  sorry

end IV_6_ex10

end Sec6A

end Neukirch_ANT_IV_6_Ex10
