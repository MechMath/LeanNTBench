/- @problem
id:          NT-0322
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/332
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex9



namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 9 — G-modulations (Mackey functors) form an abelian category ═══════════════ -/

namespace IV_6_ex9

open CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- An object of `B(G)`: a finite set with a continuous `G`-operation
(all point stabilizers open). -/
structure BSet : Type (u + 1) where
  carrier : Type u
  [fin : Finite carrier]
  [act : MulAction G carrier]
  cont : ∀ x : carrier, IsOpen {σ : G | σ • x = x}

instance (X : BSet G) : Finite X.carrier := X.fin
instance (X : BSet G) : MulAction G X.carrier := X.act

/-- The category `B(G)` of finite continuous `G`-sets, with `G`-equivariant
maps as morphisms. -/
instance : Category (BSet G) where
  Hom X Y := {φ : X.carrier → Y.carrier // ∀ (σ : G) (x : X.carrier), φ (σ • x) = σ • φ x}
  id X := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun σ x => by simp [f.2, g.2]⟩

/-- `Z` is the disjoint union `X ⊔ Y` via the pair of maps `i : X → Z`,
`j : Y → Z` (elementwise coproduct diagram). -/
def IsDisjointUnion (X Y Z : BSet G) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  Function.Injective i.1 ∧ Function.Injective j.1 ∧
    (∀ z : Z.carrier, (∃ x, i.1 x = z) ∨ (∃ y, j.1 y = z)) ∧
    ∀ (x : X.carrier) (y : Y.carrier), i.1 x ≠ j.1 y

/-- The square `X ←g'– X' –f'→ Y'`, `X –f→ Y ←g– Y'` is **cartesian**:
it commutes and `X'` is the fibre product `X ×_Y Y'` (elementwise universal
property). -/
def IsCartesianSq (X Y X' Y' : BSet G) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop :=
  (∀ w : X'.carrier, f.1 (g'.1 w) = g.1 (f'.1 w)) ∧
    ∀ (a : X.carrier) (b : Y'.carrier), f.1 a = g.1 b →
      ∃! w : X'.carrier, g'.1 w = a ∧ f'.1 w = b

/-- A **`G`-modulation** (bracketed definitions folded into the exercise):
a *double functor* `A = (A^*, A_*) : B(G) → (ab)` — a contravariant functor
`A^*` (`pull`) and a covariant functor `A_*` (`push`) with the *same* values
`A^*(X) = A_*(X) = A(X)` (`obj`, so the object identification of the book is
built in) — such that
(i)  `A(X ⊔ Y) = A(X) × A(Y)` (the canonical map given by the two
     restrictions is bijective for every disjoint-union diagram), and
(ii) for every cartesian square in `B(G)`, the induced square in `(ab)`
     commutes (the Mackey base-change condition `f'_* ∘ g'^* = g^* ∘ f_*`).
(`G`-modulations were introduced by A. Dress under the name **Mackey
functors**.) -/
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

/-- A homomorphism `h : A → B` of `G`-modulations: a family of homomorphisms
`h(X) : A(X) → B(X)` representing natural transformations `A^* → B^*` and
`A_* → B_*` (bracketed definition folded into the exercise). -/
@[ext]
structure GModulationHom (M N : GModulation G) : Type (u + 1) where
  app : ∀ X : BSet G, M.obj X →+ N.obj X
  natural_pull : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app X).comp (M.pull f) = (N.pull f).comp (app Y)
  natural_push : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app Y).comp (M.push f) = (N.push f).comp (app X)

/-- The category of `G`-modulations. -/
instance : Category (GModulation G) where
  Hom M N := GModulationHom G M N
  id M := ⟨fun X => AddMonoidHom.id _, fun f => by ext c; rfl, fun f => by ext c; rfl⟩
  comp η θ := ⟨fun X => (θ.app X).comp (η.app X), fun f => by
      ext c
      have h1 := congrArg (fun (u : _ →+ _) => u c) (η.natural_pull f)
      have h2 := congrArg (fun (u : _ →+ _) => u (η.app _ c)) (θ.natural_pull f)
      simp only [AddMonoidHom.comp_apply] at h1 h2 ⊢
      rw [h1, h2], fun f => by
      ext c
      have h1 := congrArg (fun (u : _ →+ _) => u c) (η.natural_push f)
      have h2 := congrArg (fun (u : _ →+ _) => u (η.app _ c)) (θ.natural_push f)
      simp only [AddMonoidHom.comp_apply] at h1 h2 ⊢
      rw [h1, h2]⟩
  id_comp η := by ext X c; rfl
  comp_id η := by ext X c; rfl
  assoc η θ ι := by ext X c; rfl

/-- **Neukirch IV.§6, Exercise 9** (book p. 307).

"Show: `G`-modulations form an abelian category."

(`G` profinite, as in the ambient setting of the exercises.)  Encoded as the
existence of an `Abelian` structure (in the sense of Mathlib's
`CategoryTheory.Abelian`: preadditive with finite biproducts, kernels,
cokernels, and normal monos and epis) on the category `GModulation G` defined
above. -/
theorem statement
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] :
    Nonempty (CategoryTheory.Abelian (GModulation G)) := by
  sorry

end IV_6_ex9

end Sec6A

end Neukirch_ANT_IV_6_Ex9
