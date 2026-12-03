/- @problem
id:          NT-0322
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex9.lean
status:      staging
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


variable {G : Type u} [Group G] [TopologicalSpace G]
variable {A B : GModulation G} (h : A ⟶ B)

private def kernelPull {X Y : BSet G} (f : X ⟶ Y) :
    (h.app Y).ker →+ (h.app X).ker where
  toFun a := ⟨A.pull f a, by
    change h.app X (A.pull f a) = 0
    have hh := congrArg (fun k => k a.1) (h.natural_pull f)
    exact hh.trans ((congrArg (B.pull f) a.2).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def kernelPush {X Y : BSet G} (f : X ⟶ Y) :
    (h.app X).ker →+ (h.app Y).ker where
  toFun a := ⟨A.push f a, by
    change h.app Y (A.push f a) = 0
    have hh := congrArg (fun k => k a.1) (h.natural_push f)
    exact hh.trans ((congrArg (B.push f) a.2).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def kernelModulation : GModulation G where
  obj X := AddCommGrpCat.of (h.app X).ker
  pull := kernelPull h
  push := kernelPush h
  pull_id X := by ext a; exact congrArg (fun k => k a.1) (A.pull_id X)
  push_id X := by ext a; exact congrArg (fun k => k a.1) (A.push_id X)
  pull_comp f g := by ext a; exact congrArg (fun k => k a.1) (A.pull_comp f g)
  push_comp f g := by ext a; exact congrArg (fun k => k a.1) (A.push_comp f g)
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab
      apply Subtype.ext
      apply (A.additive i j hij).1
      exact Prod.ext
        (congrArg Subtype.val (congrArg Prod.fst hab))
        (congrArg Subtype.val (congrArg Prod.snd hab))
    · rintro ⟨a, b⟩
      obtain ⟨c, hc⟩ := (A.additive i j hij).2 (a.1, b.1)
      have hi : A.pull i c = a.1 := congrArg Prod.fst hc
      have hj : A.pull j c = b.1 := congrArg Prod.snd hc
      have hz : h.app Z c = 0 := by
        apply (B.additive i j hij).1
        apply Prod.ext
        · change B.pull i (h.app Z c) = B.pull i 0
          rw [map_zero]
          have hn := congrArg (fun k => k c) (h.natural_pull i)
          exact hn.symm.trans (by simpa only [AddMonoidHom.comp_apply, hi] using a.2)
        · change B.pull j (h.app Z c) = B.pull j 0
          rw [map_zero]
          have hn := congrArg (fun k => k c) (h.natural_pull j)
          exact hn.symm.trans (by simpa only [AddMonoidHom.comp_apply, hj] using b.2)
      exact ⟨⟨c, hz⟩, Prod.ext (Subtype.ext hi) (Subtype.ext hj)⟩
  mackey g' f' f g hc := by
    ext a
    exact congrArg (fun k => k a.1) (A.mackey g' f' f g hc)

private def kernelInclusion : kernelModulation h ⟶ A where
  app X := (h.app X).ker.subtype
  natural_pull _ := rfl
  natural_push _ := rfl

private def cokernelPull {X Y : BSet G} (f : X ⟶ Y) :
    (B.obj Y ⧸ (h.app Y).range) →+ (B.obj X ⧸ (h.app X).range) :=
  QuotientAddGroup.map _ _ (B.pull f) (by
    rintro _ ⟨a, rfl⟩
    change B.pull f (h.app Y a) ∈ (h.app X).range
    have hn := congrArg (fun k => k a) (h.natural_pull f)
    exact ⟨A.pull f a, hn⟩)

private def cokernelPush {X Y : BSet G} (f : X ⟶ Y) :
    (B.obj X ⧸ (h.app X).range) →+ (B.obj Y ⧸ (h.app Y).range) :=
  QuotientAddGroup.map _ _ (B.push f) (by
    rintro _ ⟨a, rfl⟩
    change B.push f (h.app X a) ∈ (h.app Y).range
    have hn := congrArg (fun k => k a) (h.natural_push f)
    exact ⟨A.push f a, hn⟩)

private noncomputable def cokernelModulation : GModulation G where
  obj X := AddCommGrpCat.of (B.obj X ⧸ (h.app X).range)
  pull := cokernelPull h
  push := cokernelPush h
  pull_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (B.pull_id X))
  push_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (B.push_id X))
  pull_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (B.pull_comp f g))
  push_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (B.push_comp f g))
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        apply QuotientAddGroup.eq.2
        have hi : B.pull i (-a + b) ∈ (h.app X).range := by
          simpa only [map_neg, map_add] using QuotientAddGroup.eq.1 (congrArg Prod.fst hab)
        have hj : B.pull j (-a + b) ∈ (h.app Y).range := by
          simpa only [map_neg, map_add] using QuotientAddGroup.eq.1 (congrArg Prod.snd hab)
        obtain ⟨ai, hai⟩ := hi
        obtain ⟨aj, haj⟩ := hj
        obtain ⟨c, hc⟩ := (A.additive i j hij).2 (ai, aj)
        refine ⟨c, ?_⟩
        apply (B.additive i j hij).1
        apply Prod.ext
        · change B.pull i (h.app Z c) = B.pull i (-a + b)
          rw [← hai]
          calc
            _ = h.app X (A.pull i c) := (congrArg (fun k => k c) (h.natural_pull i)).symm
            _ = h.app X ai := congrArg (h.app X) (congrArg Prod.fst hc)
        · change B.pull j (h.app Z c) = B.pull j (-a + b)
          rw [← haj]
          calc
            _ = h.app Y (A.pull j c) := (congrArg (fun k => k c) (h.natural_pull j)).symm
            _ = h.app Y aj := congrArg (h.app Y) (congrArg Prod.snd hc)
    · rintro ⟨a, b⟩
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        obtain ⟨c, hc⟩ := (B.additive i j hij).2 (a, b)
        refine ⟨QuotientAddGroup.mk' _ c, ?_⟩
        apply Prod.ext
        · exact congrArg (QuotientAddGroup.mk' _) (congrArg Prod.fst hc)
        · exact congrArg (QuotientAddGroup.mk' _) (congrArg Prod.snd hc)
  mackey g' f' f g hc := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (B.mackey g' f' f g hc))

private noncomputable def cokernelProjection : B ⟶ cokernelModulation h where
  app X := QuotientAddGroup.mk' _
  natural_pull _ := rfl
  natural_push _ := rfl

instance : Preadditive (GModulation G) where
  homGroup M N :=
    let add (f g : M ⟶ N) : M ⟶ N :=
      { app := fun X => f.app X + g.app X
        natural_pull := fun k => by
          ext a
          have hf := congrArg (fun q => q a) (f.natural_pull k)
          have hg := congrArg (fun q => q a) (g.natural_pull k)
          simpa only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add] using
            congrArg₂ (· + ·) hf hg
        natural_push := fun k => by
          ext a
          have hf := congrArg (fun q => q a) (f.natural_push k)
          have hg := congrArg (fun q => q a) (g.natural_push k)
          simpa only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add] using
            congrArg₂ (· + ·) hf hg }
    let zero : M ⟶ N :=
      { app := fun _ => 0
        natural_pull := fun _ => by ext; simp
        natural_push := fun _ => by ext; simp }
    let neg (f : M ⟶ N) : M ⟶ N :=
      { app := fun X => - f.app X
        natural_pull := fun k => by
          ext a
          simpa only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, map_neg] using
            congrArg Neg.neg (congrArg (fun q => q a) (f.natural_pull k))
        natural_push := fun k => by
          ext a
          simpa only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, map_neg] using
            congrArg Neg.neg (congrArg (fun q => q a) (f.natural_push k)) }
    letI : Zero (M ⟶ N) := ⟨zero⟩
    letI : Add (M ⟶ N) := ⟨add⟩
    letI : Neg (M ⟶ N) := ⟨neg⟩
    { add := add
      add_assoc := fun a b c => by apply GModulationHom.ext; funext X; ext x; exact add_assoc _ _ _
      zero := zero
      zero_add := fun a => by apply GModulationHom.ext; funext X; ext x; exact zero_add _
      add_zero := fun a => by apply GModulationHom.ext; funext X; ext x; exact add_zero _
      nsmul := nsmulRec
      add_comm := fun a b => by apply GModulationHom.ext; funext X; ext x; exact add_comm _ _
      neg := neg
      neg_add_cancel := fun a => by apply GModulationHom.ext; funext X; ext x; exact neg_add_cancel _
      zsmul := zsmulRec }
  add_comp P Q R f g h := by
    apply GModulationHom.ext; funext X; ext x
    change h.app X (f.app X x + g.app X x) =
      h.app X (f.app X x) + h.app X (g.app X x)
    exact map_add _ _ _
  comp_add P Q R f g h := by
    apply GModulationHom.ext; funext X; ext x
    change g.app X (f.app X x) + h.app X (f.app X x) =
      g.app X (f.app X x) + h.app X (f.app X x)
    rfl

private def kernelLift {T : GModulation G} (k : T ⟶ A) (hk : k ≫ h = 0) :
    T ⟶ kernelModulation h where
  app X :=
    { toFun := fun a => ⟨k.app X a, by
        have he := congrArg (fun q => q.app X a) hk
        exact he⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
  natural_pull f := by
    ext a
    apply Subtype.ext
    exact congrArg (fun q => q a) (k.natural_pull f)
  natural_push f := by
    ext a
    apply Subtype.ext
    exact congrArg (fun q => q a) (k.natural_push f)

private def kernelIsLimit :
    Limits.IsLimit (Limits.KernelFork.ofι (f := h) (kernelInclusion h) (by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      exact x.2)) :=
  Limits.KernelFork.IsLimit.ofι _ _ (fun k hk => kernelLift h k hk)
    (fun k hk => by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x; rfl)
    (by
      intro T k hk m hm
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      apply Subtype.ext
      have he := congrArg (fun q => q.app X x) hm
      exact he)

private noncomputable def cokernelDesc {T : GModulation G} (k : B ⟶ T)
    (hk : h ≫ k = 0) : cokernelModulation h ⟶ T where
  app X := QuotientAddGroup.lift _ (k.app X) (by
    intro a ha
    obtain ⟨b, rfl⟩ := ha
    have he := congrArg (fun q => q.app X b) hk
    exact he)
  natural_pull f := by
    ext q
    induction q using QuotientAddGroup.induction_on with | H b =>
      exact congrArg (fun q => q b) (k.natural_pull f)
  natural_push f := by
    ext q
    induction q using QuotientAddGroup.induction_on with | H b =>
      exact congrArg (fun q => q b) (k.natural_push f)

private noncomputable def cokernelIsColimit :
    Limits.IsColimit (Limits.CokernelCofork.ofπ (f := h) (cokernelProjection h) (by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      apply QuotientAddGroup.eq.mpr
      simpa using (show h.app X x ∈ (h.app X).range from ⟨x, rfl⟩))) :=
  Limits.CokernelCofork.IsColimit.ofπ _ _ (fun k hk => cokernelDesc h k hk)
    (fun k hk => by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x; rfl)
    (by
      intro T k hk m hm
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro q
      induction q using QuotientAddGroup.induction_on with | H x =>
        have he := congrArg (fun q => q.app X x) hm
        exact he)

instance : Limits.HasKernels (GModulation G) where
  has_limit := fun f => Limits.HasLimit.mk ⟨_, kernelIsLimit f⟩

instance : Limits.HasCokernels (GModulation G) where
  has_colimit := fun f => Limits.HasColimit.mk ⟨_, cokernelIsColimit f⟩

private def productModulation (M N : GModulation G) : GModulation G where
  obj X := AddCommGrpCat.of (M.obj X × N.obj X)
  pull f :=
    { toFun := fun p => (M.pull f p.1, N.pull f p.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _) }
  push f :=
    { toFun := fun p => (M.push f p.1, N.push f p.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _) }
  pull_id X := by ext p <;> simp [M.pull_id, N.pull_id]
  push_id X := by ext p <;> simp [M.push_id, N.push_id]
  pull_comp f g := by ext p <;> simp [M.pull_comp, N.pull_comp]
  push_comp f g := by ext p <;> simp [M.push_comp, N.push_comp]
  additive := by
    intro X Y Z i j hij
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ he
      apply Prod.ext
      · apply (M.additive i j hij).1
        exact Prod.ext (congrArg (fun q => q.1.1) he) (congrArg (fun q => q.2.1) he)
      · apply (N.additive i j hij).1
        exact Prod.ext (congrArg (fun q => q.1.2) he) (congrArg (fun q => q.2.2) he)
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      obtain ⟨m, hm⟩ := (M.additive i j hij).2 (a,c)
      obtain ⟨n, hn⟩ := (N.additive i j hij).2 (b,d)
      refine ⟨(m,n), ?_⟩
      change ((M.pull i m, N.pull i n), (M.pull j m, N.pull j n)) = ((a,b),(c,d))
      have hmi := congrArg Prod.fst hm
      have hmj := congrArg Prod.snd hm
      have hni := congrArg Prod.fst hn
      have hnj := congrArg Prod.snd hn
      exact Prod.ext (Prod.ext hmi hni) (Prod.ext hmj hnj)
  mackey g' f' f g hc := by
    ext p
    · exact congrArg (fun q => q p.1) (M.mackey g' f' f g hc)
    · exact congrArg (fun q => q p.2) (N.mackey g' f' f g hc)

private def productFst (M N : GModulation G) : productModulation M N ⟶ M where
  app X :=
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' _ _ := rfl }
  natural_pull _ := rfl
  natural_push _ := rfl

private def productSnd (M N : GModulation G) : productModulation M N ⟶ N where
  app X :=
    { toFun := Prod.snd
      map_zero' := rfl
      map_add' _ _ := rfl }
  natural_pull _ := rfl
  natural_push _ := rfl

private def productLift {T M N : GModulation G} (f : T ⟶ M) (g : T ⟶ N) :
    T ⟶ productModulation M N where
  app X :=
    { toFun := fun a => (f.app X a, g.app X a)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _) }
  natural_pull k := by
    ext a
    exact Prod.ext (congrArg (fun q => q a) (f.natural_pull k))
      (congrArg (fun q => q a) (g.natural_pull k))
  natural_push k := by
    ext a
    exact Prod.ext (congrArg (fun q => q a) (f.natural_push k))
      (congrArg (fun q => q a) (g.natural_push k))

private def productIsLimit (M N : GModulation G) :
    Limits.IsLimit (Limits.BinaryFan.mk (productFst M N) (productSnd M N)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f g => productLift f g)
    (fun f g => by apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x; rfl)
    (fun f g => by apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x; rfl)
    (by
      intro T f g m hm hn
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      exact Prod.ext (congrArg (fun q => q.app X x) hm)
        (congrArg (fun q => q.app X x) hn))

instance (M N : GModulation G) : Limits.HasLimit (Limits.pair M N) :=
  Limits.HasLimit.mk ⟨_, productIsLimit M N⟩

instance : Limits.HasBinaryProducts (GModulation G) :=
  Limits.hasBinaryProducts_of_hasLimit_pair (GModulation G)

private def zeroModulation : GModulation G where
  obj _ := AddCommGrpCat.of (Fin 0 → G → ℤ)
  pull _ := 0
  push _ := 0
  pull_id _ := Subsingleton.elim _ _
  push_id _ := Subsingleton.elim _ _
  pull_comp _ _ := Subsingleton.elim _ _
  push_comp _ _ := Subsingleton.elim _ _
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab; exact Subsingleton.elim _ _
    · intro b; exact ⟨0, Subsingleton.elim _ _⟩
  mackey _ _ _ _ _ := Subsingleton.elim _ _

private def zeroHom (M : GModulation G) : M ⟶ zeroModulation where
  app _ := 0
  natural_pull _ := by ext; simp
  natural_push _ := by ext; simp

private instance (M : GModulation G) : Nonempty (M ⟶ zeroModulation (G := G)) :=
  ⟨zeroHom M⟩

private instance (M : GModulation G) : Subsingleton (M ⟶ zeroModulation (G := G)) where
  allEq f g := by
    apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
    change (f.app X x : Fin 0 → G → ℤ) = g.app X x
    funext i
    exact Fin.elim0 i

instance : Limits.HasTerminal (GModulation G) :=
  Limits.hasTerminal_of_unique zeroModulation

instance : Limits.HasFiniteProducts (GModulation G) :=
  CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal

private theorem app_injective_of_mono [Mono h] (X : BSet G) :
    Function.Injective (h.app X) := by
  intro a b hab
  have hz : kernelInclusion h = 0 := by
    apply (cancel_mono h).mp
    rw [Limits.zero_comp]
    apply GModulationHom.ext; funext Y; apply AddMonoidHom.ext; intro y
    change h.app Y y.1 = 0
    exact y.2
  have hy : a - b ∈ (h.app X).ker := by
    change h.app X (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hz' := congrArg (fun q => q.app X ⟨a - b, hy⟩) hz
  change a - b = 0 at hz'
  exact sub_eq_zero.mp hz'

private theorem app_surjective_of_epi [Epi h] (X : BSet G) :
    Function.Surjective (h.app X) := by
  intro b
  have hz : cokernelProjection h = 0 := by
    apply (cancel_epi h).mp
    rw [Limits.comp_zero]
    apply GModulationHom.ext; funext Y; apply AddMonoidHom.ext; intro y
    apply QuotientAddGroup.eq.mpr
    simpa using (show h.app Y y ∈ (h.app Y).range from ⟨y, rfl⟩)
  have hz' := congrArg (fun q => q.app X b) hz
  change QuotientAddGroup.mk' _ b = 0 at hz'
  have hb := QuotientAddGroup.eq.mp hz'
  have hnb : -b ∈ (h.app X).range := by simpa using hb
  have hb' : b ∈ (h.app X).range := by simpa using (h.app X).range.neg_mem hnb
  exact hb'

private theorem monoPreimageExists [Mono h] {T : GModulation G} (k : T ⟶ B)
    (hk : k ≫ cokernelProjection h = 0) (X : BSet G) (t : T.obj X) :
    ∃ a : A.obj X, h.app X a = k.app X t := by
    have he := congrArg (fun q => q.app X t) hk
    change QuotientAddGroup.mk' _ (k.app X t) = 0 at he
    have hr := QuotientAddGroup.eq.mp he
    have hn : -k.app X t ∈ (h.app X).range := by simpa using hr
    simpa using (h.app X).range.neg_mem hn

private noncomputable def monoPreimage [Mono h] {T : GModulation G} (k : T ⟶ B)
    (hk : k ≫ cokernelProjection h = 0) (X : BSet G) (t : T.obj X) : A.obj X :=
  Classical.choose (monoPreimageExists h k hk X t)

private theorem monoPreimage_spec [Mono h] {T : GModulation G} (k : T ⟶ B)
    (hk : k ≫ cokernelProjection h = 0) (X : BSet G) (t : T.obj X) :
    h.app X (monoPreimage h k hk X t) = k.app X t := by
  unfold monoPreimage
  exact Classical.choose_spec (monoPreimageExists h k hk X t)

private noncomputable def monoKernelLift [Mono h] {T : GModulation G} (k : T ⟶ B)
    (hk : k ≫ cokernelProjection h = 0) : T ⟶ A where
  app X :=
    { toFun := monoPreimage h k hk X
      map_zero' := app_injective_of_mono h X (by
        rw [monoPreimage_spec, map_zero, map_zero])
      map_add' x y := app_injective_of_mono h X (by
        rw [monoPreimage_spec, map_add, map_add, monoPreimage_spec, monoPreimage_spec]) }
  natural_pull f := by
    apply AddMonoidHom.ext; intro x
    apply app_injective_of_mono h _
    have hn := congrArg (fun q => q (monoPreimage h k hk _ x)) (h.natural_pull f)
    change h.app _ (monoPreimage h k hk _ (T.pull f x)) =
      h.app _ (A.pull f (monoPreimage h k hk _ x))
    rw [monoPreimage_spec]
    calc
      k.app _ (T.pull f x) = B.pull f (k.app _ x) :=
        congrArg (fun q => q x) (k.natural_pull f)
      _ = B.pull f (h.app _ (monoPreimage h k hk _ x)) := by rw [monoPreimage_spec]
      _ = h.app _ (A.pull f (monoPreimage h k hk _ x)) := hn.symm
  natural_push f := by
    apply AddMonoidHom.ext; intro x
    apply app_injective_of_mono h _
    have hn := congrArg (fun q => q (monoPreimage h k hk _ x)) (h.natural_push f)
    change h.app _ (monoPreimage h k hk _ (T.push f x)) =
      h.app _ (A.push f (monoPreimage h k hk _ x))
    rw [monoPreimage_spec]
    calc
      k.app _ (T.push f x) = B.push f (k.app _ x) :=
        congrArg (fun q => q x) (k.natural_push f)
      _ = B.push f (h.app _ (monoPreimage h k hk _ x)) := by rw [monoPreimage_spec]
      _ = h.app _ (A.push f (monoPreimage h k hk _ x)) := hn.symm

private noncomputable def monoIsLimit [Mono h] :
    Limits.IsLimit (Limits.KernelFork.ofι (f := cokernelProjection h) h (by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      apply QuotientAddGroup.eq.mpr
      simpa using (show h.app X x ∈ (h.app X).range from ⟨x, rfl⟩))) :=
  Limits.KernelFork.IsLimit.ofι _ _ (fun k hk => monoKernelLift h k hk)
    (fun k hk => by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      exact monoPreimage_spec h k hk X x)
    (by
      intro T k hk m hm
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      apply app_injective_of_mono h X
      change h.app X (m.app X x) = h.app X (monoPreimage h k hk X x)
      rw [monoPreimage_spec]
      exact congrArg (fun q => q.app X x) hm)

instance : IsNormalMonoCategory (GModulation G) where
  normalMonoOfMono := fun f _ => ⟨{
    Z := cokernelModulation f
    g := cokernelProjection f
    w := by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      apply QuotientAddGroup.eq.mpr
      simpa using (show f.app X x ∈ (f.app X).range from ⟨x, rfl⟩)
    isLimit := monoIsLimit f }⟩

private noncomputable def epiPreimage [Epi h] (X : BSet G) (b : B.obj X) : A.obj X :=
  Classical.choose (app_surjective_of_epi h X b)

private theorem epiPreimage_spec [Epi h] (X : BSet G) (b : B.obj X) :
    h.app X (epiPreimage h X b) = b :=
  Classical.choose_spec (app_surjective_of_epi h X b)

private noncomputable def epiDesc [Epi h] {T : GModulation G} (k : A ⟶ T)
    (hk : kernelInclusion h ≫ k = 0) : B ⟶ T where
  app X :=
    { toFun := fun b => k.app X (epiPreimage h X b)
      map_zero' := by
        let a := epiPreimage h X 0
        have ha : h.app X a = 0 := epiPreimage_spec h X 0
        have he := congrArg (fun q => q.app X ⟨a, ha⟩) hk
        change k.app X a = 0 at he
        exact he
      map_add' b c := by
        let a := epiPreimage h X (b + c) - epiPreimage h X b - epiPreimage h X c
        have ha : h.app X a = 0 := by
          dsimp [a]
          rw [map_sub, map_sub, epiPreimage_spec, epiPreimage_spec, epiPreimage_spec]
          abel
        have he := congrArg (fun q => q.app X ⟨a, ha⟩) hk
        change k.app X a = 0 at he
        dsimp [a] at he
        rw [map_sub, map_sub] at he
        apply sub_eq_zero.mp
        change k.app X (epiPreimage h X (b + c)) -
          (k.app X (epiPreimage h X b) + k.app X (epiPreimage h X c)) = 0
        abel_nf at he ⊢
        exact he }
  natural_pull f := by
    apply AddMonoidHom.ext; intro b
    let a := A.pull f (epiPreimage h _ b) - epiPreimage h _ (B.pull f b)
    have ha : h.app _ a = 0 := by
      dsimp [a]
      rw [map_sub]
      have hn := congrArg (fun q => q (epiPreimage h _ b)) (h.natural_pull f)
      change h.app _ (A.pull f (epiPreimage h _ b)) = B.pull f (h.app _ (epiPreimage h _ b)) at hn
      rw [hn, epiPreimage_spec, epiPreimage_spec, sub_self]
    have he := congrArg (fun q => q.app _ ⟨a, ha⟩) hk
    change k.app _ a = 0 at he
    dsimp [a] at he
    rw [map_sub, sub_eq_zero] at he
    change k.app _ (epiPreimage h _ (B.pull f b)) =
      T.pull f (k.app _ (epiPreimage h _ b))
    rw [← he]
    exact congrArg (fun q => q (epiPreimage h _ b)) (k.natural_pull f)
  natural_push f := by
    apply AddMonoidHom.ext; intro b
    let a := A.push f (epiPreimage h _ b) - epiPreimage h _ (B.push f b)
    have ha : h.app _ a = 0 := by
      dsimp [a]
      rw [map_sub]
      have hn := congrArg (fun q => q (epiPreimage h _ b)) (h.natural_push f)
      change h.app _ (A.push f (epiPreimage h _ b)) = B.push f (h.app _ (epiPreimage h _ b)) at hn
      rw [hn, epiPreimage_spec, epiPreimage_spec, sub_self]
    have he := congrArg (fun q => q.app _ ⟨a, ha⟩) hk
    change k.app _ a = 0 at he
    dsimp [a] at he
    rw [map_sub, sub_eq_zero] at he
    change k.app _ (epiPreimage h _ (B.push f b)) =
      T.push f (k.app _ (epiPreimage h _ b))
    rw [← he]
    exact congrArg (fun q => q (epiPreimage h _ b)) (k.natural_push f)

private noncomputable def epiIsColimit [Epi h] :
    Limits.IsColimit (Limits.CokernelCofork.ofπ (f := kernelInclusion h) h (by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      change h.app X x.1 = 0
      exact x.2)) :=
  Limits.CokernelCofork.IsColimit.ofπ _ _ (fun k hk => epiDesc h k hk)
    (fun k hk => by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      change k.app X (epiPreimage h X (h.app X x)) = k.app X x
      let a := epiPreimage h X (h.app X x) - x
      have ha : h.app X a = 0 := by
        dsimp [a]
        rw [map_sub, epiPreimage_spec, sub_self]
      have he := congrArg (fun q => q.app X ⟨a, ha⟩) hk
      change k.app X a = 0 at he
      dsimp [a] at he
      rw [map_sub, sub_eq_zero] at he
      exact he)
    (by
      intro T k hk m hm
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro b
      obtain ⟨a, rfl⟩ := app_surjective_of_epi h X b
      have he := congrArg (fun q => q.app X a) hm
      change m.app X (h.app X a) = k.app X a at he
      change m.app X (h.app X a) = k.app X (epiPreimage h X (h.app X a))
      let d := epiPreimage h X (h.app X a) - a
      have hd : h.app X d = 0 := by
        dsimp [d]
        rw [map_sub, epiPreimage_spec, sub_self]
      have hk' := congrArg (fun q => q.app X ⟨d, hd⟩) hk
      change k.app X d = 0 at hk'
      dsimp [d] at hk'
      rw [map_sub, sub_eq_zero] at hk'
      exact he.trans hk'.symm)

instance : IsNormalEpiCategory (GModulation G) where
  normalEpiOfEpi := fun f _ => ⟨{
    W := kernelModulation f
    g := kernelInclusion f
    w := by
      apply GModulationHom.ext; funext X; apply AddMonoidHom.ext; intro x
      change f.app X x.1 = 0
      exact x.2
    isColimit := epiIsColimit f }⟩

instance : Abelian (GModulation G) where


variable (G : Type u) [Group G] [TopologicalSpace G]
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
  exact ⟨inferInstance⟩

end IV_6_ex9

end Sec6A

end Neukirch_ANT_IV_6_Ex9
