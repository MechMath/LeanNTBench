import Mathlib


/- NT0308 local proof closure: prepared for eventual complete standalone solution. -/
namespace NT0308InlineClosure
/- Inlined proof dependencies from Common/ClassField/Norm.lean. Original attribution retained. -/
section Common_ClassField_Norm
/-
Copyright (c) 2026 Naganori Yamaguchi. All rights reserved.
Released under Apache 2.0 license.
Adapted from ClassFieldTheory.AbstractClassFieldTheory.Degree.Norm,
https://github.com/n-yamaguchi-0729/ClassFieldTheory
commit 7713795234690681b4406ae198b07aa95e82716a.
The adaptation uses multiplicative modules and plain subgroups, and is
independently checked against this repository's Lean 4.29.1 toolchain.
-/

/-! Actual coset-product norms between fixed subgroups, including non-Galois
extensions. Only well-definedness of the maps is proved here. -/

namespace LeanNTBench.ClassField

noncomputable section

variable (G A : Type*) [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- Fixed elements under a subgroup of the acting group. -/
def fixedSubgroup (H : Subgroup G) : Subgroup A where
  carrier := {a | ∀ h : H, (h : G) • a = a}
  one_mem' := by simp
  mul_mem' ha hb := by intro h; simp [smul_mul', ha h, hb h]
  inv_mem' ha := by intro h; simp [smul_inv', ha h]

/-- The action of a coset on an element fixed by the smaller subgroup. -/
def cosetAction (H L : Subgroup G) (hLH : L ≤ H) (a : fixedSubgroup G A L)
    (q : H ⧸ L.subgroupOf H) : A :=
  Quotient.liftOn' q (fun h : H => (h : G) • a.val) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ L.subgroupOf H := QuotientGroup.leftRel_apply.mp hxy
    let l : L := ⟨((x⁻¹ * y : H) : G), hmem⟩
    have hy : y = x * ⟨l.val, hLH l.property⟩ := by
      apply Subtype.ext
      simp [l]
    rw [hy]
    change (x : G) • a.val = ((x : G) * l.val) • a.val
    rw [mul_smul, a.property l])

@[simp] theorem cosetAction_mk (H L : Subgroup G) (hLH : L ≤ H)
    (a : fixedSubgroup G A L) (h : H) :
    cosetAction G A H L hLH a (QuotientGroup.mk h) = (h : G) • a.val := rfl

/-- Coset-product norm, before restricting its target to fixed elements. -/
def normValue (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) : A := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  exact ∏ q, cosetAction G A H L hLH a q

private def cosetLeftEquiv (H L : Subgroup G) (h : H) :
    (H ⧸ L.subgroupOf H) ≃ (H ⧸ L.subgroupOf H) where
  toFun q := h • q
  invFun q := h⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp

/-- The product lies in the fixed subgroup of the base. -/
theorem normValue_fixed (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) (h : H) :
    (h : G) • normValue G A H L hLH a = normValue G A H L hLH a := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  have ht (q : H ⧸ L.subgroupOf H) :
      (h : G) • cosetAction G A H L hLH a q =
        cosetAction G A H L hLH a (cosetLeftEquiv G H L h q) := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (h : G) • ((x : G) • a.val) = ((h : G) * (x : G)) • a.val
      exact (mul_smul _ _ _).symm
  unfold normValue
  simp_rw [Finset.smul_prod', ht]
  exact (cosetLeftEquiv G H L h).prod_comp (cosetAction G A H L hLH a)

/-- The genuine finite relative norm on fixed subgroups. -/
def relativeNorm (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] : fixedSubgroup G A L →* fixedSubgroup G A H where
  toFun a := ⟨normValue G A H L hLH a, normValue_fixed G A H L hLH a⟩
  map_one' := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    unfold normValue
    change (∏ q, cosetAction G A H L hLH 1 q) = 1
    apply Finset.prod_eq_one
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp
  map_mul' a b := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    change (∏ q, cosetAction G A H L hLH (a * b) q) =
      (∏ q, cosetAction G A H L hLH a q) * (∏ q, cosetAction G A H L hLH b q)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp [smul_mul']

end
end LeanNTBench.ClassField
end Common_ClassField_Norm

/- Inlined proof dependencies from Common/LocalField/NormCompletion.lean. Original attribution retained. -/
section Common_LocalField_NormCompletion

/-!
# Completion by a family of quotient groups

Given a decreasing family of additive subgroups, the completion is the subgroup
of compatible families in the product of the corresponding quotient groups.
-/

namespace LeanNTBench.LocalField

variable {A I : Type*} [AddCommGroup A] [Preorder I]

/-- A decreasing family of additive subgroups, indexed by refinement. -/
structure QuotientSystem (A I : Type*) [AddCommGroup A] [Preorder I] where
  subgroup : I → AddSubgroup A
  antitone : ∀ {i j}, i ≤ j → subgroup j ≤ subgroup i

namespace QuotientSystem

variable (S : QuotientSystem A I)

/-- The quotient at level `i`. -/
abbrev Level (i : I) := A ⧸ S.subgroup i

/-- The map from a finer quotient to a coarser quotient. -/
def transition {i j : I} (h : i ≤ j) : S.Level j →+ S.Level i :=
  QuotientAddGroup.map (S.subgroup j) (S.subgroup i) (AddMonoidHom.id A)
    (by simpa using S.antitone h)

@[simp] theorem transition_mk {i j : I} (h : i ≤ j) (a : A) :
    S.transition h (QuotientAddGroup.mk a : S.Level j) =
      (QuotientAddGroup.mk a : S.Level i) := by
  rfl

/-- Families whose coordinates agree under every refinement map. -/
def compatible : AddSubgroup (∀ i : I, S.Level i) where
  carrier := {x | ∀ {i j}, ∀ h : i ≤ j, S.transition h (x j) = x i}
  zero_mem' := by
    intro i j h
    exact map_zero _
  add_mem' := by
    intro x y hx hy i j h
    simp [hx h, hy h]
  neg_mem' := by
    intro x hx i j h
    simp [hx h]

/-- The quotient-family completion. -/
abbrev Completion := S.compatible

/-- The canonical map sending an element to all its quotient classes. -/
def toCompletion : A →+ S.Completion where
  toFun a := ⟨fun i => QuotientAddGroup.mk a, by
    intro i j h
    exact S.transition_mk h a⟩
  map_zero' := by
    ext i
    exact map_zero (QuotientAddGroup.mk' (S.subgroup i))
  map_add' a b := by
    ext i
    exact map_add (QuotientAddGroup.mk' (S.subgroup i)) a b

/-- Evaluation of a compatible family at level `i`. -/
def projection (i : I) : S.Completion →+ S.Level i where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projection_toCompletion (i : I) (a : A) :
    S.projection i (S.toCompletion a) = QuotientAddGroup.mk a := rfl

theorem projection_compatible {i j : I} (h : i ≤ j) (x : S.Completion) :
    S.transition h (S.projection j x) = S.projection i x := x.2 h

end QuotientSystem

namespace QuotientSystem

variable {B J : Type*} [AddCommGroup B] [Preorder J]

/-- A map between quotient systems. A target level uses the indicated source
level, and the group map sends its defining subgroup into the target one. -/
structure Hom (S : QuotientSystem A I) (T : QuotientSystem B J) where
  index : J → I
  index_mono : Monotone index
  map : A →+ B
  respects : ∀ j, S.subgroup (index j) ≤ (T.subgroup j).comap map

variable {S : QuotientSystem A I} {T : QuotientSystem B J}

/-- The induced map at a quotient level. -/
def Hom.level (F : Hom S T) (j : J) : S.Level (F.index j) →+ T.Level j :=
  QuotientAddGroup.map (S.subgroup (F.index j)) (T.subgroup j) F.map (F.respects j)

@[simp] theorem Hom.level_mk (F : Hom S T) (j : J) (a : A) :
    F.level j (QuotientAddGroup.mk a : S.Level (F.index j)) =
      (QuotientAddGroup.mk (F.map a) : T.Level j) := rfl

theorem Hom.level_transition (F : Hom S T) {j k : J} (h : j ≤ k)
    (x : S.Level (F.index k)) :
    T.transition h (F.level k x) =
      F.level j (S.transition (F.index_mono h) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a => simp

/-- A quotient-system map sends compatible families to compatible families. -/
def Hom.completion (F : Hom S T) : S.Completion →+ T.Completion where
  toFun x := ⟨fun j => F.level j (x.1 (F.index j)), by
    intro j k h
    rw [F.level_transition h]
    exact congrArg (F.level j) (S.projection_compatible (F.index_mono h) x)⟩
  map_zero' := by
    ext j
    exact map_zero (F.level j)
  map_add' x y := by
    ext j
    exact map_add (F.level j) (x.1 (F.index j)) (y.1 (F.index j))

@[simp] theorem Hom.completion_toCompletion (F : Hom S T) (a : A) :
    F.completion (S.toCompletion a) = T.toCompletion (F.map a) := by
  ext j
  rfl

end QuotientSystem

end LeanNTBench.LocalField
end Common_LocalField_NormCompletion

/- Inlined proof dependencies from Common/ClassField/Modulation.lean. Original attribution retained. -/
section Common_ClassField_Modulation

namespace LeanNTBench.ClassField


namespace Sec6B

open scoped BigOperators

universe u v

/- ═══════════════════════════════════════════════════════════════════════════
   Shared section: `B(G)`, `G`-modulations, Galois maps, inertia/ramification.
   ═══════════════════════════════════════════════════════════════════════════ -/

namespace IV_6_common

open CategoryTheory

/-- Auxiliary instance so that `ℤ_[p]` may be indexed by `Nat.Primes`. -/
instance instFactPrime (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ`: the product `∏_p ℤ_p` over all primes, canonically isomorphic
(by CRT) to the profinite completion `Ẑ = varprojlim ℤ/nℤ` of `ℤ`. -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- An object of `B(G)`: a finite set with a continuous `G`-operation (all point
stabilizers open). -/
structure BSet : Type (u + 1) where
  carrier : Type u
  [fin : Finite carrier]
  [act : MulAction G carrier]
  cont : ∀ x : carrier, IsOpen {σ : G | σ • x = x}

instance (X : BSet G) : Finite X.carrier := X.fin
instance (X : BSet G) : MulAction G X.carrier := X.act

/-- The category `B(G)` of finite continuous `G`-sets, with `G`-equivariant maps
as morphisms. -/
instance : Category (BSet G) where
  Hom X Y := {φ : X.carrier → Y.carrier // ∀ (σ : G) (x : X.carrier), φ (σ • x) = σ • φ x}
  id X := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun σ x => by simp [f.2, g.2]⟩

/-- `Z` is the disjoint union `X ⊔ Y` via `i : X → Z`, `j : Y → Z`. -/
def IsDisjointUnion (X Y Z : BSet G) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  Function.Injective i.1 ∧ Function.Injective j.1 ∧
    (∀ z : Z.carrier, (∃ x, i.1 x = z) ∨ (∃ y, j.1 y = z)) ∧
    ∀ (x : X.carrier) (y : Y.carrier), i.1 x ≠ j.1 y

/-- The square `X ←g'– X' –f'→ Y'`, `X –f→ Y ←g– Y'` is **cartesian**: it
commutes and `X'` is the fibre product `X ×_Y Y'`. -/
def IsCartesianSq (X Y X' Y' : BSet G) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop :=
  (∀ w : X'.carrier, f.1 (g'.1 w) = g.1 (f'.1 w)) ∧
    ∀ (a : X.carrier) (b : Y'.carrier), f.1 a = g.1 b →
      ∃! w : X'.carrier, g'.1 w = a ∧ f'.1 w = b

/-- A **`G`-modulation** (Mackey functor): a double functor `A = (A^*, A_*)` with
`A^*(X) = A_*(X) = A(X)` (`obj`), contravariant `pull =: f^*`, covariant
`push =: f_*`, satisfying additivity on disjoint unions and the Mackey
base-change condition on cartesian squares. -/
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

/-- A homomorphism `h : A → B` of `G`-modulations: components `h(X)` representing
natural transformations `A^* → B^*` and `A_* → B_*`. -/
@[ext]
structure GModulationHom (M N : GModulation G) : Type (u + 1) where
  app : ∀ X : BSet G, M.obj X →+ N.obj X
  natural_pull : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app X).comp (M.pull f) = (N.pull f).comp (app Y)
  natural_push : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app Y).comp (M.push f) = (N.push f).comp (app X)

/-- `X` is **connected** (nonempty and transitive). -/
def IsConn (X : BSet G) : Prop :=
  Nonempty X.carrier ∧ ∀ a b : X.carrier, ∃ σ : G, σ • a = b

/-- `G(X|Y) = Aut_Y(X)`: the group of `G`-equivariant automorphisms of `X` over
`Y`, as a subgroup of `Equiv.Perm X.carrier`. -/
def deck {X Y : BSet G} (f : X ⟶ Y) : Subgroup (Equiv.Perm X.carrier) where
  carrier := {e : Equiv.Perm X.carrier |
    (∀ (σ : G) (a : X.carrier), e (σ • a) = σ • e a) ∧ ∀ a : X.carrier, f.1 (e a) = f.1 a}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {e₁ e₂} h₁ h₂ => ⟨fun σ a => by
      simp only [Equiv.Perm.mul_apply, h₂.1, h₁.1], fun a => by
      simp only [Equiv.Perm.mul_apply, h₂.2, h₁.2]⟩
  inv_mem' := fun {e} h => by
    refine ⟨fun σ a => e.injective ?_, fun a => ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h.1, Equiv.apply_symm_apply]
    · have hthis := h.2 (e⁻¹ a)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hthis
      rw [Equiv.Perm.inv_def]
      exact hthis.symm

/-- A deck transformation `e ∈ G(X|Y)`, regarded as an endomorphism `X ⟶ X`
in `B(G)`; its `pull` is the operator `e^*` acting on `A(X)`. -/
def deckMor {X Y : BSet G} (f : X ⟶ Y) (e : ↥(deck G f)) : X ⟶ X :=
  ⟨(e.1 : Equiv.Perm X.carrier), e.2.1⟩

/-- `f : X → Y` is **Galois**: `X` and `Y` are connected and `G(X|Y)` operates
transitively on the fibres `f⁻¹(y)`. -/
def IsGaloisMap {X Y : BSet G} (f : X ⟶ Y) : Prop :=
  IsConn G X ∧ IsConn G Y ∧ ∀ a b : X.carrier, f.1 a = f.1 b → ∃ e ∈ deck G f, e a = b

/-- `d(G_x) ⊆ Ẑ`: the additive subgroup generated by the image, under `d`, of the
stabilizer `G_x = π₁(X, x)`. -/
noncomputable def dImg (d : G → ZHatModel) {X : BSet G} (x : X.carrier) : AddSubgroup ZHatModel :=
  AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G))

/-- The **inertia degree** `f_{X|Y} = (d(G_y) : d(G_x))` of `f : X → Y`
(connected, base point `x`, `y = f x`); `d(G_x) ⊆ d(G_y)` since `G_x ⊆ G_y`. -/
noncomputable def inertiaDeg (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) : ℕ :=
  (dImg G d x).relIndex (dImg G d (f.1 x))

/-- `ker(d) ≤ G` for an additive homomorphism `d : G → Ẑ`. -/
def dKernel (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : Subgroup G where
  carrier := {σ : G | d σ = 0}
  one_mem' := by
    show d (1 : G) = 0
    have h := hd 1 1; rw [one_mul] at h; linear_combination -h
  mul_mem' := by
    intro a b ha hb
    show d (a * b) = 0
    rw [hd a b, ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    show d a⁻¹ = 0
    have h1 : d (1 : G) = 0 := by have h := hd 1 1; rw [one_mul] at h; linear_combination -h
    have h := hd a a⁻¹; rw [mul_inv_cancel, h1, ha, zero_add] at h; exact h.symm

/-- The inertia subgroup `I_x = ker(d : G_x → Ẑ) = ker d ⊓ G_x`. -/
def inertiaSub (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) : Subgroup G :=
  dKernel G d hd ⊓ MulAction.stabilizer G x

/-- The **ramification index** `e_{X|Y} = (I_y : I_x)` of `f : X → Y` (connected,
base point `x`, `y = f x`); `I_x ⊆ I_y`. -/
noncomputable def ramIdx (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) : ℕ :=
  (inertiaSub G d hd x).relIndex (inertiaSub G d hd (f.1 x))

/-- `f : X → Y` is **unramified** if its ramification index is `1`. -/
def Unramified (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) : Prop :=
  ramIdx G d hd f x = 1

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The connected object `G/G_K = G/U` of `B(G)` for an open subgroup `U`
(finite by compactness; stabilizers are conjugates of `U`, hence open). -/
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

end IV_6_common
namespace IV_6_ex15
open IV_6_common CategoryTheory
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- `Zmod` (with connected identifications `ι`) **is the `Ẑ`-modulation** defined
by `d`: for a map `f : X → Y` of connected `G`-sets (base point `x`, `y = f x`),
`f^* = pull f` is multiplication by the ramification index `e_{X|Y}` and
`f_* = push f` is multiplication by the inertia degree `f_{X|Y}`. -/
def IsZHatMod (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (ι : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel)) : Prop :=
  ∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (x : X.carrier),
    (∀ c : Zmod.obj Y, ι X hX (Zmod.pull f c) = (ramIdx G d hd f x) • ι Y hY c) ∧
    (∀ c : Zmod.obj X, ι Y hY (Zmod.push f c) = (inertiaDeg G d f x) • ι X hX c)

end IV_6_ex15

namespace IV_6_ex17

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A **henselian valuation of a `G`-modulation `A`** (definition folded into the
exercise): a homomorphism of modulations `v : A → Ẑ` such that the submodulation
`v(A) ⊆ Ẑ` comes from a subgroup `Z ⊆ Ẑ` (the same on every connected `X`) with
`ℤ ⊆ Z` and `Z/nZ = ℤ/nℤ` for all `n ≥ 1`.  (The kernel `U`, with
`U(X) = ker(v.app X)`, is Neukirch's unit submodulation.) -/
def IsHenselianVal (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (_hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod) : Prop :=
  ∃ Z : AddSubgroup ZHatModel,
    -- ℤ ⊆ Z
    (∀ m : ℤ, (m : ZHatModel) ∈ Z) ∧
    -- Z/nZ = ℤ/nℤ:  Z = ℤ + nZ and ℤ ∩ nZ ⊆ nℤ, for all n ≥ 1
    (∀ n : ℕ, 0 < n → ∀ z ∈ Z, ∃ (m : ℤ) (w : ZHatModel), w ∈ Z ∧ z = (m : ZHatModel) + n • w) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ, ((m : ZHatModel) ∈ (fun w => (n : ℤ) • w) '' (Z : Set ZHatModel)) →
      (n : ℤ) ∣ m) ∧
    -- v(A) comes from Z (identically on every connected object)
    (∀ (X : BSet G) (hX : IsConn G X),
      AddSubgroup.map (ιZ X hX).toAddMonoidHom (v.app X).range = Z)

end IV_6_ex17

namespace IV_6_ex18

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The **hypotheses of Exercise 18** on a `G`-modulation `A` with henselian
valuation `v : A → Ẑ` (unit submodulation `U(X) = ker(v.app X)`):

(1) for every unramified map `f : X → Y` of connected `G`-sets (base point `x`)
and every generator `φ` of the (cyclic) deck group `G(X|Y)`, the sequence
`0 → U(Y) --f^*--> U(X) --(φ^*-1)--> U(X) --f_*--> U(Y) → 0` is exact
(written elementwise; `φ^* = A.pull (deckMor φ)`, `f^* = A.pull f`,
`f_* = A.push f`);

(2) `A(Y)^{[X:Y]} ⊆ f_* A(X)` for every Galois map `f : X → Y`
(`A(Y)^{[X:Y]}` written additively as `[X:Y] • A(Y)`, `[X:Y] = #f⁻¹(y)`). -/
def Hyp18 (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (A : GModulation G) (v : GModulationHom G A Zmod) : Prop :=
  (∀ (X Y : BSet G), IsConn G X → IsConn G Y → ∀ (f : X ⟶ Y) (x : X.carrier),
      Unramified G d hd f x → ∀ (φ : ↥(deck G f)),
      (∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k) →
      (∀ b : A.obj Y, v.app Y b = 0 → A.pull f b = 0 → b = 0) ∧
      (∀ a : A.obj X, v.app X a = 0 →
        (A.pull (deckMor G f φ) a - a = 0 ↔ ∃ b : A.obj Y, v.app Y b = 0 ∧ A.pull f b = a)) ∧
      (∀ a : A.obj X, v.app X a = 0 →
        (A.push f a = 0 ↔ ∃ a' : A.obj X, v.app X a' = 0 ∧ A.pull (deckMor G f φ) a' - a' = a)) ∧
      (∀ b : A.obj Y, v.app Y b = 0 → ∃ a : A.obj X, v.app X a = 0 ∧ A.push f a = b)) ∧
  (∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f → ∀ (y : Y.carrier) (b : A.obj Y),
      (Nat.card {a : X.carrier // f.1 a = y}) • b ∈ (A.push f).range)

end IV_6_ex18

namespace IV_6_ex19

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The **additional hypothesis of Exercise 19**: for every Galois `f : X → Y`
with cyclic `G(X|Y)` (generator `σ`), `(A(Y) : f_* A(X)) = [X:Y]` and
`ker f_* = im(σ^* - 1)` (`f_* = A.push f`, `σ^* = A.pull (deckMor σ)`). -/
def Hyp19 (A : GModulation G) : Prop :=
  ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f → ∀ (σ : ↥(deck G f)),
    (∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σ ^ k) → ∀ (y : Y.carrier),
    (A.push f).range.index = Nat.card {a : X.carrier // f.1 a = y} ∧
    (A.push f).ker = ((A.pull (deckMor G f σ)) - AddMonoidHom.id (A.obj X)).range

end IV_6_ex19

/- ═══════════════ IV.6 Exercise 20 — the canonical A → π^{ab} with kernel NA, inducing Â ≅ π^{ab} ═══════════════ -/

namespace IV_6_ex20

open IV_6_common CategoryTheory
open LeanNTBench.LocalField

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A continuous group homomorphism induces a homomorphism on topological
abelianizations. This gives the covariant maps of `πᵃᵇ` on connected orbits. -/
noncomputable def topAbelianizationMap {H K : Type*} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup H] [IsTopologicalGroup K]
    (f : H →* K) (hf : Continuous f) :
    TopologicalAbelianization H →* TopologicalAbelianization K := by
  apply QuotientGroup.map (commutator H).topologicalClosure
    (commutator K).topologicalClosure f
  apply Subgroup.topologicalClosure_minimal
  · intro x hx
    have hmap : f x ∈ (commutator H).map f := ⟨x, hx, rfl⟩
    have hle : (commutator H).map f ≤ commutator K := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact Subgroup.le_topologicalClosure _ (hle hmap)
  · exact (Subgroup.isClosed_topologicalClosure _).preimage hf

/-- Inclusion of open subgroups induces the covariant map between the
topological abelianizations attached to their transitive `G`-sets. -/
noncomputable def orbitTopAbelianizationPush
    (U V : Subgroup G) (h : V ≤ U) :
    TopologicalAbelianization ↥V →* TopologicalAbelianization ↥U :=
  topAbelianizationMap
    { toFun := fun x => ⟨x.1, h x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    (by
      change Continuous (fun x : ↥V => (⟨x.1, h x.2⟩ : ↥U))
      exact Continuous.subtype_mk continuous_subtype_val _)

/-- The raw transfer underlying the contravariant map on `πᵃᵇ`. Its source is
`U`; descent through the closed commutator quotient of `U` requires continuity. -/
noncomputable def orbitTransferRaw (U V : Subgroup G) (h : V ≤ U)
    (hFI : (V.subgroupOf U).FiniteIndex) :
    ↥U →* TopologicalAbelianization ↥V := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  exact MonoidHom.transfer
    ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- A term in the finite product defining transfer, written with a fixed
transversal. -/
noncomputable def transferTerm {K : Type*} [Group K] (H : Subgroup K)
    (T : H.LeftTransversal) (q : K ⧸ H) (g : K) : H :=
  ⟨(T.2.leftQuotientEquiv q : K)⁻¹ *
      ((g • T).2.leftQuotientEquiv q : K),
    QuotientGroup.leftRel_apply.mp <|
      Quotient.exact' ((T.2.leftQuotientEquiv.symm_apply_apply q).trans
        ((g • T).2.leftQuotientEquiv.symm_apply_apply q).symm)⟩

theorem transferTerm_continuous {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K]
    (H : Subgroup K) (hH : IsOpen (H : Set K))
    (T : H.LeftTransversal) (q : K ⧸ H) :
    Continuous (transferTerm H T q) := by
  letI : DiscreteTopology (K ⧸ H) := QuotientGroup.discreteTopology hH
  have hs : Continuous (fun q : K ⧸ H => (T.2.leftQuotientEquiv q : K)) :=
    continuous_of_discreteTopology
  have hq : Continuous (fun g : K => g⁻¹ • q) :=
    continuous_smul.comp (continuous_inv.prodMk continuous_const)
  have hval : Continuous (fun g : K =>
      (T.2.leftQuotientEquiv q : K)⁻¹ * g *
        (T.2.leftQuotientEquiv (g⁻¹ • q) : K)) := by
    fun_prop
  apply Continuous.subtype_mk
  convert hval using 1
  funext g
  simpa only [smul_eq_mul, mul_assoc] using
    congrArg (fun t : K => (T.2.leftQuotientEquiv q : K)⁻¹ * t)
      (Subgroup.smul_apply_eq_smul_apply_inv_smul g T q)

/-- Transfer to a topological commutative group is continuous when the
finite-index subgroup is open and the input homomorphism is continuous. -/
theorem continuous_transfer {K B : Type*} [Group K] [CommGroup B]
    [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace B] [IsTopologicalGroup B]
    (H : Subgroup K) [hFI : H.FiniteIndex] (hH : IsOpen (H : Set K))
    (φ : H →* B) (hφ : Continuous φ) :
    Continuous (MonoidHom.transfer φ) := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  have hform (g : K) : MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (transferTerm H T q g) := by
    rw [MonoidHom.transfer_def φ T g]
    rfl
  have hprod : Continuous (fun g : K =>
      ∏ q : K ⧸ H, φ (transferTerm H T q g)) := by
    apply continuous_finset_prod
    intro q _
    exact hφ.comp (transferTerm_continuous H hH T q)
  simpa only [← hform] using hprod

theorem subgroupOf_isOpen (U V : Subgroup G) (hV : IsOpen (V : Set G)) :
    IsOpen (V.subgroupOf U : Set ↥U) := by
  convert hV.preimage continuous_subtype_val using 1

theorem subgroupOf_finiteIndex (U V : Subgroup G)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    (V.subgroupOf U).FiniteIndex := by
  letI : CompactSpace ↥U :=
    isCompact_iff_compactSpace.mp ((U.isClosed_of_isOpen hU).isCompact)
  letI : Finite (↥U ⧸ V.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen _ (subgroupOf_isOpen G U V hV)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem orbitTransferRaw_continuous (U V : Subgroup G) (h : V ≤ U)
    (hV : IsOpen (V : Set G)) (hFI : (V.subgroupOf U).FiniteIndex) :
    Continuous (orbitTransferRaw G U V h hFI) := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  let φ : V.subgroupOf U →* TopologicalAbelianization ↥V :=
    (QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  have hφ : Continuous φ := by
    apply Continuous.comp QuotientGroup.continuous_mk
    change Continuous (fun x : V.subgroupOf U =>
      (⟨(x.1.1 : G), x.2⟩ : ↥V))
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  exact continuous_transfer (V.subgroupOf U) (subgroupOf_isOpen G U V hV) φ hφ

/-- A continuous homomorphism into a Hausdorff commutative group descends
through the closed commutator subgroup. -/
noncomputable def topAbelianizationLift {K B : Type*} [Group K] [CommGroup B]
    [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace B] [T1Space B]
    (f : K →* B) (hf : Continuous f) : TopologicalAbelianization K →* B := by
  apply QuotientGroup.lift (commutator K).topologicalClosure f
  apply Subgroup.topologicalClosure_minimal
  · exact Abelianization.commutator_subset_ker f
  · have hclosed : IsClosed {x : K | f x = 1} :=
      isClosed_singleton.preimage hf
    convert hclosed using 1

/-- Transfer on topological abelianizations of open subgroups, in the
contravariant direction of the `πᵃᵇ`-modulation. -/
noncomputable def orbitTopAbelianizationPull (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    TopologicalAbelianization ↥U →* TopologicalAbelianization ↥V := by
  letI : T1Space (TopologicalAbelianization ↥V) :=
    QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
  let hFI := subgroupOf_finiteIndex G U V hU hV
  exact topAbelianizationLift
    (orbitTransferRaw G U V h hFI)
    (orbitTransferRaw_continuous G U V h hV hFI)

theorem stabilizer_le_map {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) := by
  intro σ hσ
  change σ • f.1 x = f.1 x
  rw [← f.2 σ x, hσ]

/-- Moving the base point of a transitive `G`-set conjugates its stabilizer. -/
def stabilizerConj {X : BSet G} (x : X.carrier) (σ : G) :
    ↥(MulAction.stabilizer G x) →* ↥(MulAction.stabilizer G (σ • x)) where
  toFun h := ⟨σ * h.1 * σ⁻¹, by
    change (σ * h.1 * σ⁻¹) • (σ • x) = σ • x
    simp only [mul_smul, inv_smul_smul]
    rw [h.2]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change σ * (a.1 * b.1) * σ⁻¹ =
      (σ * a.1 * σ⁻¹) * (σ * b.1 * σ⁻¹)
    group

theorem stabilizerConj_continuous {X : BSet G} (x : X.carrier) (σ : G) :
    Continuous (stabilizerConj G x σ) := by
  change Continuous (fun h : ↥(MulAction.stabilizer G x) =>
    (⟨σ * h.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G (σ • x))))
  exact Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

/-- The canonical change of pointed orbit on topological abelianizations. -/
noncomputable def orbitTopAbelianizationConj {X : BSet G}
    (x : X.carrier) (σ : G) :
    TopologicalAbelianization ↥(MulAction.stabilizer G x) →*
      TopologicalAbelianization ↥(MulAction.stabilizer G (σ • x)) :=
  topAbelianizationMap (stabilizerConj G x σ)
    (stabilizerConj_continuous G x σ)

/-- The concrete connected-orbit data of the `πᵃᵇ`-modulation. Every
connected object is the abelianization of a point stabilizer, and every map
acts by the actual transfer and inclusion homomorphisms. -/
def IsPiAbModulation (Pmod : GModulation G)
    (ι : ∀ (X : BSet G), IsConn G X →
      ∀ x : X.carrier, Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    Prop :=
  (∀ (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : G) (a : Pmod.obj X),
      ι X hX (σ • x) a =
        (orbitTopAbelianizationConj G x σ).toAdditive (ι X hX x a)) ∧
  ∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier),
    (∀ a : Pmod.obj Y,
      ι X hX x (Pmod.pull f a) =
        (orbitTopAbelianizationPull G
          (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
          (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
          (ι Y hY (f.1 x) a)) ∧
    (∀ a : Pmod.obj X,
      ι Y hY (f.1 x) (Pmod.push f a) =
        (orbitTopAbelianizationPush G
          (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
          (stabilizer_le_map G f x)).toAdditive (ι X hX x a))

/-- A Galois cover of `X`, used as an index for its norm quotients. -/
structure NormCover (X : BSet G) : Type (u + 1) where
  source : BSet G
  map : source ⟶ X
  galois : IsGaloisMap G map

/-- `c ≤ d` means that `d` refines `c`. -/
def NormCover.Refines {X : BSet G} (c d : NormCover G X) : Prop :=
  ∃ g : d.source ⟶ c.source, g ≫ c.map = d.map

instance (X : BSet G) : Preorder (NormCover G X) where
  le := NormCover.Refines G
  le_refl := by
    intro c
    exact ⟨𝟙 c.source, by simp⟩
  le_trans := by
    intro c d e hcd hde
    obtain ⟨g, hg⟩ := hcd
    obtain ⟨h, hh⟩ := hde
    refine ⟨h ≫ g, ?_⟩
    rw [Category.assoc, hg, hh]

/-- The norm subgroup of a cover, as an actual image in `A(X)`. -/
def normSubgroup (A : GModulation G) {X : BSet G} (c : NormCover G X) :
    AddSubgroup (A.obj X) := (A.push c.map).range

/-- Refinement sends norm images into norm images. -/
theorem normSubgroup_antitone (A : GModulation G) {X : BSet G}
    {c d : NormCover G X} (h : c ≤ d) :
    normSubgroup G A d ≤ normSubgroup G A c := by
  obtain ⟨g, hg⟩ := h
  change (A.push d.map).range ≤ (A.push c.map).range
  rw [← hg, A.push_comp]
  rintro x ⟨a, rfl⟩
  exact ⟨A.push g a, rfl⟩

/-- The quotient system `A(X) / N_{Y|X} A(Y)` over all Galois covers of `X`. -/
def normQuotientSystem (A : GModulation G) (X : BSet G) :
    QuotientSystem (A.obj X) (NormCover G X) where
  subgroup := normSubgroup G A
  antitone := fun h => normSubgroup_antitone G A h

/-- The actual inverse-limit carrier at `X`: compatible quotient classes. -/
abbrev normCompletion (A : GModulation G) (X : BSet G) : Type (u + 1) :=
  (normQuotientSystem G A X).Completion

/-- The canonical map into the objectwise norm completion. -/
def normCompletionMap (A : GModulation G) (X : BSet G) :
    A.obj X →+ normCompletion G A X :=
  (normQuotientSystem G A X).toCompletion

/-- Geometric refinement needed to push quotient classes along `f`. At every
Galois cover of `Y` it selects a Galois cover of `X` whose composite through
`f` factors through the original cover. -/
structure NormCoverPushRefinement {X Y : BSet G} (f : X ⟶ Y) where
  index : NormCover G Y → NormCover G X
  index_mono : Monotone index
  factor : ∀ c : NormCover G Y, (index c).source ⟶ c.source
  factor_comm : ∀ c, factor c ≫ c.map = (index c).map ≫ f

/-- Kernel of the action on a finite continuous `G`-set. -/
def actionKernel (X : BSet G) : Subgroup G :=
  (MulAction.toPermHom G X.carrier).ker

theorem actionKernel_isOpen (X : BSet G) : IsOpen (actionKernel G X : Set G) := by
  have h : IsOpen (⋂ x : X.carrier, {σ : G | σ • x = x}) :=
    isOpen_iInter_of_finite X.cont
  convert h using 1
  ext σ
  simp [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff]

theorem actionKernel_le_stabilizer (X : BSet G) (x : X.carrier) :
    actionKernel G X ≤ MulAction.stabilizer G x := by
  intro σ hσ
  have h : ∀ y : X.carrier, σ • y = y := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hσ
  exact h x

/-- A canonical open normal subgroup fixing both the source object and a
chosen target cover pointwise. -/
def commonActionKernel {Y : BSet G} (c : NormCover G Y) (X : BSet G) : Subgroup G :=
  actionKernel G X ⊓ actionKernel G c.source

theorem commonActionKernel_isOpen {X Y : BSet G} (c : NormCover G Y) :
    IsOpen (commonActionKernel G c X : Set G) :=
  (actionKernel_isOpen G X).inter (actionKernel_isOpen G c.source)

theorem commonActionKernel_le_stabilizer_left {X Y : BSet G}
    (c : NormCover G Y) (x : X.carrier) :
    commonActionKernel G c X ≤ MulAction.stabilizer G x :=
  (inf_le_left).trans (actionKernel_le_stabilizer G X x)

theorem commonActionKernel_le_stabilizer_right {X Y : BSet G}
    (c : NormCover G Y) (z : c.source.carrier) :
    commonActionKernel G c X ≤ MulAction.stabilizer G z :=
  (inf_le_right).trans (actionKernel_le_stabilizer G c.source z)

/-- An equivariant map from `G/N` is specified by a point fixed by `N`. -/
def quotientPointMap (N : Subgroup G) {X : BSet G} (x : X.carrier)
    (hN : N ≤ MulAction.stabilizer G x) : (G ⧸ N) → X.carrier :=
  fun q => Quotient.liftOn' q (· • x) (by
    intro a b hab
    calc
      a • x = a • ((a⁻¹ * b) • x) := by rw [hN (QuotientGroup.leftRel_apply.mp hab)]
      _ = b • x := by rw [smul_smul, mul_inv_cancel_left])

@[simp] theorem quotientPointMap_mk (N : Subgroup G) {X : BSet G} (x : X.carrier)
    (hN : N ≤ MulAction.stabilizer G x) (σ : G) :
    quotientPointMap G N x hN (QuotientGroup.mk σ) = σ • x := rfl

/-- The orbit map as a morphism of finite continuous `G`-sets. -/
def quotientPointMor (N : Subgroup G) (hOpen : IsOpen (N : Set G))
    {X : BSet G} (x : X.carrier) (hN : N ≤ MulAction.stabilizer G x) :
    quotObj G N hOpen ⟶ X :=
  ⟨quotientPointMap G N x hN, by
    intro σ q
    induction q using QuotientGroup.induction_on with
    | _ τ =>
      change quotientPointMap G N x hN (QuotientGroup.mk (σ * τ)) = _
      simp [quotientPointMap_mk, smul_smul]⟩

instance (X : BSet G) : (actionKernel G X).Normal :=
  (MulAction.toPermHom G X.carrier).normal_ker

instance {Y : BSet G} (c : NormCover G Y) (X : BSet G) :
    (commonActionKernel G c X).Normal :=
  Subgroup.normal_inf_normal _ _

/-- For normal `N`, the orbit map `G/N → X` is a Galois cover whenever `X`
is connected: its deck transformations are right translations. -/
theorem quotientPointMor_isGalois (N : Subgroup G) [N.Normal]
    (hOpen : IsOpen (N : Set G)) {X : BSet G} (hX : IsConn G X)
    (x : X.carrier) (hN : N ≤ MulAction.stabilizer G x) :
    IsGaloisMap G (quotientPointMor G N hOpen x hN) := by
  refine ⟨⟨⟨QuotientGroup.mk (1 : G)⟩, ?_⟩, hX, ?_⟩
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        refine ⟨h * g⁻¹, ?_⟩
        change QuotientGroup.mk ((h * g⁻¹) * g) = QuotientGroup.mk h
        simp
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        have heq : g • x = h • x := by simpa [quotientPointMor, quotientPointMap_mk] using hab
        let t : G ⧸ N := QuotientGroup.mk (g⁻¹ * h)
        let e : Equiv.Perm (G ⧸ N) := Equiv.mulRight t
        have ht : (g⁻¹ * h) • x = x := by
          calc
            (g⁻¹ * h) • x = g⁻¹ • (h • x) := by rw [mul_smul]
            _ = g⁻¹ • (g • x) := congrArg (g⁻¹ • ·) heq.symm
            _ = x := by simp [smul_smul]
        refine ⟨e, ⟨?_, ?_⟩, ?_⟩
        · intro σ q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change QuotientGroup.mk σ * QuotientGroup.mk k * t =
              QuotientGroup.mk σ * (QuotientGroup.mk k * t)
            exact mul_assoc _ _ _
        · intro q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change quotientPointMap G N x hN (QuotientGroup.mk k * t) =
              quotientPointMap G N x hN (QuotientGroup.mk k)
            change quotientPointMap G N x hN (QuotientGroup.mk (k * (g⁻¹ * h))) = _
            rw [quotientPointMap_mk, quotientPointMap_mk, mul_smul, ht]
        · change QuotientGroup.mk g * t = QuotientGroup.mk h
          change QuotientGroup.mk (g * (g⁻¹ * h)) = QuotientGroup.mk h
          simp

theorem connectedMap_surjective {X Y : BSet G} (hX : IsConn G X)
    (hY : IsConn G Y) (f : X ⟶ Y) : Function.Surjective f.1 := by
  obtain ⟨x⟩ := hX.1
  intro y
  obtain ⟨σ, hσ⟩ := hY.2 (f.1 x) y
  exact ⟨σ • x, by rw [f.2, hσ]⟩

theorem actionKernel_le_of_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : actionKernel G X ≤ actionKernel G Y := by
  intro σ hσ
  have hfix : ∀ x : X.carrier, σ • x = x := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hσ
  change (MulAction.toPermHom G Y.carrier) σ = 1
  apply Equiv.Perm.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact (f.2 σ x).symm.trans (congrArg f.1 (hfix x))

theorem commonActionKernel_antitone {X Y : BSet G}
    {c d : NormCover G Y} (h : c ≤ d) :
    commonActionKernel G d X ≤ commonActionKernel G c X := by
  obtain ⟨g, _⟩ := h
  have hg := connectedMap_surjective G d.galois.1 c.galois.1 g
  exact inf_le_inf_left _ (actionKernel_le_of_surjective G g hg)

theorem galoisCover_surjective {Y : BSet G} (c : NormCover G Y) :
    Function.Surjective c.map.1 :=
  connectedMap_surjective G c.galois.1 c.galois.2.1 c.map

/-- A point of a Galois cover above a specified point of its base. -/
noncomputable def NormCover.pointAbove {Y : BSet G} (c : NormCover G Y)
    (y : Y.carrier) : c.source.carrier :=
  Classical.choose (galoisCover_surjective G c y)

theorem NormCover.map_pointAbove {Y : BSet G} (c : NormCover G Y)
    (y : Y.carrier) : c.map.1 (c.pointAbove G y) = y :=
  Classical.choose_spec (galoisCover_surjective G c y)

/-- The canonical normal cover refining a given target cover after base change
along `f`. Its subgroup fixes both `X` and the target cover pointwise. -/
noncomputable def pushCover {X Y : BSet G} (_f : X ⟶ Y) (hX : IsConn G X)
    (c : NormCover G Y) : NormCover G X :=
  let x := Classical.choice hX.1
  let N := commonActionKernel G c X
  let hOpen := commonActionKernel_isOpen G c
  let hN := commonActionKernel_le_stabilizer_left G c x
  { source := quotObj G N hOpen
    map := quotientPointMor G N hOpen x hN
    galois := quotientPointMor_isGalois G N hOpen hX x hN }

theorem pushCover_monotone {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) : Monotone (pushCover G f hX) := by
  intro c d hcd
  let hN := commonActionKernel_antitone G (X := X) hcd
  let g : (pushCover G f hX d).source ⟶ (pushCover G f hX c).source :=
    ⟨QuotientGroup.map _ _ (MonoidHom.id G) hN, by
      intro σ q
      induction q using QuotientGroup.induction_on with
      | _ τ =>
        change QuotientGroup.mk (σ * τ) = QuotientGroup.mk (σ * τ)
        rfl⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change τ • Classical.choice hX.1 = τ • Classical.choice hX.1
    rfl

noncomputable def pushCoverFactor {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X)
    (c : NormCover G Y) : (pushCover G f hX c).source ⟶ c.source :=
  quotientPointMor G (commonActionKernel G c X)
    (commonActionKernel_isOpen G c)
    (c.pointAbove G (f.1 (Classical.choice hX.1)))
    (commonActionKernel_le_stabilizer_right G c _)

theorem pushCoverFactor_comm {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (c : NormCover G Y) :
    pushCoverFactor G f hX c ≫ c.map = (pushCover G f hX c).map ≫ f := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change c.map.1 (τ • c.pointAbove G (f.1 (Classical.choice hX.1))) =
      f.1 (τ • Classical.choice hX.1)
    rw [c.map.2, f.2, c.map_pointAbove]

/-- A canonical compatible choice of source Galois covers for pushing along
any morphism with connected source. -/
noncomputable def canonicalPushRefinement {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) : NormCoverPushRefinement G f where
  index := pushCover G f hX
  index_mono := pushCover_monotone G f hX
  factor := pushCoverFactor G f hX
  factor_comm := pushCoverFactor_comm G f hX

/-- A geometric refinement makes `A.push f` compatible with norm quotient
systems, because norm images factor through norm images. -/
def normPushSystemHom (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)
    (r : NormCoverPushRefinement G f) :
    QuotientSystem.Hom (normQuotientSystem G A X) (normQuotientSystem G A Y) where
  index := r.index
  index_mono := r.index_mono
  map := A.push f
  respects := by
    intro c
    change (A.push (r.index c).map).range ≤
      ((A.push c.map).range).comap (A.push f)
    rintro b ⟨a, rfl⟩
    change A.push f (A.push (r.index c).map a) ∈ (A.push c.map).range
    refine ⟨A.push (r.factor c) a, ?_⟩
    have h := congrArg (fun m => A.push m) (r.factor_comm c)
    change A.push (r.factor c ≫ c.map) = A.push ((r.index c).map ≫ f) at h
    rw [A.push_comp, A.push_comp] at h
    exact congrArg (fun m => m a) h

/-- The induced push on completed norm quotients. -/
def normCompletionPush (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)
    (r : NormCoverPushRefinement G f) :
    normCompletion G A X →+ normCompletion G A Y :=
  (normPushSystemHom G A f r).completion

theorem normCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (r : NormCoverPushRefinement G f) (a : A.obj X) :
    normCompletionPush G A f r (normCompletionMap G A X a) =
      normCompletionMap G A Y (A.push f a) :=
  (normPushSystemHom G A f r).completion_toCompletion a

/-- Push on norm completions for a map whose source is connected, using the
canonical cover refinement constructed above. -/
noncomputable def canonicalNormCompletionPush (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) :
    normCompletion G A X →+ normCompletion G A Y :=
  normCompletionPush G A f (canonicalPushRefinement G f hX)

theorem canonicalNormCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (a : A.obj X) :
    canonicalNormCompletionPush G A f hX (normCompletionMap G A X a) =
      normCompletionMap G A Y (A.push f a) :=
  normCompletionPush_map G A f (canonicalPushRefinement G f hX) a

/-- The diagonal action on a fibre product of finite `G`-sets. -/
@[reducible] def fiberAction {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    MulAction G {p : X.carrier × Z.carrier // f.1 p.1 = d.1 p.2} :=
  { smul := fun σ p => ⟨(σ • p.1.1, σ • p.1.2), by
        change f.1 (σ • p.1.1) = d.1 (σ • p.1.2)
        rw [f.2 σ p.1.1, d.2 σ p.1.2, p.2]⟩
    one_smul := by
      intro p
      apply Subtype.ext
      change (1 • p.1.1, 1 • p.1.2) = p.1
      simp
    mul_smul := by
      intro σ τ p
      apply Subtype.ext
      change ((σ * τ) • p.1.1, (σ * τ) • p.1.2) =
        (σ • (τ • p.1.1), σ • (τ • p.1.2))
      simp [mul_smul] }

/-- The finite continuous `G`-set underlying a pullback in `B(G)`. -/
def fiberObj {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) : BSet G where
  carrier := {p : X.carrier × Z.carrier // f.1 p.1 = d.1 p.2}
  fin := inferInstance
  act := fiberAction G f d
  cont := by
    letI := fiberAction G f d
    intro p
    have hset : {σ : G | σ • p = p} =
        {σ : G | σ • p.1.1 = p.1.1} ∩ {σ : G | σ • p.1.2 = p.1.2} := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨congrArg (fun z => z.1.1) h, congrArg (fun z => z.1.2) h⟩
      · rintro ⟨h₁, h₂⟩
        apply Subtype.ext
        exact Prod.ext h₁ h₂
    rw [hset]
    exact (X.cont p.1.1).inter (Z.cont p.1.2)

def fiberPr1 {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    fiberObj G f d ⟶ X :=
  ⟨fun p => p.1.1, fun _ _ => rfl⟩

def fiberPr2 {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    fiberObj G f d ⟶ Z :=
  ⟨fun p => p.1.2, fun _ _ => rfl⟩

theorem fiberObj_cartesian {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    IsCartesianSq G X Y (fiberObj G f d) Z
      (fiberPr1 G f d) (fiberPr2 G f d) f d := by
  constructor
  · exact fun p => p.2
  · intro x z h
    refine ⟨⟨(x, z), h⟩, ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    apply Subtype.ext
    exact Prod.ext hp.1 hp.2

/-- If `N` fixes a finite `G`-set pointwise, its `G`-action factors through
the quotient group `G/N`. -/
@[reducible] def quotientAction (N : Subgroup G) [N.Normal] (X : BSet G)
    (hN : N ≤ actionKernel G X) : MulAction (G ⧸ N) X.carrier where
  smul q x := quotientPointMap G N x
    (hN.trans (actionKernel_le_stabilizer G X x)) q
  one_smul x := by
    change quotientPointMap G N x _ (QuotientGroup.mk (1 : G)) = x
    rw [quotientPointMap_mk, one_smul]
  mul_smul q r x := by
    induction q using QuotientGroup.induction_on with
    | _ g =>
      induction r using QuotientGroup.induction_on with
      | _ h =>
        change quotientPointMap G N x _ (QuotientGroup.mk (g * h)) =
          quotientPointMap G N (h • x) _ (QuotientGroup.mk g)
        rw [quotientPointMap_mk, quotientPointMap_mk, mul_smul]

theorem quotientAction_mk (N : Subgroup G) [N.Normal] (X : BSet G)
    (hN : N ≤ actionKernel G X) (g : G) (x : X.carrier) :
    letI := quotientAction G N X hN
    (QuotientGroup.mk g : G ⧸ N) • x = g • x := rfl

theorem quotientAction_map (N : Subgroup G) [N.Normal] {X Y : BSet G}
    (hX : N ≤ actionKernel G X) (hY : N ≤ actionKernel G Y)
    (f : X ⟶ Y) (q : G ⧸ N) (x : X.carrier) :
    letI := quotientAction G N X hX
    letI := quotientAction G N Y hY
    f.1 (q • x) = q • f.1 x := by
  induction q using QuotientGroup.induction_on with
  | _ g => exact f.2 g x

/-- A regular quotient `G/N` trivializes any Galois cover `c` whose source
and base are fixed pointwise by `N`. -/
noncomputable def quotientCoverLift {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (x : X.carrier) (q : G ⧸ N) : c.source.carrier := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  exact q • c.pointAbove G (q⁻¹ • x)

theorem quotientCoverLift_map {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (x : X.carrier) (q : G ⧸ N) :
    c.map.1 (quotientCoverLift G c N hX hC x q) = x := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  change c.map.1 (q • c.pointAbove G (q⁻¹ • x)) = x
  rw [quotientAction_map G N hC hX c.map q,
    c.map_pointAbove, smul_smul, mul_inv_cancel, one_smul]

theorem quotientCoverLift_smul {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (σ : G) (x : X.carrier) (q : G ⧸ N) :
    quotientCoverLift G c N hX hC (σ • x) ((QuotientGroup.mk σ) * q) =
      σ • quotientCoverLift G c N hX hC x q := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  have hnorm : ((QuotientGroup.mk σ : G ⧸ N) * q)⁻¹ • (σ • x) = q⁻¹ • x := by
    rw [mul_inv_rev, mul_smul]
    change q⁻¹ • ((QuotientGroup.mk σ : G ⧸ N)⁻¹ •
      ((QuotientGroup.mk σ : G ⧸ N) • x)) = q⁻¹ • x
    rw [inv_smul_smul]
  change ((QuotientGroup.mk σ : G ⧸ N) * q) •
      c.pointAbove G (((QuotientGroup.mk σ : G ⧸ N) * q)⁻¹ • (σ • x)) =
    σ • (q • c.pointAbove G (q⁻¹ • x))
  rw [hnorm, mul_smul, quotientAction_mk]

/-- A regular Galois cover of `Y` whose kernel trivializes a fixed Galois
cover `c` of `X`. -/
noncomputable def pullCover {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) : NormCover G Y :=
  let x := Classical.choice hX.1
  let N := commonActionKernel G c X
  let hOpen := commonActionKernel_isOpen G c
  let hN : N ≤ MulAction.stabilizer G (f.1 x) := by
    intro σ hσ
    have hx := commonActionKernel_le_stabilizer_left G c x hσ
    change σ • f.1 x = f.1 x
    rw [← f.2 σ x, hx]
  { source := quotObj G N hOpen
    map := quotientPointMor G N hOpen (f.1 x) hN
    galois := quotientPointMor_isGalois G N hOpen hY (f.1 x) hN }

theorem pullCover_monotone {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) :
    Monotone (pullCover G f hX hY) := by
  intro c d hcd
  let hN := commonActionKernel_antitone G (X := X) hcd
  let g : (pullCover G f hX hY d).source ⟶ (pullCover G f hX hY c).source :=
    ⟨QuotientGroup.map _ _ (MonoidHom.id G) hN, by
      intro σ q
      induction q using QuotientGroup.induction_on with
      | _ τ =>
        change QuotientGroup.mk (σ * τ) = QuotientGroup.mk (σ * τ)
        rfl⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change τ • f.1 (Classical.choice hX.1) =
      τ • f.1 (Classical.choice hX.1)
    rfl

/-- The equivariant lift from the pullback of the regular cover to `c`. -/
noncomputable def pullFiberLift {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) :
    fiberObj G f (pullCover G f hX hY c).map ⟶ c.source :=
  ⟨fun p => quotientCoverLift G c (commonActionKernel G c X)
      inf_le_left inf_le_right p.1.1 p.1.2, by
    intro σ p
    exact quotientCoverLift_smul G c (commonActionKernel G c X)
      inf_le_left inf_le_right σ p.1.1 p.1.2⟩

theorem pullFiberLift_comm {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) :
    pullFiberLift G f hX hY c ≫ c.map =
      fiberPr1 G f (pullCover G f hX hY c).map := by
  apply Subtype.ext
  funext p
  exact quotientCoverLift_map G c (commonActionKernel G c X)
    inf_le_left inf_le_right p.1.1 p.1.2

theorem fiberObj_cartesian_swap {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    IsCartesianSq G Z Y (fiberObj G f d) X
      (fiberPr2 G f d) (fiberPr1 G f d) d f := by
  constructor
  · exact fun p => p.2.symm
  · intro z x h
    refine ⟨⟨(x, z), h.symm⟩, ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    apply Subtype.ext
    exact Prod.ext hp.2 hp.1

/-- The actual pull map on the norm quotient systems, built from the regular
cover and the Cartesian square above. -/
noncomputable def normPullSystemHom (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) :
    QuotientSystem.Hom (normQuotientSystem G A Y) (normQuotientSystem G A X) where
  index := pullCover G f hX hY
  index_mono := pullCover_monotone G f hX hY
  map := A.pull f
  respects := by
    intro c
    let d := pullCover G f hX hY c
    let W := fiberObj G f d.map
    let prX := fiberPr1 G f d.map
    let prZ := fiberPr2 G f d.map
    let lift := pullFiberLift G f hX hY c
    change (A.push d.map).range ≤ ((A.push c.map).range).comap (A.pull f)
    rintro b ⟨a, rfl⟩
    have hm := A.mackey prZ prX d.map f (fiberObj_cartesian_swap G f d.map)
    change (A.push prX).comp (A.pull prZ) =
      (A.pull f).comp (A.push d.map) at hm
    refine ⟨A.push lift (A.pull prZ a), ?_⟩
    have hfactor : lift ≫ c.map = prX := pullFiberLift_comm G f hX hY c
    have hpush := congrArg (fun m => A.push m) hfactor
    change A.push (lift ≫ c.map) = A.push prX at hpush
    rw [A.push_comp] at hpush
    exact (congrArg (fun m => m (A.pull prZ a)) hpush).trans
      (congrArg (fun m => m a) hm)

/-- Pull on connected norm completions, obtained without supplied cover data. -/
noncomputable def canonicalNormCompletionPull (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) :
    normCompletion G A Y →+ normCompletion G A X :=
  (normPullSystemHom G A f hX hY).completion

theorem canonicalNormCompletionPull_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) (a : A.obj Y) :
    canonicalNormCompletionPull G A f hX hY (normCompletionMap G A Y a) =
      normCompletionMap G A X (A.pull f a) :=
  (normPullSystemHom G A f hX hY).completion_toCompletion a

/-- Identification of a proposed completion modulation with compatible
families of norm quotient classes, including its pull and push operations on
connected objects. -/
def IsUniversalNormCompletion (A Ahat : GModulation G)
    (cmpl : GModulationHom G A Ahat) : Prop :=
  ∃ e : ∀ (X : BSet G), IsConn G X →
      Ahat.obj X ≃+ normCompletion G A X,
    (∀ (X : BSet G) (hX : IsConn G X) (a : A.obj X),
      e X hX (cmpl.app X a) = normCompletionMap G A X a) ∧
    (∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
      (f : X ⟶ Y) (a : Ahat.obj Y),
      e X hX (Ahat.pull f a) =
        canonicalNormCompletionPull G A f hX hY (e Y hY a)) ∧
    (∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
      (f : X ⟶ Y) (a : Ahat.obj X),
      e Y hY (Ahat.push f a) =
        canonicalNormCompletionPush G A f hX (e X hX a))
end IV_6_ex20

end Sec6B

end LeanNTBench.ClassField
end Common_ClassField_Modulation

/- Inlined proof dependencies from Common/ClassField/TransferComposition.lean. Original attribution retained. -/
section Common_ClassField_TransferComposition

/-! Identity and functoriality laws for the transfer used in the
topological abelianization modulation. -/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {K B C : Type*} [Group K] [CommGroup B] [CommGroup C]

/-- Transfer to the whole group is the original homomorphism. -/
theorem transfer_top (φ : (⊤ : Subgroup K) →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, Subgroup.mem_top g⟩ := by
  classical
  letI : (⊤ : Subgroup K).FiniteIndex := inferInstance
  letI : Subsingleton (K ⧸ (⊤ : Subgroup K)) := QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ (⊤ : Subgroup K)) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : (⊤ : Subgroup K).LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
  simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup K))⁻¹ *
      ⟨g, Subgroup.mem_top g⟩ * ⟨a, Subgroup.mem_top a⟩ =
      ⟨a⁻¹ * (g * a), Subgroup.mem_top _⟩ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

/-- Postcomposition with a homomorphism of commutative groups commutes with transfer. -/
theorem transfer_map (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (ψ : B →* C) :
    ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer (ψ.comp φ) := by
  classical
  ext g
  let T : H.LeftTransversal := default
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def φ T g,
    MonoidHom.transfer_def (ψ.comp φ) T g]
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

/-- Transfer evaluated using any chosen representative of each left coset. -/
theorem transfer_eq_prod_representatives (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H,
        φ ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
          have hq : QuotientGroup.mk (f q) = q := hf q
          have hq' : QuotientGroup.mk (f (g⁻¹ • q)) = g⁻¹ • q := hf _
          have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
              QuotientGroup.mk (g * f (g⁻¹ • q)) := by
            calc
              QuotientGroup.mk (f q) = q := hq
              _ = g • (g⁻¹ • q) := by simp
              _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hq']
              _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
                rw [MulAction.Quotient.smul_mk, smul_eq_mul]
          simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩ := by
  classical
  let T : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [MonoidHom.transfer_def φ T g]
  unfold Subgroup.leftTransversals.diff
  apply Finset.prod_congr rfl
  intro q _
  have hrep (r : K ⧸ H) : (T.2.leftQuotientEquiv r : K) = f r :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf r
  have hvalue :
      ((T.2.leftQuotientEquiv q : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv q : K)) =
        (f q)⁻¹ * g * f (g⁻¹ • q) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [hrep, smul_eq_mul]
    group
  congr 1
  apply Subtype.ext
  exact hvalue

/-- Transfer from a subgroup containing every group element is evaluation. -/
theorem transfer_of_forall_mem (H : Subgroup K) [H.FiniteIndex]
    (h : ∀ x : K, x ∈ H) (φ : H →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, h g⟩ := by
  classical
  have htop : H = ⊤ := top_unique (fun x _ => h x)
  letI : Subsingleton (K ⧸ H) := by
    rw [htop]
    exact QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ H) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  have hval : ((g • T).2.leftQuotientEquiv default : K) =
      g * (T.2.leftQuotientEquiv default : K) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  have hterm :
      (⟨(T.2.leftQuotientEquiv default : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv default : K),
        Subgroup.leftTransversals.diff._proof_2 T (g • T) default⟩ : H) =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    exact congrArg (fun z : K => a⁻¹ * z) hval
  rw [hterm]
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, h a⟩ : H)⁻¹ * ⟨g, h g⟩ * ⟨a, h a⟩ =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restricting a transfer to the same open subgroup is the canonical map to
its topological abelianization. -/
theorem orbitTransferRaw_self (U : Subgroup G)
    (hFI : (U.subgroupOf U).FiniteIndex) (x : U) :
    orbitTransferRaw G U U le_rfl hFI x = QuotientGroup.mk x := by
  unfold orbitTransferRaw
  letI : (U.subgroupOf U).FiniteIndex := hFI
  rw [transfer_of_forall_mem]
  · rfl
  · intro y
    exact y.2

/-- A representative of a left coset in a tower is the product of outer
and inner representatives. This fixes the indexing of the tower transfer. -/
theorem quotientEquivProdOfLE_rep {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r) =
      QuotientGroup.mk (f q * (r.out : K)) := by
  rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
  refine Quotient.ind' ?_ r
  intro b
  change QuotientGroup.mk (f q * (b : K)) =
    QuotientGroup.mk (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K))
  have hb : (QuotientGroup.mk b : H ⧸ J.subgroupOf H) =
      QuotientGroup.mk ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out) := by
    exact (Quotient.out_eq' _).symm
  have hJ : b⁻¹ * (Quotient.mk'' b : H ⧸ J.subgroupOf H).out ∈ J.subgroupOf H :=
    QuotientGroup.eq.mp hb
  apply QuotientGroup.eq.mpr
  change (f q * (b : K))⁻¹ * (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K)) ∈ J
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hJ

/-- The outer coset coordinate of `g⁻¹` acting on a tower coset. -/
theorem quotientEquivProdOfLE_action_fst {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).1 =
        g⁻¹ • q := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  change QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) = g⁻¹ • q
  calc
    QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) =
        g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
          exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
    _ = g⁻¹ • QuotientGroup.mk (f q) := by
      rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
    _ = g⁻¹ • q := by rw [hf q]

/-- The element of the middle subgroup which controls the inner coordinate
of the action on a tower of cosets. -/
noncomputable def towerActionElement (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) : H :=
  ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
    have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
        QuotientGroup.mk (g * f (g⁻¹ • q)) := by
      calc
        QuotientGroup.mk (f q) = q := hf q
        _ = g • (g⁻¹ • q) := by simp
        _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hf _]
        _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩

@[simp] theorem towerActionElement_coe (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) :
    (towerActionElement H f hf g q : K) =
      (f q)⁻¹ * g * f (g⁻¹ • q) := rfl

/-- The representative product formula in terms of the subgroup element
determined by the action on a coset. -/
theorem transfer_eq_prod_towerActionElement (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (towerActionElement H f hf g q) :=
  transfer_eq_prod_representatives H φ f hf g

/-- The second coordinate of the action in a tower of left cosets. -/
theorem quotientEquivProdOfLE_action_snd {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).2 =
        (towerActionElement H f hf g q)⁻¹ • r := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  simp only [Quotient.map'_mk'']
  let z : K := g⁻¹ * (f q * (r.out : K))
  have houter : (QuotientGroup.mk z : K ⧸ H) = g⁻¹ • q := by
    calc
      QuotientGroup.mk z = g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
        exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
      _ = g⁻¹ • QuotientGroup.mk (f q) := by
        rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
      _ = g⁻¹ • q := by rw [hf q]
  have hz : (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z ∈ H := by
    apply QuotientGroup.eq.mp
    exact hf _
  let zH : H := ⟨(f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z, hz⟩
  have hzval : zH = (towerActionElement H f hf g q)⁻¹ *
      ⟨r.out, r.out.2⟩ := by
    apply Subtype.ext
    change (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    rw [houter]
    change (f (g⁻¹ • q))⁻¹ * (g⁻¹ * (f q * (r.out : K))) =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    simp only [Subgroup.coe_inv, towerActionElement_coe]
    group
  change QuotientGroup.mk zH = _
  rw [hzval]
  change (towerActionElement H f hf g q)⁻¹ •
      (QuotientGroup.mk r.out : H ⧸ J.subgroupOf H) = _
  simp only [Quotient.out_eq' r]

/-- Chosen outer and inner representatives combine into a representative
for every coset of the smallest subgroup. -/
noncomputable def towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (p : K ⧸ J) : K :=
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  f qr.1 * (s qr.2 : K)

theorem towerRepresentative_rightInverse {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (hs : Function.RightInverse s QuotientGroup.mk) :
    Function.RightInverse (towerRepresentative hJH f hf s) QuotientGroup.mk := by
  intro p
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  have hq : QuotientGroup.mk (f qr.1 * (s qr.2 : K)) =
      (Subgroup.quotientEquivProdOfLE' hJH f hf).symm qr := by
    rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
    have hr : (QuotientGroup.mk (s qr.2) : H ⧸ J.subgroupOf H) =
        QuotientGroup.mk qr.2.out := (hs qr.2).trans (Quotient.out_eq' qr.2).symm
    have hj : (s qr.2)⁻¹ * qr.2.out ∈ J.subgroupOf H := QuotientGroup.eq.mp hr
    conv_rhs => rw [← Quotient.out_eq' qr.2]
    simp only [Quotient.map'_mk'']
    apply QuotientGroup.eq.mpr
    change (f qr.1 * (s qr.2 : K))⁻¹ *
      (f qr.1 * (qr.2.out : K)) ∈ J
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hj
  exact hq.trans ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm_apply_apply p)

/-- The transfer factor for the combined representative is the inner
transfer factor for the outer transfer's subgroup element. -/
theorem towerRepresentative_factor {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (g : K)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (towerRepresentative hJH f hf s
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)))⁻¹ * g *
      towerRepresentative hJH f hf s
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (s r)⁻¹ * (towerActionElement H f hf g q : K) *
        (s ((towerActionElement H f hf g q)⁻¹ • r) : K) := by
  have hcoord :
      (Subgroup.quotientEquivProdOfLE' hJH f hf)
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (g⁻¹ • q, (towerActionElement H f hf g q)⁻¹ • r) := by
    apply Prod.ext
    · exact quotientEquivProdOfLE_action_fst hJH f hf g q r
    · exact quotientEquivProdOfLE_action_snd hJH f hf g q r
  unfold towerRepresentative
  rw [(Subgroup.quotientEquivProdOfLE' hJH f hf).apply_symm_apply, hcoord]
  simp only [towerActionElement_coe, Subgroup.coe_inv]
  group

/-- The subgroup elements in the direct and iterated transfer products agree. -/
theorem towerActionElement_towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (hs : Function.RightInverse s QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    towerActionElement J (towerRepresentative hJH f hf s)
        (towerRepresentative_rightInverse hJH f hf s hs) g
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (Subgroup.subgroupOfEquivOfLe hJH)
        (towerActionElement (J.subgroupOf H) s hs
          (towerActionElement H f hf g q) r) := by
  apply Subtype.ext
  exact towerRepresentative_factor hJH f hf s g q r

/-- Transfer along a tower of finite-index subgroups is the composite
of the two transfers, with the subgroup-of-subgroup identified with `J`. -/
theorem transfer_tower {J H : Subgroup K} (hJH : J ≤ H)
    [J.FiniteIndex] [H.FiniteIndex] [(J.subgroupOf H).FiniteIndex]
    (φ : J →* B) :
    MonoidHom.transfer φ =
      MonoidHom.transfer
        (MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)) := by
  classical
  ext g
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let s : H ⧸ J.subgroupOf H → H := Quotient.out
  have hs : Function.RightInverse s QuotientGroup.mk := Quotient.out_eq'
  let t := towerRepresentative hJH f hf s
  have ht : Function.RightInverse t QuotientGroup.mk :=
    towerRepresentative_rightInverse hJH f hf s hs
  let E := Subgroup.quotientEquivProdOfLE' hJH f hf
  let φinner : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φmiddle : H →* B := MonoidHom.transfer φinner
  letI : Fintype (K ⧸ J) := J.fintypeQuotientOfFiniteIndex
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (H ⧸ J.subgroupOf H) :=
    (J.subgroupOf H).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ g = MonoidHom.transfer φmiddle g
  rw [transfer_eq_prod_towerActionElement J φ t ht g,
    transfer_eq_prod_towerActionElement H φmiddle f hf g]
  calc
    ∏ p : K ⧸ J, φ (towerActionElement J t ht g p) =
        ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φ (towerActionElement J t ht g (E.symm qr)) := by
            exact (E.symm.prod_comp _).symm
    _ = ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g qr.1) qr.2) := by
            apply Finset.prod_congr rfl
            intro qr _
            rcases qr with ⟨q, r⟩
            exact congrArg φ (towerActionElement_towerRepresentative hJH f hf s hs g q r)
    _ = ∏ q : K ⧸ H, ∏ r : H ⧸ J.subgroupOf H,
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g q) r) := Fintype.prod_prod_type _
    _ = ∏ q : K ⧸ H, φmiddle (towerActionElement H f hf g q) := by
          apply Finset.prod_congr rfl
          intro q _
          exact (transfer_eq_prod_towerActionElement
            (J.subgroupOf H) φinner s hs (towerActionElement H f hf g q)).symm

/-- A group equivalence sends left cosets to left cosets of the mapped subgroup. -/
def quotientEquivMap {L : Type*} [Group L] (e : K ≃* L) (H : Subgroup K) :
    K ⧸ H ≃ L ⧸ H.map e.toMonoidHom :=
  Quotient.congr e.toEquiv (by
    intro a b
    dsimp
    rw [← Quotient.eq'', ← Quotient.eq'', QuotientGroup.eq, QuotientGroup.eq,
      ← map_inv, ← map_mul]
    constructor
    · intro hab
      exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact e.injective heq ▸ hx)

theorem quotientEquivMap_mk {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (a : K) :
    quotientEquivMap e H (QuotientGroup.mk a) = QuotientGroup.mk (e a) := rfl

theorem quotientEquivMap_smul {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (g : K) (p : K ⧸ H) :
    quotientEquivMap e H (g • p) = e g • quotientEquivMap e H p := by
  induction p using Quotient.inductionOn with | h a =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientEquivMap_mk, map_mul,
      quotientEquivMap_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Representatives transported by a group equivalence remain representatives. -/
theorem quotientEquivMap_representatives {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk) :
    Function.RightInverse
      (fun q : L ⧸ H.map e.toMonoidHom =>
        e (f ((quotientEquivMap e H).symm q))) QuotientGroup.mk := by
  intro q
  have h := congrArg (quotientEquivMap e H)
    (hf ((quotientEquivMap e H).symm q))
  rw [quotientEquivMap_mk, Equiv.apply_symm_apply] at h
  exact h

/-- A transfer factor is preserved by transporting the subgroup and its
cosets along a group equivalence. -/
theorem towerActionElement_equiv {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (p : K ⧸ H) :
    (e.subgroupMap H) (towerActionElement H f hf g p) =
      towerActionElement (H.map e.toMonoidHom)
        (fun q : L ⧸ H.map e.toMonoidHom =>
          e (f ((quotientEquivMap e H).symm q)))
        (quotientEquivMap_representatives e H f hf)
        (e g) (quotientEquivMap e H p) := by
  apply Subtype.ext
  have hact : (quotientEquivMap e H).symm ((e g)⁻¹ • quotientEquivMap e H p) =
      g⁻¹ • p := by
    rw [← map_inv, ← quotientEquivMap_smul, Equiv.symm_apply_apply]
  simp only [MulEquiv.coe_subgroupMap_apply, towerActionElement_coe,
    Equiv.symm_apply_apply, hact, map_mul, map_inv]

/-- Transfer is natural under a group equivalence of the ambient groups. -/
theorem transfer_equiv {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) [H.FiniteIndex] [(H.map e.toMonoidHom).FiniteIndex]
    (φ : H.map e.toMonoidHom →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) := by
  classical
  ext g
  let E := quotientEquivMap e H
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let fL : L ⧸ H.map e.toMonoidHom → L :=
    fun q => e (f (E.symm q))
  have hfL : Function.RightInverse fL QuotientGroup.mk :=
    quotientEquivMap_representatives e H f hf
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (L ⧸ H.map e.toMonoidHom) :=
    (H.map e.toMonoidHom).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ (e g) =
    MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) g
  rw [transfer_eq_prod_towerActionElement (H.map e.toMonoidHom) φ fL hfL (e g),
    transfer_eq_prod_towerActionElement H
      (φ.comp (e.subgroupMap H).toMonoidHom) f hf g]
  calc
    ∏ q : L ⧸ H.map e.toMonoidHom,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) q) =
      ∏ p : K ⧸ H,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) (E p)) := by
          exact (E.prod_comp _).symm
    _ = ∏ p : K ⧸ H,
        (φ.comp (e.subgroupMap H).toMonoidHom)
          (towerActionElement H f hf g p) := by
          apply Finset.prod_congr rfl
          intro p _
          exact congrArg φ (towerActionElement_equiv e H f hf g p).symm

/-- Mapping the nested subgroup in a tower through the canonical ambient
equivalence gives the subgroup at the middle level. -/
theorem subgroupOfTower_map {J H U : Subgroup K}
    (hHU : H ≤ U) :
    ((J.subgroupOf U).subgroupOf (H.subgroupOf U)).map
      (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom =
        J.subgroupOf H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨⟨x.1, hHU x.2⟩, x.2⟩, hx, ?_⟩
    rfl

theorem transfer_subgroup_congr {H H' : Subgroup K} (h : H = H')
    [H.FiniteIndex] [H'.FiniteIndex] (φ : H' →* B) :
    MonoidHom.transfer (φ.comp (MulEquiv.subgroupCongr h).toMonoidHom) =
      MonoidHom.transfer φ := by
  cases h
  rfl

/-- Transfer in an ambient subgroup tower, expressed using the original
middle and small subgroups rather than nested subtype groups. -/
theorem transfer_subgroupOf_tower {J H U : Subgroup K}
    (hJU : J ≤ U) (hHU : H ≤ U) (hJH : J ≤ H)
    [(J.subgroupOf U).FiniteIndex] [(H.subgroupOf U).FiniteIndex]
    [(J.subgroupOf H).FiniteIndex] (φ : J →* B) :
    MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom) =
      MonoidHom.transfer
        ((MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)).comp
            (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom) := by
  let J' := J.subgroupOf U
  let H' := H.subgroupOf U
  have hJ'H' : J' ≤ H' := by
    intro x hx
    exact hJH hx
  let N := J'.subgroupOf H'
  let e := Subgroup.subgroupOfEquivOfLe hHU
  have hmap : N.map e.toMonoidHom = J.subgroupOf H := subgroupOfTower_map hHU
  letI : N.FiniteIndex := inferInstance
  letI : (N.map e.toMonoidHom).FiniteIndex := hmap ▸ inferInstance
  let φU : J' →* B := φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom
  let φH : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φN : N →* B := φU.comp (Subgroup.subgroupOfEquivOfLe hJ'H').toMonoidHom
  let φmap : N.map e.toMonoidHom →* B :=
    φH.comp (MulEquiv.subgroupCongr hmap).toMonoidHom
  have hφ : φmap.comp (e.subgroupMap N).toMonoidHom = φN := by
    ext x
    rfl
  have htransferMap : MonoidHom.transfer φmap = MonoidHom.transfer φH := by
    exact transfer_subgroup_congr hmap φH
  have hnat := transfer_equiv e N φmap
  rw [hφ, htransferMap] at hnat
  change MonoidHom.transfer φU =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  rw [transfer_tower hJ'H' φU]
  change MonoidHom.transfer (MonoidHom.transfer φN) =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  simpa only [] using congrArg (fun ψ : H' →* B => MonoidHom.transfer ψ) hnat.symm

/-- Raw orbit transfer composes along a tower of open stabilizers. -/
theorem orbitTransferRaw_tower (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hFIWU : (W.subgroupOf U).FiniteIndex)
    (hFIVU : (V.subgroupOf U).FiniteIndex)
    (hFIWV : (W.subgroupOf V).FiniteIndex) :
    orbitTransferRaw G U W (hWV.trans hVU) hFIWU =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV hFIWV).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (W.subgroupOf U).FiniteIndex := hFIWU
  letI : (V.subgroupOf U).FiniteIndex := hFIVU
  letI : (W.subgroupOf V).FiniteIndex := hFIWV
  let φ : W →* TopologicalAbelianization W :=
    QuotientGroup.mk' ((commutator W).topologicalClosure)
  change MonoidHom.transfer
      (φ.comp (Subgroup.subgroupOfEquivOfLe (hWV.trans hVU)).toMonoidHom) =
    MonoidHom.transfer
      ((MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hWV).toMonoidHom)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom)
  exact transfer_subgroupOf_tower (hWV.trans hVU) hVU hWV φ

theorem orbitTopAbelianizationPull_mk
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (x : U) :
    orbitTopAbelianizationPull G U V h hU hV (QuotientGroup.mk x) =
      orbitTransferRaw G U V h (subgroupOf_finiteIndex G U V hU hV) x := by
  unfold orbitTopAbelianizationPull topAbelianizationLift
  exact QuotientGroup.lift_mk _ _ x

/-- Applying a pull map after raw transfer is transfer with the pulled
coefficient map. -/
theorem orbitTopAbelianizationPull_comp_raw
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {U V W : Subgroup G} [(V.subgroupOf U).FiniteIndex]
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTransferRaw G U V hVU (subgroupOf_finiteIndex G U V hU hV)) =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV
          (subgroupOf_finiteIndex G V W hV hW)).comp
            (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  let φ : V.subgroupOf U →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let ψ := orbitTopAbelianizationPull G V W hWV hV hW
  have hφ : ψ.comp φ =
      (orbitTransferRaw G V W hWV
        (subgroupOf_finiteIndex G V W hV hW)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom := by
    ext x
    exact orbitTopAbelianizationPull_mk G V W hWV hV hW
      ((Subgroup.subgroupOfEquivOfLe hVU) x)
  change ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer _
  rw [transfer_map, hφ]

/-- The contravariant map on topological abelianizations composes along
a tower of open subgroups. -/
theorem orbitTopAbelianizationPull_tower
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V W : Subgroup G) (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    orbitTopAbelianizationPull G U W (hWV.trans hVU) hU hW =
      (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTopAbelianizationPull G U V hVU hU hV) := by
  letI : (W.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U W hU hW
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  letI : (W.subgroupOf V).FiniteIndex := subgroupOf_finiteIndex G V W hV hW
  apply MonoidHom.ext
  intro q
  induction q using QuotientGroup.induction_on with | H x =>
    rw [MonoidHom.comp_apply,
      orbitTopAbelianizationPull_mk G U W (hWV.trans hVU) hU hW x,
      orbitTopAbelianizationPull_mk G U V hVU hU hV x]
    have hraw := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTopAbelianizationPull_comp_raw G hVU hWV hU hV hW)
    have htower := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTransferRaw_tower G U V W hVU hWV
        (subgroupOf_finiteIndex G U W hU hW)
        (subgroupOf_finiteIndex G U V hU hV)
        (subgroupOf_finiteIndex G V W hV hW))
    exact htower.trans hraw.symm


end LeanNTBench.ClassField.Sec6B.IV_6_ex20
end Common_ClassField_TransferComposition

/- Inlined proof dependencies from Common/LocalClassField/QuotientTower.lean. Original attribution retained. -/
section Common_LocalClassField_QuotientTower
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

/-!
# Quotients in subgroup towers

This file supplies the type-level equivalences between the quotient of a
subgroup and the corresponding quotient after viewing that subgroup inside a
larger group. They complement Mathlib's natural-number relative-index laws
when cardinal-valued indices must also cover infinite towers.
-/

noncomputable section

universe u

namespace Subgroup

open _root_.Subgroup

variable {G : Type u} [Group G]

/-- Viewing `H` inside `K` does not change the quotient of `H` by the
subgroup induced by `M`. -/
def quotientSubgroupOfEquiv {H K M : Subgroup G} (hHK : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := Quotient.map' (subgroupOfEquivOfLe hHK) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  invFun := Quotient.map' (subgroupOfEquivOfLe hHK).symm (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).apply_symm_apply x)

/-- A quotient by the bottom of a subgroup tower is equivalent to the product
of the two successive quotient types. -/
def quotientTowerEquiv {M L K : Subgroup G} (hML : M ≤ L) (hLK : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K hML)).trans
    (Equiv.prodCongr (Equiv.refl _) (quotientSubgroupOfEquiv hLK))

end Subgroup
end
end Common_LocalClassField_QuotientTower

/- Inlined proof dependencies from Common/ClassField/PValuation.lean. Original attribution retained. -/
section Common_ClassField_PValuation

/-! The pro-P valuation data in Neukirch IV.5 Exercise 2. Norms are actual
coset products. Relative valuations are normalized by the base valuation;
reciprocity is not part of these definitions. -/

namespace LeanNTBench.ClassField

noncomputable section

instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev ZP (P : Set Nat.Primes) := ∀ p : P, ℤ_[(p : Nat.Primes).1]

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

abbrev Fixed (H : OpenSubgroup G) := fixedSubgroup G A H.toSubgroup

/-- Norm for an inclusion of open subgroups, hence a finite abstract extension. -/
def openNorm (L H : OpenSubgroup G) (h : L ≤ H) : Fixed (A := A) L →* Fixed (A := A) H :=
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  relativeNorm G A H.toSubgroup L.toSubgroup h

/-- The residue degree determined by the actual degree homomorphism. -/
def residueDegree {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (H : OpenSubgroup G) : ℕ := (H.toSubgroup.map d).index

/-- Discrete continuity of the coefficient action is the convention in the
book's term `G-module`. -/
def IsDiscreteModule : Prop := ∀ a : A, IsOpen {g : G | g • a = a}

/-- A Henselian P-valuation, with the indexed valuations fixed by their
normalization against the base valuation. The norm map is not a data field. -/
structure PValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : ∀ H : OpenSubgroup G, Fixed (A := A) H →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation ⊤ a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation ⊤ a = Multiplicative.ofAdd (m : ZP P) * (valuation ⊤ b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation ⊤ b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation ⊤).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation ⊤ b) ^ residueDegree d H)
  normalized : ∀ (H : OpenSubgroup G) (a : Fixed (A := A) H),
    (valuation H a) ^ residueDegree d H = valuation ⊤ (openNorm H ⊤ le_top a)

/-- The cyclic unit-cohomology condition for unramified extensions, written
as norm surjectivity and the norm-one/coboundary condition. -/
def UnitCohomologyVanishes {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (v : PValuation (A := A) P d) : Prop :=
  ∀ (H L : OpenSubgroup G) (h : L ≤ H),
    (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
    H.toSubgroup ⊓ d.ker ≤ L.toSubgroup →
    ∀ st : H, d st = Multiplicative.ofAdd (residueDegree d H : ZP P) →
      (∀ u : Fixed (A := A) H, v.valuation H u = 1 →
        ∃ w : Fixed (A := A) L, v.valuation L w = 1 ∧ openNorm L H h w = u) ∧
      (∀ w : Fixed (A := A) L, v.valuation L w = 1 → openNorm L H h w = 1 →
        ∃ a : Fixed (A := A) L, v.valuation L a = 1 ∧
          (w : A) = (st : G) • (a : A) * (a : A)⁻¹)

end
end LeanNTBench.ClassField
end Common_ClassField_PValuation

/- Inlined proof dependencies from Common/ClassField/BasePValuation.lean. Original attribution retained. -/
section Common_ClassField_BasePValuation

/-! Construct the indexed valuations from the single base valuation in the source. -/
namespace LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The single Henselian valuation specified in Neukirch IV.5 Exercise 2.
Relative valuations are derived below, not additional input. -/
structure BasePValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : Fixed (A := A) (⊤ : OpenSubgroup G) →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation a = Multiplicative.ofAdd (m : ZP P) * (valuation b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation b) ^ residueDegree d H)

variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem residueDegree_ne_zero (hd : Function.Surjective d) (H : OpenSubgroup G) :
    residueDegree d H ≠ 0 := by
  exact ne_zero_of_dvd_ne_zero H.toSubgroup.index_ne_zero_of_finite
    (H.toSubgroup.index_map_dvd hd)

theorem zp_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : Multiplicative (ZP P) => x ^ n) := by
  exact pow_left_injective hn

@[simp] theorem openNorm_self (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    openNorm H H le_rfl a = a := by
  have hs : H.toSubgroup.subgroupOf H.toSubgroup = ⊤ := by ext x; simp
  letI : Finite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; infer_instance
  letI := Fintype.ofFinite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup H.toSubgroup le_rfl a = a.val
  unfold normValue
  haveI : Subsingleton (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; exact QuotientGroup.subsingleton_quotient_top
  trans cosetAction G A H.toSubgroup H.toSubgroup le_rfl a (QuotientGroup.mk (1 : H))
  · exact Fintype.prod_subsingleton _ _
  · change (1 : G) • (a : A) = a
    exact one_smul G _

namespace BasePValuation
variable (v : BasePValuation (A := A) P d)

theorem exists_normalized (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    ∃ x : Multiplicative (ZP P), x ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) := by
  have h : v.valuation (openNorm H ⊤ le_top a) ∈
      Set.range ((v.valuation).comp (openNorm H ⊤ le_top)) := ⟨a, rfl⟩
  rw [v.norm_image] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨v.valuation b, hb⟩

/-- Division of the base valuation of the norm by the actual residue degree. -/
def normalizedValue (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    Multiplicative (ZP P) := (v.exists_normalized H a).choose

theorem normalizedValue_spec (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    v.normalizedValue H a ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) :=
  (v.exists_normalized H a).choose_spec

/-- The relative valuation is a homomorphism by uniqueness of division. -/
def normalizedHom (hd : Function.Surjective d) (H : OpenSubgroup G) :
    Fixed (A := A) H →* Multiplicative (ZP P) where
  toFun := v.normalizedValue H
  map_one' := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    simp [v.normalizedValue_spec]
  map_mul' a b := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    dsimp only
    rw [mul_pow, v.normalizedValue_spec, v.normalizedValue_spec,
      v.normalizedValue_spec, map_mul, map_mul]

@[simp] theorem normalizedHom_top (hd : Function.Surjective d)
    (a : Fixed (A := A) (⊤ : OpenSubgroup G)) :
    v.normalizedHom hd ⊤ a = v.valuation a := by
  have hf : residueDegree d (⊤ : OpenSubgroup G) = 1 := by
    unfold residueDegree
    have hmap : (⊤ : Subgroup G).map d = ⊤ := Subgroup.map_top_of_surjective d hd
    rw [show (⊤ : OpenSubgroup G).toSubgroup = ⊤ from rfl, hmap]
    exact Subgroup.index_top
  have h := v.normalizedValue_spec ⊤ a
  simpa [hf, normalizedHom] using h

/-- Construct every indexed valuation from the single valuation in the book. -/
def toPValuation (hd : Function.Surjective d) : PValuation (A := A) P d where
  valuation := v.normalizedHom hd
  integers := by simpa using v.integers
  mod_integers := by simpa using v.mod_integers
  norm_image H := by
    simpa only [MonoidHom.coe_comp, Function.comp_def, normalizedHom_top] using v.norm_image H
  normalized H a := by
    simpa only [normalizedHom_top] using v.normalizedValue_spec H a

end BasePValuation
end
end LeanNTBench.ClassField
end Common_ClassField_BasePValuation

/- Inlined proof dependencies from Common/ClassField/DegreeModulation.lean. Original attribution retained. -/
section Common_ClassField_DegreeModulation

/-! The normalized degree map in Neukirch IV.6 Exercise 15, printed p. 309.
The predicate specifies the component of a modulation morphism by the actual
degree homomorphism on point stabilizers. It does not assert existence. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B Sec6B.IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The absolute residue degree of a pointed connected finite G-set:
the index of d(G_x) in the profinite integers. -/
noncomputable def absoluteDegree (d : G → ZHatModel) {X : BSet G}
    (x : X.carrier) : ℕ := (dImg G d x).index

/-- The components are d_x = d / [Ẑ : d(G_x)]. Multiplying out avoids a
chosen division operation on the profinite integers. For continuous
surjective d the index is positive, so this pins the component uniquely.
The concrete πᵃᵇ- and Ẑ-modulation conditions are supplied separately. -/
def IsNormalizedDegreeMap (d : G → ZHatModel)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (δ : GModulationHom G P Z) : Prop :=
  ∀ (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)),
    absoluteDegree G d x •
      ιZ X hX (δ.app X ((ιP X hX x).symm
        (Additive.ofMul (QuotientGroup.mk σ)))) = d (σ : G)

end DegreeModulation
end LeanNTBench.ClassField
end Common_ClassField_DegreeModulation

section NT0314DegreeImageProof
/- NT-0301 proof-only arithmetic through the end of its namespace is copied
   from .workspace/tmp/nt0301-prop/NT0301ProPNormalizedDegreeClassification.lean.
   The NT-0314 bridge follows that existing proof. -/

/-!
# Parameterized degree data for NT-0301

This is the first codomain-independent layer of the abstract reciprocity
development.  The existing `ClassFormation.DegreeData` fixes its codomain to
`Multiplicative ZHat`; here the additive degree target is a parameter.

The finite Frobenius lifting step uses the fact that every class modulo a
finite-index subgroup has a strictly positive integral representative. This
file proves that fact for `ZP P` using a finite Chinese remainder argument
and openness of full-rank multiple subgroups.
-/

set_option autoImplicit false

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable section

universe u v

/-- A chosen copy of the integers in an additive degree target. -/
structure IntegralDegreeTarget (C : Type v) [AddCommGroup C] where
  integer : ℤ →+ C

namespace IntegralDegreeTarget

variable {C : Type v} [AddCommGroup C]

/-- The multiplicative degree corresponding to the integer `n`. -/
def positive (T : IntegralDegreeTarget C) (n : ℕ) : Multiplicative C :=
  Multiplicative.ofAdd (T.integer (n : ℤ))

@[simp] theorem positive_zero (T : IntegralDegreeTarget C) : T.positive 0 = 1 := by
  simp [positive]

@[simp] theorem positive_add (T : IntegralDegreeTarget C) (m n : ℕ) :
    T.positive (m + n) = T.positive m * T.positive n := by
  simp [positive, Nat.cast_add]

end IntegralDegreeTarget

/-- The finite-index coset property of the degree target used to produce
strictly positive Frobenius lifts. -/
def PositiveCosetRepresentatives {C : Type v} [AddCommGroup C]
    (T : IntegralDegreeTarget C) : Prop :=
  ∀ J : Subgroup (Multiplicative C), J.index ≠ 0 → ∀ z : Multiplicative C,
    ∃ n : ℕ, 0 < n ∧ z⁻¹ * T.positive n ∈ J

/-- Every prime divisor of an index belongs to `P`. -/
def HasPrimeSupport (P : Set Nat.Primes) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {C : Type v} [AddCommGroup C] [TopologicalSpace C]

/-- Degree data with a parameterized profinite additive target.  This is the
codomain-general counterpart of `ClassFormation.DegreeData`. -/
structure DegreeData (G : Type u) [Group G] [TopologicalSpace G]
    (C : Type v) [AddCommGroup C] [TopologicalSpace C] where
  target : IntegralDegreeTarget C
  degree : G →ₜ* Multiplicative C
  degree_surjective : Function.Surjective degree

namespace DegreeData

variable (D : DegreeData G C)

/-- The inertia subgroup of a parameterized degree map. -/
def inertia : Subgroup G := D.degree.toMonoidHom.ker

@[simp] theorem mem_inertia_iff (g : G) : g ∈ D.inertia ↔ D.degree g = 1 :=
  Iff.rfl

/-- The image of a subgroup under the actual degree map. -/
def subgroupImage (H : Subgroup G) : Subgroup (Multiplicative C) :=
  H.map D.degree.toMonoidHom

/-- The actual residue degree attached to a subgroup. -/
def residueDegree (H : Subgroup G) : ℕ := (D.subgroupImage H).index

/-- The degree image of the full ambient group is the whole target. -/
@[simp] theorem subgroupImage_top : D.subgroupImage ⊤ = ⊤ := by
  exact Subgroup.map_top_of_surjective D.degree.toMonoidHom D.degree_surjective

@[simp] theorem residueDegree_top : D.residueDegree ⊤ = 1 := by
  simp [residueDegree]

/-- A finite-index subgroup has finite-index degree image.  This is the
group-theoretic input which lets the target's positive-coset property apply. -/
theorem subgroupImage_index_ne_zero (H : Subgroup G) (hH : H.index ≠ 0) :
    (D.subgroupImage H).index ≠ 0 := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  have hcomap : ((D.subgroupImage H).comap D.degree.toMonoidHom).index =
      (D.subgroupImage H).index :=
    Subgroup.index_comap_of_surjective _ D.degree_surjective
  rw [hcomap] at hdvd
  intro hz
  rw [hz] at hdvd
  exact hH (zero_dvd_iff.mp hdvd)

/-- The index of the degree image divides the original subgroup index. -/
theorem subgroupImage_index_dvd (H : Subgroup G) :
    (D.subgroupImage H).index ∣ H.index := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  rwa [Subgroup.index_comap_of_surjective _ D.degree_surjective] at hdvd

/-- A representative of a finite quotient whose degree is a strictly positive
integral degree.  This is the parameterized version of the core lifting
calculation in `frobeniusRestriction_surjective`.

It is deliberately stated directly on quotient representatives, so it does
not depend on the later normalized-degree, abstract-field, or valuation APIs. -/
theorem exists_positive_degree_quotientRepresentative
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n := by
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    hpositive (D.subgroupImage N) hImage0 (D.degree s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show D.degree l = _ from hdl]
    simp

/-- Surjectivity formulation of the positive Frobenius lifting theorem. -/
theorem positiveFrobeniusRestriction_surjective
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] :
    Function.Surjective
      (fun x : {t : G // ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n} =>
        (QuotientGroup.mk x.1 : G ⧸ N)) := by
  intro q
  obtain ⟨t, htq, n, hn, hdt⟩ :=
    D.exists_positive_degree_quotientRepresentative hpositive N q
  exact ⟨⟨t, n, hn, hdt⟩, htq⟩

end DegreeData

/-! The actual `ZP P` target and its elementary integral-degree formulas. -/

open LeanNTBench.ClassField

/-- The diagonal integer map into the product of the selected `p`-adic
integer rings. -/
def zpIntegralTarget (P : Set Nat.Primes) : IntegralDegreeTarget (ZP P) where
  integer :=
    { toFun := fun m p => (m : ℤ_[(p : Nat.Primes).1])
      map_zero' := by ext p; simp
      map_add' := by intro m n; ext p; simp }

@[simp] theorem zpIntegralTarget_integer_apply (P : Set Nat.Primes) (m : ℤ)
    (p : P) : (zpIntegralTarget P).integer m p = (m : ℤ_[(p : Nat.Primes).1]) :=
  rfl

@[simp] theorem zp_positive_apply (P : Set Nat.Primes) (n : ℕ) (p : P) :
    ((zpIntegralTarget P).positive n).toAdd p = (n : ℤ_[(p : Nat.Primes).1]) :=
  rfl

/-- The positive degrees used in NT-0301 are powers of the diagonal degree
one, just as in the all-prime `ZHat` development. -/
theorem zp_positive_eq_pow_one (P : Set Nat.Primes) (n : ℕ) :
    (zpIntegralTarget P).positive n =
      (Multiplicative.ofAdd ((1 : ℕ) : ZP P)) ^ n := by
  apply Multiplicative.ext
  ext p
  simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-- The original degree homomorphism packages directly as parameterized
degree data; no equivalence with `ZHat` is used. -/
def zpDegreeData (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    DegreeData G (ZP P) where
  target := zpIntegralTarget P
  degree :=
    { toMonoidHom := d
      continuous_toFun := hd_cont }
  degree_surjective := hd_surj

@[simp] theorem zpDegreeData_degree (P : Set Nat.Primes)
    (d : G →* Multiplicative (ZP P)) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d) (g : G) :
    (zpDegreeData P d hd_cont hd_surj).degree g = d g :=
  rfl

/-- The parameterized residue degree agrees definitionally with the
benchmark's actual residue degree on open subgroups. -/
@[simp] theorem zpDegreeData_residueDegree_open
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (H : OpenSubgroup G) :
    (zpDegreeData P d hd_cont hd_surj).residueDegree H.toSubgroup =
      residueDegree d H :=
  rfl

/-- The parameterized inertia subgroup is the actual kernel of `d`. -/
@[simp] theorem zpDegreeData_inertia
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    (zpDegreeData P d hd_cont hd_surj).inertia = d.ker :=
  rfl

/-- The base valuation input is converted to the unique normalized family
already constructed in `Common.ClassField.BasePValuation`. -/
def zpValuationData
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d) :
    PValuation (G := G) (A := A) P d :=
  v.toPValuation hd_surj

@[simp] theorem zpValuationData_at_top
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d)
    (a : Fixed (G := G) (A := A) (⊤ : OpenSubgroup G)) :
    (zpValuationData P d hd_surj v).valuation ⊤ a = v.valuation a := by
  exact v.normalizedHom_top hd_surj a

/-! Adapted from the open-multiples argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex). -/

theorem zp_nsmul_range_isOpen (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP P => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP P => n • z) := by
    intro x hx
    let z : ZP P := fun p =>
      if hp : (p.1 : ℕ) ∣ n then
        Classical.choose (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      else
        Classical.choose (isUnit_iff_exists_inv.mp (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp)))) * x p
    refine ⟨z, funext fun p => ?_⟩
    by_cases hp : (p.1 : ℕ) ∣ n
    · have hz := Classical.choose_spec
        (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      simpa [z, hp, nsmul_eq_mul, mul_comm] using hz.symm
    · have hu : IsUnit (n : ℤ_[p.1.1]) := by
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp))
      change (n : ℤ_[p.1.1]) * z p = x p
      rw [show z p = Classical.choose (isUnit_iff_exists_inv.mp hu) * x p by simp [z, hp]]
      rw [← mul_assoc, (Classical.choose_spec (isUnit_iff_exists_inv.mp hu)), one_mul]
  have hzero : (0 : ZP P) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP P) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

/-! Adapted from the finite CRT and diagonal-density argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex).  The index type is now arbitrary `P`. -/

theorem zp_finite_approximation (P : Set Nat.Primes) (s : Finset {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
    (k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ)
    (x : ZP P) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p _
    exact pow_ne_zero _ p.1.2.ne_zero
  have hcop : (s : Set _).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes p.1.2 q.1.2).mpr (fun heq =>
      hpq (Subtype.ext (Subtype.ext heq)))
  let a := Nat.chineseRemainderOfFinset b m s hm hcop
  refine ⟨a.1, ?_⟩
  intro p hp
  have hmod := a.2 p hp
  simp only [m, b] at hmod
  have hcast : (a.1 : ZMod (p.1.1 ^ k p)) = ((x p).appr (k p) : ZMod (p.1.1 ^ k p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [PadicInt.toZModPow, PadicInt.toZModHom] using hcast

private theorem padic_congruence_mem_open
    (P : Set Nat.Primes) (p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
    (x : ℤ_[p.1.1]) (U : Set ℤ_[p.1.1])
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k x → y ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
  refine ⟨k, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]


/-- The ordinary nonnegative integers are dense in the product of all p-adic
integer rings. The simultaneous approximation is the finite Chinese remainder
theorem, with no imposed compatibility between different primes. -/
theorem zp_nat_diagonal_dense (P : Set Nat.Primes) :
    DenseRange (fun n : ℕ => (n : ZP P)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open P p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation P s k x
  refine ⟨(a : ZP P), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open P p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open P p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

/-- Every finite-index subgroup of the selected p-adic product is open.
The exponent `J.index` places an open full-rank multiple subgroup inside it. -/
theorem zp_finiteIndexSubgroup_isOpen (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) (hJ : J.index ≠ 0) :
    IsOpen (J : Set (Multiplicative (ZP P))) := by
  letI : J.Normal := inferInstance
  have hsubset : Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z)) ⊆ (J : Set (Multiplicative (ZP P))) := by
    rintro x ⟨z, rfl⟩
    change (Multiplicative.ofAdd z) ^ J.index ∈ J
    exact J.pow_index_mem _
  have hopen : IsOpen (Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z))) := by
    have h := zp_nsmul_range_isOpen P J.index hJ
    convert (isOpenMap_ofAdd _ h) using 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨J.index • z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hone : (1 : Multiplicative (ZP P)) ∈
      Set.range (fun z : ZP P => Multiplicative.ofAdd (J.index • z)) := by
    exact ⟨0, by simp⟩
  exact J.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hopen.mem_nhds hone) hsubset)

/-- The arithmetic coset property needed from `ZP P`, restricted to the
indices which can arise from finite pro-`P` quotients. -/
def ProPPositiveCosetRepresentatives (P : Set Nat.Primes) : Prop :=
  ∀ J : Subgroup (Multiplicative (ZP P)),
    J.index ≠ 0 → HasPrimeSupport P J.index →
    ∀ z : Multiplicative (ZP P),
      ∃ n : ℕ, 0 < n ∧ z⁻¹ * (zpIntegralTarget P).positive n ∈ J

/-- Every finite-index degree coset contains a positive integral
representative.  The proof uses openness and the CRT density of diagonal
naturals; the prime-support restriction is consequently unnecessary here. -/
theorem zp_proPPositiveCosetRepresentatives (P : Set Nat.Primes) :
    ProPPositiveCosetRepresentatives P := by
  intro J hJ _ z
  have hOpenJ : IsOpen (J : Set (Multiplicative (ZP P))) :=
    zp_finiteIndexSubgroup_isOpen P J hJ
  have hOpenCoset : IsOpen {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J} :=
    hOpenJ.preimage (continuous_const.mul continuous_id)
  have hNonempty : {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J}.Nonempty := by
    exact ⟨z, by simp⟩
  have hDense : DenseRange (fun n : ℕ => (zpIntegralTarget P).positive n) := by
    have h := zp_nat_diagonal_dense P
    have hOfAdd : DenseRange (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) :=
      (show Function.Surjective (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) from
        fun x => ⟨x.toAdd, rfl⟩).denseRange
    have hComp := hOfAdd.comp h continuous_ofAdd
    exact hComp
  obtain ⟨x, hx, n, hn⟩ :=
    (dense_iff_inter_open.mp hDense) _ hOpenCoset hNonempty
  by_cases hn0 : n = 0
  · refine ⟨J.index, Nat.pos_of_ne_zero hJ, ?_⟩
    have hx0 : z⁻¹ ∈ J := by
      rcases hn with rfl
      simpa [hn0, IntegralDegreeTarget.positive] using hx
    have hpow : (zpIntegralTarget P).positive J.index ∈ J := by
      letI : J.Normal := inferInstance
      rw [zp_positive_eq_pow_one]
      exact J.pow_index_mem _
    exact J.mul_mem hx0 hpow
  · refine ⟨n, Nat.pos_of_ne_zero hn0, ?_⟩
    simpa [← hn] using hx

/-- The pro-`P` restriction passes to a subgroup's degree image. -/
theorem degreeImage_hasPrimeSupport
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) (hproP : HasPrimeSupport P N.index) :
    HasPrimeSupport P ((zpDegreeData P d hd_cont hd_surj).subgroupImage N).index := by
  intro q hq hqImage
  apply hproP q hq
  exact dvd_trans hqImage
    ((zpDegreeData P d hd_cont hd_surj).subgroupImage_index_dvd N)

/-- Positive Frobenius representatives in a finite pro-`P` quotient. The
arithmetic coset theorem is proved above for arbitrary `P`. -/
theorem exists_proP_positive_degree_quotientRepresentative
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (hproP : HasPrimeSupport P N.index) (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ d t = Multiplicative.ofAdd ((n : ℕ) : ZP P) := by
  let D := zpDegreeData P d hd_cont hd_surj
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  have hsupport : HasPrimeSupport P (D.subgroupImage N).index :=
    degreeImage_hasPrimeSupport P d hd_cont hd_surj N hproP
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    (zp_proPPositiveCosetRepresentatives P)
      (D.subgroupImage N) hImage0 hsupport (d s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show d l = _ from hdl]
    apply Multiplicative.ext
    ext p
    simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-! Finite-index classification for an arbitrary selected set of primes. -/

/-- Every coset of a finite-index subgroup contains a diagonal natural integer. -/
theorem zp_coset_contains_nat (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) (x : ZP P) :
    ∃ a : ℕ, x - (a : ZP P) ∈ J := by
  have hOpen : IsOpen (J : Set (ZP P)) := by
    have h := zp_finiteIndexSubgroup_isOpen P J.toSubgroup hJ
    exact h
  have hCoset : IsOpen {y : ZP P | x - y ∈ J} :=
    hOpen.preimage (continuous_const.sub continuous_id)
  have hNonempty : {y : ZP P | x - y ∈ J}.Nonempty :=
    ⟨x, by simp⟩
  obtain ⟨_, hy, a, rfl⟩ :=
    (dense_iff_inter_open.mp (zp_nat_diagonal_dense P)) _ hCoset hNonempty
  exact ⟨a, hy⟩

/-- A finite-index additive subgroup of `ZP P` is the image of
multiplication by its index. -/
theorem zp_addSubgroup_eq_nsmul_range (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZP P) J.index).range := by
  have hle : (nsmulAddMonoidHom (α := ZP P) J.index).range ≤ J := by
    rintro y ⟨x, rfl⟩
    exact J.nsmul_index_mem x
  have hRangeOpen : IsOpen
      ((nsmulAddMonoidHom (α := ZP P) J.index).range : Set (ZP P)) := by
    simpa [AddMonoidHom.coe_range] using zp_nsmul_range_isOpen P J.index hJ
  have hDense : DenseRange (fun a : ℕ => (a : ZP P)) := zp_nat_diagonal_dense P
  have hInt : ∀ a : ℕ, (a : ZP P) ∈ J →
      (a : ZP P) ∈ (nsmulAddMonoidHom (α := ZP P) J.index).range := by
    intro a ha
    have hdiv : J.index ∣ a := by
      letI : J.Normal := inferInstance
      let q : (ZP P) ⧸ J := ((1 : ℕ) : ZP P)
      have hgen : ∀ y : (ZP P) ⧸ J, y ∈ AddSubgroup.zmultiples q := by
        refine Quotient.ind' (fun x => ?_)
        obtain ⟨b, hb⟩ := zp_coset_contains_nat P J hJ x
        have heq : (x : (ZP P) ⧸ J) = (b : ℕ) • q := by
          apply (QuotientAddGroup.eq_iff_sub_mem).2
          simpa [q, Nat.smul_one_eq_cast] using hb
        change (x : (ZP P) ⧸ J) ∈ AddSubgroup.zmultiples q
        rw [heq]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples q) _
      have horder : addOrderOf q = J.index := by
        rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen]
        exact (AddSubgroup.index_eq_card J).symm
      have hz : a • q = 0 := by
        have hq : ((a : ZP P) : (ZP P) ⧸ J) = 0 :=
          (QuotientAddGroup.eq_zero_iff (a : ZP P)).mpr ha
        calc
          a • q = ((a • (1 : ZP P) : ZP P) : (ZP P) ⧸ J) := by
            change a • ((1 : ZP P) : (ZP P) ⧸ J) = _
            exact (map_nsmul (QuotientAddGroup.mk' J) a (1 : ZP P)).symm
          _ = ((a : ZP P) : (ZP P) ⧸ J) := by
            congr 1
            ext p
            simp
          _ = 0 := hq
      exact horder ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    obtain ⟨b, rfl⟩ := hdiv
    exact ⟨(b : ZP P), by ext p; simp [nsmul_eq_mul, Nat.cast_mul]⟩
  apply le_antisymm
  · intro x hx
    have hCoset : IsOpen {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range} :=
      hRangeOpen.preimage (continuous_const.sub continuous_id)
    have hNonempty : {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range}.Nonempty :=
      ⟨x, by
        change x - x ∈
          (nsmulAddMonoidHom (α := ZP P) J.index).range
        rw [sub_self]
        exact AddSubgroup.zero_mem _⟩
    obtain ⟨_, hy, a, rfl⟩ :=
      (dense_iff_inter_open.mp hDense) _ hCoset hNonempty
    have haJ : (a : ZP P) ∈ J := by
      convert J.sub_mem hx (hle hy) using 1
      ext p
      simp
    have haR := hInt a haJ
    have hsum := (nsmulAddMonoidHom (α := ZP P) J.index).range.add_mem hy haR
    simpa using hsum
  · exact hle

/-- Multiplication by a positive integer on the selected p-adic product. -/
def zpMulNat (P : Set Nat.Primes) (n : ℕ) :
    ContinuousAddMonoidHom (ZP P) (ZP P) where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

@[simp] theorem zpMulNat_apply (P : Set Nat.Primes) (n : ℕ) (x : ZP P) :
    zpMulNat P n x = n • x := rfl

theorem zpMulNat_injective (P : Set Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (zpMulNat P n) := by
  intro x y h
  apply zp_pow_injective (P := P) hn
  exact congrArg Multiplicative.ofAdd h

/-- Continuous division by a positive integer on its image. -/
noncomputable def zpDivide (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    ContinuousAddMonoidHom (zpMulNat P n).toAddMonoidHom.range (ZP P) := by
  let e : ZP P ≃+
      (zpMulNat P n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zpMulNat_injective P hn)
  have he : Continuous e := by
    change Continuous fun x : ZP P =>
      (⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :
        (zpMulNat P n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zpMulNat P n))
      fun x => ⟨x, rfl⟩
  let h : ZP P ≃ₜ
      (zpMulNat P n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e.symm.toAddMonoidHom with
      continuous_toFun := h.symm.continuous }

@[simp] theorem zpMulNat_zpDivide (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (y : (zpMulNat P n).toAddMonoidHom.range) :
    zpMulNat P n (zpDivide P n hn y) = y.1 := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :=
    Subtype.ext hx.symm
  rw [hy]
  change zpMulNat P n
    ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x)) = _
  rw [AddEquiv.symm_apply_apply]

@[simp] theorem zpDivide_zpMulNat (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (x : ZP P) :
    zpDivide P n hn ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ = x := by
  change
    (AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x) = x
  exact AddEquiv.symm_apply_apply _ _

namespace DegreeData

variable {P : Set Nat.Primes}
variable (D : DegreeData G (ZP P)) [IsTopologicalGroup G]
  [CompactSpace G]

/-- Additive image of the degree of an open subgroup. -/
def subgroupImageAdd (H : OpenSubgroup G) : AddSubgroup (ZP P) :=
  Subgroup.toAddSubgroup' (D.subgroupImage H.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem subgroupImageAdd_index (H : OpenSubgroup G) :
    (D.subgroupImageAdd H).index = D.residueDegree H.toSubgroup := by
  exact Subgroup.index_toAddSubgroup

theorem residueDegree_open_ne_zero (H : OpenSubgroup G) :
    D.residueDegree H.toSubgroup ≠ 0 := by
  have hFinite : Finite (G ⧸ H.toSubgroup) :=
    H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  exact D.subgroupImage_index_ne_zero H.toSubgroup
    H.toSubgroup.index_ne_zero_of_finite

/-- Classification of the actual open subgroup degree image. -/
theorem subgroupImageAdd_eq_mulNat_range (H : OpenSubgroup G) :
    D.subgroupImageAdd H =
      (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  convert zp_addSubgroup_eq_nsmul_range P
    (D.subgroupImageAdd H)
    (by simpa using D.residueDegree_open_ne_zero H)

/-- The original degree restricted to H, with membership in its indexed
multiple subgroup certified by the image classification. -/
def restrictedDegreeInMulNatRange (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  refine ⟨(D.degree k.1).toAdd, ?_⟩
  rw [← D.subgroupImageAdd_eq_mulNat_range H]
  change D.degree k.1 ∈ D.subgroupImage H.toSubgroup
  exact ⟨k.1, k.2, rfl⟩

/-- The normalized degree d_H = d / f_H for every open subgroup. -/
def normalizedDegree (H : OpenSubgroup G) :
    H.toSubgroup →ₜ* Multiplicative (ZP P) where
  toFun k := Multiplicative.ofAdd
    (zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H k))
  map_one' := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H 1) = 0
    rw [show D.restrictedDegreeInMulNatRange H 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd (map_one D.degree)]
    exact map_zero _
  map_mul' x y := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
        (D.residueDegree_open_ne_zero H)
        (D.restrictedDegreeInMulNatRange H (x * y)) =
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H x) +
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H y)
    rw [show D.restrictedDegreeInMulNatRange H (x * y) =
        D.restrictedDegreeInMulNatRange H x +
          D.restrictedDegreeInMulNatRange H y by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul D.degree x.1 y.1)]
    exact map_add _ _ _
  continuous_toFun := by
    apply (continuous_ofAdd.comp
      (map_continuous
        (zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)))).comp
    exact Continuous.subtype_mk
      (continuous_toAdd.comp
        (D.degree.continuous_toFun.comp continuous_subtype_val))
      (fun k => (D.restrictedDegreeInMulNatRange H k).2)

theorem residueDegree_nsmul_normalizedDegree (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    D.residueDegree H.toSubgroup • (D.normalizedDegree H k).toAdd =
      (D.degree k.1).toAdd := by
  exact zpMulNat_zpDivide P (D.residueDegree H.toSubgroup)
    (D.residueDegree_open_ne_zero H)
    (D.restrictedDegreeInMulNatRange H k)

/-- The normalized degree onto the selected p-adic product. -/
theorem normalizedDegree_surjective (H : OpenSubgroup G) :
    Function.Surjective (D.normalizedDegree H) := by
  intro z
  have hzImageAdd : D.residueDegree H.toSubgroup • z.toAdd ∈
      D.subgroupImageAdd H := by
    rw [D.subgroupImageAdd_eq_mulNat_range H]
    exact ⟨z.toAdd, rfl⟩
  have hzImage : Multiplicative.ofAdd
      (D.residueDegree H.toSubgroup • z.toAdd) ∈
      D.subgroupImage H.toSubgroup := hzImageAdd
  obtain ⟨k, hk⟩ := hzImage
  obtain ⟨hkH, hkD⟩ := hk
  refine ⟨⟨k, hkH⟩, ?_⟩
  apply Multiplicative.ext
  apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
  change D.residueDegree H.toSubgroup •
    (D.normalizedDegree H ⟨k, hkH⟩).toAdd =
      D.residueDegree H.toSubgroup • z.toAdd
  rw [D.residueDegree_nsmul_normalizedDegree H]
  exact congrArg Multiplicative.toAdd hkD

/-- Kernel of normalized degree equals the inertia inside the open subgroup. -/
theorem normalizedDegree_ker (H : OpenSubgroup G) :
    (D.normalizedDegree H).toMonoidHom.ker =
      (D.inertia).subgroupOf H.toSubgroup := by
  ext k
  constructor
  · intro hk
    change D.degree k.1 = 1
    apply Multiplicative.ext
    rw [← D.residueDegree_nsmul_normalizedDegree H k]
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd = 0
    rw [show D.normalizedDegree H k = 1 from hk]
    simp
  · intro hk
    apply Multiplicative.ext
    apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd =
        D.residueDegree H.toSubgroup • (1 : Multiplicative (ZP P)).toAdd
    rw [D.residueDegree_nsmul_normalizedDegree H]
    simpa using congrArg Multiplicative.toAdd hk

end DegreeData

end

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace NT0314ActualUseProvedZHatSubgroupClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
open Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable def modelEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

theorem zhatModel_addSubgroup_eq_nsmul_range
    (J : AddSubgroup ZHatModel) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZHatModel) J.index).range := by
  let K : AddSubgroup (ZP Set.univ) := J.map modelEquiv.toAddMonoidHom
  have hindex : K.index = J.index := J.index_map_equiv modelEquiv
  have hK : K = (nsmulAddMonoidHom (α := ZP Set.univ) K.index).range :=
    zp_addSubgroup_eq_nsmul_range Set.univ K (hindex ▸ hJ)
  apply AddSubgroup.ext
  intro z
  have hz : z ∈ J ↔ modelEquiv z ∈ K := by
    simp [K]
  rw [hz, hK, hindex]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv.symm w, ?_⟩
    simpa only [map_nsmul, AddEquiv.symm_apply_apply] using
      congrArg modelEquiv.symm hw
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv w, ?_⟩
    simpa only [map_nsmul] using congrArg modelEquiv hw

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The actual stabilizer degree lies in the image of multiplication by its
absolute residue degree. -/
theorem normalized_stabilizer_degree_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G) := by
  have hclass := zhatModel_addSubgroup_eq_nsmul_range (dImg G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  have hmem : d (σ : G) ∈ dImg G d x := by
    apply AddSubgroup.subset_closure
    exact ⟨σ.1, σ.2, rfl⟩
  rw [hclass] at hmem
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

end NT0314ActualUseProvedZHatSubgroupClassification

end NT0314DegreeImageProof
end NT0308InlineClosure
set_option autoImplicit true


open NT0308InlineClosure
set_option autoImplicit true


/- NT-0308 scratch: started 2026-10-13 13:46:57 UTC.
   Scope: restricted transfer and norm image for finite normal inclusions.
   Token metadata: unavailable. -/

namespace NT0308ActualCyclicTransferImageEquality

open scoped BigOperators

variable {K B : Type*} [Group K] [CommGroup B]

/-- Transfer of an element of a normal subgroup is the product of its
conjugates, taken in the abelian target. -/
theorem transfer_normal_apply (H : Subgroup K) [H.Normal] [H.FiniteIndex]
    (φ : H →* B) (v : H) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ (v : K) =
      ∏ q : K ⧸ H,
        φ ⟨q.out⁻¹ * (v : K) * q.out, by
          exact (inferInstance : H.Normal).conj_mem' _ v.property _⟩ := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := ⟨Set.range (fun q : K ⧸ H => q.out),
    Subgroup.isComplement_range_left (fun q => Quotient.out_eq' q)⟩
  rw [MonoidHom.transfer_def φ T]
  unfold Subgroup.leftTransversals.diff
  apply Finset.prod_congr rfl
  intro q _
  have hfix : (v : K)⁻¹ • q = q := by
    induction q using Quotient.inductionOn' with
    | _ g =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
      apply QuotientGroup.eq.mpr
      simpa using (inferInstance : H.Normal).conj_mem' _ v.property _
  have hrep (r : K ⧸ H) : ((T.2.leftQuotientEquiv r : K)) = r.out :=
    Subgroup.IsComplement.leftQuotientEquiv_apply (fun q => Quotient.out_eq' q) r
  have hvalue :
      ((T.2.leftQuotientEquiv q : K)⁻¹ *
        (((v : K) • T).2.leftQuotientEquiv q : K)) =
      q.out⁻¹ * (v : K) * q.out := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul (v : K) T q]
    rw [smul_eq_mul]
    rw [← mul_assoc]
    change ((T.2.leftQuotientEquiv q : K)⁻¹ *
      (v : K) * (T.2.leftQuotientEquiv ((v : K)⁻¹ • q) : K)) = _
    rw [hfix, hrep]
  congr 1
  apply Subtype.ext
  exact hvalue

/-- Reindex a coset product by inversion. The group structure is available
because the subgroup is normal. -/
theorem prod_quotient_inv (H : Subgroup K) [H.Normal] [H.FiniteIndex]
    (F : (K ⧸ H) → B) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    (∏ q : K ⧸ H, F q⁻¹) = ∏ q : K ⧸ H, F q := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  exact Fintype.prod_equiv (Equiv.inv (K ⧸ H)) _ _ (fun _ => rfl)

/-- The benchmark's cyclicity witness makes the normal quotient cyclic. -/
theorem isCyclic_quotient_of_witness
    (H : Subgroup K) [H.Normal]
    (x : K) (hx : ∀ y : K, ∃ m : ℤ, y⁻¹ * x ^ m ∈ H) :
    IsCyclic (K ⧸ H) := by
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨QuotientGroup.mk x, ?_⟩
  apply Subgroup.ext
  intro q
  constructor
  · intro _; trivial
  · intro _
    induction q using Quotient.inductionOn' with
    | _ y =>
      obtain ⟨m, hm⟩ := hx y
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨m, ?_⟩
      rw [← QuotientGroup.mk_zpow]
      apply QuotientGroup.eq.mpr
      simpa only [mul_inv_rev, inv_inv] using H.inv_mem hm

/-- The topological commutator closure is contained in an open normal
subgroup with cyclic quotient. -/
theorem closure_commutator_le_of_cyclic_witness
    [TopologicalSpace K] [IsTopologicalGroup K]
    (H : Subgroup K) [H.Normal] (hH : IsOpen (H : Set K))
    (x : K) (hx : ∀ y : K, ∃ m : ℤ, y⁻¹ * x ^ m ∈ H) :
    (commutator K).topologicalClosure ≤ H := by
  letI : IsCyclic (K ⧸ H) := isCyclic_quotient_of_witness H x hx
  apply Subgroup.topologicalClosure_minimal
  · exact (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp
      IsCyclic.commutative
  · exact H.isClosed_of_isOpen hH

/-- An open subgroup of a compact open subgroup has finite index. -/
theorem subgroupOf_finiteIndex_of_open
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (U V : Subgroup K) (hU : IsOpen (U : Set K))
    (hV : IsOpen (V : Set K)) :
    (V.subgroupOf U).FiniteIndex := by
  letI : CompactSpace ↥U :=
    isCompact_iff_compactSpace.mp ((U.isClosed_of_isOpen hU).isCompact)
  have hVU : IsOpen (V.subgroupOf U : Set ↥U) := by
    convert hV.preimage continuous_subtype_val using 1
  letI : Finite (↥U ⧸ V.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen _ hVU
  exact Subgroup.finiteIndex_of_finite_quotient

end NT0308ActualCyclicTransferImageEquality

/- @problem
id:          NT-0308
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex6.lean
status:      in-review
targets:     statement_i, statement_ii, statement_iii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/318
upstream:
reviewed_by:
defects:
-/

namespace Neukirch_ANT_IV_6_Ex6



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex6

instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ` as `∏_p ℤ_p` (see `IV_6_ex1.ZHatModel`). -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `A_K = A^{G_K}` (see `IV_6_ex1.fixedSub`). -/
def fixedSub (U : Subgroup G) : Subgroup A where
  carrier := {a : A | ∀ σ ∈ U, σ • a = a}
  one_mem' := fun σ _ => smul_one σ
  mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
  inv_mem' := fun {a} ha σ hσ => by rw [smul_inv', ha σ hσ]

/-- The norm `N_{L|K}` (see `IV_6_ex1.transNorm`). -/
noncomputable def transNorm (U V : Subgroup G) (a : A) : A :=
  ∏ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : ↥U) : G) • a

/-- The norm group `N_{L|K}A_L` (see `IV_6_ex1.normGroup`). -/
noncomputable def normGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure (transNorm G A U V '' (fixedSub G A V : Set A))

private theorem transNorm_eq_normValue (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] (a : fixedSub G A V) :
    transNorm G A U V a =
      LeanNTBench.ClassField.normValue G A U V hVU
        ⟨a.val, fun h => a.property h.val h.property⟩ := by
  letI := Fintype.ofFinite (↥U ⧸ V.subgroupOf U)
  unfold transNorm LeanNTBench.ClassField.normValue
  rw [finprod_eq_prod_of_fintype]
  apply Finset.prod_congr rfl
  intro q _
  change ((q.out : ↥U) : G) • a.val =
    LeanNTBench.ClassField.cosetAction G A U V hVU
      ⟨a.val, fun h => a.property h.val h.property⟩ q
  calc
    ((q.out : ↥U) : G) • a.val =
        LeanNTBench.ClassField.cosetAction G A U V hVU
          ⟨a.val, fun h => a.property h.val h.property⟩
          (QuotientGroup.mk q.out) := by
            rw [LeanNTBench.ClassField.cosetAction_mk]
    _ = LeanNTBench.ClassField.cosetAction G A U V hVU
          ⟨a.val, fun h => a.property h.val h.property⟩ q := by
            exact congrArg _ (Quotient.out_eq' q)

private theorem transNorm_mem_fixed (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] (a : A) (ha : a ∈ fixedSub G A V) :
    transNorm G A U V a ∈ fixedSub G A U := by
  intro σ hσ
  let av : fixedSub G A V := ⟨a, ha⟩
  rw [transNorm_eq_normValue G A U V hVU av]
  exact LeanNTBench.ClassField.normValue_fixed G A U V hVU
    ⟨av.val, fun h => av.property h.val h.property⟩ ⟨σ, hσ⟩

private theorem normGroup_le_fixed (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] :
    normGroup G A U V ≤ fixedSub G A U := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨a, ha, rfl⟩
  exact transNorm_mem_fixed G A U V hVU a ha

/-- The raw norm is a homomorphism on the fixed subgroup. -/
private noncomputable def fixedNormHom (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] :
    ↥(fixedSub G A V) →* ↥(fixedSub G A U) where
  toFun a := ⟨transNorm G A U V a, transNorm_mem_fixed G A U V hVU a a.property⟩
  map_one' := by
    apply Subtype.ext
    letI := Fintype.ofFinite (↥U ⧸ V.subgroupOf U)
    simp [transNorm, finprod_eq_prod_of_fintype]
  map_mul' a b := by
    apply Subtype.ext
    letI := Fintype.ofFinite (↥U ⧸ V.subgroupOf U)
    simp only [Subgroup.coe_mul, Subtype.coe_mk]
    unfold transNorm
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    exact (smul_mul' _ _ _)

/-- The closure in the benchmark's norm group is precisely the image of the
finite relative norm homomorphism. -/
private theorem normGroup_eq_range (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] :
    (normGroup G A U V).subgroupOf (fixedSub G A U) =
      (fixedNormHom G A U V hVU).range := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have hcl : normGroup G A U V ≤
        Subgroup.map (Subgroup.subtype (fixedSub G A U))
          (fixedNormHom G A U V hVU).range := by
      apply (Subgroup.closure_le _).mpr
      rintro y ⟨a, ha, rfl⟩
      exact ⟨⟨transNorm G A U V a,
        transNorm_mem_fixed G A U V hVU a ha⟩,
        ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    rcases hcl hx with ⟨y, ⟨a, ha⟩, hy⟩
    exact ⟨a, by apply Subtype.ext; simpa only [ha] using hy⟩
  · rintro ⟨a, ha⟩
    change (x : A) ∈ normGroup G A U V
    rw [← ha]
    exact Subgroup.subset_closure ⟨a.val, a.property, rfl⟩

private theorem mem_normGroup_iff_exists_norm (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] (x : A) :
    x ∈ normGroup G A U V ↔
      ∃ a ∈ fixedSub G A V, transNorm G A U V a = x := by
  constructor
  · intro hx
    have hxf : x ∈ fixedSub G A U := normGroup_le_fixed G A U V hVU hx
    have hr : (⟨x, hxf⟩ : fixedSub G A U) ∈
        (fixedNormHom G A U V hVU).range := by
      rw [← normGroup_eq_range G A U V hVU]
      exact hx
    rcases hr with ⟨a, ha⟩
    exact ⟨a.val, a.property, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact Subgroup.subset_closure ⟨a, ha, rfl⟩


private theorem transNorm_fixed_pow (U V : Subgroup G) (hVU : V ≤ U)
    [Finite (↥U ⧸ V.subgroupOf U)] (a : A)
    (ha : a ∈ fixedSub G A U) :
    transNorm G A U V a = a ^ (V.subgroupOf U).index := by
  letI := Fintype.ofFinite (↥U ⧸ V.subgroupOf U)
  unfold transNorm
  rw [finprod_eq_prod_of_fintype]
  have hc (q : ↥U ⧸ V.subgroupOf U) : ((q.out : ↥U) : G) • a = a :=
    ha q.out.val q.out.property
  simp_rw [hc]
  rw [Finset.prod_const]
  congr 1
  simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- The augmentation subgroup `I_{G(L|K)}A_L` (see `IV_6_ex1.augGroup`). -/
def augGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure {x : A | ∃ σ ∈ U, ∃ a ∈ fixedSub G A V, x = (σ • a) * a⁻¹}

/-- `f_K = (d(G) : d(G_K))` (see `IV_6_ex1.dIndex`). -/
noncomputable def dIndex (d : G → ZHatModel) (U : Subgroup G) : ℕ :=
  (AddSubgroup.closure (d '' (U : Set G))).index

/-- Henselian valuation with respect to `d` (see `IV_6_ex1.IsHenselian`). -/
noncomputable def IsHenselian (d : G → ZHatModel) (v : A → ZHatModel) : Prop :=
  (∀ m : ℤ, ∃ a ∈ fixedSub G A (⊤ : Subgroup G), v a = (m : ZHatModel)) ∧
  (∀ n : ℕ, 0 < n →
    (∀ a ∈ fixedSub G A (⊤ : Subgroup G), ∃ (m : ℤ) (b : A),
        b ∈ fixedSub G A (⊤ : Subgroup G) ∧ v a = (m : ZHatModel) + n • v b) ∧
    (∀ (m : ℤ) (b : A), b ∈ fixedSub G A (⊤ : Subgroup G) →
        (m : ZHatModel) = n • v b → (n : ℤ) ∣ m)) ∧
  (∀ U : Subgroup G, IsOpen (U : Set G) →
    v '' (transNorm G A ⊤ U '' (fixedSub G A U : Set A)) =
      (fun z : ZHatModel => dIndex G d U • z) '' (v '' (fixedSub G A (⊤ : Subgroup G) : Set A)))

/-- The class field axiom (see `IV_6_ex1.ClassFieldAxiom`).  Its two clauses,
for cyclic finite `L|K`, are exactly `#H⁰(G(L|K), A_L) = [L:K]` (as an index)
and `#H⁻¹(G(L|K), A_L) = 1` (norm-one elements = augmentation subgroup). -/
noncomputable def ClassFieldAxiom : Prop :=
  ∀ U V : Subgroup G, IsOpen (U : Set G) → IsOpen (V : Set G) → V ≤ U →
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) →
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index = (V.subgroupOf U).index ∧
    (∀ a ∈ fixedSub G A V, (transNorm G A U V a = 1 ↔ a ∈ augGroup G A U V))

/-- The transfer into the topological abelianization (see `IV_6_ex5.VerHom`). -/
noncomputable def VerHom (U V : Subgroup G) (h : V ≤ U) [(V.subgroupOf U).FiniteIndex] :
    ↥U →* TopologicalAbelianization ↥V :=
  MonoidHom.transfer ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
    (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- Conjugation-invariance of a class in `G_L^{ab}` (see `IV_6_ex5.ConjFixed`). -/
def ConjFixed (V : Subgroup G) (σ : G) (y : TopologicalAbelianization ↥V) : Prop :=
  ∀ τ : ↥V, (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = y →
    ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) = y

/-- The scd-2 hypothesis of the exercise: for every finite Galois `L|K`
(closed `V ≤ U` of finite index, `V` normal in `U`, `K` an arbitrary field),
`Ver : G_K^{ab} → (G_L^{ab})^{G(L|K)}` is
an isomorphism — encoded on representatives: the kernel of
`VerHom : G_K → G_L^{ab}` is exactly `cl[G_K, G_K]` (injectivity on
`G_K^{ab}`), every value is `G(L|K)`-invariant, and every invariant class is
a value (surjectivity onto the invariants). -/
noncomputable def VerIso : Prop :=
  ∀ (U V : Subgroup G) (_ : IsClosed (U : Set G)) (_ : IsClosed (V : Set G))
    (hVU : V ≤ U) (_ : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    [(V.subgroupOf U).FiniteIndex],
    (∀ x : ↥U, VerHom G U V hVU x = 1 ↔ x ∈ (commutator ↥U).topologicalClosure) ∧
    (∀ x : ↥U, ∀ σ ∈ U, ConjFixed G V σ (VerHom G U V hVU x)) ∧
    (∀ y : TopologicalAbelianization ↥V,
      (∀ σ ∈ U, ConjFixed G V σ y) → ∃ x : ↥U, VerHom G U V hVU x = y)

/-- The identification `A_K = G_K^{ab}` of the tautological theory: a family
of isomorphisms `ι U : G_U^{ab} ≃ A^U` (for `U` open), compatible with the
transfer (for `V ≤ U`, `ι V ∘ Ver_{U,V} = (inclusion A^U ⊆ A^V) ∘ ι U` — this
is how `A = varinjlim G_K^{ab}` is glued) and with conjugation (the `G`-action
on `A` corresponds to conjugation `G_U^{ab} → G_{σUσ⁻¹}^{ab}`).  This is the
hypotheses-gated encoding of "`put A_K = G_K^{ab}` and form the direct limit
`A = varinjlim A_K` via the transfer; then `A_K` is identified with `A^{G_K}`". -/
noncomputable def TautologicalModule
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U))) : Prop :=
  (∀ (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex],
    ∀ x : ↥U,
      ((ι V hV (VerHom G U V hVU x) : ↥(fixedSub G A V)) : A) =
        ((ι U hU (QuotientGroup.mk x) : ↥(fixedSub G A U)) : A)) ∧
  (∀ (U W : Subgroup G) (hU : IsOpen (U : Set G)) (hW : IsOpen (W : Set G)) (σ : G),
    (∀ g : G, g ∈ W ↔ σ⁻¹ * g * σ ∈ U) →
    ∀ (τ : ↥U) (h : σ * ↑τ * σ⁻¹ ∈ W),
      σ • ((ι U hU (QuotientGroup.mk τ) : ↥(fixedSub G A U)) : A) =
        ((ι W hW (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥W)) : ↥(fixedSub G A W)) : A))


private theorem inv_out_smul_eq (U V : Subgroup G) (hVU : V ≤ U)
    [Hnormal : (V.subgroupOf U).Normal]
    (a : A) (ha : a ∈ fixedSub G A V) (q : ↥U ⧸ V.subgroupOf U) :
    (((q⁻¹).out : ↥U) : G)⁻¹ • a = ((q.out : ↥U) : G) • a := by
  let x : ↥U := q.out
  let y : ↥U := (q⁻¹).out⁻¹
  have heq : (QuotientGroup.mk y : ↥U ⧸ V.subgroupOf U) = QuotientGroup.mk x := by
    simp [y, x, Quotient.out_eq']
  have hm : x⁻¹ * y ∈ V.subgroupOf U := QuotientGroup.eq.mp heq.symm
  have hfix : (((x⁻¹ * y : ↥U) : G)) • a = a := ha _ hm
  have hxy : y = x * (x⁻¹ * y) := by simp
  change ((y : G)) • a = (x : G) • a
  rw [hxy, Subgroup.coe_mul, mul_smul, hfix]

private theorem transNorm_inv_out (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] [(V.subgroupOf U).FiniteIndex]
    (a : A) (ha : a ∈ fixedSub G A V) :
    letI : Fintype (↥U ⧸ V.subgroupOf U) := (V.subgroupOf U).fintypeQuotientOfFiniteIndex
    (∏ q : ↥U ⧸ V.subgroupOf U, (((q.out : ↥U) : G)⁻¹ • a)) =
      transNorm G A U V a := by
  classical
  letI : Fintype (↥U ⧸ V.subgroupOf U) := (V.subgroupOf U).fintypeQuotientOfFiniteIndex
  rw [← NT0308ActualCyclicTransferImageEquality.prod_quotient_inv
    (V.subgroupOf U) (fun q => (((q.out : ↥U) : G)⁻¹ • a))]
  simp_rw [inv_out_smul_eq G A U V hVU a ha]
  unfold transNorm
  rw [finprod_eq_prod_of_fintype]

/-- Transfer gluing and conjugation force the actual field norm of a
represented abelianization element to be its inclusion into the upper group. -/
theorem transNorm_tautological_representative
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal] [(V.subgroupOf U).FiniteIndex]
    (v : ↥V) :
    transNorm G A U V (ι V hV (QuotientGroup.mk v)) =
      (ι U hU (QuotientGroup.mk (⟨v.val, hVU v.property⟩ : ↥U)) : A) := by
  classical
  let H := V.subgroupOf U
  let φ : H →* TopologicalAbelianization ↥V :=
    (QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let vH : H := ⟨⟨v.val, hVU v.property⟩, v.property⟩
  letI : Fintype (↥U ⧸ H) := H.fintypeQuotientOfFiniteIndex
  have htr := NT0308ActualCyclicTransferImageEquality.transfer_normal_apply H φ vH
  have hglue := hι.1 U V hU hV hVU (⟨v.val, hVU v.property⟩ : ↥U)
  have hconj (q : ↥U ⧸ H) :
      ((ι V hV (φ ⟨q.out⁻¹ * (vH : ↥U) * q.out,
          (inferInstance : H.Normal).conj_mem' _ vH.property _⟩)) : A) =
      (((q.out : ↥U) : G)⁻¹ • ((ι V hV (QuotientGroup.mk v)) : A)) := by
    symm
    have hstable : ∀ g : G, g ∈ V ↔
        ((q.out : ↥U) : G)⁻¹⁻¹ * g * ((q.out : ↥U) : G)⁻¹ ∈ V := by
      intro g
      have hh : ∀ x : ↥U, ∀ z ∈ V, (x : G) * z * (x : G)⁻¹ ∈ V := by
        intro x z hz
        have hvz : (⟨z, hVU hz⟩ : ↥U) ∈ H := hz
        exact (inferInstance : H.Normal).conj_mem _ hvz x
      constructor
      · intro hg
        simpa using hh q.out g hg
      · intro hg
        have h := hh q.out⁻¹ (↑q.out * g * (↑q.out)⁻¹) (by simpa using hg)
        simpa [mul_assoc] using h
    have hvconj : ((q.out : ↥U) : G)⁻¹ * (v : G) *
        ((q.out : ↥U) : G)⁻¹⁻¹ ∈ V := by
      simpa using ((inferInstance : H.Normal).conj_mem' _ vH.property q.out)
    have hc := hι.2 V V hV hV ((q.out : ↥U) : G)⁻¹ hstable v hvconj
    simpa only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Subgroup.subgroupOfEquivOfLe, QuotientGroup.mk'_apply,
      Subgroup.coe_mul, Subgroup.coe_inv, vH, inv_inv] using hc
  calc
    transNorm G A U V (ι V hV (QuotientGroup.mk v)) =
        ∏ q : ↥U ⧸ H,
          (((q.out : ↥U) : G)⁻¹ • ((ι V hV (QuotientGroup.mk v)) : A)) := by
          symm
          exact transNorm_inv_out G A U V hVU _ (ι V hV (QuotientGroup.mk v)).property
    _ = ((ι V hV (∏ q : ↥U ⧸ H,
          φ ⟨q.out⁻¹ * (vH : ↥U) * q.out,
            (inferInstance : H.Normal).conj_mem' _ vH.property _⟩)) : A) := by
          rw [map_prod]
          push_cast
          apply Finset.prod_congr rfl
          intro q _
          exact (hconj q).symm
    _ = ((ι V hV (VerHom G U V hVU (⟨v.val, hVU v.property⟩ : ↥U))) : A) := by
          rw [← htr]
          rfl
    _ = (ι U hU (QuotientGroup.mk (⟨v.val, hVU v.property⟩ : ↥U)) : A) := hglue

/-- The actual norm subgroup is the image of the subgroup V in U's
abelianization, transported through the tautological identification. -/
theorem mem_normGroup_tautological_iff
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal] [(V.subgroupOf U).FiniteIndex]
    (x : A) :
    x ∈ normGroup G A U V ↔ ∃ v : ↥V,
      (ι U hU (QuotientGroup.mk (⟨v.val, hVU v.property⟩ : ↥U)) : A) = x := by
  rw [mem_normGroup_iff_exists_norm G A U V hVU]
  constructor
  · rintro ⟨a, ha, han⟩
    obtain ⟨v, hv⟩ := Quotient.exists_rep ((ι V hV).symm ⟨a, ha⟩)
    have hva : (ι V hV (QuotientGroup.mk v) : A) = a := by
      change (((ι V hV) (Quotient.mk _ v) : fixedSub G A V) : A) = a
      rw [hv, MulEquiv.apply_symm_apply]
    refine ⟨v, ?_⟩
    rw [← transNorm_tautological_representative G A ι hι U V hU hV hVU v, hva]
    exact han
  · rintro ⟨v, hv⟩
    refine ⟨ι V hV (QuotientGroup.mk v), (ι V hV (QuotientGroup.mk v)).property, ?_⟩
    rw [transNorm_tautological_representative G A ι hι U V hU hV hVU v]
    exact hv

/-- The quotient reciprocity map for the actual tautological module is
induced by the identity on representatives. -/
theorem tautological_quotient_identity
    [CompactSpace G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (hcyc : ∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) :
    ∃ e : (↥(fixedSub G A U) ⧸ (normGroup G A U V).subgroupOf (fixedSub G A U)) ≃*
        (↥U ⧸ V.subgroupOf U),
      ∀ σ : ↥U,
        e (QuotientGroup.mk (ι U hU (QuotientGroup.mk σ))) = QuotientGroup.mk σ := by
  classical
  let H := V.subgroupOf U
  letI : H.FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open U V hU hV
  have hHopen : IsOpen (H : Set ↥U) := by
    change IsOpen ((Subtype.val : ↥U → G) ⁻¹' (V : Set G))
    exact hV.preimage continuous_subtype_val
  obtain ⟨g, hgU, hg⟩ := hcyc
  have hD : (commutator ↥U).topologicalClosure ≤ H :=
    NT0308ActualCyclicTransferImageEquality.closure_commutator_le_of_cyclic_witness
      H hHopen ⟨g, hgU⟩ (by intro t; exact hg t.val t.property)
  let ψ : TopologicalAbelianization ↥U →* (↥U ⧸ H) :=
    QuotientGroup.lift ((commutator ↥U).topologicalClosure)
      (QuotientGroup.mk' H) (by simpa only [QuotientGroup.ker_mk'] using hD)
  let f : ↥(fixedSub G A U) →* (↥U ⧸ H) :=
    ψ.comp (ι U hU).symm.toMonoidHom
  have hf (t : ↥U) : f (ι U hU (QuotientGroup.mk t)) = QuotientGroup.mk t := by
    simp [f, ψ]
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    exact ⟨ι U hU (QuotientGroup.mk t), hf t⟩
  have hker : (normGroup G A U V).subgroupOf (fixedSub G A U) = f.ker := by
    apply Subgroup.ext
    intro a
    change (a : A) ∈ normGroup G A U V ↔ f a = 1
    rw [mem_normGroup_tautological_iff G A ι hι U V hU hV hVU]
    obtain ⟨t, ht⟩ := Quotient.exists_rep ((ι U hU).symm a)
    have hta : ι U hU (QuotientGroup.mk t) = a := by
      change ι U hU (Quotient.mk _ t) = a
      rw [ht, MulEquiv.apply_symm_apply]
    constructor
    · rintro ⟨v, hv⟩
      have hva : ι U hU (QuotientGroup.mk (⟨v.val, hVU v.property⟩ : ↥U)) = a :=
        Subtype.ext hv
      rw [← hva, hf, QuotientGroup.eq_one_iff]
      exact v.property
    · intro ha
      rw [← hta, hf, QuotientGroup.eq_one_iff] at ha
      refine ⟨⟨t.val, ha⟩, ?_⟩
      exact congrArg Subtype.val hta
  let e := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)
  refine ⟨e, ?_⟩
  intro t
  change f (ι U hU (QuotientGroup.mk t)) = QuotientGroup.mk t
  exact hf t

theorem tautological_norm_index
    [CompactSpace G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (hcyc : ∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) :
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index =
      (V.subgroupOf U).index := by
  obtain ⟨e, he⟩ := tautological_quotient_identity G A ι hι U V hU hV hVU hcyc
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_congr e.toEquiv

end IV_6_ex6
end Sec6A
end Neukirch_ANT_IV_6_Ex6


/- Inlined proof component NT0308Augmentation; original attribution retained. -/

open scoped commutatorElement

namespace NT0308Augmentation

theorem cyclic_commutator_le {U : Type*} [Group U]
    (H N : Subgroup U) [N.Normal]
    (hHN : ⁅(⊤ : Subgroup U), H⁆ ≤ N)
    (g : U) (hg : ∀ x : U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ H) :
    commutator U ≤ N := by
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  let f : U →* U ⧸ N := QuotientGroup.mk' N
  have hcentral (v : U) (hv : v ∈ H) (x : U) :
      Commute (f v) (f x) := by
    apply (commutatorElement_eq_one_iff_commute).mp
    rw [← map_commutatorElement]
    change QuotientGroup.mk' N ⁅v, x⁆ = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← commutatorElement_inv]
    exact N.inv_mem (hHN (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hv))
  have hmul (a b : U ⧸ N) : a * b = b * a := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
    obtain ⟨m, hm⟩ := hg x
    obtain ⟨n, hn⟩ := hg y
    let vx := x⁻¹ * g ^ m
    let vy := y⁻¹ * g ^ n
    have hx : x = g ^ m * vx⁻¹ := by dsimp [vx]; group
    have hy : y = g ^ n * vy⁻¹ := by dsimp [vy]; group
    have hcx := hcentral vx hm g
    have hcy := hcentral vy hn g
    have hcxy := hcentral vx hm vy
    rw [hx, hy]
    simp only [map_mul, map_inv, map_zpow]
    have h1 : Commute ((f vx)⁻¹) ((f g) ^ n) := (hcx.zpow_right n).inv_left
    have h2 : Commute ((f vy)⁻¹) ((f g) ^ m) := (hcy.zpow_right m).inv_left
    have h3 : Commute ((f vx)⁻¹) ((f vy)⁻¹) := hcxy.inv_inv
    calc
      (f g) ^ m * (f vx)⁻¹ * ((f g) ^ n * (f vy)⁻¹) =
          ((f g) ^ m * (f g) ^ n) * ((f vx)⁻¹ * (f vy)⁻¹) := by
            calc
              _ = (f g) ^ m * ((f vx)⁻¹ * (f g) ^ n) * (f vy)⁻¹ := by group
              _ = _ := by rw [h1.eq]; group
      _ = ((f g) ^ n * (f g) ^ m) * ((f vy)⁻¹ * (f vx)⁻¹) := by
        rw [(Commute.zpow_zpow_self (f g) m n).eq, h3.eq]
      _ = (f g) ^ n * (f vy)⁻¹ * ((f g) ^ m * (f vx)⁻¹) := by
        calc
          _ = (f g) ^ n * ((f vy)⁻¹ * (f g) ^ m) * (f vx)⁻¹ := by rw [h2.eq]; group
          _ = _ := by group
  exact ⟨hmul⟩

theorem cyclic_closed_commutator_eq {U : Type*} [Group U]
    [TopologicalSpace U] [IsTopologicalGroup U]
    (H : Subgroup U) [H.Normal]
    (g : U) (hg : ∀ x : U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ H) :
    (commutator U).topologicalClosure =
      (⁅(⊤ : Subgroup U), H⁆).topologicalClosure := by
  letI : (⁅(⊤ : Subgroup U), H⁆).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure _
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
      _ (cyclic_commutator_le H _ (Subgroup.le_topologicalClosure _) g hg)
    exact Subgroup.isClosed_topologicalClosure _
  · apply Subgroup.topologicalClosure_mono
    rw [commutator_def]
    exact Subgroup.commutator_mono le_rfl le_top

end NT0308Augmentation



/- Inlined proof component NT0308AugmentationBridge; original attribution retained. -/

namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

theorem tautological_norm_one_iff_closed_commutator
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    [(V.subgroupOf U).FiniteIndex]
    (v : ↥V) :
    transNorm G A U V (ι V hV (QuotientGroup.mk v)) = 1 ↔
      (⟨v.val, hVU v.property⟩ : ↥U) ∈ (commutator ↥U).topologicalClosure := by
  rw [transNorm_tautological_representative G A ι hι U V hU hV hVU v]
  rw [← Subgroup.coe_one, Subtype.coe_inj]
  rw [← map_one (ι U hU), (ι U hU).injective.eq_iff]
  exact QuotientGroup.eq_one_iff (N := (commutator ↥U).topologicalClosure)
    (⟨v.val, hVU v.property⟩ : ↥U)

theorem tautological_augmentation_generator
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (s : ↥U) (v : ↥V) :
    ∃ w : ↥V, w.val = s.val * v.val * s.val⁻¹ * v.val⁻¹ ∧
      (s.val • ((ι V hV (QuotientGroup.mk v) : ↥(fixedSub G A V)) : A)) *
        ((ι V hV (QuotientGroup.mk v) : ↥(fixedSub G A V)) : A)⁻¹ =
      ((ι V hV (QuotientGroup.mk w) : ↥(fixedSub G A V)) : A) := by
  have hstable : ∀ g : G, g ∈ V ↔ s.val⁻¹ * g * s.val ∈ V := by
    intro g
    have hh : ∀ x : ↥U, ∀ z ∈ V, x.val * z * x.val⁻¹ ∈ V := by
      intro x z hz
      have hz' : (⟨z, hVU hz⟩ : ↥U) ∈ V.subgroupOf U := hz
      have hc := (inferInstance : (V.subgroupOf U).Normal).conj_mem
        (⟨z, hVU hz⟩ : ↥U) hz' x
      simpa using hc
    constructor
    · intro hg
      simpa using hh s⁻¹ g hg
    · intro hg
      have h := hh s (s.val⁻¹ * g * s.val) hg
      simpa [mul_assoc] using h
  have hconj : s.val * v.val * s.val⁻¹ ∈ V := by
    have hv : (⟨v.val, hVU v.property⟩ : ↥U) ∈ V.subgroupOf U := v.property
    have hc := (inferInstance : (V.subgroupOf U).Normal).conj_mem
      (⟨v.val, hVU v.property⟩ : ↥U) hv s
    simpa using hc
  have hsmul := hι.2 V V hV hV s.val hstable v hconj
  let w : ↥V := ⟨s.val * v.val * s.val⁻¹ * v.val⁻¹,
    V.mul_mem hconj (V.inv_mem v.property)⟩
  refine ⟨w, rfl, ?_⟩
  rw [hsmul]
  change (((ι V hV (QuotientGroup.mk (⟨s.val * v.val * s.val⁻¹, hconj⟩ : ↥V))) *
      (ι V hV (QuotientGroup.mk v))⁻¹ : ↥(fixedSub G A V)) : A) =
      ((ι V hV (QuotientGroup.mk w) : ↥(fixedSub G A V)) : A)
  congr 1
  rw [← map_inv (ι V hV), ← map_mul (ι V hV)]
  congr 1

noncomputable def fixedCoboundaryHom
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (s : ↥U) : ↥(fixedSub G A V) →* ↥(fixedSub G A V) where
  toFun a := ⟨s.val • a.val * a.val⁻¹, by
    intro τ hτ
    have hτ' : (⟨τ, hVU hτ⟩ : ↥U) ∈ V.subgroupOf U := hτ
    have hc := (inferInstance : (V.subgroupOf U).Normal).conj_mem
      (⟨τ, hVU hτ⟩ : ↥U) hτ' s⁻¹
    have hconj : s.val⁻¹ * τ * s.val ∈ V := by simpa using hc
    have hsa : τ • (s.val • a.val) = s.val • a.val := by
      calc
        τ • (s.val • a.val) = s.val • ((s.val⁻¹ * τ * s.val) • a.val) := by
          simp [mul_smul]
        _ = s.val • a.val := by rw [a.property _ hconj]
    rw [smul_mul', hsa, smul_inv', a.property τ hτ]
  ⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change s.val • (a.val * b.val) * (a.val * b.val)⁻¹ =
      (s.val • a.val * a.val⁻¹) * (s.val • b.val * b.val⁻¹)
    rw [smul_mul', mul_inv_rev]
    ac_rfl

end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6



/- Inlined proof component NT0308CompactCoboundary; original attribution retained. -/

namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def conjugateInV (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) (v : ↥V) : ↥V :=
  ⟨s.val * v.val * s.val⁻¹, by
    have hv : (⟨v.val, hVU v.property⟩ : ↥U) ∈ V.subgroupOf U := v.property
    have hc := (inferInstance : (V.subgroupOf U).Normal).conj_mem
      (⟨v.val, hVU v.property⟩ : ↥U) hv s
    simpa using hc⟩

theorem continuous_conjugateInV (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) :
    Continuous (conjugateInV G U V hVU s) := by
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

def compactCoboundary (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) (v : ↥V) :
    TopologicalAbelianization ↥V :=
  QuotientGroup.mk' ((commutator ↥V).topologicalClosure)
    (conjugateInV G U V hVU s v * v⁻¹)

theorem continuous_compactCoboundary (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) :
    Continuous (compactCoboundary G U V hVU s) := by
  exact QuotientGroup.continuous_mk.comp
    ((continuous_conjugateInV G U V hVU s).mul continuous_inv)

def compactCoboundaryHom (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) :
    ↥V →* TopologicalAbelianization ↥V where
  toFun := compactCoboundary G U V hVU s
  map_one' := by
    change QuotientGroup.mk' ((commutator ↥V).topologicalClosure)
      (conjugateInV G U V hVU s 1 * (1 : ↥V)⁻¹) = 1
    have hc : conjugateInV G U V hVU s 1 = 1 := by
      apply Subtype.ext
      simp [conjugateInV]
    rw [hc]
    simp
  map_mul' a b := by
    have hconj : conjugateInV G U V hVU s (a * b) =
        conjugateInV G U V hVU s a * conjugateInV G U V hVU s b := by
      apply Subtype.ext
      simp [conjugateInV, mul_assoc]
    simp only [compactCoboundary, hconj, mul_inv_rev, map_mul, map_inv]
    ac_rfl

theorem compactCoboundary_range_subgroup (U V : Subgroup G)
    (hVU : V ≤ U) [(V.subgroupOf U).Normal] (s : ↥U) :
    Set.range (compactCoboundary G U V hVU s) =
      (compactCoboundaryHom G U V hVU s).range := by
  ext x
  simp [compactCoboundaryHom]

theorem isClosed_compactCoboundary_range
    [CompactSpace G] [T2Space G]
    (U V : Subgroup G) (hV : IsOpen (V : Set G)) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) :
    IsClosed (Set.range (compactCoboundary G U V hVU s)) := by
  letI : CompactSpace ↥V :=
    isCompact_iff_compactSpace.mp ((V.isClosed_of_isOpen hV).isCompact)
  letI : T2Space (TopologicalAbelianization ↥V) := by
    change T2Space (↥V ⧸ (commutator ↥V).topologicalClosure)
    letI : ((commutator ↥V).topologicalClosure).Normal :=
      Subgroup.is_normal_topologicalClosure _
    letI : IsClosed ((commutator ↥V).topologicalClosure : Set ↥V) :=
      Subgroup.isClosed_topologicalClosure _
    infer_instance
  exact (isCompact_range (continuous_compactCoboundary G U V hVU s)).isClosed

end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6



/- Inlined proof component NT0308FinalAugmentation; original attribution retained. -/

open scoped commutatorElement

namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

private theorem compactCoboundary_image_mem_augGroup
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (s : ↥U) (v : ↥V) :
    ((ι V hV (compactCoboundary G U V hVU s v) : ↥(fixedSub G A V)) : A) ∈
      augGroup G A U V := by
  obtain ⟨w, hw, heq⟩ :=
    tautological_augmentation_generator G A ι hι U V hU hV hVU s v
  have hc : compactCoboundary G U V hVU s v = QuotientGroup.mk w := by
    unfold compactCoboundary
    change QuotientGroup.mk' _ (conjugateInV G U V hVU s v * v⁻¹) =
      QuotientGroup.mk' _ w
    congr 1
    apply Subtype.ext
    simpa [conjugateInV, mul_assoc] using hw.symm
  rw [hc, ← heq]
  apply Subgroup.subset_closure
  exact ⟨s.val, s.property, _, (ι V hV (QuotientGroup.mk v)).property, rfl⟩

private theorem compactCoboundary_mul (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s t : ↥U) (v : ↥V) :
    compactCoboundary G U V hVU (s * t) v =
      compactCoboundary G U V hVU s (conjugateInV G U V hVU t v) *
        compactCoboundary G U V hVU t v := by
  let q : ↥V →* TopologicalAbelianization ↥V :=
    QuotientGroup.mk' ((commutator ↥V).topologicalClosure)
  have hconj : conjugateInV G U V hVU (s * t) v =
      conjugateInV G U V hVU s (conjugateInV G U V hVU t v) := by
    apply Subtype.ext
    simp [conjugateInV, mul_assoc]
  unfold compactCoboundary
  rw [hconj]
  change q (_ * _) = q (_ * _) * q (_ * _)
  simp only [map_mul, map_inv]
  group

private theorem compactCoboundary_one (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (v : ↥V) :
    compactCoboundary G U V hVU 1 v = 1 := by
  have h : conjugateInV G U V hVU 1 v = v := by
    apply Subtype.ext
    simp [conjugateInV]
  simp [compactCoboundary, h]

private theorem compactCoboundary_inv (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (s : ↥U) (v : ↥V) :
    compactCoboundary G U V hVU s⁻¹ v =
      (compactCoboundary G U V hVU s
        (conjugateInV G U V hVU s⁻¹ v))⁻¹ := by
  have h := compactCoboundary_mul G U V hVU s s⁻¹ v
  have h' : compactCoboundary G U V hVU s
      (conjugateInV G U V hVU s⁻¹ v) *
      compactCoboundary G U V hVU s⁻¹ v = 1 := by
    simpa [compactCoboundary_one G U V hVU] using h.symm
  exact eq_inv_of_mul_eq_one_right h'

private def coboundaryStabilizer (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (R : Subgroup (TopologicalAbelianization ↥V)) :
    Subgroup ↥U where
  carrier := {s | ∀ v : ↥V, compactCoboundary G U V hVU s v ∈ R}
  one_mem' := by
    intro v
    rw [compactCoboundary_one]
    exact R.one_mem
  mul_mem' := by
    intro s t hs ht v
    rw [compactCoboundary_mul]
    exact R.mul_mem (hs _) (ht _)
  inv_mem' := by
    intro s hs v
    rw [compactCoboundary_inv]
    exact R.inv_mem (hs _)

private theorem compactCoboundary_mem_generator_range
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (g : ↥U) (hg : ∀ x : ↥U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ V.subgroupOf U)
    (s : ↥U) (v : ↥V) :
    compactCoboundary G U V hVU s v ∈
      (compactCoboundaryHom G U V hVU g).range := by
  let R := (compactCoboundaryHom G U V hVU g).range
  let K := coboundaryStabilizer G U V hVU R
  have hgK : g ∈ K := by
    intro w
    exact ⟨w, rfl⟩
  have hVK (w : ↥V) : (⟨w.val, hVU w.property⟩ : ↥U) ∈ K := by
    intro v
    have hcomm : compactCoboundary G U V hVU
        (⟨w.val, hVU w.property⟩ : ↥U) v = 1 := by
      change QuotientGroup.mk' ((commutator ↥V).topologicalClosure)
        (conjugateInV G U V hVU (⟨w.val, hVU w.property⟩ : ↥U) v * v⁻¹) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hc : conjugateInV G U V hVU
          (⟨w.val, hVU w.property⟩ : ↥U) v * v⁻¹ = ⁅w, v⁆ := by
        apply Subtype.ext
        simp [conjugateInV, commutatorElement_def]
      rw [hc]
      exact Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top w) (Subgroup.mem_top v))
    rw [hcomm]
    exact R.one_mem
  obtain ⟨m, hm⟩ := hg s
  have haux : (s⁻¹ * g ^ m : ↥U) ∈ K := by
    let w : ↥V := ⟨(s⁻¹ * g ^ m).val, hm⟩
    exact hVK w
  have hsK : s ∈ K := by
    have hgm : g ^ m ∈ K := K.zpow_mem hgK m
    have heq : s = g ^ m * (s⁻¹ * g ^ m)⁻¹ := by group
    rw [heq]
    exact K.mul_mem hgm (K.inv_mem haux)
  exact hsK v

private def coboundaryPreimage (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (g : ↥U) : Subgroup ↥V :=
  ((compactCoboundaryHom G U V hVU g).range).comap
    (QuotientGroup.mk' ((commutator ↥V).topologicalClosure))

private theorem isClosed_coboundaryPreimage_map
    [CompactSpace G] [T2Space G]
    (U V : Subgroup G) (hV : IsOpen (V : Set G)) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal] (g : ↥U) :
    IsClosed (((coboundaryPreimage G U V hVU g).map
      (Subgroup.inclusion hVU)) : Set ↥U) := by
  letI : CompactSpace ↥V :=
    isCompact_iff_compactSpace.mp ((V.isClosed_of_isOpen hV).isCompact)
  have hR : IsClosed ((compactCoboundaryHom G U V hVU g).range :
      Set (TopologicalAbelianization ↥V)) := by
    rw [← compactCoboundary_range_subgroup]
    exact isClosed_compactCoboundary_range G U V hV hVU g
  have hP : IsClosed (coboundaryPreimage G U V hVU g : Set ↥V) :=
    hR.preimage QuotientGroup.continuous_mk
  letI : CompactSpace ↥(coboundaryPreimage G U V hVU g) :=
    isCompact_iff_compactSpace.mp hP.isCompact
  have hc : Continuous (fun v : ↥(coboundaryPreimage G U V hVU g) =>
      (Subgroup.inclusion hVU) v.val) := by
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK := (isCompact_range hc).isClosed
  convert hK using 1
  ext x
  simp

private theorem closedCommutator_mem_coboundaryPreimage
    [CompactSpace G] [T2Space G]
    (U V : Subgroup G) (hV : IsOpen (V : Set G)) (hVU : V ≤ U)
    [(V.subgroupOf U).Normal]
    (g : ↥U) (hg : ∀ x : ↥U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ V.subgroupOf U)
    (x : ↥U) (hx : x ∈ (commutator ↥U).topologicalClosure) :
    x ∈ (coboundaryPreimage G U V hVU g).map (Subgroup.inclusion hVU) := by
  let H := V.subgroupOf U
  let P := (coboundaryPreimage G U V hVU g).map (Subgroup.inclusion hVU)
  have hcomm : ⁅(⊤ : Subgroup ↥U), H⁆ ≤ P := by
    apply Subgroup.commutator_le.mpr
    intro s _ t ht
    let v : ↥V := ⟨t.val, ht⟩
    let w : ↥V := conjugateInV G U V hVU s v * v⁻¹
    have hw : w ∈ coboundaryPreimage G U V hVU g := by
      exact compactCoboundary_mem_generator_range G U V hVU g hg s v
    apply Subgroup.mem_map.mpr
    refine ⟨w, hw, ?_⟩
    apply Subtype.ext
    simp [w, v, conjugateInV, commutatorElement_def, mul_assoc]
  have hclosed : IsClosed (P : Set ↥U) :=
    isClosed_coboundaryPreimage_map G U V hV hVU g
  have hclosure : (⁅(⊤ : Subgroup ↥U), H⁆).topologicalClosure ≤ P :=
    Subgroup.topologicalClosure_minimal _ hcomm hclosed
  rw [NT0308Augmentation.cyclic_closed_commutator_eq H g hg] at hx
  exact hclosure hx

theorem tautological_closedCommutator_mem_augGroup
    [CompactSpace G] [T2Space G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    (g : ↥U) (hg : ∀ x : ↥U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ V.subgroupOf U)
    (v : ↥V)
    (hv : (⟨v.val, hVU v.property⟩ : ↥U) ∈
      (commutator ↥U).topologicalClosure) :
    ((ι V hV (QuotientGroup.mk v) : ↥(fixedSub G A V)) : A) ∈
      augGroup G A U V := by
  obtain ⟨w, hw, heq⟩ := Subgroup.mem_map.mp
    (closedCommutator_mem_coboundaryPreimage G U V hV hVU g hg _ hv)
  obtain ⟨u, hu⟩ := hw
  have hvw : v = w := by
    apply Subtype.ext
    exact (congrArg Subtype.val heq).symm
  subst v
  have hval : QuotientGroup.mk w = compactCoboundary G U V hVU g u := hu.symm
  rw [hval]
  exact compactCoboundary_image_mem_augGroup G A ι hι U V hU hV hVU g u

end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6



/- Inlined proof component NT0308AugmentationNormKernel; original attribution retained. -/

open scoped commutatorElement

namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- Reverse direction: every augmentation product has relative norm one. -/
theorem tautological_augGroup_norm_one
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal] [(V.subgroupOf U).FiniteIndex]
    (a : A) (_ha : a ∈ fixedSub G A V) (haug : a ∈ augGroup G A U V) :
    transNorm G A U V a = 1 := by
  classical
  letI : Fintype (↥U ⧸ V.subgroupOf U) :=
    (V.subgroupOf U).fintypeQuotientOfFiniteIndex
  change a ∈ Subgroup.closure _ at haug
  refine Subgroup.closure_induction (p := fun x _ => transNorm G A U V x = 1)
    ?_ ?_ ?_ ?_ haug
  · rintro x ⟨s, hs, b, hb, rfl⟩
    let bv : fixedSub G A V := ⟨b, hb⟩
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective ((ι V hV).symm bv)
    have hbv : ((ι V hV (QuotientGroup.mk v) : fixedSub G A V) : A) = b := by
      rw [hv, (ι V hV).apply_symm_apply]
    obtain ⟨w, hw, heq⟩ := tautological_augmentation_generator G A ι hι
      U V hU hV hVU ⟨s, hs⟩ v
    rw [← hbv, heq]
    apply (tautological_norm_one_iff_closed_commutator G A ι hι
      U V hU hV hVU w).mpr
    apply Subgroup.le_topologicalClosure
    have he : (⟨w.val, hVU w.property⟩ : ↥U) =
        ⁅(⟨s, hs⟩ : ↥U), (⟨v.val, hVU v.property⟩ : ↥U)⁆ := by
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def] using hw
    rw [he]
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
  · simp [transNorm, finprod_eq_prod_of_fintype]
  · intro x y _ _ hx hy
    simp only [transNorm, finprod_eq_prod_of_fintype, smul_mul',
      Finset.prod_mul_distrib] at hx hy ⊢
    rw [hx, hy, one_mul]
  · intro x _ hx
    simp only [transNorm, finprod_eq_prod_of_fintype, smul_inv',
      Finset.prod_inv_distrib] at hx ⊢
    rw [hx, inv_one]

end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6



/- Inlined proof component NT0308StatementIAssembly; original attribution retained. -/

namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

theorem tautological_norm_one_mem_augGroup
    [CompactSpace G] [T2Space G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).Normal]
    [(V.subgroupOf U).FiniteIndex]
    (g : ↥U) (hg : ∀ x : ↥U, ∃ m : ℤ, x⁻¹ * g ^ m ∈ V.subgroupOf U)
    (a : A) (ha : a ∈ fixedSub G A V)
    (hn : transNorm G A U V a = 1) : a ∈ augGroup G A U V := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep ((ι V hV).symm ⟨a, ha⟩)
  have hva : (ι V hV (QuotientGroup.mk v) : A) = a := by
    change (((ι V hV) (Quotient.mk _ v) : fixedSub G A V) : A) = a
    rw [hv, MulEquiv.apply_symm_apply]
  rw [← hva] at hn ⊢
  have hclosed := (tautological_norm_one_iff_closed_commutator G A ι hι
    U V hU hV hVU v).mp hn
  exact tautological_closedCommutator_mem_augGroup G A ι hι U V hU hV hVU
    g hg v hclosed

theorem tautological_classfield_for_cyclic_of_reverse
    [CompactSpace G] [T2Space G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U)
    (hnormal : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    (hcyc : ∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V)
    (hreverse : ∀ a : A, a ∈ augGroup G A U V →
      transNorm G A U V a = 1) :
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index =
      (V.subgroupOf U).index ∧
      (∀ a ∈ fixedSub G A V,
        (transNorm G A U V a = 1 ↔ a ∈ augGroup G A U V)) := by
  letI : (V.subgroupOf U).Normal := ⟨by
    intro t ht s
    exact hnormal s.val s.property t.val ht⟩
  letI : (V.subgroupOf U).FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open
      U V hU hV
  refine ⟨tautological_norm_index G A ι hι U V hU hV hVU hcyc, ?_⟩
  obtain ⟨g, hgU, hg⟩ := hcyc
  have hcyc' : ∀ x : ↥U, ∃ m : ℤ, x⁻¹ * (⟨g, hgU⟩ : ↥U) ^ m ∈
      V.subgroupOf U := by
    intro x
    exact hg x.val x.property
  intro a ha
  constructor
  · exact tautological_norm_one_mem_augGroup G A ι hι U V hU hV hVU
      ⟨g, hgU⟩ hcyc' a ha
  · exact hreverse a

theorem statement_i
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι) :
    ClassFieldAxiom G A := by
  intro U V hU hV hVU hnormal hcyc
  apply tautological_classfield_for_cyclic_of_reverse G A ι hι U V hU hV hVU
    hnormal hcyc
  intro a haug
  letI : (V.subgroupOf U).Normal := ⟨by
    intro t ht s
    exact hnormal s.val s.property t.val ht⟩
  letI : (V.subgroupOf U).FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open
      U V hU hV
  have ha : a ∈ fixedSub G A V := by
    have hsub : augGroup G A U V ≤ fixedSub G A V := by
      unfold augGroup
      apply (Subgroup.closure_le (fixedSub G A V)).2
      change {x : A | ∃ σ ∈ U, ∃ b ∈ fixedSub G A V,
        x = (σ • b) * b⁻¹} ⊆ fixedSub G A V
      rintro x ⟨s, hs, b, hb, rfl⟩
      have hconj : ∀ t ∈ V, s⁻¹ * t * s ∈ V := by
        intro t ht
        simpa using hnormal s⁻¹ (U.inv_mem hs) t ht
      intro t ht
      rw [smul_mul', smul_inv']
      have hfix : t • (s • b) = s • b := by
        calc
          t • (s • b) = s • ((s⁻¹ * t * s) • b) := by simp [mul_smul]
          _ = s • b := by rw [hb _ (hconj t ht)]
      rw [hfix, hb t ht]
    exact hsub haug
  exact tautological_augGroup_norm_one G A ι hι U V hU hV hVU a ha haug

end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6



private theorem transfer_comp_abelian_pow {K B : Type*} [Group K] [CommGroup B]
    (H : Subgroup K) [H.FiniteIndex] (f : K →* B) (g : K) :
    MonoidHom.transfer (f.comp H.subtype) g = f g ^ H.index := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  rw [LeanNTBench.ClassField.Sec6B.IV_6_ex20.transfer_eq_prod_representatives
    H (f.comp H.subtype) (fun q : K ⧸ H => q.out)
    (fun q => Quotient.out_eq q) g]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]
  have hperm : (∏ q : K ⧸ H, f (Quotient.out (g⁻¹ • q))) =
      ∏ q : K ⧸ H, f (Quotient.out q) := by
    exact Fintype.prod_equiv (MulAction.toPerm g⁻¹)
      (fun q : K ⧸ H => f (Quotient.out (g⁻¹ • q)))
      (fun q : K ⧸ H => f (Quotient.out q)) (fun q => rfl)
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hperm]
  simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]


namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]
private def degreeMulHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := by
    apply Multiplicative.toAdd.injective
    have h := hd 1 1
    simp only [one_mul] at h
    change d 1 = 0
    apply add_left_cancel (a := d 1)
    simpa only [add_zero] using h.symm
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    exact hd σ τ

private noncomputable def degreeAbHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) :
    TopologicalAbelianization G →* Multiplicative ZHatModel := by
  let f := degreeMulHom G d hd
  have hf : Continuous f := hc
  have hker : IsClosed (f.ker : Set G) := by
    change IsClosed (f ⁻¹' {1})
    exact isClosed_singleton.preimage hf
  have hcomm : commutator G ≤ f.ker := by
    exact Abelianization.commutator_subset_ker f
  exact QuotientGroup.lift _ f
    (Subgroup.topologicalClosure_minimal _ hcomm hker)

private theorem degreeAbHom_mk (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (σ : G) :
    Multiplicative.toAdd
      (degreeAbHom G d hd hc (QuotientGroup.mk σ)) = d σ := by
  simp [degreeAbHom, degreeMulHom]

private theorem top_open : IsOpen ((⊤ : Subgroup G) : Set G) := by
  simp only [Subgroup.coe_top]
  exact isOpen_univ

private noncomputable def inducedDegree
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (a : A) : ZHatModel := by
  classical
  exact if ha : a ∈ fixedSub G A ⊤ then
    Multiplicative.toAdd
      (degreeAbHom (↥(⊤ : Subgroup G)) (fun x : ↥(⊤ : Subgroup G) => d x)
        (fun x y => hd x y) (hc.comp continuous_subtype_val)
        ((ι ⊤ (top_open G)).symm ⟨a, ha⟩))
  else 0

private theorem inducedDegree_fixed
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (a : ↥(fixedSub G A ⊤)) :
    inducedDegree G A ι d hd hc a =
      Multiplicative.toAdd
        (degreeAbHom (↥(⊤ : Subgroup G)) (fun x : ↥(⊤ : Subgroup G) => d x)
          (fun x y => hd x y) (hc.comp continuous_subtype_val)
          ((ι ⊤ (top_open G)).symm a)) := by
  classical
  simp [inducedDegree]

private theorem inducedDegree_mk
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (σ : G) :
    inducedDegree G A ι d hd hc
      ((ι ⊤ (top_open G)
        (QuotientGroup.mk (⟨σ, Subgroup.mem_top σ⟩ : ↥(⊤ : Subgroup G))) :
          ↥(fixedSub G A ⊤)) : A) = d σ := by
  rw [inducedDegree_fixed]
  rw [MulEquiv.symm_apply_apply]
  exact degreeAbHom_mk (↥(⊤ : Subgroup G))
    (fun x : ↥(⊤ : Subgroup G) => d x)
    (fun x y => hd x y) (hc.comp continuous_subtype_val)
    ⟨σ, Subgroup.mem_top σ⟩

private theorem inducedDegree_mul
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (a b : A)
    (ha : a ∈ fixedSub G A ⊤) (hb : b ∈ fixedSub G A ⊤) :
    inducedDegree G A ι d hd hc (a * b) =
      inducedDegree G A ι d hd hc a + inducedDegree G A ι d hd hc b := by
  let a' : ↥(fixedSub G A ⊤) := ⟨a, ha⟩
  let b' : ↥(fixedSub G A ⊤) := ⟨b, hb⟩
  change inducedDegree G A ι d hd hc (↑(a' * b')) =
    inducedDegree G A ι d hd hc (a' : A) +
      inducedDegree G A ι d hd hc (b' : A)
  rw [inducedDegree_fixed, inducedDegree_fixed, inducedDegree_fixed]
  rw [map_mul, map_mul]
  rfl

private theorem zhat_nsmul_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun z : ZHatModel => n • z) := by
  intro x y hxy
  funext p
  have hp : n • x p = n • y p := congrFun hxy p
  exact (nsmul_right_injective (M := ℤ_[(p : ℕ)]) hn) hp

private theorem inducedDegree_fixed_surjective
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (hs : Function.Surjective d) :
    ∀ z : ZHatModel, ∃ a ∈ fixedSub G A ⊤,
      inducedDegree G A ι d hd hc a = z := by
  intro z
  obtain ⟨σ, rfl⟩ := hs z
  exact ⟨ι ⊤ (top_open G)
    (QuotientGroup.mk (⟨σ, Subgroup.mem_top σ⟩ : ↥(⊤ : Subgroup G))),
    (ι ⊤ (top_open G) _).property, inducedDegree_mk G A ι d hd hc σ⟩

private theorem normalCore_open
    [CompactSpace G] [T2Space G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    IsOpen (U.normalCore : Set G) := by
  letI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  letI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  letI : U.normalCore.FiniteIndex := inferInstance
  exact U.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.normalCore_isClosed (U.isClosed_of_isOpen hU))

private theorem degree_ver_pow
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (U W : Subgroup G) (hWU : W ≤ U)
    [(W.subgroupOf U).FiniteIndex] (σ : ↥U) :
    Multiplicative.toAdd
      (degreeAbHom (↥W) (fun x : ↥W => d x)
        (fun x y => hd x y) (hc.comp continuous_subtype_val)
        (VerHom G U W hWU σ)) =
      (W.subgroupOf U).index • d (σ : G) := by
  let f : ↥U →* Multiplicative ZHatModel :=
    degreeMulHom (↥U) (fun x : ↥U => d x) (fun x y => hd x y)
  let ψ : TopologicalAbelianization ↥W →* Multiplicative ZHatModel :=
    degreeAbHom (↥W) (fun x : ↥W => d x)
      (fun x y => hd x y) (hc.comp continuous_subtype_val)
  let φ : (W.subgroupOf U) →* TopologicalAbelianization ↥W :=
    (QuotientGroup.mk' ((commutator ↥W).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hWU).toMonoidHom
  have hφ : ψ.comp φ = f.comp (W.subgroupOf U).subtype := by
    apply MonoidHom.ext
    intro x
    change ψ (QuotientGroup.mk
      ((Subgroup.subgroupOfEquivOfLe hWU) x)) = f (x : ↥U)
    apply Multiplicative.toAdd.injective
    exact degreeAbHom_mk (↥W) (fun y : ↥W => d y)
      (fun x y => hd x y) (hc.comp continuous_subtype_val)
      ((Subgroup.subgroupOfEquivOfLe hWU) x)
  have hm := LeanNTBench.ClassField.Sec6B.IV_6_ex20.transfer_map
    (W.subgroupOf U) φ ψ
  have hp := transfer_comp_abelian_pow (W.subgroupOf U) f σ
  have heq : ψ (VerHom G U W hWU σ) = f σ ^ (W.subgroupOf U).index := by
    calc
      ψ (VerHom G U W hWU σ) =
          MonoidHom.transfer (ψ.comp φ) σ := by
            exact congrFun (congrArg DFunLike.coe hm) σ
      _ = MonoidHom.transfer (f.comp (W.subgroupOf U).subtype) σ := by rw [hφ]
      _ = f σ ^ (W.subgroupOf U).index := hp
  have hadd := congrArg Multiplicative.toAdd heq
  simpa [ψ, f, degreeMulHom] using hadd

private theorem degree_image_eq_index_multiple
    [CompactSpace G]
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hs : Function.Surjective d)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    d '' (U : Set G) =
      (fun z : ZHatModel => dIndex G d U • z) '' Set.univ := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun σ => d σ.toMul) (fun σ τ => hd σ.toMul τ.toMul)
  have hDs : Function.Surjective D := hs
  have hindex : (U.toAddSubgroup.map D).index ≠ 0 := by
    have hfi : U.FiniteIndex := by
      letI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
      exact Subgroup.finiteIndex_of_finite_quotient
    have hh := U.toAddSubgroup.index_map_dvd hDs
    rw [Subgroup.index_toAddSubgroup] at hh
    exact ne_zero_of_dvd_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) hh
  have hJ : AddSubgroup.closure (d '' (U : Set G)) = U.toAddSubgroup.map D := by
    rw [← AddSubgroup.closure_eq (U.toAddSubgroup.map D)]
    congr 1
  have hclass :=
    NT0314ActualUseProvedZHatSubgroupClassification.zhatModel_addSubgroup_eq_nsmul_range
      (U.toAddSubgroup.map D) hindex
  rw [← hJ] at hclass
  have hrange : (U.toAddSubgroup.map D : Set ZHatModel) = d '' (U : Set G) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.toMul, hx, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  rw [← hrange]
  rw [← hJ]
  simpa [dIndex, AddMonoidHom.coe_range] using
    congrArg (fun J : AddSubgroup ZHatModel => (J : Set ZHatModel)) hclass

private theorem cosetAction_towerProductEquiv
    (H L M : Subgroup G) (hML : M ≤ L) (hLH : L ≤ H)
    [Finite (↥H ⧸ M.subgroupOf H)]
    [Finite (↥H ⧸ L.subgroupOf H)]
    [Finite (↥L ⧸ M.subgroupOf L)]
    (a : LeanNTBench.ClassField.fixedSubgroup G A M)
    (q : ↥H ⧸ L.subgroupOf H) (r : ↥L ⧸ M.subgroupOf L) :
    LeanNTBench.ClassField.cosetAction G A H M (hML.trans hLH) a
      ((Subgroup.quotientTowerEquiv hML hLH).symm (q, r)) =
    (Quotient.out q : H).1 •
      LeanNTBench.ClassField.cosetAction G A L M hML a r := by
  induction r using QuotientGroup.induction_on with
  | _ x =>
    have he : (Subgroup.quotientTowerEquiv hML hLH).symm
        (q, QuotientGroup.mk x) =
        QuotientGroup.mk (Quotient.out q * Subgroup.inclusion hLH x) := rfl
    rw [he, LeanNTBench.ClassField.cosetAction_mk,
      LeanNTBench.ClassField.cosetAction_mk]
    change ((Quotient.out q : H).1 * x.1) • a.1 =
      (Quotient.out q : H).1 • x.1 • a.1
    rw [mul_smul]

private theorem normValue_tower (H L M : Subgroup G)
    (hML : M ≤ L) (hLH : L ≤ H)
    [Finite (↥H ⧸ L.subgroupOf H)]
    [Finite (↥L ⧸ M.subgroupOf L)]
    [Finite (↥H ⧸ M.subgroupOf H)]
    (a : LeanNTBench.ClassField.fixedSubgroup G A M) :
    LeanNTBench.ClassField.normValue G A H L hLH
      ⟨LeanNTBench.ClassField.normValue G A L M hML a,
        LeanNTBench.ClassField.normValue_fixed G A L M hML a⟩ =
    LeanNTBench.ClassField.normValue G A H M (hML.trans hLH) a := by
  classical
  let fHL : Fintype (↥H ⧸ L.subgroupOf H) := Fintype.ofFinite _
  let fLM : Fintype (↥L ⧸ M.subgroupOf L) := Fintype.ofFinite _
  let fHM : Fintype (↥H ⧸ M.subgroupOf H) :=
    Fintype.ofEquiv ((↥H ⧸ L.subgroupOf H) × (↥L ⧸ M.subgroupOf L))
      (Subgroup.quotientTowerEquiv hML hLH).symm
  have hfHL : Fintype.ofFinite (↥H ⧸ L.subgroupOf H) = fHL := Subsingleton.elim _ _
  have hfLM : Fintype.ofFinite (↥L ⧸ M.subgroupOf L) = fLM := Subsingleton.elim _ _
  have hfHM : Fintype.ofFinite (↥H ⧸ M.subgroupOf H) = fHM := Subsingleton.elim _ _
  unfold LeanNTBench.ClassField.normValue
  rw [hfHL, hfHM]
  have houter : ∀ q : ↥H ⧸ L.subgroupOf H,
      LeanNTBench.ClassField.cosetAction G A H L hLH
        ⟨LeanNTBench.ClassField.normValue G A L M hML a,
          LeanNTBench.ClassField.normValue_fixed G A L M hML a⟩ q =
        (Quotient.out q : H).1 •
          LeanNTBench.ClassField.normValue G A L M hML a := by
    intro q
    conv_lhs => rw [← Quotient.out_eq' q]
    rw [LeanNTBench.ClassField.cosetAction_mk]
  change (∏ q : ↥H ⧸ L.subgroupOf H,
      LeanNTBench.ClassField.cosetAction G A H L hLH
        ⟨LeanNTBench.ClassField.normValue G A L M hML a,
          LeanNTBench.ClassField.normValue_fixed G A L M hML a⟩ q) = _
  simp_rw [houter]
  simp only [LeanNTBench.ClassField.normValue]
  rw [hfLM]
  simp_rw [Finset.smul_prod']
  calc
    (∏ q : ↥H ⧸ L.subgroupOf H,
        ∏ r : ↥L ⧸ M.subgroupOf L,
          (Quotient.out q : H).1 •
            LeanNTBench.ClassField.cosetAction G A L M hML a r) =
      ∏ q : (↥H ⧸ L.subgroupOf H) × (↥L ⧸ M.subgroupOf L),
        LeanNTBench.ClassField.cosetAction G A H M (hML.trans hLH) a
          ((Subgroup.quotientTowerEquiv hML hLH).symm q) := by
          rw [Fintype.prod_prod_type]
          apply Fintype.prod_congr
          intro q
          apply Fintype.prod_congr
          intro r
          exact (cosetAction_towerProductEquiv G A H L M hML hLH a q r).symm
    _ = ∏ q, LeanNTBench.ClassField.cosetAction G A H M (hML.trans hLH) a q := by
      exact (Subgroup.quotientTowerEquiv hML hLH).symm.prod_comp _

private theorem henselian_transNorm_eq_normValue (H M : Subgroup G) (hMH : M ≤ H)
    [Finite (↥H ⧸ M.subgroupOf H)] (a : A)
    (ha : a ∈ fixedSub G A M) :
    transNorm G A H M a =
      LeanNTBench.ClassField.normValue G A H M hMH
        ⟨a, fun ⟨g, hg⟩ => ha g hg⟩ := by
  classical
  letI : Fintype (↥H ⧸ M.subgroupOf H) := Fintype.ofFinite _
  unfold transNorm LeanNTBench.ClassField.normValue
  rw [finprod_eq_prod_of_fintype]
  apply Finset.prod_congr rfl
  intro q _
  conv_rhs => rw [← Quotient.out_eq' q]
  rw [LeanNTBench.ClassField.cosetAction_mk]

private theorem henselian_transNorm_mem_fixed (H M : Subgroup G) (hMH : M ≤ H)
    [Finite (↥H ⧸ M.subgroupOf H)] (a : A)
    (ha : a ∈ fixedSub G A M) :
    transNorm G A H M a ∈ fixedSub G A H := by
  intro g hg
  rw [henselian_transNorm_eq_normValue G A H M hMH a ha]
  exact LeanNTBench.ClassField.normValue_fixed G A H M hMH
    ⟨a, fun ⟨x, hx⟩ => ha x hx⟩ ⟨g, hg⟩

private theorem transNorm_pow (H M : Subgroup G) (hMH : M ≤ H)
    [Finite (↥H ⧸ M.subgroupOf H)] (a : A) (k : ℕ) :
    transNorm G A H M (a ^ k) = (transNorm G A H M a) ^ k := by
  classical
  letI : Fintype (↥H ⧸ M.subgroupOf H) := Fintype.ofFinite _
  unfold transNorm
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp_rw [smul_pow']
  exact Finset.prod_pow _ k _

private theorem inducedDegree_pow
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (a : A) (ha : a ∈ fixedSub G A ⊤) (k : ℕ) :
    inducedDegree G A ι d hd hc (a ^ k) =
      k • inducedDegree G A ι d hd hc a := by
  let a' : ↥(fixedSub G A ⊤) := ⟨a, ha⟩
  change inducedDegree G A ι d hd hc (↑(a' ^ k)) =
    k • inducedDegree G A ι d hd hc (a' : A)
  rw [inducedDegree_fixed, inducedDegree_fixed, map_pow, map_pow]
  rfl

private theorem transNorm_tower (H L M : Subgroup G)
    (hML : M ≤ L) (hLH : L ≤ H)
    [Finite (↥H ⧸ L.subgroupOf H)]
    [Finite (↥L ⧸ M.subgroupOf L)]
    [Finite (↥H ⧸ M.subgroupOf H)]
    (a : A) (ha : a ∈ fixedSub G A M) :
    transNorm G A H L (transNorm G A L M a) =
      transNorm G A H M a := by
  have hfix : transNorm G A L M a ∈ fixedSub G A L := by
    intro g hg
    let aa : LeanNTBench.ClassField.fixedSubgroup G A M :=
      ⟨a, fun ⟨x, hx⟩ => ha x hx⟩
    have h := LeanNTBench.ClassField.normValue_fixed G A L M hML aa ⟨g, hg⟩
    rw [henselian_transNorm_eq_normValue G A L M hML a ha]
    exact h
  let aa : LeanNTBench.ClassField.fixedSubgroup G A M :=
    ⟨a, fun ⟨x, hx⟩ => ha x hx⟩
  have ht := normValue_tower G A H L M hML hLH aa
  calc
    transNorm G A H L (transNorm G A L M a) =
        LeanNTBench.ClassField.normValue G A H L hLH
          ⟨transNorm G A L M a, fun ⟨g, hg⟩ => hfix g hg⟩ :=
      henselian_transNorm_eq_normValue G A H L hLH _ hfix
    _ = LeanNTBench.ClassField.normValue G A H L hLH
          ⟨LeanNTBench.ClassField.normValue G A L M hML aa,
            LeanNTBench.ClassField.normValue_fixed G A L M hML aa⟩ := by
          congr 1
          apply Subtype.ext
          exact henselian_transNorm_eq_normValue G A L M hML a ha
    _ = LeanNTBench.ClassField.normValue G A H M (hML.trans hLH) aa := ht
    _ = transNorm G A H M a := (henselian_transNorm_eq_normValue G A H M (hML.trans hLH) a ha).symm

private theorem degree_norm_representative
    [CompactSpace G] [T2Space G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (σ : ↥U) :
    inducedDegree G A ι d hd hc
      (transNorm G A ⊤ U (ι U hU (QuotientGroup.mk σ))) = d (σ : G) := by
  classical
  let W := U.normalCore
  have hWU : W ≤ U := U.normalCore_le
  have hW : IsOpen (W : Set G) := normalCore_open G U hU
  letI : (W.subgroupOf U).FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open U W hU hW
  letI : (U.subgroupOf (⊤ : Subgroup G)).FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open ⊤ U
      (top_open G) hU
  letI : (W.subgroupOf (⊤ : Subgroup G)).FiniteIndex :=
    NT0308ActualCyclicTransferImageEquality.subgroupOf_finiteIndex_of_open ⊤ W
      (top_open G) hW
  letI : W.Normal := U.normalCore_normal
  letI : (W.subgroupOf (⊤ : Subgroup G)).Normal := by infer_instance
  let a : A := ι U hU (QuotientGroup.mk σ)
  have haU : a ∈ fixedSub G A U := (ι U hU (QuotientGroup.mk σ)).property
  have haW : a ∈ fixedSub G A W := fun g hg => haU g (hWU hg)
  let m := (W.subgroupOf U).index
  have hm : m ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨w, hw⟩ := Quotient.exists_rep (VerHom G U W hWU σ)
  have haVer : (ι W hW (QuotientGroup.mk w) : A) = a := by
    have h := hι.1 U W hU hW hWU σ
    rw [← hw] at h
    exact h
  have hnormW : transNorm G A ⊤ W a =
      (ι ⊤ (top_open G)
        (QuotientGroup.mk (⟨(w : G), Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G))) : A) := by
    rw [← haVer]
    exact transNorm_tautological_representative G A ι hι ⊤ W
      (top_open G) hW le_top w
  have hnormUfix : transNorm G A ⊤ U a ∈ fixedSub G A ⊤ :=
    henselian_transNorm_mem_fixed G A ⊤ U le_top a haU
  have hnormWval : inducedDegree G A ι d hd hc (transNorm G A ⊤ W a) =
      m • d (σ : G) := by
    rw [hnormW, inducedDegree_mk]
    have hdw := degree_ver_pow G d hd hc U W hWU σ
    rw [← hw] at hdw
    exact hdw
  have htower : transNorm G A ⊤ W a =
      (transNorm G A ⊤ U a) ^ m := by
    calc
      transNorm G A ⊤ W a =
          transNorm G A ⊤ U (transNorm G A U W a) :=
        (transNorm_tower G A ⊤ U W hWU le_top a haW).symm
      _ = transNorm G A ⊤ U (a ^ m) := by
        rw [transNorm_fixed_pow G A U W hWU a haU]
      _ = (transNorm G A ⊤ U a) ^ m := transNorm_pow G A ⊤ U le_top a m
  rw [htower, inducedDegree_pow G A ι d hd hc _ hnormUfix m] at hnormWval
  exact zhat_nsmul_injective hm hnormWval

private theorem degree_norm_image
    [CompactSpace G] [T2Space G]
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) (hs : Function.Surjective d)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    inducedDegree G A ι d hd hc ''
      (transNorm G A ⊤ U '' (fixedSub G A U : Set A)) =
    (fun z : ZHatModel => dIndex G d U • z) ''
      (inducedDegree G A ι d hd hc '' (fixedSub G A ⊤ : Set A)) := by
  have hnorm : inducedDegree G A ι d hd hc ''
      (transNorm G A ⊤ U '' (fixedSub G A U : Set A)) =
      d '' (U : Set G) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := Quotient.exists_rep ((ι U hU).symm ⟨a, ha⟩)
      have hrep : (ι U hU (QuotientGroup.mk σ) : A) = a := by
        exact congrArg Subtype.val
          ((congrArg (ι U hU) hσ).trans (MulEquiv.apply_symm_apply _ _))
      refine ⟨σ, σ.property, ?_⟩
      rw [← hrep]
      exact (degree_norm_representative G A ι hι d hd hc U hU σ).symm
    · rintro ⟨σ, hσ, rfl⟩
      let σU : ↥U := ⟨σ, hσ⟩
      refine ⟨transNorm G A ⊤ U (ι U hU (QuotientGroup.mk σU)), ?_, ?_⟩
      · exact ⟨ι U hU (QuotientGroup.mk σU),
          (ι U hU (QuotientGroup.mk σU)).property, rfl⟩
      · exact degree_norm_representative G A ι hι d hd hc U hU σU
  have hrange : inducedDegree G A ι d hd hc ''
      (fixedSub G A ⊤ : Set A) = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact inducedDegree_fixed_surjective G A ι d hd hc hs z
  rw [hnorm, hrange]
  exact degree_image_eq_index_multiple G d hd hs U hU

private theorem zhat_mod_integer (n : ℕ) (hn : 0 < n) (z : ZHatModel) :
    ∃ (m : ℤ) (w : ZHatModel), z = (m : ZHatModel) + n • w := by
  let E := NT0314ActualUseProvedZHatSubgroupClassification.modelEquiv
  let J : AddSubgroup (LeanNTBench.ClassField.ZP Set.univ) :=
    (nsmulAddMonoidHom (α := LeanNTBench.ClassField.ZP Set.univ) n).range
  have hOpen : IsOpen (J : Set (LeanNTBench.ClassField.ZP Set.univ)) := by
    simpa [J, AddMonoidHom.coe_range] using
      Neukirch_ANT_IV_5_Ex2.Parameterized.zp_nsmul_range_isOpen
        Set.univ n (Nat.ne_of_gt hn)
  have hCoset : IsOpen {y : LeanNTBench.ClassField.ZP Set.univ |
      E z - y ∈ J} := hOpen.preimage (continuous_const.sub continuous_id)
  have hNonempty : ({y : LeanNTBench.ClassField.ZP Set.univ |
      E z - y ∈ J}).Nonempty := ⟨E z, by simp⟩
  obtain ⟨_, hy, a, rfl⟩ :=
    (dense_iff_inter_open.mp
      (Neukirch_ANT_IV_5_Ex2.Parameterized.zp_nat_diagonal_dense Set.univ))
      _ hCoset hNonempty
  obtain ⟨w, hw⟩ := hy
  refine ⟨a, E.symm w, ?_⟩
  apply E.injective
  rw [map_add, map_nsmul, E.apply_symm_apply]
  have ha : E ((a : ℤ) : ZHatModel) =
      (a : LeanNTBench.ClassField.ZP Set.univ) := by
    ext p
    rfl
  rw [ha]
  change n • w = E z - (a : LeanNTBench.ClassField.ZP Set.univ) at hw
  rw [add_comm]
  exact eq_add_of_sub_eq hw.symm

private theorem zhat_integer_multiple_dvd (n : ℕ) (hn : 0 < n)
    (m : ℤ) (w : ZHatModel) (hm : (m : ZHatModel) = n • w) :
    (n : ℤ) ∣ m := by
  apply Int.natCast_dvd.mpr
  have hprime : ∀ p : Nat.Primes,
      (p.1 : ℕ) ^ padicValNat p.1 n ∣ m.natAbs := by
    intro p
    let e := padicValNat p.1 n
    have he : (p.1 : ℕ) ^ e ∣ n := pow_padicValNat_dvd
    letI : Fact p.1.Prime := ⟨p.2⟩
    have hm' := congrFun hm p
    have hmod := congrArg (PadicInt.toZModPow e) hm'
    have hpow : ((n : ℤ) : ZMod (p.1 ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast he
    have hzero : ((m : ℤ) : ZMod (p.1 ^ e)) = 0 := by
      change (PadicInt.toZModPow e) (m : ℤ_[p.1]) =
        (PadicInt.toZModPow e) (n • w p) at hmod
      have hmul : (n : ZMod (p.1 ^ e)) = 0 := by
        simpa using hpow
      simpa [map_intCast, map_nsmul, nsmul_eq_mul, hmul] using hmod
    exact (Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd m (p.1 ^ e)).mp hzero))
  by_cases hm0 : m = 0
  · simp [hm0]
  apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hn)
    (Int.natAbs_ne_zero.mpr hm0)).mp
  intro q
  by_cases hq : q.Prime
  · let p : Nat.Primes := ⟨q, hq⟩
    have hp := hprime p
    rw [← Nat.factorization_def n hq] at hp
    exact (Nat.Prime.pow_dvd_iff_le_factorization hq
      (Int.natAbs_ne_zero.mpr hm0)).mp hp
  · simp [Nat.factorization_eq_zero_of_not_prime n hq]



theorem statement_ii
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (d : G → ZHatModel) (hd_hom : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    ∃ v : A → ZHatModel,
      (∀ σ : G,
        v ((ι ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)
            (QuotientGroup.mk (⟨σ, Subgroup.mem_top σ⟩ : ↥(⊤ : Subgroup G))) :
              ↥(fixedSub G A (⊤ : Subgroup G))) : A) = d σ) ∧
      (∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
        b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b) ∧
      IsHenselian G A d v := by
  refine ⟨inducedDegree G A ι d hd_hom hd_cont, ?_, ?_, ?_⟩
  · intro σ
    simpa only [top_open] using inducedDegree_mk G A ι d hd_hom hd_cont σ
  · intro a b ha hb
    exact inducedDegree_mul G A ι d hd_hom hd_cont a b ha hb
  · change IsHenselian G A d (inducedDegree G A ι d hd_hom hd_cont)
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact inducedDegree_fixed_surjective G A ι d hd_hom hd_cont hd_surj m
    · intro n hn
      constructor
      · intro a ha
        obtain ⟨m, w, hw⟩ := zhat_mod_integer n hn
          (inducedDegree G A ι d hd_hom hd_cont a)
        obtain ⟨b, hb, hbv⟩ :=
          inducedDegree_fixed_surjective G A ι d hd_hom hd_cont hd_surj w
        exact ⟨m, b, hb, by rw [hbv]; exact hw⟩
      · intro m b hb hmb
        exact zhat_integer_multiple_dvd n hn m
          (inducedDegree G A ι d hd_hom hd_cont b) hmb
    · intro U hU
      exact degree_norm_image G A ι hι d hd_hom hd_cont hd_surj U hU


end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6


namespace Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]
theorem statement_iii
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U)
    (hGal : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    (hcyc : ∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V)
    [instN : (V.subgroupOf U).Normal] :
    ∃ e : (↥(fixedSub G A U) ⧸ (normGroup G A U V).subgroupOf (fixedSub G A U)) ≃*
        (↥U ⧸ V.subgroupOf U),
      ∀ σ : ↥U,
        e (QuotientGroup.mk (ι U hU (QuotientGroup.mk σ))) = QuotientGroup.mk σ := by
  exact tautological_quotient_identity G A ι hι U V hU hV hVU hcyc


end Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6


#print axioms Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6.statement_i
#print axioms Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6.statement_ii
#print axioms Neukirch_ANT_IV_6_Ex6.Sec6A.IV_6_ex6.statement_iii
