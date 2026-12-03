/- @problem
id:          NT-0316
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex17
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex17.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/326
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex17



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

/-- The projection `f : G/G_L → G/G_K` (`V = G_L ≤ U = G_K`), as a morphism
`quotObj V ⟶ quotObj U`. -/
def projMor (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (h : V ≤ U) : quotObj G V hV ⟶ quotObj G U hU :=
  ⟨fun c => Quotient.liftOn' c (fun g => (QuotientGroup.mk g : G ⧸ U)) fun a b hab =>
      QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hab)),
   fun σ c => by
     refine QuotientGroup.induction_on c fun g => ?_
     rfl⟩

end IV_6_common

namespace IV_6_ex15

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The coset space `G/U` is a connected `G`-set. -/
theorem quotObj_conn (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    IsConn G (quotObj G U hU) := by
  refine ⟨⟨(QuotientGroup.mk 1 : G ⧸ U)⟩, ?_⟩
  intro a b
  refine QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b => ?_
  refine ⟨b * a⁻¹, ?_⟩
  show (QuotientGroup.mk (b * a⁻¹ * a) : G ⧸ U) = QuotientGroup.mk b
  rw [inv_mul_cancel_right]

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


/- ═══════════════ IV.6 Exercise 17 — henselian valuation of a G-modulation; comparison with (4.6) ═══════════════ -/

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

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    (dImg G d x).index ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem valuation_push_range
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) :
    AddSubgroup.map (ιZ Y hY).toAddMonoidHom ((v.app Y).comp (A.push f)).range =
      AddSubgroup.map ((inertiaDeg G d f x) • AddMonoidHom.id ZHatModel)
        (AddSubgroup.map (ιZ X hX).toAddMonoidHom (v.app X).range) := by
  rw [AddSubgroup.map_map, ← AddMonoidHom.range_comp, ← AddMonoidHom.range_comp]
  congr 1
  apply AddMonoidHom.ext
  intro a
  have hv := congrArg (fun h => h a) (v.natural_push f)
  change v.app Y (A.push f a) = Zmod.push f (v.app X a) at hv
  change ιZ Y hY (v.app Y (A.push f a)) = inertiaDeg G d f x • ιZ X hX (v.app X a)
  rw [hv]
  exact (hZ X Y hX hY f x).2 (v.app X a)

/-- **Neukirch IV.§6, Exercise 17** (book p. 309).

"[A henselian valuation of a `G`-modulation `A` is a homomorphism `v : A → Ẑ`
such that the submodulation `v(A)` of `Ẑ` comes from a subgroup `Z ⊆ Ẑ` with
`ℤ ⊆ Z` and `Z/nZ = ℤ/nℤ`.  `U = ker v`.]  Compare this definition with the
definition (4.6) of a henselian valuation of a `G`-module `A`."

Encoding of the comparison.  `IsHenselianVal` (the modulation definition above)
is equivalent, on the base object `A_k = A(G/G) = A(quotObj ⊤)`, to the
condition (4.6): there is a subgroup `Z ⊆ Ẑ` with `ℤ ⊆ Z`, `Z/nZ = ℤ/nℤ`, and,
for the base valuation `v_k = ιZ ∘ v.app(G/G)`, the norm condition
`v_k(N_{K|k} A_K) = f_{K|k}·Z` for every connected cover `f : X → G/G` (`f_*` the
modulation norm `push f`, `f_{K|k} = f_{X|G/G}` the inertia degree).  This
`↔` is the requested comparison of the two definitions. -/
theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod) :
    IsHenselianVal G d hd Zmod ιZ hZ A v ↔
      ∃ Z : AddSubgroup ZHatModel,
        (∀ m : ℤ, (m : ZHatModel) ∈ Z) ∧
        (∀ n : ℕ, 0 < n → ∀ z ∈ Z, ∃ (m : ℤ) (w : ZHatModel), w ∈ Z ∧ z = (m : ZHatModel) + n • w) ∧
        (∀ n : ℕ, 0 < n → ∀ m : ℤ, ((m : ZHatModel) ∈ (fun w => (n : ℤ) • w) '' (Z : Set ZHatModel)) →
          (n : ℤ) ∣ m) ∧
        -- base valuation identity + the (4.6) norm condition on the base object G/G
        (AddSubgroup.map
            (ιZ (quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))
              (IV_6_ex15.quotObj_conn G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))).toAddMonoidHom
            (v.app (quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))).range = Z) ∧
        (∀ (X : BSet G) (hX : IsConn G X)
          (f : X ⟶ quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)) (x : X.carrier),
          AddSubgroup.map
              (ιZ (quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))
                (IV_6_ex15.quotObj_conn G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))).toAddMonoidHom
              ((v.app (quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ))).comp
                (A.push f)).range =
            AddSubgroup.map ((inertiaDeg G d f x) • (AddMonoidHom.id ZHatModel)) Z) := by
  constructor
  · rintro ⟨Z, hZ1, hZ2, hZ3, hval⟩
    refine ⟨Z, hZ1, hZ2, hZ3, hval _ _, ?_⟩
    intro X hX f x
    rw [valuation_push_range G d hd Zmod ιZ hZ A v X _ hX _ f x, hval X hX]
  · rintro ⟨Z, hZ1, hZ2, hZ3, hbase, hnorm⟩
    refine ⟨Z, hZ1, hZ2, hZ3, ?_⟩
    intro X hX
    obtain ⟨x⟩ := hX.1
    let B := quotObj G ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)
    have hB : IsConn G B := IV_6_ex15.quotObj_conn G ⊤ _
    letI : Subsingleton B.carrier := by
      change Subsingleton (G ⧸ (⊤ : Subgroup G))
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with | _ a =>
        induction b using QuotientGroup.induction_on with | _ b =>
          exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
    let f : X ⟶ B := ⟨fun _ => QuotientGroup.mk 1, fun _ _ => Subsingleton.elim _ _⟩
    have hh := hnorm X hX f x
    rw [valuation_push_range G d hd Zmod ιZ hZ A v X B hX hB f x] at hh
    letI : (dImg G d x).FiniteIndex := ⟨degree_index_ne_zero G d hd hd_surj X x⟩
    have hn : inertiaDeg G d f x ≠ 0 :=
      AddSubgroup.FiniteIndex.index_ne_zero (H := (dImg G d x).addSubgroupOf (dImg G d (f.1 x)))
    exact AddSubgroup.map_injective (f := (inertiaDeg G d f x) • AddMonoidHom.id ZHatModel)
      (nsmul_right_injective hn) hh


end IV_6_ex17

end Sec6B

end Neukirch_ANT_IV_6_Ex17
