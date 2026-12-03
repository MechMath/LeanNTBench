import Mathlib
import Common.LocalField.NormCompletion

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



/-- The **strengthened Exercise-18 hypothesis package** (NT-0318 repair,
2026-10-23, user-approved direction (a)): the original `Hyp18` retained
verbatim, PLUS at EVERY Galois map `f : X → Y` (no cyclicity/unramifiedness
restriction): units descend injectively onto deck invariants; the deck-invariant
units are exactly the pullbacks of base units; the push kernel on units is
generated by all deck differences of units; and the unit norm is surjective.
The relation subgroup uses UNIT arguments, not arbitrary elements of `A(X)`.
The twice-narrowed form was refuted by a gate-verified counterexample
(metadata/NT-0318-counterexample.lean); the repair model-death verification is
`.workspace/tmp/NT0318ModelDeath.lean`. Audit: metadata/NT-0318-source-audit.md. -/
def Hyp18All (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod) : Prop :=
  Hyp18 G d hd Zmod A v ∧
  ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
    (∀ b : A.obj Y, v.app Y b = 0 → A.pull f b = 0 → b = 0) ∧
    (∀ a : A.obj X, v.app X a = 0 →
      ((∀ σ : ↥(deck G f), A.pull (deckMor G f σ) a = a) ↔
        ∃ b : A.obj Y, v.app Y b = 0 ∧ A.pull f b = a)) ∧
    ((A.push f).ker ⊓ (v.app X).ker =
      ⨆ σ : ↥(deck G f), AddSubgroup.map
        (A.pull (deckMor G f σ) - AddMonoidHom.id (A.obj X)) (v.app X).ker) ∧
    (∀ b : A.obj Y, v.app Y b = 0 →
      ∃ a : A.obj X, v.app X a = 0 ∧ A.push f a = b)

/-- The strengthened package preserves every original Exercise-18 hypothesis. -/
theorem hyp18All_imp_hyp18
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (h : Hyp18All G d hd Zmod A v) : Hyp18 G d hd Zmod A v := h.1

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

/-- The **strengthened Exercise-19 hypothesis** (NT-0319 second-round repair,
2026-10-23): for every Galois map `f : X → Y` (no cyclicity restriction on the
deck group), the norm index equals `#(deck)^ab` — the book's actual formula
`#A(Y)/f_*A(X) = #G(X|Y)^ab`, which the `Hyp19` formalization narrowed to the
fiber cardinality (equal only for cyclic deck groups) — and the push kernel is
the norm-relations subgroup generated by all `(σ* − 1)`. `Hyp19All → Hyp19` is
verified in `.workspace/tmp/NT0319LRepairSpec.lean` (`hyp19All_imp_hyp19`);
the A5-counterexample to the twice-narrowed form is gate-verified dead under
`Hyp19All` (`.workspace/tmp/NT0319LModelDeath.lean`, `augmented_not_hyp19All`).
Audit: metadata/NT-0319-source-audit.md. -/
def Hyp19All (A : GModulation G) : Prop :=
  ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
    (A.push f).range.index = Nat.card (Abelianization ↥(deck G f)) ∧
      (A.push f).ker =
        ⨆ (σ : ↥(deck G f)),
          ((A.pull (deckMor G f σ)) - AddMonoidHom.id (A.obj X)).range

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
