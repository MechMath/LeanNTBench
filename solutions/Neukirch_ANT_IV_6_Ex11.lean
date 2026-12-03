import Common.ClassField.OrbitDoubleFunctor
import Mathlib.GroupTheory.DoubleCoset


namespace Neukirch_ANT_IV_6_Ex11
namespace Sec6B.IV_6_ex11

open CategoryTheory LeanNTBench.ClassField
open LeanNTBench.ClassField.Sec6B.IV_6_common
open OrbitFunctor
open LeanNTBench.ClassField.Sec6B.IV_6_ex20

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-! Proof-local dependent finite push, adapted from the original
`Common.ClassField.FiniteOrbitPush` development. -/
private noncomputable def localFiniteDependentPush {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (p : ∀ i, A i →+ B (f i)) :
    (∀ i, A i) →+ ∀ j, B j := by
  classical
  exact
    { toFun := fun a j => ∑ i, if h : f i = j then h ▸ p i (a i) else 0
      map_zero' := by
        funext j
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with h
        · subst j; exact map_zero _
        · rfl
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · subst j; exact map_add _ _ _
        · simp }

private theorem localFiniteDependentPush_at_of_injective {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (hf : Function.Injective f)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (i : I) :
    localFiniteDependentPush A B f p a (f i) = p i (a i) := by
  classical
  unfold localFiniteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact dif_neg (fun h => hji (hf h))
  · simp

private theorem localFiniteDependentPush_eq_zero {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (j : J)
    (h : ∀ i, f i ≠ j) : localFiniteDependentPush A B f p a j = 0 := by
  classical
  unfold localFiniteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  exact dif_neg (h i)

private theorem localFiniteDependentPush_congr {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f g : I → J)
    {p : ∀ i, A i →+ B (f i)} {q : ∀ i, A i →+ B (g i)}
    (h : f = g) (hp : HEq p q) :
    localFiniteDependentPush A B f p = localFiniteDependentPush A B g q := by
  subst g
  cases hp
  rfl

private theorem localFiniteDependentPush_comp {I J K : Type*} [Fintype I] [Fintype J]
    (A : I → Type*) (B : J → Type*) (C : K → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ j, AddCommMonoid (B j)] [∀ k, AddCommMonoid (C k)]
    (f : I → J) (g : J → K) (p : ∀ i, A i →+ B (f i)) (q : ∀ j, B j →+ C (g j)) :
    (localFiniteDependentPush B C g q).comp (localFiniteDependentPush A B f p) =
      localFiniteDependentPush A C (g ∘ f) (fun i => (q (f i)).comp (p i)) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext k
  simp only [localFiniteDependentPush, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Function.comp_apply]
  have hs (j : J) :
      (if h : g j = k then h ▸ q j (∑ i, if h : f i = j then h ▸ p i (a i) else 0) else 0) =
      ∑ i, if h : g j = k then h ▸ q j (if h : f i = j then h ▸ p i (a i) else 0) else 0 := by
    split_ifs with h
    · subst k; exact map_sum _ _ _
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · by_cases h : g (f i) = k
    · subst k
      simp only
      rfl
    · simp [h]
  · intro j _ hji
    by_cases h : g j = k
    · subst k; simp [Ne.symm hji]
    · simp [h]
  · simp

private theorem sum_apply_localFiniteDependentPush {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Type*) (B : J → Type*) (C : Type*)
    [∀ i, AddCommMonoid (A i)] [∀ j, AddCommMonoid (B j)] [AddCommMonoid C]
    (f : I → J) (p : ∀ i, A i →+ B (f i)) (q : ∀ j, B j →+ C)
    (a : ∀ i, A i) :
    ∑ j, q j (localFiniteDependentPush A B f p a j) =
      ∑ i, q (f i) (p i (a i)) := by
  classical
  simp only [localFiniteDependentPush, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private abbrev OrbitIndex (X : BSet G) :=
  MulAction.orbitRel.Quotient G X.carrier

private instance (X : BSet G) : Finite (OrbitIndex X) :=
  Finite.of_surjective (fun x : X.carrier => Quotient.mk'' x)
    Quotient.mk''_surjective

private noncomputable def orbitAnchor (X : BSet G) (i : OrbitIndex X) : X.carrier :=
  Quotient.out i

private theorem orbitAnchor_tag (X : BSet G) (i : OrbitIndex X) :
    (Quotient.mk'' (orbitAnchor X i) : OrbitIndex X) = i :=
  Quotient.out_eq' i

private def orbitStabilizer (X : BSet G) (i : OrbitIndex X) : OpenSubgroup G where
  carrier := {g : G | g • orbitAnchor X i = orbitAnchor X i}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a * b) • orbitAnchor X i = orbitAnchor X i
    rw [mul_smul, hb, ha]
  inv_mem' := by
    intro a ha
    change a⁻¹ • orbitAnchor X i = orbitAnchor X i
    exact (inv_smul_eq_iff).mpr ha.symm
  isOpen' := X.cont (orbitAnchor X i)

private theorem orbitAnchor_mem (X : BSet G) (i : OrbitIndex X) :
    orbitAnchor X i ∈ i.orbit := by
  rw [MulAction.orbitRel.Quotient.mem_orbit]
  exact orbitAnchor_tag X i

private def component (X : BSet G) (i : OrbitIndex X) : Set X.carrier := i.orbit

private theorem component_iff (X : BSet G) (i : OrbitIndex X) (x : X.carrier) :
    x ∈ component X i ↔ (Quotient.mk'' x : OrbitIndex X) = i :=
  MulAction.orbitRel.Quotient.mem_orbit

private theorem orbit_mem_component (X : BSet G) (i : OrbitIndex X)
    (x : X.carrier) (hx : x ∈ MulAction.orbit G (orbitAnchor X i)) :
    x ∈ component X i := by
  obtain ⟨g, rfl⟩ := hx
  exact (component_iff X i _).mpr
    ((show (Quotient.mk'' (g • orbitAnchor X i) : OrbitIndex X) =
      Quotient.mk'' (orbitAnchor X i) from Quotient.sound' ⟨g, rfl⟩).trans
        (orbitAnchor_tag X i))

private noncomputable def orbitDecomposition (X : BSet G) :
    X.carrier ≃ Σ i : OrbitIndex X, (orbit G (orbitStabilizer X i)).carrier :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X.carrier

private noncomputable def extensionObj (A : DoubleFunctor G) (X : BSet G) :
    AddCommGrpCat.{u} :=
  AddCommGrpCat.of (∀ i : OrbitIndex X, A.obj (orbitStabilizer X i))

private noncomputable def orbitMap {X Y : BSet G} (f : X ⟶ Y) (i : OrbitIndex X) : OrbitIndex Y :=
  Quotient.mk'' (f.1 (orbitAnchor X i))

private theorem orbitMap_smul {X Y : BSet G} (f : X ⟶ Y) (i : OrbitIndex X) (g : G) :
    (Quotient.mk'' (f.1 (g • orbitAnchor X i)) : OrbitIndex Y) = orbitMap f i := by
  rw [f.2]
  apply Quotient.sound
  exact ⟨g, rfl⟩

private theorem orbitMap_eq {X Y : BSet G} (f : X ⟶ Y) (i : OrbitIndex X) (x : X.carrier)
    (hx : (Quotient.mk'' x : OrbitIndex X) = i) :
    (Quotient.mk'' (f.1 x) : OrbitIndex Y) = orbitMap f i := by
  have ho : x ∈ MulAction.orbit G (orbitAnchor X i) := by
    rw [← MulAction.orbitRel.Quotient.orbit_mk, orbitAnchor_tag]
    exact (component_iff X i x).mpr hx
  obtain ⟨g, rfl⟩ := ho
  exact orbitMap_smul f i g

private theorem orbitMap_id (X : BSet G) (i : OrbitIndex X) :
    orbitMap (𝟙 X) i = i :=
  orbitAnchor_tag X i

private theorem orbitMap_comp {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : OrbitIndex X) :
    orbitMap (f ≫ g) i = orbitMap g (orbitMap f i) := by
  change (Quotient.mk'' (g.1 (f.1 (orbitAnchor X i))) : OrbitIndex Z) =
    orbitMap g (orbitMap f i)
  exact orbitMap_eq g (orbitMap f i) (f.1 (orbitAnchor X i)) rfl

private noncomputable def orbitComponentMor {X Y : BSet G} (f : X ⟶ Y)
    (i : OrbitIndex X) :
    orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y (orbitMap f i)) := by
  let x := orbitAnchor X i
  let j := orbitMap f i
  let y := orbitAnchor Y j
  have hmem (q : (orbit G (orbitStabilizer X i)).carrier) :
      f.1 (MulAction.ofQuotientStabilizer G x q) ∈ MulAction.orbit G y := by
    rw [← MulAction.orbitRel.Quotient.orbit_mk]
    apply (MulAction.orbitRel.Quotient.mem_orbit).mpr
    have h := orbitMap_eq f i (MulAction.ofQuotientStabilizer G x q) (by
      induction q using Quotient.inductionOn' with | _ g =>
      change (Quotient.mk'' (g • x) : OrbitIndex X) = i
      exact ((show (Quotient.mk'' (g • x) : OrbitIndex X) = Quotient.mk'' x from
        Quotient.sound' ⟨g, rfl⟩).trans (orbitAnchor_tag X i)))
    exact h.trans (orbitAnchor_tag Y j).symm
  let ψ : (orbit G (orbitStabilizer X i)).carrier →
      (orbit G (orbitStabilizer Y j)).carrier := fun q =>
    (MulAction.orbitEquivQuotientStabilizer G y) ⟨
      f.1 (MulAction.ofQuotientStabilizer G x q), hmem q⟩
  have hψ (q : (orbit G (orbitStabilizer X i)).carrier) :
      MulAction.ofQuotientStabilizer G y (ψ q) =
        f.1 (MulAction.ofQuotientStabilizer G x q) := by
    exact congrArg Subtype.val
      ((MulAction.orbitEquivQuotientStabilizer G y).symm_apply_apply
        ⟨f.1 (MulAction.ofQuotientStabilizer G x q), hmem q⟩)
  exact ⟨ψ, by
    intro g q
    apply MulAction.injective_ofQuotientStabilizer G y
    change (MulAction.ofQuotientStabilizer G y (ψ (g • q))) =
      MulAction.ofQuotientStabilizer G y (g • ψ q)
    calc
      _ = f.1 (MulAction.ofQuotientStabilizer G x (g • q)) := hψ (g • q)
      _ = g • f.1 (MulAction.ofQuotientStabilizer G x q) := by
        calc
          _ = f.1 (g • MulAction.ofQuotientStabilizer G x q) :=
            congrArg f.1 (MulAction.ofQuotientStabilizer_smul G x g q)
          _ = _ := f.2 g _
      _ = MulAction.ofQuotientStabilizer G y (g • ψ q) := by
        exact (congrArg (g • ·) (hψ q)).symm.trans
          (MulAction.ofQuotientStabilizer_smul G y g (ψ q)).symm
    ⟩

private theorem orbitComponentMor_ofQuotient {X Y : BSet G} (f : X ⟶ Y)
    (i : OrbitIndex X) (q : (orbit G (orbitStabilizer X i)).carrier) :
    MulAction.ofQuotientStabilizer G (orbitAnchor Y (orbitMap f i))
        ((orbitComponentMor f i).1 q) =
      f.1 (MulAction.ofQuotientStabilizer G (orbitAnchor X i) q) := by
  unfold orbitComponentMor
  dsimp only
  exact congrArg Subtype.val
    ((MulAction.orbitEquivQuotientStabilizer G (orbitAnchor Y (orbitMap f i))).symm_apply_apply _)

private theorem orbitPoint_heq (X : BSet G) {j k : OrbitIndex X} (h : j = k)
    (qj : (orbit G (orbitStabilizer X j)).carrier)
    (qk : (orbit G (orbitStabilizer X k)).carrier)
    (hv : HEq (MulAction.ofQuotientStabilizer G (orbitAnchor X j) qj)
      (MulAction.ofQuotientStabilizer G (orbitAnchor X k) qk)) : HEq qj qk := by
  subst k
  apply heq_of_eq
  apply MulAction.injective_ofQuotientStabilizer G (orbitAnchor X j)
  exact eq_of_heq hv

private theorem orbitMor_heq {X Y : BSet G} (i : OrbitIndex X)
    {j k : OrbitIndex Y} (h : j = k)
    (f : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y j))
    (g : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y k))
    (hv : ∀ q, HEq (f.1 q) (g.1 q)) : HEq f g := by
  subst k
  apply heq_of_eq
  apply Subtype.ext
  funext q
  exact eq_of_heq (hv q)

private theorem orbitComponentMor_id (X : BSet G) (i : OrbitIndex X) :
    HEq (orbitComponentMor (𝟙 X) i) (𝟙 (orbit G (orbitStabilizer X i))) := by
  apply orbitMor_heq i (orbitMap_id X i)
  intro q
  apply orbitPoint_heq X (orbitMap_id X i)
  apply heq_of_eq
  rw [orbitComponentMor_ofQuotient]
  rfl

private theorem orbitComponentMor_comp {X Y Z : BSet G} (f : X ⟶ Y)
    (g : Y ⟶ Z) (i : OrbitIndex X) :
    HEq (orbitComponentMor f i ≫ orbitComponentMor g (orbitMap f i))
      (orbitComponentMor (f ≫ g) i) := by
  apply orbitMor_heq i (orbitMap_comp f g i).symm
  intro q
  apply orbitPoint_heq Z (orbitMap_comp f g i).symm
  apply heq_of_eq
  change MulAction.ofQuotientStabilizer G _
      ((orbitComponentMor g (orbitMap f i)).1 ((orbitComponentMor f i).1 q)) = _
  rw [orbitComponentMor_ofQuotient, orbitComponentMor_ofQuotient,
    orbitComponentMor_ofQuotient]
  rfl

private theorem orbitPull_apply_congr (A : DoubleFunctor G) {X Y : BSet G}
    (i : OrbitIndex X) {j k : OrbitIndex Y} (h : j = k)
    (m : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y j))
    (n : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y k))
    (hm : HEq m n) (a : ∀ l : OrbitIndex Y, A.obj (orbitStabilizer Y l)) :
    A.pull m (a j) = A.pull n (a k) := by
  subst k
  have he : m = n := eq_of_heq hm
  subst n
  rfl

private theorem orbitPush_map_congr (A : DoubleFunctor G) {X Y : BSet G}
    (i : OrbitIndex X) {j k : OrbitIndex Y} (h : j = k)
    (m : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y j))
    (n : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y k))
    (hm : HEq m n) : HEq (A.push m) (A.push n) := by
  subst k
  have he : m = n := eq_of_heq hm
  subst n
  rfl

private theorem orbitPush_apply_congr (A : DoubleFunctor G) {X Y : BSet G}
    (i : OrbitIndex X) {j k : OrbitIndex Y} (h : j = k)
    (m : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y j))
    (n : orbit G (orbitStabilizer X i) ⟶ orbit G (orbitStabilizer Y k))
    (hm : HEq m n) (x : A.obj (orbitStabilizer X i)) :
    HEq (A.push m x) (A.push n x) := by
  subst k
  have he : m = n := eq_of_heq hm
  subst n
  rfl

private noncomputable def extensionPull (A : DoubleFunctor G) {X Y : BSet G}
    (f : X ⟶ Y) : extensionObj A Y →+ extensionObj A X where
  toFun a i := A.pull (orbitComponentMor f i) (a (orbitMap f i))
  map_zero' := by funext i; exact map_zero _
  map_add' a b := by funext i; exact map_add _ _ _

private noncomputable def extensionPush (A : DoubleFunctor G) {X Y : BSet G}
    (f : X ⟶ Y) : extensionObj A X →+ extensionObj A Y := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  exact localFiniteDependentPush
    (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
    (fun j : OrbitIndex Y => A.obj (orbitStabilizer Y j))
    (orbitMap f) (fun i => A.push (orbitComponentMor f i))

private theorem extensionPull_id (A : DoubleFunctor G) (X : BSet G) :
    extensionPull A (𝟙 X) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  funext i
  change A.pull (orbitComponentMor (𝟙 X) i) (a (orbitMap (𝟙 X) i)) = a i
  have hi := orbitMap_id X i
  have hm := orbitComponentMor_id X i
  calc
    _ = A.pull (𝟙 (orbit G (orbitStabilizer X i))) (a i) :=
      orbitPull_apply_congr A i hi _ _ hm a
    _ = a i := by rw [A.pull_id]; rfl

private theorem extensionPull_comp (A : DoubleFunctor G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    extensionPull A (f ≫ g) = (extensionPull A f).comp (extensionPull A g) := by
  apply AddMonoidHom.ext
  intro a
  funext i
  change A.pull (orbitComponentMor (f ≫ g) i) (a (orbitMap (f ≫ g) i)) =
    A.pull (orbitComponentMor f i)
      (A.pull (orbitComponentMor g (orbitMap f i)) (a (orbitMap g (orbitMap f i))))
  have hi := orbitMap_comp f g i
  have hm := orbitComponentMor_comp f g i
  calc
    _ = A.pull (orbitComponentMor f i ≫ orbitComponentMor g (orbitMap f i))
        (a (orbitMap g (orbitMap f i))) :=
      (orbitPull_apply_congr A i hi _ _ hm.symm a)
    _ = _ := by rw [A.pull_comp]; rfl

private theorem extensionPush_id (A : DoubleFunctor G) (X : BSet G) :
    extensionPush A (𝟙 X) = AddMonoidHom.id _ := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  apply AddMonoidHom.ext
  intro a
  funext i
  change localFiniteDependentPush
      (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
      (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
      (orbitMap (𝟙 X)) (fun i => A.push (orbitComponentMor (𝟙 X) i)) a i = a i
  rw [← orbitMap_id X i]
  rw [localFiniteDependentPush_at_of_injective]
  · have hp := orbitPush_apply_congr A i (orbitMap_id X i)
      _ _ (orbitComponentMor_id X i) (a i)
    have hid : A.push (𝟙 (orbit G (orbitStabilizer X i))) (a i) = a i := by
      rw [A.push_id]; rfl
    exact eq_of_heq ((hp.trans (heq_of_eq hid)).trans
      (congr_arg_heq a (orbitMap_id X i).symm))
  · intro j k hjk
    simpa only [orbitMap_id] using hjk

private theorem extensionPush_comp (A : DoubleFunctor G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    extensionPush A (f ≫ g) = (extensionPush A g).comp (extensionPush A f) := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  letI : Fintype (OrbitIndex Y) := Fintype.ofFinite _
  unfold extensionPush
  calc
    _ = localFiniteDependentPush
        (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
        (fun k : OrbitIndex Z => A.obj (orbitStabilizer Z k))
        (orbitMap g ∘ orbitMap f)
        (fun i => (A.push (orbitComponentMor g (orbitMap f i))).comp
          (A.push (orbitComponentMor f i))) := by
      apply localFiniteDependentPush_congr
      · funext i
        exact orbitMap_comp f g i
      · apply Function.hfunext rfl
        intro i j hij
        have hi : i = j := eq_of_heq hij
        subst j
        have hm := orbitComponentMor_comp f g i
        have hp := orbitPush_map_congr A i (orbitMap_comp f g i)
          (orbitComponentMor (f ≫ g) i)
          (orbitComponentMor f i ≫ orbitComponentMor g (orbitMap f i)) hm.symm
        have hc := A.push_comp (orbitComponentMor f i)
          (orbitComponentMor g (orbitMap f i))
        exact hp.trans (heq_of_eq hc)
    _ = _ := (localFiniteDependentPush_comp
      (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
      (fun j : OrbitIndex Y => A.obj (orbitStabilizer Y j))
      (fun k : OrbitIndex Z => A.obj (orbitStabilizer Z k))
      (orbitMap f) (orbitMap g)
      (fun i => A.push (orbitComponentMor f i))
      (fun j => A.push (orbitComponentMor g j))).symm

private theorem orbitMap_injective_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) : Function.Injective (orbitMap f) := by
  intro i j hij
  rw [← orbitAnchor_tag X i, ← orbitAnchor_tag X j]
  apply Quotient.sound
  obtain ⟨g, hg⟩ := Quotient.exact hij
  exact ⟨g, hf ((f.2 g (orbitAnchor X j)).trans hg)⟩

private theorem orbitStabilizer_eq_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) = MulAction.stabilizer G x := by
  ext g
  change g • f.1 x = f.1 x ↔ g • x = x
  rw [← f.2]
  exact hf.eq_iff

private theorem orbitComponentMor_bijective_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (i : OrbitIndex X) :
    Function.Bijective (orbitComponentMor f i).1 := by
  constructor
  · intro q r hqr
    apply MulAction.injective_ofQuotientStabilizer G (orbitAnchor X i)
    apply hf
    rw [← orbitComponentMor_ofQuotient, ← orbitComponentMor_ofQuotient, hqr]
  · intro q
    let x := orbitAnchor X i
    let y := orbitAnchor Y (orbitMap f i)
    have hy : MulAction.orbitRel G Y.carrier (f.1 x) y := by
      apply Quotient.exact
      change orbitMap f i = (Quotient.mk'' y : OrbitIndex Y)
      exact (orbitAnchor_tag Y (orbitMap f i)).symm
    obtain ⟨s, hs⟩ := hy
    induction q using Quotient.inductionOn' with | _ g =>
      have hsource : s⁻¹ • f.1 x = y := by
        rw [← hs, inv_smul_smul]
      have htarget : g • y = f.1 ((g * s⁻¹) • x) := by
        rw [f.2, mul_smul, hsource]
      let r : (orbit G (orbitStabilizer X i)).carrier := QuotientGroup.mk (g * s⁻¹)
      refine ⟨r, ?_⟩
      apply MulAction.injective_ofQuotientStabilizer G y
      rw [orbitComponentMor_ofQuotient]
      change f.1 ((g * s⁻¹) • x) = g • y
      exact htarget.symm

private theorem orbitComponentMor_inverse_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (i : OrbitIndex X) :
    ∃ g : orbit G (orbitStabilizer Y (orbitMap f i)) ⟶
        orbit G (orbitStabilizer X i),
      orbitComponentMor f i ≫ g = 𝟙 _ ∧ g ≫ orbitComponentMor f i = 𝟙 _ := by
  let e := Equiv.ofBijective (orbitComponentMor f i).1
    (orbitComponentMor_bijective_of_injective f hf i)
  have he (s : G) (q) : e.symm (s • q) = s • e.symm q := by
    apply e.injective
    rw [e.apply_symm_apply]
    change s • q = (orbitComponentMor f i).1 (s • e.symm q)
    rw [(orbitComponentMor f i).2]
    exact congrArg (s • ·) (e.apply_symm_apply q).symm
  let g : orbit G (orbitStabilizer Y (orbitMap f i)) ⟶
      orbit G (orbitStabilizer X i) := ⟨e.symm, he⟩
  exact ⟨g, by apply Subtype.ext; funext q; exact e.symm_apply_apply q,
    by apply Subtype.ext; funext q; exact e.apply_symm_apply q⟩

private theorem orbitComponentPull_bijective_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1)
    (i : OrbitIndex X) : Function.Bijective (A.pull (orbitComponentMor f i)) := by
  obtain ⟨g, hfg, hgf⟩ := orbitComponentMor_inverse_of_injective f hf i
  have hp := A.inverse (orbitComponentMor f i) g hfg hgf
  rw [hp]
  constructor
  · intro a b hab
    have h := congrArg (A.push (orbitComponentMor f i)) hab
    have hh : A.push (orbitComponentMor f i) ((A.push g) a) = a := by
      have hc := A.push_comp g (orbitComponentMor f i)
      have he : (A.push (orbitComponentMor f i)).comp (A.push g) = AddMonoidHom.id _ := by
        rw [← hc, hgf, A.push_id]
      exact DFunLike.congr_fun he a
    have hhb : A.push (orbitComponentMor f i) ((A.push g) b) = b := by
      have hc := A.push_comp g (orbitComponentMor f i)
      have he : (A.push (orbitComponentMor f i)).comp (A.push g) = AddMonoidHom.id _ := by
        rw [← hc, hgf, A.push_id]
      exact DFunLike.congr_fun he b
    exact hh.symm.trans (h.trans hhb)
  · intro b
    refine ⟨A.push (orbitComponentMor f i) b, ?_⟩
    change A.push g (A.push (orbitComponentMor f i) b) = b
    have hc := A.push_comp (orbitComponentMor f i) g
    exact DFunLike.congr_fun (by simpa only [hfg, A.push_id] using hc) b |>.symm

private theorem orbitComponentPullPush_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1)
    (i : OrbitIndex X) :
    (A.pull (orbitComponentMor f i)).comp (A.push (orbitComponentMor f i)) =
      AddMonoidHom.id _ := by
  obtain ⟨g, hfg, hgf⟩ := orbitComponentMor_inverse_of_injective f hf i
  rw [A.inverse (orbitComponentMor f i) g hfg hgf]
  rw [← A.push_comp, hfg, A.push_id]

private theorem orbitComponentPushPull_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1)
    (i : OrbitIndex X) :
    (A.push (orbitComponentMor f i)).comp (A.pull (orbitComponentMor f i)) =
      AddMonoidHom.id _ := by
  obtain ⟨g, hfg, hgf⟩ := orbitComponentMor_inverse_of_injective f hf i
  rw [A.inverse (orbitComponentMor f i) g hfg hgf]
  rw [← A.push_comp, hgf, A.push_id]

private theorem extensionPush_at_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : extensionObj A X) (i : OrbitIndex X) :
    extensionPush A f a (orbitMap f i) = A.push (orbitComponentMor f i) (a i) := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  unfold extensionPush
  exact localFiniteDependentPush_at_of_injective _ _ _
    (orbitMap_injective_of_injective f hf) _ a i

private theorem extensionPushPull_at_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : extensionObj A Y) (i : OrbitIndex X) :
    extensionPush A f (extensionPull A f a) (orbitMap f i) = a (orbitMap f i) := by
  rw [extensionPush_at_of_injective A f hf]
  exact DFunLike.congr_fun (orbitComponentPushPull_of_injective A f hf i) _

private theorem extensionPullPush_of_injective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1) :
    (extensionPull A f).comp (extensionPush A f) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  funext i
  change A.pull (orbitComponentMor f i)
    (extensionPush A f a (orbitMap f i)) = a i
  rw [extensionPush_at_of_injective A f hf]
  exact DFunLike.congr_fun (orbitComponentPullPush_of_injective A f hf i) (a i)


private theorem extensionPushPull_of_bijective (A : DoubleFunctor G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Bijective f.1) :
    (extensionPush A f).comp (extensionPull A f) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  funext j
  let y := orbitAnchor Y j
  obtain ⟨x, hx⟩ := hf.2 y
  let i : OrbitIndex X := Quotient.mk'' x
  have hij : orbitMap f i = j := by
    have ht := orbitMap_eq f i x rfl
    exact ht.symm.trans ((congrArg Quotient.mk'' hx).trans (orbitAnchor_tag Y j))
  rw [← hij]
  exact extensionPushPull_at_of_injective A f hf.1 a i

private theorem orbitMap_disjoint {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j)
    (a : OrbitIndex X) (b : OrbitIndex Y) : orbitMap i a ≠ orbitMap j b := by
  intro hab
  obtain ⟨s, hs⟩ := Quotient.exact hab
  exact h.2.2.2 (orbitAnchor X a) (s • orbitAnchor Y b)
    ((j.2 s (orbitAnchor Y b)).trans hs).symm

private theorem orbitMap_cover {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j)
    (o : OrbitIndex Z) :
    (∃ a, orbitMap i a = o) ∨ (∃ b, orbitMap j b = o) := by
  have htag := orbitAnchor_tag Z o
  obtain (⟨x, hx⟩ | ⟨y, hy⟩) := h.2.2.1 (orbitAnchor Z o)
  · refine Or.inl ⟨Quotient.mk'' x, ?_⟩
    change orbitMap i (Quotient.mk'' x) = o
    calc
      _ = Quotient.mk'' (i.1 x) := orbitMap_eq i _ x rfl |>.symm
      _ = o := (congrArg Quotient.mk'' hx).trans htag
  · refine Or.inr ⟨Quotient.mk'' y, ?_⟩
    change orbitMap j (Quotient.mk'' y) = o
    calc
      _ = Quotient.mk'' (j.1 y) := orbitMap_eq j _ y rfl |>.symm
      _ = o := (congrArg Quotient.mk'' hy).trans htag

private noncomputable def orbitIndexDisjointEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    OrbitIndex X ⊕ OrbitIndex Y ≃ OrbitIndex Z :=
  Equiv.ofBijective (Sum.elim (orbitMap i) (orbitMap j)) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (orbitMap_injective_of_injective i h.1 hab)
        | inr b => exact False.elim (orbitMap_disjoint i j h a b hab)
      | inr a =>
        cases b with
        | inl b => exact False.elim (orbitMap_disjoint i j h b a hab.symm)
        | inr b => exact congrArg Sum.inr (orbitMap_injective_of_injective j h.2.1 hab)
    · intro z
      obtain (⟨a, ha⟩ | ⟨b, hb⟩) := orbitMap_cover i j h z
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩)

private theorem extensionAdditive (A : DoubleFunctor G) {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun c : extensionObj A Z =>
      (extensionPull A i c, extensionPull A j c)) := by
  let e := orbitIndexDisjointEquiv i j h
  let P := fun o : OrbitIndex Z => A.obj (orbitStabilizer Z o)
  let ex : (∀ o : OrbitIndex X, P (orbitMap i o)) ≃ extensionObj A X :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (A.pull (orbitComponentMor i o))
      (orbitComponentPull_bijective_of_injective A i h.1 o))
  let ey : (∀ o : OrbitIndex Y, P (orbitMap j o)) ≃ extensionObj A Y :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (A.pull (orbitComponentMor j o))
      (orbitComponentPull_bijective_of_injective A j h.2.1 o))
  let es : (∀ o : OrbitIndex Z, P o) ≃
      (∀ a : OrbitIndex X ⊕ OrbitIndex Y, P (e a)) :=
    (Equiv.piCongrLeft (fun o => (P o : Type u)) e).symm
  let ep : (∀ a : OrbitIndex X ⊕ OrbitIndex Y, P (e a)) ≃
      (∀ o : OrbitIndex X, P (orbitMap i o)) ×
        (∀ o : OrbitIndex Y, P (orbitMap j o)) :=
    Equiv.sumPiEquivProdPi (fun o => P (e o))
  exact ((es.trans ep).trans (Equiv.prodCongr ex ey)).bijective

private def ExtensionMackey (A : DoubleFunctor G) : Prop :=
  ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
    (extensionPush A f').comp (extensionPull A g') =
      (extensionPull A g).comp (extensionPush A f)

private noncomputable def extensionModulation (A : DoubleFunctor G)
    (hm : ExtensionMackey A) : GModulation G where
  obj := extensionObj A
  pull := extensionPull A
  push := extensionPush A
  pull_id := extensionPull_id A
  push_id := extensionPush_id A
  pull_comp := extensionPull_comp A
  push_comp := extensionPush_comp A
  additive := extensionAdditive A
  mackey := hm

private noncomputable def orbitSubobject (X : BSet G) (o : OrbitIndex X) : BSet G where
  carrier := MulAction.orbit G (orbitAnchor X o)
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

private def orbitSubobjectInclusion (X : BSet G) (o : OrbitIndex X) :
    orbitSubobject X o ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

private theorem orbitSubobjectInclusion_injective (X : BSet G) (o : OrbitIndex X) :
    Function.Injective (orbitSubobjectInclusion X o).1 := Subtype.val_injective

private theorem orbitSubobjectInclusion_index (X : BSet G) (o : OrbitIndex X)
    (p : OrbitIndex (orbitSubobject X o)) : orbitMap (orbitSubobjectInclusion X o) p = o := by
  unfold orbitMap
  exact (component_iff X o _).mp (show
    (orbitAnchor (orbitSubobject X o) p).1 ∈ component X o from
      orbit_mem_component X o _ (orbitAnchor (orbitSubobject X o) p).2)

private theorem orbitSubobject_connected (X : BSet G) (o : OrbitIndex X) :
    IsConn G (orbitSubobject X o) := by
  constructor
  · exact ⟨⟨orbitAnchor X o, MulAction.mem_orbit_self _⟩⟩
  · intro a b
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    refine ⟨t * s⁻¹, Subtype.ext ?_⟩
    change (t * s⁻¹) • a.1 = b.1
    rw [mul_smul, ← hs, inv_smul_smul]
    exact ht

private def orbitSubobjectMap {X Y : BSet G} (f : X ⟶ Y) (o : OrbitIndex X) :
    orbitSubobject X o ⟶ orbitSubobject Y (orbitMap f o) :=
  ⟨fun x => ⟨f.1 x.1, by
      change f.1 x.1 ∈ MulAction.orbit G (orbitAnchor Y (orbitMap f o))
      have hx : (Quotient.mk'' x.1 : OrbitIndex X) = o :=
        (component_iff X o _).mp (orbit_mem_component X o _ x.2)
      have hf := orbitMap_eq f o x.1 hx
      rw [← MulAction.orbitRel.Quotient.orbit_mk]
      exact (MulAction.orbitRel.Quotient.mem_orbit).mpr
        (hf.trans (orbitAnchor_tag Y (orbitMap f o)).symm)⟩,
    fun s x => Subtype.ext (f.2 s x.1)⟩

private theorem orbitSubobjectMap_square {X Y : BSet G} (f : X ⟶ Y)
    (o : OrbitIndex X) :
    orbitSubobjectMap f o ≫ orbitSubobjectInclusion Y (orbitMap f o) =
      orbitSubobjectInclusion X o ≫ f := rfl

private theorem extensionPullInclusions_ext (A : DoubleFunctor G)
    (X : BSet G) (a b : extensionObj A X)
    (h : ∀ o : OrbitIndex X,
      extensionPull A (orbitSubobjectInclusion X o) a =
        extensionPull A (orbitSubobjectInclusion X o) b) : a = b := by
  funext o
  let p : OrbitIndex (orbitSubobject X o) :=
    Quotient.mk'' (⟨orbitAnchor X o, MulAction.mem_orbit_self _⟩ :
      (orbitSubobject X o).carrier)
  let inc := orbitSubobjectInclusion X o
  have hi : orbitMap inc p = o := orbitSubobjectInclusion_index X o p
  have hp := congrArg (fun z => z p) (h o)
  change A.pull (orbitComponentMor inc p) (a (orbitMap inc p)) =
    A.pull (orbitComponentMor inc p) (b (orbitMap inc p)) at hp
  have hinj := (orbitComponentPull_bijective_of_injective A inc
    (orbitSubobjectInclusion_injective X o) p).1
  exact hi ▸ hinj hp

private theorem orbitIndex_subsingleton_of_connected (X : BSet G)
    (hX : IsConn G X) : Subsingleton (OrbitIndex X) := by
  constructor
  intro a b
  rw [← orbitAnchor_tag X a, ← orbitAnchor_tag X b]
  obtain ⟨s, hs⟩ := hX.2 (orbitAnchor X b) (orbitAnchor X a)
  exact Quotient.sound' ⟨s, hs⟩

private theorem orbit_connected (U : OpenSubgroup G) : IsConn G (orbit G U) := by
  constructor
  · exact ⟨(QuotientGroup.mk 1 : G ⧸ U.toSubgroup)⟩
  · intro a b
    induction a using Quotient.inductionOn' with | _ s =>
      induction b using Quotient.inductionOn' with | _ t =>
        refine ⟨t * s⁻¹, ?_⟩
        change (QuotientGroup.mk ((t * s⁻¹) * s) : G ⧸ U.toSubgroup) =
          QuotientGroup.mk t
        congr 1
        group

private noncomputable def connectedOrbitEvaluation (A : DoubleFunctor G)
    (X : BSet G) (hX : IsConn G X) (i : OrbitIndex X) :
    extensionObj A X ≃+ A.obj (orbitStabilizer X i) := by
  letI : Subsingleton (OrbitIndex X) := orbitIndex_subsingleton_of_connected X hX
  letI : Unique (OrbitIndex X) := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  exact AddEquiv.piUnique (fun i => A.obj (orbitStabilizer X i))

private noncomputable def orbitPresentation (U : OpenSubgroup G) (i : OrbitIndex (orbit G U)) :
    orbit G (orbitStabilizer (orbit G U) i) ⟶ orbit G U :=
  ⟨MulAction.ofQuotientStabilizer G (orbitAnchor (orbit G U) i),
    fun s q => MulAction.ofQuotientStabilizer_smul G _ s q⟩

private theorem orbitPresentation_bijective (U : OpenSubgroup G)
    (i : OrbitIndex (orbit G U)) : Function.Bijective (orbitPresentation U i).1 := by
  constructor
  · exact MulAction.injective_ofQuotientStabilizer G _
  · intro y
    obtain ⟨s, hs⟩ := (orbit_connected U).2 (orbitAnchor (orbit G U) i) y
    refine ⟨QuotientGroup.mk s, ?_⟩
    exact hs

private noncomputable def orbitPresentationInverse (U : OpenSubgroup G)
    (i : OrbitIndex (orbit G U)) :
    orbit G U ⟶ orbit G (orbitStabilizer (orbit G U) i) := by
  let e := Equiv.ofBijective (orbitPresentation U i).1
    (orbitPresentation_bijective U i)
  have he (s : G) (q) : e.symm (s • q) = s • e.symm q := by
    apply e.injective
    rw [e.apply_symm_apply]
    change s • q = (orbitPresentation U i).1 (s • e.symm q)
    rw [(orbitPresentation U i).2]
    exact congrArg (s • ·) (e.apply_symm_apply q).symm
  exact ⟨e.symm, he⟩

private theorem orbitPresentationInverse_left (U : OpenSubgroup G)
    (i : OrbitIndex (orbit G U)) :
    orbitPresentation U i ≫ orbitPresentationInverse U i = 𝟙 _ := by
  apply Subtype.ext
  funext q
  exact (Equiv.ofBijective (orbitPresentation U i).1
    (orbitPresentation_bijective U i)).symm_apply_apply q

private theorem orbitPresentationInverse_right (U : OpenSubgroup G)
    (i : OrbitIndex (orbit G U)) :
    orbitPresentationInverse U i ≫ orbitPresentation U i = 𝟙 _ := by
  apply Subtype.ext
  funext q
  exact (Equiv.ofBijective (orbitPresentation U i).1
    (orbitPresentation_bijective U i)).apply_symm_apply q

private theorem orbitPresentation_natural {U V : OpenSubgroup G}
    (f : orbit G U ⟶ orbit G V) (i : OrbitIndex (orbit G U)) :
    orbitComponentMor f i ≫ orbitPresentation V (orbitMap f i) =
      orbitPresentation U i ≫ f := by
  apply Subtype.ext
  funext q
  exact orbitComponentMor_ofQuotient f i q

private noncomputable def orbitBaseIndex (U : OpenSubgroup G) : OrbitIndex (orbit G U) :=
  Quotient.mk'' (QuotientGroup.mk 1 : G ⧸ U.toSubgroup)

private theorem orbitMap_baseIndex {U V : OpenSubgroup G}
    (f : orbit G U ⟶ orbit G V) :
    orbitMap f (orbitBaseIndex U) = orbitBaseIndex V := by
  letI := orbitIndex_subsingleton_of_connected (orbit G V) (orbit_connected V)
  exact Subsingleton.elim _ _

private noncomputable def extensionOrbitEquiv (A : DoubleFunctor G)
    (U : OpenSubgroup G) : extensionObj A (orbit G U) ≃+ A.obj U := by
  let i : OrbitIndex (orbit G U) :=
    Quotient.mk'' (QuotientGroup.mk 1 : G ⧸ U.toSubgroup)
  let ev := connectedOrbitEvaluation A (orbit G U) (orbit_connected U) i
  let m := orbitPresentation U i
  let n := orbitPresentationInverse U i
  let e : A.obj (orbitStabilizer (orbit G U) i) ≃+ A.obj U :=
    AddEquiv.ofBijective (A.push m) (by
      have hm := A.push_comp m n
      have hn := A.push_comp n m
      rw [orbitPresentationInverse_left] at hm
      rw [orbitPresentationInverse_right] at hn
      constructor
      · intro x y hxy
        have he : (A.push n).comp (A.push m) = AddMonoidHom.id _ := by
          rw [← hm, A.push_id]
        have h := congrArg (A.push n) hxy
        calc
          x = (A.push n) ((A.push m) x) :=
            (DFunLike.congr_fun he x).symm
          _ = (A.push n) ((A.push m) y) := h
          _ = y := DFunLike.congr_fun he y
      · intro y
        refine ⟨A.push n y, ?_⟩
        have he : (A.push m).comp (A.push n) = AddMonoidHom.id _ := by
          rw [← hn, A.push_id]
        exact DFunLike.congr_fun he y)
  exact ev.trans e

private theorem extensionOrbitEquiv_apply (A : DoubleFunctor G)
    (U : OpenSubgroup G) (a : extensionObj A (orbit G U)) :
    extensionOrbitEquiv A U a =
      A.push (orbitPresentation U (orbitBaseIndex U)) (a (orbitBaseIndex U)) := by
  rfl

private theorem extensionPush_at_connected (A : DoubleFunctor G)
    {X Y : BSet G} (hX : IsConn G X) (f : X ⟶ Y)
    (a : extensionObj A X) (i : OrbitIndex X) :
    extensionPush A f a (orbitMap f i) = A.push (orbitComponentMor f i) (a i) := by
  classical
  letI : Subsingleton (OrbitIndex X) := orbitIndex_subsingleton_of_connected X hX
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  change localFiniteDependentPush
    (fun k : OrbitIndex X => A.obj (orbitStabilizer X k))
    (fun j : OrbitIndex Y => A.obj (orbitStabilizer Y j))
    (orbitMap f) (fun k => A.push (orbitComponentMor f k)) a (orbitMap f i) = _
  unfold localFiniteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    exact (hki (Subsingleton.elim k i)).elim
  · simp

private theorem extensionOrbitEquiv_push (A : DoubleFunctor G)
    (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (a : extensionObj A (orbit G U)) :
    extensionOrbitEquiv A V (extensionPush A f a) =
      A.push f (extensionOrbitEquiv A U a) := by
  let i := orbitBaseIndex U
  let j := orbitBaseIndex V
  rw [extensionOrbitEquiv_apply, extensionOrbitEquiv_apply]
  have hji : orbitMap f i = j := orbitMap_baseIndex f
  have hs := extensionPush_at_connected A (orbit_connected U) f a i
  change (A.push (orbitPresentation V j))
      ((extensionPush A f) a j) =
    (A.push f) ((A.push (orbitPresentation U i)) (a i))
  subst j
  rw [← hji] at *
  rw [hs]
  have hn := orbitPresentation_natural f i
  change ((A.push (orbitPresentation V (orbitMap f i))).comp
      (A.push (orbitComponentMor f i))) (a i) =
    ((A.push f).comp (A.push (orbitPresentation U i))) (a i)
  rw [← A.push_comp, hn, A.push_comp]

private theorem extensionOrbitEquiv_pull (A : DoubleFunctor G)
    (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (a : extensionObj A (orbit G V)) :
    extensionOrbitEquiv A U (extensionPull A f a) =
      A.pull f (extensionOrbitEquiv A V a) := by
  let i := orbitBaseIndex U
  let j := orbitBaseIndex V
  rw [extensionOrbitEquiv_apply, extensionOrbitEquiv_apply]
  have hji : orbitMap f i = j := orbitMap_baseIndex f
  change (A.push (orbitPresentation U i))
      ((A.pull (orbitComponentMor f i)) (a (orbitMap f i))) =
    (A.pull f) ((A.push (orbitPresentation V j)) (a j))
  subst j
  rw [← hji]
  let mU := orbitPresentation U i
  let nU := orbitPresentationInverse U i
  let mV := orbitPresentation V (orbitMap f i)
  let nV := orbitPresentationInverse V (orbitMap f i)
  let c := orbitComponentMor f i
  have hpushU : A.push mU = A.pull nU := by
    symm
    exact A.inverse nU mU (orbitPresentationInverse_right U i)
      (orbitPresentationInverse_left U i)
  have hpushV : A.push mV = A.pull nV := by
    symm
    exact A.inverse nV mV (orbitPresentationInverse_right V (orbitMap f i))
      (orbitPresentationInverse_left V (orbitMap f i))
  have hnat : c ≫ mV = mU ≫ f := orbitPresentation_natural f i
  have hmor : nU ≫ c = f ≫ nV := by
    have hh : (nU ≫ c) ≫ mV = (f ≫ nV) ≫ mV := by
      calc
        (nU ≫ c) ≫ mV = nU ≫ (c ≫ mV) := Category.assoc _ _ _
        _ = nU ≫ (mU ≫ f) := by rw [hnat]
        _ = (nU ≫ mU) ≫ f := (Category.assoc _ _ _).symm
        _ = f := by rw [orbitPresentationInverse_right, Category.id_comp]
        _ = f ≫ (nV ≫ mV) := by
          rw [orbitPresentationInverse_right, Category.comp_id]
        _ = (f ≫ nV) ≫ mV := (Category.assoc _ _ _).symm
    apply Subtype.ext
    funext q
    apply (orbitPresentation_bijective V (orbitMap f i)).1
    exact congrArg (fun k => k.1 q) hh
  rw [hpushU, hpushV]
  change ((A.pull nU).comp (A.pull c)) (a (orbitMap f i)) =
    ((A.pull f).comp (A.pull nV)) (a (orbitMap f i))
  rw [← A.pull_comp, hmor, A.pull_comp]

private theorem quotient_out_mem_of_le (U W : OpenSubgroup G) (hUW : U ≤ W)
    (q : G ⧸ U.toSubgroup) (hq : ∃ w : W, (QuotientGroup.mk (w : G) : G ⧸ U.toSubgroup) = q) :
    q.out ∈ W := by
  obtain ⟨w, rfl⟩ := hq
  have hrel := QuotientGroup.eq.mp
    (QuotientGroup.out_eq' (QuotientGroup.mk (w : G) : G ⧸ U.toSubgroup))
  have hw : (QuotientGroup.mk (w : G) : G ⧸ U.toSubgroup).out =
      (w : G) * ((w : G)⁻¹ * (QuotientGroup.mk (w : G) : G ⧸ U.toSubgroup).out) := by
    group
  rw [hw]
  apply W.mul_mem w.2
  apply hUW
  simpa only [mul_inv_rev, inv_inv] using U.inv_mem hrel

private noncomputable def doubleCosetOfQuotient (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (q : G ⧸ V.toSubgroup) :
    DoubleCoset.Quotient ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
      (V.toSubgroup.subgroupOf W.toSubgroup) := by
  classical
  by_cases hq : ∃ w : W, (QuotientGroup.mk (w : G) : G ⧸ V.toSubgroup) = q
  · exact DoubleCoset.mk _ _
      (⟨q.out, quotient_out_mem_of_le V W hVW q hq⟩ : W)
  · exact DoubleCoset.mk _ _ 1

private theorem doubleCosetOfQuotient_surjective (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    Function.Surjective (doubleCosetOfQuotient U V W hUW hVW) := by
  intro r
  let w : W := r.out
  let q : G ⧸ V.toSubgroup := QuotientGroup.mk (w : G)
  refine ⟨q, ?_⟩
  have hq : ∃ a : W, (QuotientGroup.mk (a : G) : G ⧸ V.toSubgroup) = q := ⟨w, rfl⟩
  unfold doubleCosetOfQuotient
  simp only [dif_pos hq]
  change DoubleCoset.mk _ _
    (⟨q.out, quotient_out_mem_of_le V W hVW q hq⟩ : W) = r
  rw [← DoubleCoset.out_eq' _ _ r]
  apply (DoubleCoset.eq _ _ _ _).mpr
  have hv : q.out⁻¹ * (w : G) ∈ V :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  refine ⟨1, by simp, ⟨q.out⁻¹ * (w : G), hVW hv⟩, ?_, ?_⟩
  · change q.out⁻¹ * (w : G) ∈ V.toSubgroup
    exact hv
  · apply Subtype.ext
    change (w : G) = 1 * q.out * (q.out⁻¹ * (w : G))
    group

private instance doubleCosetFinite (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    Finite (DoubleCoset.Quotient ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
      (V.toSubgroup.subgroupOf W.toSubgroup)) :=
  Finite.of_surjective (doubleCosetOfQuotient U V W hUW hVW)
    (doubleCosetOfQuotient_surjective U V W hUW hVW)

private noncomputable def doubleCosetReps (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) : Finset G := by
  classical
  let Q := DoubleCoset.Quotient
      ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
      (V.toSubgroup.subgroupOf W.toSubgroup)
  letI := doubleCosetFinite U V W hUW hVW
  letI : Fintype Q := Fintype.ofFinite Q
  exact (Finset.univ : Finset Q).image (fun q : Q => (q.out : W).1)

private theorem doubleCosetReps_spec (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    IsDoubleCosetRepresentatives G U W V (doubleCosetReps U V W hUW hVW) := by
  classical
  let Q := DoubleCoset.Quotient
      ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
      (V.toSubgroup.subgroupOf W.toSubgroup)
  letI := doubleCosetFinite U V W hUW hVW
  letI : Fintype Q := Fintype.ofFinite Q
  constructor
  · intro s hs
    rw [doubleCosetReps, Finset.mem_image] at hs
    obtain ⟨q, _, rfl⟩ := hs
    exact q.out.2
  · intro w hw
    let q : DoubleCoset.Quotient
        ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
        (V.toSubgroup.subgroupOf W.toSubgroup) :=
      DoubleCoset.mk _ _ (⟨w, hw⟩ : W)
    refine ⟨(q.out : W).1, ?_, ?_⟩
    · constructor
      · rw [doubleCosetReps, Finset.mem_image]
        exact ⟨q, Finset.mem_univ _, rfl⟩
      · have hrel := (DoubleCoset.eq _ _ (q.out : W) ⟨w, hw⟩).mp
          (DoubleCoset.out_eq' _ _ q)
        obtain ⟨a, ha, b, hb, hab⟩ := hrel
        refine ⟨a.1, ?_, b.1, ?_, ?_⟩
        · exact ha
        · exact hb
        exact congrArg Subtype.val hab
    · intro s hs
      obtain ⟨hsR, a, ha, b, hb, hab⟩ := hs
      rw [doubleCosetReps, Finset.mem_image] at hsR
      obtain ⟨r, _, hr⟩ := hsR
      have hsW : s ∈ W := hr ▸ r.out.2
      have hq : DoubleCoset.mk
          (U.toSubgroup.subgroupOf W.toSubgroup)
          (V.toSubgroup.subgroupOf W.toSubgroup) (⟨s, hsW⟩ : W) = q := by
        apply (DoubleCoset.eq _ _ _ _).mpr
        refine ⟨⟨a, hUW ha⟩, ?_,
          ⟨b, hVW hb⟩, ?_, ?_⟩
        · exact ha
        · exact hb
        · apply Subtype.ext
          exact hab
      have hrq : r = q := by
        rw [← DoubleCoset.out_eq' _ _ r]
        have hsout : (⟨s, hsW⟩ : W) = r.out := by
          apply Subtype.ext
          exact hr.symm
        exact hsout ▸ hq
      exact hr.symm.trans (congrArg (fun z => (z.out : W).1) hrq)

private theorem inductionFormula_available (A : DoubleFunctor G)
    (hA : HasInductionFormula G A) (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    (A.pull (projection G U W hUW)).comp
        (A.push (projection G V W hVW)) =
      ∑ s ∈ doubleCosetReps U V W hUW hVW,
        (A.push (projection G (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
          (conjugate_inf_le G s U V))).comp
          ((A.push (conjugation G s (V ⊓ conjugate G s⁻¹ U))).comp
            (A.pull (projection G (V ⊓ conjugate G s⁻¹ U) V inf_le_left))) :=
  hA U V W hUW hVW _ (doubleCosetReps_spec U V W hUW hVW)

private theorem orbitMap_cartesian_commutes {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (o : OrbitIndex X') :
    orbitMap f (orbitMap g' o) = orbitMap g (orbitMap f' o) := by
  rw [← orbitMap_comp, ← orbitMap_comp]
  have hs : g' ≫ f = f' ≫ g := by
    apply Subtype.ext
    funext w
    exact h.1 w
  rw [hs]

private theorem orbitMap_cartesian_pair_surjective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (i : OrbitIndex X) (j : OrbitIndex Y')
    (hij : orbitMap f i = orbitMap g j) :
    ∃ o : OrbitIndex X', orbitMap g' o = i ∧ orbitMap f' o = j := by
  have horbit : MulAction.orbitRel G Y.carrier
      (f.1 (orbitAnchor X i)) (g.1 (orbitAnchor Y' j)) :=
    Quotient.exact hij
  obtain ⟨s, hs⟩ := horbit
  have hfg : f.1 (s⁻¹ • orbitAnchor X i) = g.1 (orbitAnchor Y' j) := by
    rw [f.2]
    rw [← hs, inv_smul_smul]
  obtain ⟨w, hw, _⟩ := h.2 (s⁻¹ • orbitAnchor X i) (orbitAnchor Y' j) hfg
  let o : OrbitIndex X' := Quotient.mk'' w
  refine ⟨o, ?_, ?_⟩
  · have ht : orbitMap g' o = Quotient.mk'' (g'.1 w) :=
      (orbitMap_eq g' o w rfl).symm
    rw [ht, hw.1]
    exact ((Quotient.sound' ⟨s⁻¹, rfl⟩ :
      (Quotient.mk'' (s⁻¹ • orbitAnchor X i) : OrbitIndex X) =
        Quotient.mk'' (orbitAnchor X i))).trans (orbitAnchor_tag X i)
  · have ht : orbitMap f' o = Quotient.mk'' (f'.1 w) :=
      (orbitMap_eq f' o w rfl).symm
    rw [ht, hw.2]
    exact orbitAnchor_tag Y' j

private theorem orbitComponentMor_cartesian_commutes {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (o : OrbitIndex X') :
    HEq (orbitComponentMor g' o ≫ orbitComponentMor f (orbitMap g' o))
      (orbitComponentMor f' o ≫ orbitComponentMor g (orbitMap f' o)) := by
  apply orbitMor_heq o (orbitMap_cartesian_commutes g' f' f g h o)
  intro q
  apply orbitPoint_heq Y (orbitMap_cartesian_commutes g' f' f g h o)
  apply heq_of_eq
  change MulAction.ofQuotientStabilizer G _
      ((orbitComponentMor f (orbitMap g' o)).1 ((orbitComponentMor g' o).1 q)) = _
  rw [orbitComponentMor_ofQuotient, orbitComponentMor_ofQuotient]
  change _ = MulAction.ofQuotientStabilizer G _
    ((orbitComponentMor g (orbitMap f' o)).1 ((orbitComponentMor f' o).1 q))
  rw [orbitComponentMor_ofQuotient, orbitComponentMor_ofQuotient]
  exact h.1 (MulAction.ofQuotientStabilizer G (orbitAnchor X' o) q)

private theorem cartesian_horizontal_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hf : Function.Injective f.1) : Function.Injective f'.1 := by
  intro a b hab
  have hh : g'.1 a = g'.1 b :=
    hf ((h.1 a).trans ((congrArg g.1 hab).trans (h.1 b).symm))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hh.symm, hab.symm⟩).symm

private theorem cartesian_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) : Function.Injective g'.1 := by
  intro a b hab
  have hfy : f'.1 a = f'.1 b :=
    hg ((h.1 a).symm.trans ((congrArg f.1 hab).trans (h.1 b)))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hab.symm, hfy.symm⟩).symm

private theorem extension_sum_orbits (A : DoubleFunctor G)
    (X : BSet G) (a : extensionObj A X) :
    letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
    ∑ o : OrbitIndex X,
      extensionPush A (orbitSubobjectInclusion X o)
        (extensionPull A (orbitSubobjectInclusion X o) a) = a := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  funext o
  unfold extensionObj at *
  simp only [Fintype.sum_apply]
  rw [Finset.sum_eq_single o]
  · let p : OrbitIndex (orbitSubobject X o) :=
      Quotient.mk'' (⟨orbitAnchor X o, MulAction.mem_orbit_self _⟩ :
        (orbitSubobject X o).carrier)
    let i := orbitSubobjectInclusion X o
    have hi : orbitMap i p = o := orbitSubobjectInclusion_index X o p
    have hp := extensionPushPull_at_of_injective A i
      (orbitSubobjectInclusion_injective X o) a p
    rw [hi] at hp
    simpa only [i] using hp
  · intro j _ hjo
    change extensionPush A (orbitSubobjectInclusion X j)
        (extensionPull A (orbitSubobjectInclusion X j) a) o = 0
    letI : Fintype (OrbitIndex (orbitSubobject X j)) := Fintype.ofFinite _
    unfold extensionPush
    apply localFiniteDependentPush_eq_zero
    intro p
    rw [orbitSubobjectInclusion_index]
    exact hjo
  · simp

private theorem cartesian_point_stabilizer {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (w : X'.carrier) :
    MulAction.stabilizer G w =
      MulAction.stabilizer G (g'.1 w) ⊓ MulAction.stabilizer G (f'.1 w) := by
  ext s
  constructor
  · intro hs
    constructor
    · change s • g'.1 w = g'.1 w
      rw [← g'.2, hs]
    · change s • f'.1 w = f'.1 w
      rw [← f'.2, hs]
  · rintro ⟨hs, ht⟩
    have hw : g'.1 (s • w) = g'.1 w ∧ f'.1 (s • w) = f'.1 w := by
      exact ⟨(g'.2 s w).trans hs, (f'.2 s w).trans ht⟩
    obtain ⟨v, hv, hu⟩ := h.2 (g'.1 w) (f'.1 w) (h.1 w)
    exact (hu (s • w) hw).trans (hu w ⟨rfl, rfl⟩).symm

private theorem extensionMackey_of_orbit_pairs (A : DoubleFunctor G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hpair : ∀ (i : OrbitIndex X) (j : OrbitIndex Y')
      (a : extensionObj A (orbitSubobject X i)),
      extensionPull A (orbitSubobjectInclusion Y' j)
          (extensionPush A f'
            (extensionPull A g'
              (extensionPush A (orbitSubobjectInclusion X i) a))) =
        extensionPull A (orbitSubobjectInclusion Y' j)
          (extensionPull A g
            (extensionPush A f
              (extensionPush A (orbitSubobjectInclusion X i) a)))) :
    (extensionPush A f').comp (extensionPull A g') =
      (extensionPull A g).comp (extensionPush A f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  apply extensionPullInclusions_ext A Y'
  intro j
  have hsum := extension_sum_orbits A X a
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  rw [← hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact hpair i j (extensionPull A (orbitSubobjectInclusion X i) a)


private theorem orbitMap_ne_of_not_mem_range {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (h : ¬ ∃ x, f.1 x = y) (o : OrbitIndex X) :
    orbitMap f o ≠ Quotient.mk'' y := by
  intro ho
  have ht := orbitMap_eq f o (orbitAnchor X o) (orbitAnchor_tag X o)
  obtain ⟨s, hs⟩ := Quotient.exact (ht.symm.trans ho)
  apply h
  refine ⟨s⁻¹ • orbitAnchor X o, ?_⟩
  rw [f.2, ← hs, inv_smul_smul]

private theorem extensionPush_eq_zero_at (A : DoubleFunctor G) {X Y : BSet G}
    (f : X ⟶ Y) (a : extensionObj A X) (j : OrbitIndex Y)
    (h : ∀ i, orbitMap f i ≠ j) : extensionPush A f a j = 0 := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  unfold extensionPush
  exact localFiniteDependentPush_eq_zero _ _ _ _ a j h


private theorem extensionMackey_of_horizontal_injective (A : DoubleFunctor G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hf : Function.Injective f.1) :
    (extensionPush A f').comp (extensionPull A g') =
      (extensionPull A g).comp (extensionPush A f) := by
  have hf' := cartesian_horizontal_injective g' f' f g h hf
  have hs : g' ≫ f = f' ≫ g := by
    apply Subtype.ext
    funext w
    exact h.1 w
  have hcomm (b : extensionObj A Y) :
      extensionPull A g' (extensionPull A f b) =
        extensionPull A f' (extensionPull A g b) := by
    calc
      _ = extensionPull A (g' ≫ f) b :=
        (DFunLike.congr_fun (extensionPull_comp A g' f) b).symm
      _ = extensionPull A (f' ≫ g) b := by rw [hs]
      _ = _ := DFunLike.congr_fun (extensionPull_comp A f' g) b
  apply AddMonoidHom.ext
  intro a
  funext j
  let y := orbitAnchor Y' j
  by_cases hy : ∃ w, f'.1 w = y
  · obtain ⟨w, hw⟩ := hy
    let o : OrbitIndex X' := Quotient.mk'' w
    have hj : orbitMap f' o = j := by
      have ht := orbitMap_eq f' o w rfl
      exact ht.symm.trans ((congrArg Quotient.mk'' hw).trans (orbitAnchor_tag Y' j))
    have hp : extensionPull A f'
        (extensionPush A f' (extensionPull A g' a)) =
      extensionPull A f' (extensionPull A g (extensionPush A f a)) := by
      rw [← hcomm]
      rw [show extensionPull A f'
          (extensionPush A f' (extensionPull A g' a)) = extensionPull A g' a from
        DFunLike.congr_fun (extensionPullPush_of_injective A f' hf') _]
      rw [show extensionPull A f (extensionPush A f a) = a from
        DFunLike.congr_fun (extensionPullPush_of_injective A f hf) a]
    have hp' := congrArg (fun z => z o) hp
    change A.pull (orbitComponentMor f' o)
        (extensionPush A f' (extensionPull A g' a) (orbitMap f' o)) =
      A.pull (orbitComponentMor f' o)
        (extensionPull A g (extensionPush A f a) (orbitMap f' o)) at hp'
    have hinj := (orbitComponentPull_bijective_of_injective A f' hf' o).1
    exact hj ▸ hinj hp'
  · have hfy : ¬ ∃ x, f.1 x = g.1 y := by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw, _⟩ := h.2 x y hx
      exact hy ⟨w, hw.2⟩
    change extensionPush A f' (extensionPull A g' a) j =
      A.pull (orbitComponentMor g j)
        (extensionPush A f a (orbitMap g j))
    rw [extensionPush_eq_zero_at A f' _ j]
    · rw [extensionPush_eq_zero_at A f _ (orbitMap g j)]
      exact (A.pull (orbitComponentMor g j)).map_zero.symm
      intro i
      have hjg : orbitMap g j = Quotient.mk'' (g.1 y) :=
        (orbitMap_eq g j y (orbitAnchor_tag Y' j)).symm
      rw [hjg]
      exact orbitMap_ne_of_not_mem_range f (g.1 y) hfy i
    · intro o
      have hj : j = Quotient.mk'' y := (orbitAnchor_tag Y' j).symm
      rw [hj]
      exact orbitMap_ne_of_not_mem_range f' y hy o


private theorem localFiniteDependentPush_at_congr_local {I J : Type*} [Fintype I]
    (A₀ : I → Type*) (B₀ : J → Type*) [∀ i, AddCommMonoid (A₀ i)]
    [∀ j, AddCommMonoid (B₀ j)] (f₀ : I → J)
    (p₀ : ∀ i, A₀ i →+ B₀ (f₀ i)) (a b : ∀ i, A₀ i) (j : J)
    (h : ∀ i, f₀ i = j → a i = b i) :
    localFiniteDependentPush A₀ B₀ f₀ p₀ a j = localFiniteDependentPush A₀ B₀ f₀ p₀ b j := by
  classical
  unfold localFiniteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [h i hi]
  · rfl

private theorem cartesian_orbit_preimage_of_vertical_injective
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (y : Y'.carrier) (o : OrbitIndex X)
    (ho : orbitMap f o = Quotient.mk'' (g.1 y)) :
    ∃ w : OrbitIndex X', orbitMap g' w = o := by
  have horbit : MulAction.orbitRel G Y.carrier
      (f.1 (orbitAnchor X o)) (g.1 y) := Quotient.exact ho
  obtain ⟨s, hs⟩ := horbit
  have hxy : f.1 (s⁻¹ • orbitAnchor X o) = g.1 y := by
    rw [f.2, ← hs, inv_smul_smul]
  obtain ⟨w, hw, _⟩ := h.2 (s⁻¹ • orbitAnchor X o) y hxy
  let q : OrbitIndex X' := Quotient.mk'' w
  refine ⟨q, ?_⟩
  have ht := orbitMap_eq g' q w rfl
  rw [ht.symm, hw.1]
  exact ((Quotient.sound' ⟨s⁻¹, rfl⟩ :
    (Quotient.mk'' (s⁻¹ • orbitAnchor X o) : OrbitIndex X) =
      Quotient.mk'' (orbitAnchor X o))).trans (orbitAnchor_tag X o)

private theorem extensionPush_restrict_cartesian_image (A : DoubleFunctor G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : extensionObj A X) (y : Y'.carrier) :
    extensionPush A f
        (extensionPush A g' (extensionPull A g' a))
        (Quotient.mk'' (g.1 y)) =
      extensionPush A f a (Quotient.mk'' (g.1 y)) := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  unfold extensionPush
  apply localFiniteDependentPush_at_congr_local
  intro o ho
  obtain ⟨w, hw⟩ := cartesian_orbit_preimage_of_vertical_injective
    g' f' f g h y o ho
  rw [← hw]
  exact extensionPushPull_at_of_injective A g' hg' a w

private theorem extensionPull_push_restrict_cartesian_image (A : DoubleFunctor G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : extensionObj A X) :
    extensionPull A g
        (extensionPush A f
          (extensionPush A g' (extensionPull A g' a))) =
      extensionPull A g (extensionPush A f a) := by
  funext o
  change A.pull (orbitComponentMor g o)
      (extensionPush A f
        (extensionPush A g' (extensionPull A g' a)) (orbitMap g o)) =
    A.pull (orbitComponentMor g o) (extensionPush A f a (orbitMap g o))
  let y := orbitAnchor Y' o
  have ho : orbitMap g o = Quotient.mk'' (g.1 y) :=
    (orbitMap_eq g o y (orbitAnchor_tag Y' o)).symm
  have hr := extensionPush_restrict_cartesian_image A g' f' f g h hg' a y
  apply congrArg (A.pull (orbitComponentMor g o))
  exact hr

private theorem extensionMackey_of_vertical_injective (A : DoubleFunctor G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) :
    (extensionPush A f').comp (extensionPull A g') =
      (extensionPull A g).comp (extensionPush A f) := by
  have hg' := cartesian_vertical_injective g' f' f g h hg
  have hs : g' ≫ f = f' ≫ g := by
    apply Subtype.ext
    funext w
    exact h.1 w
  apply AddMonoidHom.ext
  intro a
  simp only [AddMonoidHom.comp_apply]
  have hr := extensionPull_push_restrict_cartesian_image A g' f' f g h hg' a
  let b := extensionPull A g' a
  calc
    extensionPush A f' b =
        extensionPull A g (extensionPush A g (extensionPush A f' b)) := by
      symm
      exact DFunLike.congr_fun (extensionPullPush_of_injective A g hg) _
    _ = extensionPull A g (extensionPush A (f' ≫ g) b) := by
      congr 1
      exact (DFunLike.congr_fun (extensionPush_comp A f' g) b).symm
    _ = extensionPull A g (extensionPush A (g' ≫ f) b) := by rw [hs]
    _ = extensionPull A g
        (extensionPush A f (extensionPush A g' b)) := by
      congr 1
      exact DFunLike.congr_fun (extensionPush_comp A g' f) b
    _ = extensionPull A g (extensionPush A f a) := hr


private noncomputable def orbitComponentInclusion (X : BSet G) (i : OrbitIndex X) :
    orbit G (orbitStabilizer X i) ⟶ X :=
  ⟨MulAction.ofQuotientStabilizer G (orbitAnchor X i),
    fun s q => MulAction.ofQuotientStabilizer_smul G _ s q⟩

private theorem orbitComponentInclusion_natural {X Y : BSet G}
    (f : X ⟶ Y) (i : OrbitIndex X) :
    orbitComponentMor f i ≫ orbitComponentInclusion Y (orbitMap f i) =
      orbitComponentInclusion X i ≫ f := by
  apply Subtype.ext
  funext q
  exact orbitComponentMor_ofQuotient f i q

private theorem orbitComponentInclusion_injective (X : BSet G) (i : OrbitIndex X) :
    Function.Injective (orbitComponentInclusion X i).1 :=
  MulAction.injective_ofQuotientStabilizer G (orbitAnchor X i)

private theorem orbitComponentInclusion_image (X : BSet G) (i : OrbitIndex X)
    (x : X.carrier) :
    (∃ q, (orbitComponentInclusion X i).1 q = x) ↔
      (Quotient.mk'' x : OrbitIndex X) = i := by
  constructor
  · rintro ⟨q, rfl⟩
    apply (component_iff X i _).mp
    apply orbit_mem_component X i
    induction q using Quotient.inductionOn' with | _ s =>
      exact ⟨s, rfl⟩
  · intro hx
    have hm : x ∈ MulAction.orbit G (orbitAnchor X i) := by
      rw [← MulAction.orbitRel.Quotient.orbit_mk, orbitAnchor_tag]
      exact (component_iff X i x).mpr hx
    obtain ⟨s, hs⟩ := hm
    refine ⟨QuotientGroup.mk s, ?_⟩
    exact hs



private noncomputable def extensionComparisonApp (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (X : BSet G) : extensionObj A X →+ B'.obj X := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  exact
    { toFun := fun a => ∑ i : OrbitIndex X,
        B'.push (orbitComponentInclusion X i) ((e' (orbitStabilizer X i)).symm (a i))
      map_zero' := by
        apply Finset.sum_eq_zero
        intro i _
        change B'.push (orbitComponentInclusion X i)
          ((e' (orbitStabilizer X i)).symm (0 : A.obj (orbitStabilizer X i))) = 0
        rw [map_zero, map_zero]
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change B'.push (orbitComponentInclusion X i)
          ((e' (orbitStabilizer X i)).symm (a i + b i)) = _
        rw [map_add, map_add] }

private theorem extensionComparisonApp_natural_push (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') {X Y : BSet G} (f : X ⟶ Y) :
    (extensionComparisonApp A B' e' Y).comp (extensionPush A f) =
      (B'.push f).comp (extensionComparisonApp A B' e' X) := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  letI : Fintype (OrbitIndex Y) := Fintype.ofFinite _
  apply AddMonoidHom.ext
  intro a
  change (∑ j : OrbitIndex Y,
      B'.push (orbitComponentInclusion Y j)
        ((e' (orbitStabilizer Y j)).symm (extensionPush A f a j))) =
    B'.push f (∑ i : OrbitIndex X,
      B'.push (orbitComponentInclusion X i)
        ((e' (orbitStabilizer X i)).symm (a i)))
  rw [map_sum]
  change (∑ j : OrbitIndex Y,
      ((B'.push (orbitComponentInclusion Y j)).comp
        (e' (orbitStabilizer Y j)).symm.toAddMonoidHom)
        (extensionPush A f a j)) = _
  rw [show extensionPush A f a = localFiniteDependentPush
    (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
    (fun j : OrbitIndex Y => A.obj (orbitStabilizer Y j))
    (orbitMap f) (fun i => A.push (orbitComponentMor f i)) a from rfl]
  rw [sum_apply_localFiniteDependentPush
    (fun i : OrbitIndex X => A.obj (orbitStabilizer X i))
    (fun j : OrbitIndex Y => A.obj (orbitStabilizer Y j))
    (B'.obj Y) (orbitMap f) (fun i => A.push (orbitComponentMor f i))
    (fun j => (B'.push (orbitComponentInclusion Y j)).comp
      (e' (orbitStabilizer Y j)).symm.toAddMonoidHom) a]
  apply Finset.sum_congr rfl
  intro i _
  change B'.push (orbitComponentInclusion Y (orbitMap f i))
      ((e' (orbitStabilizer Y (orbitMap f i))).symm
        (A.push (orbitComponentMor f i) (a i))) = _
  have hi := he'.1 (orbitStabilizer X i) (orbitStabilizer Y (orbitMap f i))
    (orbitComponentMor f i) ((e' (orbitStabilizer X i)).symm (a i))
  have hi' := congrArg (e' (orbitStabilizer Y (orbitMap f i))).symm hi
  simp only [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply] at hi'
  rw [← hi']
  change B'.push (orbitComponentInclusion Y (orbitMap f i))
      (B'.push (orbitComponentMor f i)
        ((e' (orbitStabilizer X i)).symm (a i))) =
    B'.push f
      (B'.push (orbitComponentInclusion X i)
        ((e' (orbitStabilizer X i)).symm (a i)))
  change ((B'.push (orbitComponentInclusion Y (orbitMap f i))).comp
      (B'.push (orbitComponentMor f i))) _ =
    ((B'.push f).comp (B'.push (orbitComponentInclusion X i))) _
  rw [← B'.push_comp, ← B'.push_comp, orbitComponentInclusion_natural]


private theorem extensionComparisonApp_orbit (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') (U : OpenSubgroup G)
    (a : extensionObj A (orbit G U)) :
    extensionComparisonApp A B' e' (orbit G U) a =
      (e' U).symm (extensionOrbitEquiv A U a) := by
  classical
  let i := orbitBaseIndex U
  letI : Subsingleton (OrbitIndex (orbit G U)) :=
    orbitIndex_subsingleton_of_connected (orbit G U) (orbit_connected U)
  unfold extensionComparisonApp
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · change B'.push (orbitPresentation U i)
      ((e' (orbitStabilizer (orbit G U) i)).symm (a i)) =
    (e' U).symm (A.push (orbitPresentation U i) (a i))
    have h := he'.1 (orbitStabilizer (orbit G U) i) U
      (orbitPresentation U i)
      ((e' (orbitStabilizer (orbit G U) i)).symm (a i))
    apply (e' U).injective
    simpa using h
  · intro j _ hji
    exact (hji (Subsingleton.elim j i)).elim
  · simp

private theorem extensionComparisonApp_orbit_bijective (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') (U : OpenSubgroup G) :
    Function.Bijective (extensionComparisonApp A B' e' (orbit G U)) := by
  let E : extensionObj A (orbit G U) ≃+ B'.obj (orbit G U) :=
    (extensionOrbitEquiv A U).trans (e' U).symm
  have hfun : (extensionComparisonApp A B' e' (orbit G U) :
      extensionObj A (orbit G U) → B'.obj (orbit G U)) = E := by
    funext a
    exact extensionComparisonApp_orbit A B' e' he' U a
  rw [hfun]
  exact E.bijective


private theorem doubleCoset_mk_congr_leftRel (U V : Subgroup G)
    {a a' b b' : G} (ha : QuotientGroup.leftRel U a a')
    (hb : QuotientGroup.leftRel V b b') :
    DoubleCoset.mk U V (a⁻¹ * b) = DoubleCoset.mk U V (a'⁻¹ * b') := by
  rw [QuotientGroup.leftRel_apply] at ha hb
  apply (DoubleCoset.eq U V _ _).mpr
  have hU : a'⁻¹ * a ∈ U := by
    convert U.inv_mem ha using 1 <;> group
  refine ⟨a'⁻¹ * a, hU, b⁻¹ * b', hb, ?_⟩
  group

private def cosetPairDoubleCoset (U V : Subgroup G) :
    (G ⧸ U) × (G ⧸ V) → DoubleCoset.Quotient (U : Set G) V :=
  fun q => Quotient.liftOn' q.1
    (fun a => Quotient.liftOn' q.2
      (fun b => DoubleCoset.mk U V (a⁻¹ * b))
      (fun _ _ hb => doubleCoset_mk_congr_leftRel U V (by rfl) hb))
    (fun a a' ha => by
      induction q.2 using Quotient.inductionOn' with
      | _ b => exact doubleCoset_mk_congr_leftRel U V ha (by rfl))

private theorem cosetPairDoubleCoset_mk (U V : Subgroup G) (a b : G) :
    cosetPairDoubleCoset U V
      (QuotientGroup.mk a, QuotientGroup.mk b) =
      DoubleCoset.mk U V (a⁻¹ * b) := rfl

private theorem cosetPairDoubleCoset_smul (U V : Subgroup G)
    (s : G) (q : (G ⧸ U) × (G ⧸ V)) :
    cosetPairDoubleCoset U V (s • q) = cosetPairDoubleCoset U V q := by
  rcases q with ⟨qa, qb⟩
  induction qa using Quotient.inductionOn' with
  | _ a =>
    induction qb using Quotient.inductionOn' with
    | _ b =>
      change DoubleCoset.mk U V ((s * a)⁻¹ * (s * b)) =
        DoubleCoset.mk U V (a⁻¹ * b)
      congr 1
      group

private abbrev PairOrbitQuotient (U V : Subgroup G) :=
  MulAction.orbitRel.Quotient G ((G ⧸ U) × (G ⧸ V))

private noncomputable def pairOrbitToDoubleCoset (U V : Subgroup G) :
    PairOrbitQuotient U V ≃ DoubleCoset.Quotient (U : Set G) V where
  toFun := Quotient.lift (cosetPairDoubleCoset U V) (by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hxy
    exact cosetPairDoubleCoset_smul U V s y)
  invFun := Quotient.lift
    (fun x : G => Quotient.mk''
      ((QuotientGroup.mk 1 : G ⧸ U), (QuotientGroup.mk x : G ⧸ V))) (by
        intro x y hxy
        obtain ⟨a, ha, b, hb, rfl⟩ := (DoubleCoset.rel_iff.mp hxy)
        apply Quotient.sound'
        refine ⟨a⁻¹, ?_⟩
        change (a⁻¹ • ((QuotientGroup.mk 1 : G ⧸ U),
          (QuotientGroup.mk (a * x * b) : G ⧸ V))) =
          ((QuotientGroup.mk 1 : G ⧸ U), (QuotientGroup.mk x : G ⧸ V))
        apply Prod.ext
        · change QuotientGroup.mk (a⁻¹ * 1) = QuotientGroup.mk 1
          apply QuotientGroup.eq.mpr
          simpa using ha
        · change QuotientGroup.mk (a⁻¹ * (a * x * b)) = QuotientGroup.mk x
          apply QuotientGroup.eq.mpr
          simpa [mul_assoc] using V.inv_mem hb)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ q =>
      rcases q with ⟨qa, qb⟩
      induction qa using Quotient.inductionOn' with
      | _ a =>
        induction qb using Quotient.inductionOn' with
        | _ b =>
          change Quotient.mk''
              ((QuotientGroup.mk 1 : G ⧸ U),
                (QuotientGroup.mk (a⁻¹ * b) : G ⧸ V)) =
            Quotient.mk'' ((QuotientGroup.mk a : G ⧸ U),
              (QuotientGroup.mk b : G ⧸ V))
          apply Quotient.sound'
          refine ⟨a⁻¹, ?_⟩
          apply Prod.ext
          · change QuotientGroup.mk (a⁻¹ * a) = QuotientGroup.mk 1
            simp
          · change QuotientGroup.mk (a⁻¹ * b) = QuotientGroup.mk (a⁻¹ * b)
            rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
      change DoubleCoset.mk U V (1⁻¹ * x) = DoubleCoset.mk U V x
      simp

private theorem stabilizer_cosetPair (U V : Subgroup G) (a b : G) :
    MulAction.stabilizer G
        ((QuotientGroup.mk a : G ⧸ U), (QuotientGroup.mk b : G ⧸ V)) =
      (U.comap (MulAut.conj a⁻¹).toMonoidHom) ⊓
        (V.comap (MulAut.conj b⁻¹).toMonoidHom) := by
  ext s
  change s • ((QuotientGroup.mk a : G ⧸ U), (QuotientGroup.mk b : G ⧸ V)) =
      ((QuotientGroup.mk a : G ⧸ U), (QuotientGroup.mk b : G ⧸ V)) ↔ _
  rw [Prod.ext_iff]
  change (QuotientGroup.mk (s * a) = QuotientGroup.mk a ∧
      QuotientGroup.mk (s * b) = QuotientGroup.mk b) ↔ _
  rw [QuotientGroup.eq, QuotientGroup.eq]
  simp only [Subgroup.mem_inf, Subgroup.mem_comap]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · change a⁻¹ * s * (a⁻¹)⁻¹ ∈ U
      convert U.inv_mem ha using 1 <;> group
    · change b⁻¹ * s * (b⁻¹)⁻¹ ∈ V
      convert V.inv_mem hb using 1 <;> group
  · rintro ⟨ha, hb⟩
    constructor
    · change a⁻¹ * s * (a⁻¹)⁻¹ ∈ U at ha
      convert U.inv_mem ha using 1 <;> group
    · change b⁻¹ * s * (b⁻¹)⁻¹ ∈ V at hb
      convert V.inv_mem hb using 1 <;> group

private theorem pairOrbitToDoubleCoset_mk (U V : Subgroup G) (a b : G) :
    pairOrbitToDoubleCoset U V
      (Quotient.mk'' (QuotientGroup.mk a, QuotientGroup.mk b)) =
      DoubleCoset.mk U V (a⁻¹ * b) := rfl


private theorem conjugate_le_of_le (V W : OpenSubgroup G) (s : W) (hVW : V ≤ W) :
    conjugate G (s : G) V ≤ W := by
  intro x hx
  have hs : (s : G) ∈ W := s.2
  have hv : (s : G)⁻¹ * x * s ∈ W := hVW hx
  have he : x = (s : G) * ((s : G)⁻¹ * x * s) * (s : G)⁻¹ := by group
  rw [he]
  exact W.mul_mem (W.mul_mem hs hv) (W.inv_mem hs)

private theorem stabilizer_cosetPair_one_right (U V : OpenSubgroup G) (s : G) :
    MulAction.stabilizer G
        ((QuotientGroup.mk 1 : G ⧸ U.toSubgroup),
          (QuotientGroup.mk s : G ⧸ V.toSubgroup)) =
      (U ⊓ conjugate G s V).toSubgroup := by
  rw [stabilizer_cosetPair]
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_comap]
  change (1⁻¹ * x * (1⁻¹)⁻¹ ∈ U ∧ s⁻¹ * x * (s⁻¹)⁻¹ ∈ V) ↔
    (x ∈ U ∧ s⁻¹ * x * s ∈ V)
  simp

private theorem conjugate_inf_eq_stabilizer_cosetPair_one_right
    (U V : OpenSubgroup G) (s : G) :
    (conjugate G s (V ⊓ conjugate G s⁻¹ U)).toSubgroup =
      MulAction.stabilizer G
        ((QuotientGroup.mk 1 : G ⧸ U.toSubgroup),
          (QuotientGroup.mk s : G ⧸ V.toSubgroup)) := by
  rw [stabilizer_cosetPair_one_right]
  ext x
  constructor
  · intro hx
    have hv : s⁻¹ * x * s ∈ V := hx.1
    have hu' := hx.2
    change (s⁻¹)⁻¹ * (s⁻¹ * x * s) * s⁻¹ ∈ U at hu'
    simp only [inv_inv] at hu'
    have hu : x ∈ U := by
      convert hu' using 1 <;> group
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    change s⁻¹ * x * s ∈ V ⊓ conjugate G s⁻¹ U
    refine ⟨hv, ?_⟩
    change (s⁻¹)⁻¹ * (s⁻¹ * x * s) * s⁻¹ ∈ U
    convert hu using 1 <;> group


private def OrbitPullback (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) : BSet G :=
  fiberObj G (projection G U W hUW) (projection G V W hVW)

private def orbitPullbackLeft (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) : OrbitPullback U V W hUW hVW ⟶ orbit G U :=
  fiberPr1 G (projection G U W hUW) (projection G V W hVW)

private def orbitPullbackRight (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) : OrbitPullback U V W hUW hVW ⟶ orbit G V :=
  fiberPr2 G (projection G U W hUW) (projection G V W hVW)

private theorem orbitPullback_cartesian (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    IsCartesianSq G (orbit G U) (orbit G W) (OrbitPullback U V W hUW hVW)
      (orbit G V) (orbitPullbackLeft U V W hUW hVW)
      (orbitPullbackRight U V W hUW hVW)
      (projection G U W hUW) (projection G V W hVW) :=
  fiberObj_cartesian G _ _

private def orbitPullbackPoint (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    (OrbitPullback U V W hUW hVW).carrier := by
  refine ⟨((QuotientGroup.mk 1 : G ⧸ U.toSubgroup),
    (QuotientGroup.mk (s : G) : G ⧸ V.toSubgroup)), ?_⟩
  apply QuotientGroup.eq.mpr
  change 1⁻¹ * (s : G) ∈ W
  simpa using s.2

private def inductionTermSubgroup (U V : OpenSubgroup G) (s : G) : OpenSubgroup G :=
  V ⊓ conjugate G s⁻¹ U

private def inductionTermLeft (U V : OpenSubgroup G) (s : G) :
    orbit G (inductionTermSubgroup U V s) ⟶ orbit G U :=
  conjugation G s (inductionTermSubgroup U V s) ≫
    projection G (conjugate G s (inductionTermSubgroup U V s)) U
      (conjugate_inf_le G s U V)

private def inductionTermRight (U V : OpenSubgroup G) (s : G) :
    orbit G (inductionTermSubgroup U V s) ⟶ orbit G V :=
  projection G (inductionTermSubgroup U V s) V inf_le_left

/-- The orbit map whose two coordinates are precisely the three maps in one
summand of the double-coset induction formula. -/
private def inductionTermMap (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    orbit G (inductionTermSubgroup U V (s : G)) ⟶
      OrbitPullback U V W hUW hVW := by
  let l := inductionTermLeft U V (s : G)
  let r := inductionTermRight U V (s : G)
  refine ⟨fun q => ⟨(l.1 q, r.1 q), ?_⟩, ?_⟩
  · induction q using QuotientGroup.induction_on with
    | _ g =>
      apply QuotientGroup.eq.mpr
      change (g * (s : G)⁻¹)⁻¹ * g ∈ W
      have hs : (s : G) ∈ W := s.2
      convert hs using 1 <;> group
  · intro g q
    apply Subtype.ext
    apply Prod.ext
    · exact l.2 g q
    · exact r.2 g q

private theorem inductionTermMap_left (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    inductionTermMap U V W hUW hVW s ≫ orbitPullbackLeft U V W hUW hVW =
      inductionTermLeft U V (s : G) := rfl

private theorem inductionTermMap_right (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    inductionTermMap U V W hUW hVW s ≫ orbitPullbackRight U V W hUW hVW =
      inductionTermRight U V (s : G) := rfl

private theorem inductionTermMap_injective (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    Function.Injective (inductionTermMap U V W hUW hVW s).1 := by
  intro q r hqr
  induction q using QuotientGroup.induction_on with
  | _ a =>
    induction r using QuotientGroup.induction_on with
    | _ b =>
      apply QuotientGroup.eq.mpr
      have hp := congrArg Subtype.val hqr
      have hl := congrArg Prod.fst hp
      have hr := congrArg Prod.snd hp
      have hU : (s : G) * (a⁻¹ * b) * (s : G)⁻¹ ∈ U := by
        have h := QuotientGroup.eq.mp hl
        convert h using 1 <;> group
      have hV : a⁻¹ * b ∈ V := QuotientGroup.eq.mp hr
      refine ⟨hV, ?_⟩
      change ((s : G)⁻¹)⁻¹ * (a⁻¹ * b) * (s : G)⁻¹ ∈ U
      simpa only [inv_inv] using hU

/-- After applying the double functor, one pull-push term on the explicit
pullback orbit is exactly the corresponding summand in `HasInductionFormula`. -/
private theorem termwise_induction_map_identity (A : DoubleFunctor G)
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    (A.push (inductionTermLeft U V (s : G))).comp
        (A.pull (inductionTermRight U V (s : G))) =
      (A.push (projection G
        (conjugate G (s : G) (V ⊓ conjugate G (s : G)⁻¹ U)) U
        (conjugate_inf_le G (s : G) U V))).comp
        ((A.push (conjugation G (s : G)
          (V ⊓ conjugate G (s : G)⁻¹ U))).comp
          (A.pull (projection G (V ⊓ conjugate G (s : G)⁻¹ U) V inf_le_left))) := by
  unfold inductionTermLeft inductionTermRight inductionTermSubgroup
  rw [A.push_comp]
  rfl

private theorem orbitPullbackPoint_stabilizer (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    MulAction.stabilizer G (orbitPullbackPoint U V W hUW hVW s) =
      (U ⊓ conjugate G (s : G) V).toSubgroup := by
  ext x
  change x • orbitPullbackPoint U V W hUW hVW s =
      orbitPullbackPoint U V W hUW hVW s ↔ _
  constructor
  · intro hx
    have hp := congrArg Subtype.val hx
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    change QuotientGroup.mk (x * 1) = QuotientGroup.mk 1 at h1
    change QuotientGroup.mk (x * (s : G)) = QuotientGroup.mk (s : G) at h2
    constructor
    · simpa using QuotientGroup.eq.mp h1
    · change (s : G)⁻¹ * x * s ∈ V
      have hv := V.inv_mem (QuotientGroup.eq.mp h2)
      convert hv using 1 <;> group
  · rintro ⟨hU, hV⟩
    apply Subtype.ext
    apply Prod.ext
    · apply QuotientGroup.eq.mpr
      simpa using hU
    · apply QuotientGroup.eq.mpr
      have hv := V.inv_mem hV
      change (x * (s : G))⁻¹ * (s : G) ∈ V
      convert hv using 1 <;> group

private noncomputable def orbitPullbackOrbitToDoubleCoset (U V W : OpenSubgroup G)
    (hUW : U ≤ W) (hVW : V ≤ W) :
    OrbitIndex (OrbitPullback U V W hUW hVW) →
      DoubleCoset.Quotient
        ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
        (V.toSubgroup.subgroupOf W.toSubgroup) := by
  intro o
  let q := orbitAnchor (OrbitPullback U V W hUW hVW) o
  let a : G := q.1.1.out
  let b : G := q.1.2.out
  have ha : (QuotientGroup.mk a : G ⧸ U.toSubgroup) = q.1.1 :=
    QuotientGroup.out_eq' q.1.1
  have hb : (QuotientGroup.mk b : G ⧸ V.toSubgroup) = q.1.2 :=
    QuotientGroup.out_eq' q.1.2
  have hw : a⁻¹ * b ∈ W := by
    have he := q.2
    have haW : (QuotientGroup.mk a : G ⧸ W.toSubgroup) =
        (projection G U W hUW).1 q.1.1 := by
      rw [← ha]
      rfl
    have hbW : (QuotientGroup.mk b : G ⧸ W.toSubgroup) =
        (projection G V W hVW).1 q.1.2 := by
      rw [← hb]
      rfl
    exact QuotientGroup.eq.mp (haW.trans (he.trans hbW.symm))
  exact DoubleCoset.mk _ _ (⟨a⁻¹ * b, hw⟩ : W)

private theorem orbitPullbackOrbitToDoubleCoset_eq
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W)
    (o : OrbitIndex (OrbitPullback U V W hUW hVW)) (a b : G)
    (ha : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.1 = QuotientGroup.mk a)
    (hb : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.2 = QuotientGroup.mk b) :
    orbitPullbackOrbitToDoubleCoset U V W hUW hVW o =
      DoubleCoset.mk
        (U.toSubgroup.subgroupOf W.toSubgroup)
        (V.toSubgroup.subgroupOf W.toSubgroup)
        (⟨a⁻¹ * b, by
          have he := (orbitAnchor (OrbitPullback U V W hUW hVW) o).2
          rw [ha, hb] at he
          exact QuotientGroup.eq.mp he⟩ : W) := by
  unfold orbitPullbackOrbitToDoubleCoset
  dsimp only
  apply (DoubleCoset.eq _ _ _ _).mpr
  let ao := (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.1.out
  let bo := (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.2.out
  have hUa : ao⁻¹ * a ∈ U := by
    apply QuotientGroup.eq.mp
    exact (QuotientGroup.out_eq' _).trans ha
  have hVb : bo⁻¹ * b ∈ V := by
    apply QuotientGroup.eq.mp
    exact (QuotientGroup.out_eq' _).trans hb
  have hUa_inv : a⁻¹ * ao ∈ U := by
    convert U.inv_mem hUa using 1 <;> group
  let l : W := ⟨a⁻¹ * ao, hUW hUa_inv⟩
  let r : W := ⟨bo⁻¹ * b, hVW hVb⟩
  refine ⟨l, ?_, r, ?_, ?_⟩
  · exact hUa_inv
  · exact hVb
  · apply Subtype.ext
    dsimp [l, r, ao, bo]
    group

private theorem orbitPullbackOrbitToDoubleCoset_surjective
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    Function.Surjective (orbitPullbackOrbitToDoubleCoset U V W hUW hVW) := by
  intro q
  let s : W := q.out
  let p := orbitPullbackPoint U V W hUW hVW s
  let o : OrbitIndex (OrbitPullback U V W hUW hVW) := Quotient.mk'' p
  refine ⟨o, ?_⟩
  obtain ⟨t, ht⟩ := Quotient.exact (orbitAnchor_tag (OrbitPullback U V W hUW hVW) o)
  have ha : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.1 =
      QuotientGroup.mk t := by
    rw [← ht]
    change QuotientGroup.mk (t * 1) = QuotientGroup.mk t
    congr 1
    group
  have hb : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.2 =
      QuotientGroup.mk (t * (s : G)) := by
    rw [← ht]
    change t • (QuotientGroup.mk (s : G) : G ⧸ V.toSubgroup) =
      QuotientGroup.mk (t * (s : G))
    rfl
  have he := orbitPullbackOrbitToDoubleCoset_eq U V W hUW hVW o t (t * (s : G)) ha hb
  rw [he]
  have harg : t⁻¹ * (t * (s : G)) = (s : G) := by group
  simpa only [harg] using (DoubleCoset.out_eq' _ _ q)

private theorem orbitPullbackOrbitToDoubleCoset_point
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    orbitPullbackOrbitToDoubleCoset U V W hUW hVW
        (Quotient.mk'' (orbitPullbackPoint U V W hUW hVW s)) =
      DoubleCoset.mk
        (U.toSubgroup.subgroupOf W.toSubgroup)
        (V.toSubgroup.subgroupOf W.toSubgroup) s := by
  let o : OrbitIndex (OrbitPullback U V W hUW hVW) :=
    Quotient.mk'' (orbitPullbackPoint U V W hUW hVW s)
  obtain ⟨t, ht⟩ := Quotient.exact
    (orbitAnchor_tag (OrbitPullback U V W hUW hVW) o)
  have ha : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.1 =
      QuotientGroup.mk t := by
    rw [← ht]
    change QuotientGroup.mk (t * 1) = QuotientGroup.mk t
    congr 1
    group
  have hb : (orbitAnchor (OrbitPullback U V W hUW hVW) o).1.2 =
      QuotientGroup.mk (t * (s : G)) := by
    rw [← ht]
    change t • (QuotientGroup.mk (s : G) : G ⧸ V.toSubgroup) =
      QuotientGroup.mk (t * (s : G))
    rfl
  rw [orbitPullbackOrbitToDoubleCoset_eq U V W hUW hVW o t
    (t * (s : G)) ha hb]
  have he : t⁻¹ * (t * (s : G)) = (s : G) := by group
  simpa only [he]

private theorem inductionTermMap_base_orbit
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (s : W) :
    orbitMap (inductionTermMap U V W hUW hVW s)
        (orbitBaseIndex (inductionTermSubgroup U V (s : G))) =
      Quotient.mk'' (orbitPullbackPoint U V W hUW hVW s) := by
  let K := inductionTermSubgroup U V (s : G)
  let q : (orbit G K).carrier := QuotientGroup.mk 1
  have hm := orbitMap_eq (inductionTermMap U V W hUW hVW s)
    (orbitBaseIndex K) q rfl
  rw [← hm]
  apply Quotient.sound'
  refine ⟨(s : G)⁻¹, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change QuotientGroup.mk ((s : G)⁻¹ * 1) =
      QuotientGroup.mk (1 * (s : G)⁻¹)
    congr 1
    group
  · change QuotientGroup.mk ((s : G)⁻¹ * (s : G)) =
      QuotientGroup.mk 1
    congr 1
    group

private theorem orbitPullbackOrbitToDoubleCoset_injective
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    Function.Injective (orbitPullbackOrbitToDoubleCoset U V W hUW hVW) := by
  intro o p hop
  rw [← orbitAnchor_tag (OrbitPullback U V W hUW hVW) o,
    ← orbitAnchor_tag (OrbitPullback U V W hUW hVW) p]
  apply Quotient.sound'
  let qo := orbitAnchor (OrbitPullback U V W hUW hVW) o
  let qp := orbitAnchor (OrbitPullback U V W hUW hVW) p
  let a := qo.1.1.out
  let b := qo.1.2.out
  let c := qp.1.1.out
  let d := qp.1.2.out
  have hoa : qo.1.1 = QuotientGroup.mk a := (QuotientGroup.out_eq' _).symm
  have hob : qo.1.2 = QuotientGroup.mk b := (QuotientGroup.out_eq' _).symm
  have hpc : qp.1.1 = QuotientGroup.mk c := (QuotientGroup.out_eq' _).symm
  have hpd : qp.1.2 = QuotientGroup.mk d := (QuotientGroup.out_eq' _).symm
  have heo := orbitPullbackOrbitToDoubleCoset_eq U V W hUW hVW o a b hoa hob
  have hep := orbitPullbackOrbitToDoubleCoset_eq U V W hUW hVW p c d hpc hpd
  have hdc := (DoubleCoset.eq _ _ _ _).mp (heo.symm.trans (hop.trans hep))
  obtain ⟨l, hl, r, hr, he⟩ := hdc
  let t : G := a * (l : W)⁻¹ * c⁻¹
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · have hpc' : (t • qp).1.1 = t • (QuotientGroup.mk c : G ⧸ U.toSubgroup) := by
      exact congrArg (t • ·) hpc
    rw [hpc', hoa]
    change QuotientGroup.mk (t * c) = QuotientGroup.mk a
    apply QuotientGroup.eq.mpr
    change (t * c)⁻¹ * a ∈ U
    have hlU : (l : G) ∈ U := hl
    dsimp [t]
    convert hlU using 1 <;> group
  · have hpd' : (t • qp).1.2 = t • (QuotientGroup.mk d : G ⧸ V.toSubgroup) := by
      exact congrArg (t • ·) hpd
    rw [hpd', hob]
    change QuotientGroup.mk (t * d) = QuotientGroup.mk b
    apply QuotientGroup.eq.mpr
    change (t * d)⁻¹ * b ∈ V
    have hrV : (r : G) ∈ V := hr
    have heg := congrArg Subtype.val he
    have heq : b⁻¹ * (a * (l : W)⁻¹ * c⁻¹ * d) = (r : W) := by
      calc
        b⁻¹ * (a * (l : W)⁻¹ * c⁻¹ * d) =
            (b⁻¹ * a * (l : W)⁻¹) * (c⁻¹ * d) := by group
        _ = (r : W) := by
          have heg' : c⁻¹ * d = (l : G) * (a⁻¹ * b) * (r : G) := by
            exact congrArg Subtype.val he
          rw [heg']
          have hlinv : ((l⁻¹ : W) : G) = (l : G)⁻¹ := rfl
          rw [hlinv]
          group
    have hm : b⁻¹ * (t * d) ∈ V := by
      have het : b⁻¹ * (t * d) = (r : G) := by
        dsimp [t]
        simpa only [map_inv] using heq
      rw [het]
      exact hrV
    convert V.inv_mem hm using 1 <;> group

private noncomputable def orbitPullbackOrbitEquivDoubleCoset
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    OrbitIndex (OrbitPullback U V W hUW hVW) ≃
      DoubleCoset.Quotient
        ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
        (V.toSubgroup.subgroupOf W.toSubgroup) :=
  Equiv.ofBijective (orbitPullbackOrbitToDoubleCoset U V W hUW hVW)
    ⟨orbitPullbackOrbitToDoubleCoset_injective U V W hUW hVW,
      orbitPullbackOrbitToDoubleCoset_surjective U V W hUW hVW⟩

private noncomputable def doubleCosetEquivReps
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    DoubleCoset.Quotient
        ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
        (V.toSubgroup.subgroupOf W.toSubgroup) ≃
      {s // s ∈ doubleCosetReps U V W hUW hVW} := by
  classical
  let Q := DoubleCoset.Quotient
      ((U.toSubgroup.subgroupOf W.toSubgroup) : Set W)
      (V.toSubgroup.subgroupOf W.toSubgroup)
  letI := doubleCosetFinite U V W hUW hVW
  letI : Fintype Q := Fintype.ofFinite Q
  let f : Q → {s // s ∈ doubleCosetReps U V W hUW hVW} := fun q =>
    ⟨(q.out : W).1, by
      rw [doubleCosetReps, Finset.mem_image]
      exact ⟨q, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q r hqr
    have hqr' := congrArg Subtype.val hqr
    dsimp only [f] at hqr'
    have hout : q.out = r.out := by
      apply Subtype.ext
      exact hqr'
    rw [← DoubleCoset.out_eq'
        (U.toSubgroup.subgroupOf W.toSubgroup)
        (V.toSubgroup.subgroupOf W.toSubgroup) q,
      ← DoubleCoset.out_eq'
        (U.toSubgroup.subgroupOf W.toSubgroup)
        (V.toSubgroup.subgroupOf W.toSubgroup) r,
      hout]
  · rintro ⟨s, hs⟩
    rw [doubleCosetReps, Finset.mem_image] at hs
    obtain ⟨q, _, rfl⟩ := hs
    exact ⟨q, rfl⟩

private noncomputable def orbitPullbackOrbitEquivReps
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    OrbitIndex (OrbitPullback U V W hUW hVW) ≃
      {s // s ∈ doubleCosetReps U V W hUW hVW} :=
  (orbitPullbackOrbitEquivDoubleCoset U V W hUW hVW).trans
    (doubleCosetEquivReps U V W hUW hVW)

private theorem sum_orbitPullback_eq_sum_reps
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W)
    [Fintype (OrbitIndex (OrbitPullback U V W hUW hVW))]
    {M : Type*} [AddCommMonoid M]
    (F : OrbitIndex (OrbitPullback U V W hUW hVW) → M)
    (T : G → M)
    (hterm : ∀ o, F o = T (orbitPullbackOrbitEquivReps U V W hUW hVW o).1) :
    ∑ o, F o = ∑ s ∈ doubleCosetReps U V W hUW hVW, T s := by
  classical
  let e := orbitPullbackOrbitEquivReps U V W hUW hVW
  calc
    ∑ o, F o = ∑ o, T (e o).1 := Finset.sum_congr rfl (fun o _ => hterm o)
    _ = ∑ s : {s // s ∈ doubleCosetReps U V W hUW hVW}, T s.1 :=
      e.sum_comp (fun s => T s.1)
    _ = ∑ s ∈ doubleCosetReps U V W hUW hVW, T s :=
      (Finset.sum_subtype (doubleCosetReps U V W hUW hVW)
        (fun _ => Iff.rfl) T).symm

set_option maxHeartbeats 1000000 in
private theorem canonical_orbit_term_anchor_transport (A : DoubleFunctor G)
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W)
    (s : G) (hsW : s ∈ W)
    (o : OrbitIndex (OrbitPullback U V W hUW hVW))
    (hti : orbitMap (inductionTermMap U V W hUW hVW ⟨s, hsW⟩)
      (orbitBaseIndex (inductionTermSubgroup U V s)) = o) :
    let l := orbitComponentMor (orbitPullbackLeft U V W hUW hVW) o ≫
      orbitPresentation U (orbitMap (orbitPullbackLeft U V W hUW hVW) o)
    let r := orbitComponentMor (orbitPullbackRight U V W hUW hVW) o ≫
      orbitPresentation V (orbitMap (orbitPullbackRight U V W hUW hVW) o)
    (A.push l).comp (A.pull r) =
      (A.push (inductionTermLeft U V s)).comp
        (A.pull (inductionTermRight U V s)) := by
  classical
  let sw : W := ⟨s, hsW⟩
  let K := inductionTermSubgroup U V s
  let t := inductionTermMap U V W hUW hVW sw
  let i := orbitBaseIndex K
  change orbitMap t i = o at hti
  subst o
  obtain ⟨cinv, hc, hc'⟩ := orbitComponentMor_inverse_of_injective t
    (inductionTermMap_injective U V W hUW hVW sw) i
  let c := orbitComponentMor t i
  let pres := orbitPresentation K i
  let d := cinv ≫ pres
  let pP := orbitComponentInclusion
    (OrbitPullback U V W hUW hVW) (orbitMap t i)
  have hnatT : pres ≫ t = c ≫ pP := by
    simpa only [pres, c, pP, K, sw] using
      (orbitComponentInclusion_natural t i).symm
  have hdleft : d ≫ inductionTermLeft U V s =
      orbitComponentMor (orbitPullbackLeft U V W hUW hVW) (orbitMap t i) ≫
        orbitPresentation U
          (orbitMap (orbitPullbackLeft U V W hUW hVW) (orbitMap t i)) := by
    rw [← inductionTermMap_left U V W hUW hVW sw]
    change ((cinv ≫ pres) ≫ t) ≫ orbitPullbackLeft U V W hUW hVW = _
    rw [Category.assoc cinv pres t, hnatT]
    rw [← Category.assoc cinv c pP, hc', Category.id_comp]
    simpa only [pP, orbitComponentInclusion, orbitPresentation] using
      (orbitComponentInclusion_natural
        (orbitPullbackLeft U V W hUW hVW) (orbitMap t i)).symm
  have hdright : d ≫ inductionTermRight U V s =
      orbitComponentMor (orbitPullbackRight U V W hUW hVW) (orbitMap t i) ≫
        orbitPresentation V
          (orbitMap (orbitPullbackRight U V W hUW hVW) (orbitMap t i)) := by
    rw [← inductionTermMap_right U V W hUW hVW sw]
    change ((cinv ≫ pres) ≫ t) ≫ orbitPullbackRight U V W hUW hVW = _
    rw [Category.assoc cinv pres t, hnatT]
    rw [← Category.assoc cinv c pP, hc', Category.id_comp]
    simpa only [pP, orbitComponentInclusion, orbitPresentation] using
      (orbitComponentInclusion_natural
        (orbitPullbackRight U V W hUW hVW) (orbitMap t i)).symm
  dsimp only
  rw [← hdleft, ← hdright, A.push_comp, A.pull_comp]
  let dinv := orbitPresentationInverse K i ≫ c
  have hdinvLeft : d ≫ dinv = 𝟙 _ := by
    change (cinv ≫ pres) ≫ (orbitPresentationInverse K i ≫ c) = 𝟙 _
    rw [Category.assoc, ← Category.assoc pres, orbitPresentationInverse_left,
      Category.id_comp, hc']
  have hdinvRight : dinv ≫ d = 𝟙 _ := by
    change (orbitPresentationInverse K i ≫ c) ≫ (cinv ≫ pres) = 𝟙 _
    rw [Category.assoc, ← Category.assoc c, hc, Category.id_comp,
      orbitPresentationInverse_right]
  have hpull : A.pull d = A.push dinv :=
    A.inverse d dinv hdinvLeft hdinvRight
  rw [hpull]
  change (A.push (inductionTermLeft U V s)).comp
    ((A.push d).comp ((A.push dinv).comp
      (A.pull (inductionTermRight U V s)))) = _
  congr 1
  rw [← AddMonoidHom.comp_assoc, ← A.push_comp dinv d,
    hdinvRight, A.push_id, AddMonoidHom.id_comp]


private theorem extensionOrbitEquiv_apply_at (A : DoubleFunctor G)
    (V : OpenSubgroup G) (a : extensionObj A (orbit G V))
    (i : OrbitIndex (orbit G V)) :
    extensionOrbitEquiv A V a = A.push (orbitPresentation V i) (a i) := by
  letI : Subsingleton (OrbitIndex (orbit G V)) :=
    orbitIndex_subsingleton_of_connected _ (orbit_connected V)
  have hi : i = orbitBaseIndex V := Subsingleton.elim _ _
  subst i
  exact extensionOrbitEquiv_apply A V a

private theorem orbitPresentation_push_cast (A : DoubleFunctor G)
    (U : OpenSubgroup G) {i j : OrbitIndex (orbit G U)} (h : i = j)
    (x : A.obj (orbitStabilizer (orbit G U) i)) :
    A.push (orbitPresentation U j) (h ▸ x) =
      A.push (orbitPresentation U i) x := by
  subst j
  rfl

private theorem canonical_pullback_mackey (A : DoubleFunctor G)
    (hA : HasInductionFormula G A)
    (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) :
    (extensionPush A (orbitPullbackLeft U V W hUW hVW)).comp
        (extensionPull A (orbitPullbackRight U V W hUW hVW)) =
      (extensionPull A (projection G U W hUW)).comp
        (extensionPush A (projection G V W hVW)) := by
  classical
  let P := OrbitPullback U V W hUW hVW
  let l := orbitPullbackLeft U V W hUW hVW
  let r := orbitPullbackRight U V W hUW hVW
  let iU := orbitBaseIndex U
  let iV := orbitBaseIndex V
  letI : Subsingleton (OrbitIndex (orbit G U)) :=
    orbitIndex_subsingleton_of_connected _ (orbit_connected U)
  letI : Subsingleton (OrbitIndex (orbit G V)) :=
    orbitIndex_subsingleton_of_connected _ (orbit_connected V)
  letI : Fintype (OrbitIndex P) := Fintype.ofFinite _
  apply AddMonoidHom.ext
  intro a
  apply (extensionOrbitEquiv A U).injective
  simp only [AddMonoidHom.comp_apply]
  rw [extensionOrbitEquiv_pull, extensionOrbitEquiv_push]
  rw [extensionOrbitEquiv_apply]
  change A.push (orbitPresentation U iU)
      (localFiniteDependentPush
        (fun o : OrbitIndex P => A.obj (orbitStabilizer P o))
        (fun i : OrbitIndex (orbit G U) => A.obj (orbitStabilizer (orbit G U) i))
        (orbitMap l) (fun o => A.push (orbitComponentMor l o))
        (extensionPull A r a) iU) = _
  unfold localFiniteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  have hlbase : ∀ o : OrbitIndex P, orbitMap l o = iU := fun o =>
    Subsingleton.elim _ _
  simp only [hlbase, dif_pos]
  have haV : ∀ o : OrbitIndex P,
      A.pull (orbitComponentMor r o) (a (orbitMap r o)) =
        A.pull (orbitComponentMor r o ≫
          orbitPresentation V (orbitMap r o)) (extensionOrbitEquiv A V a) := by
    intro o
    rw [A.pull_comp, extensionOrbitEquiv_apply_at A V a (orbitMap r o)]
    have hp := A.inverse
      (orbitPresentation V (orbitMap r o))
      (orbitPresentationInverse V (orbitMap r o))
      (orbitPresentationInverse_left V (orbitMap r o))
      (orbitPresentationInverse_right V (orbitMap r o))
    rw [hp]
    have hc := A.push_comp (orbitPresentation V (orbitMap r o))
      (orbitPresentationInverse V (orbitMap r o))
    have hid : (A.push (orbitPresentationInverse V (orbitMap r o))).comp
        (A.push (orbitPresentation V (orbitMap r o))) = AddMonoidHom.id _ := by
      rw [← hc, orbitPresentationInverse_left, A.push_id]
    exact congrArg (A.pull (orbitComponentMor r o))
      (DFunLike.congr_fun hid (a (orbitMap r o))).symm


  have hind := congrArg (fun q => q (extensionOrbitEquiv A V a))
    (inductionFormula_available A hA U V W hUW hVW)
  simp only [AddMonoidHom.comp_apply, map_sum] at hind
  rw [hind]

  let b := extensionOrbitEquiv A V a
  let F : OrbitIndex P → A.obj U := fun o =>
    ((A.push (orbitComponentMor l o ≫
      orbitPresentation U (orbitMap l o))).comp
      (A.pull (orbitComponentMor r o ≫
        orbitPresentation V (orbitMap r o)))) b
  let T : G → A.obj U := fun s =>
    ((A.push (inductionTermLeft U V s)).comp
      (A.pull (inductionTermRight U V s))) b
  calc
    _ = ∑ o : OrbitIndex P, F o := by
          apply Finset.sum_congr rfl
          intro o _
          let x := A.push (orbitComponentMor l o)
            (A.pull (orbitComponentMor r o) (a (orbitMap r o)))
          refine (orbitPresentation_push_cast A U (hlbase o) x).trans ?_
          change A.push (orbitPresentation U (orbitMap l o))
            (A.push (orbitComponentMor l o)
              (A.pull (orbitComponentMor r o) (a (orbitMap r o)))) = F o
          rw [haV o]
          change ((A.push (orbitPresentation U (orbitMap l o))).comp
              (A.push (orbitComponentMor l o)))
              (A.pull (orbitComponentMor r o ≫
                orbitPresentation V (orbitMap r o)) b) = _
          rw [← A.push_comp]
          rfl
    _ = ∑ s ∈ doubleCosetReps U V W hUW hVW, T s := by
      apply sum_orbitPullback_eq_sum_reps U V W hUW hVW F T
      intro o
      let s := (orbitPullbackOrbitEquivReps U V W hUW hVW o).1
      have hs : s ∈ doubleCosetReps U V W hUW hVW :=
        (orbitPullbackOrbitEquivReps U V W hUW hVW o).2
      have hti : orbitMap
          (inductionTermMap U V W hUW hVW ⟨s,
            (doubleCosetReps_spec U V W hUW hVW).1 s hs⟩)
          (orbitBaseIndex (inductionTermSubgroup U V s)) = o := by
        apply orbitPullbackOrbitToDoubleCoset_injective U V W hUW hVW
        rw [inductionTermMap_base_orbit,
          orbitPullbackOrbitToDoubleCoset_point]
        change DoubleCoset.mk _ _
          (⟨s, (doubleCosetReps_spec U V W hUW hVW).1 s hs⟩ : W) = _
        let q := orbitPullbackOrbitToDoubleCoset U V W hUW hVW o
        have hsout : s = (q.out : W).1 := by
          rfl
        subst s
        exact DoubleCoset.out_eq' _ _ q
      exact DFunLike.congr_fun
        (canonical_orbit_term_anchor_transport A U V W hUW hVW s
          ((doubleCosetReps_spec U V W hUW hVW).1 s hs) o hti) b
    _ = _ := by
      calc
        ∑ s ∈ doubleCosetReps U V W hUW hVW, T s =
            ∑ s ∈ doubleCosetReps U V W hUW hVW,
              ((A.push (projection G
                (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
                (conjugate_inf_le G s U V))).comp
                ((A.push (conjugation G s
                  (V ⊓ conjugate G s⁻¹ U))).comp
                  (A.pull (projection G
                    (V ⊓ conjugate G s⁻¹ U) V inf_le_left)))) b := by
          apply Finset.sum_congr rfl
          intro s hs
          exact DFunLike.congr_fun
            (termwise_induction_map_identity A U V W hUW hVW
              ⟨s, (doubleCosetReps_spec U V W hUW hVW).1 s hs⟩) b
        _ = _ := by
          let Q : G → (A.obj V →+ A.obj U) := fun s =>
            (A.push (projection G
              (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
              (conjugate_inf_le G s U V))).comp
              ((A.push (conjugation G s
                (V ⊓ conjugate G s⁻¹ U))).comp
                (A.pull (projection G
                  (V ⊓ conjugate G s⁻¹ U) V inf_le_left)))
          change (∑ s ∈ doubleCosetReps U V W hUW hVW,
              Q s (extensionOrbitEquiv A V a)) =
            (∑ s ∈ doubleCosetReps U V W hUW hVW, Q s)
              (extensionOrbitEquiv A V a)
          have hc := AddMonoidHom.coe_finset_sum Q
            (doubleCosetReps U V W hUW hVW)
          simpa only [Finset.sum_apply] using
            (congrFun hc (extensionOrbitEquiv A V a)).symm



/-! Proof-local orbit restrictions used to reduce Mackey squares to connected pieces.
Adapted from the original `Common.ClassField.OrbitMackeyRestriction` development. -/
private noncomputable def localOrbitSourcePartAction {X X' : BSet G}
    (g' : X' ⟶ X) (o : OrbitIndex X) : SubMulAction G X'.carrier where
  carrier := {w | g'.1 w ∈ MulAction.orbit G o.out}
  smul_mem' := by
    intro σ w hw
    obtain ⟨τ, hτ⟩ := hw
    refine ⟨σ * τ, ?_⟩
    change τ • o.out = g'.1 w at hτ
    change (σ * τ) • o.out = g'.1 (σ • w)
    rw [mul_smul, hτ, g'.2]

private noncomputable def localOrbitSourcePart {X X' : BSet G}
    (g' : X' ⟶ X) (o : OrbitIndex X) : BSet G where
  carrier := localOrbitSourcePartAction g' o
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

private def localOrbitSourcePartInclusion {X X' : BSet G}
    (g' : X' ⟶ X) (o : OrbitIndex X) : localOrbitSourcePart g' o ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

private def localOrbitSourcePartLeft {X X' : BSet G}
    (g' : X' ⟶ X) (o : OrbitIndex X) :
    localOrbitSourcePart g' o ⟶ orbitSubobject X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

private theorem localOrbitSourcePart_cartesian {X X' : BSet G}
    (g' : X' ⟶ X) (o : OrbitIndex X) :
    IsCartesianSq G (orbitSubobject X o) X (localOrbitSourcePart g' o) X'
      (localOrbitSourcePartLeft g' o) (localOrbitSourcePartInclusion g' o)
      (orbitSubobjectInclusion X o) g' := by
  constructor
  · intro w
    rfl
  · intro a w hw
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out
      rw [← hw]
      exact a.2
    · exact ⟨Subtype.ext hw.symm, rfl⟩
    · intro z hz
      exact Subtype.ext hz.2

private theorem localOrbitSourcePart_main_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : OrbitIndex X) :
    IsCartesianSq G (orbitSubobject X o) Y (localOrbitSourcePart g' o) Y'
      (localOrbitSourcePartLeft g' o)
      (localOrbitSourcePartInclusion g' o ≫ f')
      (orbitSubobjectInclusion X o ≫ f) g := by
  constructor
  · intro w
    exact h.1 w.1
  · intro a b hab
    obtain ⟨w, hw, huniq⟩ := h.2 a.1 b hab
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out
      rw [hw.1]
      exact a.2
    · exact ⟨Subtype.ext hw.1, hw.2⟩
    · intro z hz
      apply Subtype.ext
      exact huniq z.1 ⟨congrArg Subtype.val hz.1, hz.2⟩

/-- The two orbit conditions form an invariant subset of the cartesian source. -/
private noncomputable def localOrbitSquarePartAction {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    SubMulAction G X'.carrier where
  carrier := {w : X'.carrier |
    g'.1 w ∈ MulAction.orbit G o.out ∧ f'.1 w ∈ MulAction.orbit G p.out}
  smul_mem' := by
    intro σ w hw
    constructor
    · obtain ⟨τ, hτ⟩ := hw.1
      refine ⟨σ * τ, ?_⟩
      change τ • o.out = g'.1 w at hτ
      change (σ * τ) • o.out = g'.1 (σ • w)
      rw [mul_smul, hτ, g'.2]
    · obtain ⟨τ, hτ⟩ := hw.2
      refine ⟨σ * τ, ?_⟩
      change τ • p.out = f'.1 w at hτ
      change (σ * τ) • p.out = f'.1 (σ • w)
      rw [mul_smul, hτ, f'.2]

/-- The part of a cartesian source whose two projections lie in specified
orbits of the horizontal source and vertical source. -/
private noncomputable def localOrbitSquarePart {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') : BSet G where
  carrier := localOrbitSquarePartAction g' f' o p
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

private def localOrbitSquarePartInclusion {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    localOrbitSquarePart g' f' o p ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

private def localOrbitSquarePartLeft {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    localOrbitSquarePart g' f' o p ⟶ orbitSubobject X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2.1⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

private def localOrbitSquarePartRight {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    localOrbitSquarePart g' f' o p ⟶ orbitSubobject Y' p :=
  ⟨fun w => ⟨f'.1 w.1, w.2.2⟩, fun s w => Subtype.ext (f'.2 s w.1)⟩

private def localOrbitSquarePartToSource {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    localOrbitSquarePart g' f' o p ⟶ localOrbitSourcePart g' o :=
  ⟨fun w => ⟨w.1, w.2.1⟩, fun _ _ => rfl⟩

private theorem localOrbitSquarePart_target_cartesian {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    IsCartesianSq G (localOrbitSourcePart g' o) Y'
      (localOrbitSquarePart g' f' o p) (orbitSubobject Y' p)
      (localOrbitSquarePartToSource g' f' o p)
      (localOrbitSquarePartRight g' f' o p)
      (localOrbitSourcePartInclusion g' o ≫ f')
      (orbitSubobjectInclusion Y' p) := by
  constructor
  · intro w
    rfl
  · intro w b hw
    refine ⟨⟨w.1, ⟨w.2, ?_⟩⟩, ?_, ?_⟩
    · change f'.1 w.1 ∈ MulAction.orbit G p.out
      change f'.1 w.1 = b.1 at hw
      rw [hw]
      exact b.2
    · exact ⟨rfl, Subtype.ext hw⟩
    · intro z hz
      apply Subtype.ext
      exact congrArg (fun t : (localOrbitSourcePart g' o).carrier => t.1) hz.1

private theorem localOrbitSquarePart_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : OrbitIndex X) (p : OrbitIndex Y') :
    IsCartesianSq G (orbitSubobject X o) Y
      (localOrbitSquarePart g' f' o p) (orbitSubobject Y' p)
      (localOrbitSquarePartLeft g' f' o p) (localOrbitSquarePartRight g' f' o p)
      (orbitSubobjectInclusion X o ≫ f)
      (orbitSubobjectInclusion Y' p ≫ g) := by
  constructor
  · intro w
    exact h.1 w.1
  · intro a b hab
    obtain ⟨w, hw, huniq⟩ := h.2 a.1 b.1 hab
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out ∧
        f'.1 w ∈ MulAction.orbit G p.out
      rw [hw.1, hw.2]
      exact ⟨a.2, b.2⟩
    · exact ⟨Subtype.ext hw.1, Subtype.ext hw.2⟩
    · intro z hz
      apply Subtype.ext
      exact huniq z.1 ⟨congrArg Subtype.val hz.1, congrArg Subtype.val hz.2⟩


private theorem extensionMackey_of_connected
    (A : DoubleFunctor G)
    (hconn : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsConn G X → IsConn G Y' →
      IsCartesianSq G X Y X' Y' g' f' f g →
      (extensionPush A f').comp (extensionPull A g') =
        (extensionPull A g).comp (extensionPush A f)) : ExtensionMackey A := by
  classical
  intro X Y X' Y' g' f' f g h
  apply AddMonoidHom.ext
  intro a
  apply extensionPullInclusions_ext A Y'
  intro p
  let j := orbitSubobjectInclusion Y' p
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  have hsum := extension_sum_orbits A X a
  rw [← hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  let i := orbitSubobjectInclusion X o
  let S := localOrbitSourcePart g' o
  let k := localOrbitSourcePartInclusion g' o
  let l := localOrbitSourcePartLeft g' o
  let T := localOrbitSquarePart g' f' o p
  let kt := localOrbitSquarePartToSource g' f' o p
  let r := localOrbitSquarePartRight g' f' o p
  let lt := localOrbitSquarePartLeft g' f' o p
  have hs := localOrbitSourcePart_cartesian g' o
  have ht := localOrbitSquarePart_target_cartesian g' f' o p
  have hc := localOrbitSquarePart_cartesian g' f' f g h o p
  have hinj := DFunLike.congr_fun
    (extensionMackey_of_horizontal_injective A l k i g' hs
      (orbitSubobjectInclusion_injective X o))
  have hmain := DFunLike.congr_fun
    (extensionMackey_of_vertical_injective A kt r
      (k ≫ f') j ht
      (orbitSubobjectInclusion_injective Y' p))
  have hconnected := DFunLike.congr_fun
    (hconn lt r (i ≫ f) (j ≫ g)
      (orbitSubobject_connected X o)
      (orbitSubobject_connected Y' p) hc)
  let z := extensionPull A i a
  have hkl : kt ≫ l = lt := rfl
  calc
    extensionPull A j
        (((extensionPush A f').comp (extensionPull A g'))
          (extensionPush A i z)) =
      extensionPull A j
          (extensionPush A f'
          (extensionPush A k (extensionPull A l z))) := by
            change extensionPull A j
              (extensionPush A f'
                (extensionPull A g' (extensionPush A i z))) = _
            rw [show extensionPull A g' (extensionPush A i z) =
              extensionPush A k (extensionPull A l z) from (hinj z).symm]
    _ = extensionPull A j
        (extensionPush A (k ≫ f') (extensionPull A l z)) := by
          congr 1
          exact (DFunLike.congr_fun (extensionPush_comp A k f') _).symm
    _ = extensionPush A r
        (extensionPull A kt (extensionPull A l z)) := by
          exact (hmain (extensionPull A l z)).symm
    _ = extensionPush A r (extensionPull A lt z) := by
          congr 1
          rw [← hkl]
          exact (DFunLike.congr_fun (extensionPull_comp A kt l) z).symm
    _ = extensionPull A (j ≫ g)
        (extensionPush A (i ≫ f) z) := hconnected z
    _ = extensionPull A j
        (extensionPull A g
          (extensionPush A (i ≫ f) z)) := by
          exact DFunLike.congr_fun (extensionPull_comp A j g) _
    _ = extensionPull A j
        (extensionPull A g
          (extensionPush A f (extensionPush A i z))) := by
          congr 2
          exact DFunLike.congr_fun (extensionPush_comp A i f) z



private def pointStabilizer (X : BSet G) (x : X.carrier) : OpenSubgroup G where
  carrier := {s : G | s • x = x}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; change (a * b) • x = x; rw [mul_smul, hb, ha]
  inv_mem' := by intro a ha; exact (inv_smul_eq_iff).mpr ha.symm
  isOpen' := X.cont x

private noncomputable def pointPresentation (X : BSet G) (x : X.carrier) :
    orbit G (pointStabilizer X x) ⟶ X :=
  ⟨MulAction.ofQuotientStabilizer G x,
    fun s q => MulAction.ofQuotientStabilizer_smul G x s q⟩

private theorem pointPresentation_bijective (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) : Function.Bijective (pointPresentation X x).1 := by
  constructor
  · exact MulAction.injective_ofQuotientStabilizer G x
  · intro y
    obtain ⟨s, hs⟩ := hX.2 x y
    exact ⟨QuotientGroup.mk s, hs⟩

private noncomputable def bSetInverse {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Bijective f.1) : Y ⟶ X := by
  let e := Equiv.ofBijective f.1 hf
  refine ⟨e.symm, ?_⟩
  intro s y
  apply hf.1
  change f.1 (e.symm (s • y)) = f.1 (s • e.symm y)
  calc
    _ = s • y := e.apply_symm_apply _
    _ = s • f.1 (e.symm y) := congrArg (s • ·) (e.apply_symm_apply y).symm
    _ = _ := (f.2 s _).symm

private theorem bSetInverse_left {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Bijective f.1) : f ≫ bSetInverse f hf = 𝟙 X := by
  apply Subtype.ext
  funext x
  change (Equiv.ofBijective f.1 hf).symm (f.1 x) = x
  exact (Equiv.ofBijective f.1 hf).symm_apply_apply x

private theorem bSetInverse_right {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Bijective f.1) : bSetInverse f hf ≫ f = 𝟙 Y := by
  apply Subtype.ext
  funext y
  change f.1 ((Equiv.ofBijective f.1 hf).symm y) = y
  exact (Equiv.ofBijective f.1 hf).apply_symm_apply y

private theorem pointStabilizer_map_le {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    pointStabilizer X x ≤ pointStabilizer Y (f.1 x) := by
  intro s hs
  change s • f.1 x = f.1 x
  rw [← f.2, hs]

private theorem pointPresentation_projection {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) :
    pointPresentation X x ≫ f =
      projection G (pointStabilizer X x) (pointStabilizer Y (f.1 x))
        (pointStabilizer_map_le f x) ≫ pointPresentation Y (f.1 x) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ s =>
      change f.1 (s • x) = s • f.1 x
      exact f.2 s x

private theorem pointPresentation_projection_to {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (y : Y.carrier) (hxy : f.1 x = y)
    (hle : pointStabilizer X x ≤ pointStabilizer Y y) :
    pointPresentation X x ≫ f =
      projection G (pointStabilizer X x) (pointStabilizer Y y) hle ≫
        pointPresentation Y y := by
  subst y
  simpa only using pointPresentation_projection f x

private theorem pointPresentation_eq_of_base {X : BSet G} (x y : X.carrier)
    (hxy : x = y) : HEq (pointPresentation X x) (pointPresentation X y) := by
  subst y
  rfl

private noncomputable def connectedSquareFromPullback
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (w : X'.carrier) :
    let U := pointStabilizer X (g'.1 w)
    let V := pointStabilizer Y' (f'.1 w)
    let W := pointStabilizer Y (f.1 (g'.1 w))
    let hUW : U ≤ W := pointStabilizer_map_le f (g'.1 w)
    let hVW : V ≤ W := by
      intro s hs
      change s • f.1 (g'.1 w) = f.1 (g'.1 w)
      rw [h.1 w]
      change s • g.1 (f'.1 w) = g.1 (f'.1 w)
      rw [← g.2, hs]
    OrbitPullback U V W hUW hVW ⟶ X' := by
  dsimp only
  let U := pointStabilizer X (g'.1 w)
  let V := pointStabilizer Y' (f'.1 w)
  let W := pointStabilizer Y (f.1 (g'.1 w))
  let hUW : U ≤ W := pointStabilizer_map_le f (g'.1 w)
  let hVW : V ≤ W := by
    intro s hs
    change s • f.1 (g'.1 w) = f.1 (g'.1 w)
    rw [h.1 w]
    change s • g.1 (f'.1 w) = g.1 (f'.1 w)
    rw [← g.2, hs]
  let pX := pointPresentation X (g'.1 w)
  let pY' := pointPresentation Y' (f'.1 w)
  let l := orbitPullbackLeft U V W hUW hVW
  let r := orbitPullbackRight U V W hUW hVW
  have hcompat (q : (OrbitPullback U V W hUW hVW).carrier) :
      f.1 (pX.1 (l.1 q)) = g.1 (pY'.1 (r.1 q)) := by
    have hpX := congrArg (fun m => m.1 (l.1 q))
      (pointPresentation_projection f (g'.1 w))
    have hpY := congrArg (fun m => m.1 (r.1 q))
      (pointPresentation_projection_to g (f'.1 w) (f.1 (g'.1 w))
        (h.1 w).symm hVW)
    calc
      _ = (pointPresentation Y (f.1 (g'.1 w))).1
          ((projection G U W hUW).1 (l.1 q)) := hpX
      _ = (pointPresentation Y (f.1 (g'.1 w))).1
          ((projection G V W hVW).1 (r.1 q)) :=
        congrArg (pointPresentation Y (f.1 (g'.1 w))).1 q.2
      _ = _ := hpY.symm
  let φ : (OrbitPullback U V W hUW hVW).carrier → X'.carrier := fun q =>
    Classical.choose (h.2 (pX.1 (l.1 q)) (pY'.1 (r.1 q)) (hcompat q))
  have hφ (q) : g'.1 (φ q) = pX.1 (l.1 q) ∧ f'.1 (φ q) = pY'.1 (r.1 q) :=
    (Classical.choose_spec (h.2 (pX.1 (l.1 q)) (pY'.1 (r.1 q)) (hcompat q))).1
  refine ⟨φ, ?_⟩
  intro s q
  let hu := (Classical.choose_spec
    (h.2 (pX.1 (l.1 (s • q))) (pY'.1 (r.1 (s • q))) (hcompat (s • q)))).2
  exact (hu (s • φ q) (by
    constructor
    · rw [g'.2, hφ q |>.1, ← pX.2, ← l.2]
    · rw [f'.2, hφ q |>.2, ← pY'.2, ← r.2])).symm

private theorem connectedSquareFromPullback_bijective
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (w : X'.carrier) :
    Function.Bijective (connectedSquareFromPullback g' f' f g h w).1 := by
  let U := pointStabilizer X (g'.1 w)
  let V := pointStabilizer Y' (f'.1 w)
  let W := pointStabilizer Y (f.1 (g'.1 w))
  let hUW : U ≤ W := pointStabilizer_map_le f (g'.1 w)
  let hVW : V ≤ W := by
    intro s hs
    change s • f.1 (g'.1 w) = f.1 (g'.1 w)
    rw [h.1 w]
    change s • g.1 (f'.1 w) = g.1 (f'.1 w)
    rw [← g.2, hs]
  let pX := pointPresentation X (g'.1 w)
  let pY' := pointPresentation Y' (f'.1 w)
  let eX := Equiv.ofBijective pX.1 (pointPresentation_bijective X hX (g'.1 w))
  let eY' := Equiv.ofBijective pY'.1 (pointPresentation_bijective Y' hY' (f'.1 w))
  let c := connectedSquareFromPullback g' f' f g h w
  have hc (q) : g'.1 (c.1 q) = pX.1 q.1.1 ∧ f'.1 (c.1 q) = pY'.1 q.1.2 := by
    unfold c connectedSquareFromPullback
    dsimp only
    let hq : f.1 ((pointPresentation X (g'.1 w)).1
          ((orbitPullbackLeft U V W hUW hVW).1 q)) =
        g.1 ((pointPresentation Y' (f'.1 w)).1
          ((orbitPullbackRight U V W hUW hVW).1 q)) := by
      have hpX := congrArg (fun m => m.1 ((orbitPullbackLeft U V W hUW hVW).1 q))
        (pointPresentation_projection f (g'.1 w))
      have hpY := congrArg (fun m => m.1 ((orbitPullbackRight U V W hUW hVW).1 q))
        (pointPresentation_projection_to g (f'.1 w) (f.1 (g'.1 w))
        (h.1 w).symm hVW)
      calc
        _ = (pointPresentation Y (f.1 (g'.1 w))).1
            ((projection G U W hUW).1
              ((orbitPullbackLeft U V W hUW hVW).1 q)) := hpX
        _ = (pointPresentation Y (f.1 (g'.1 w))).1
            ((projection G V W hVW).1
              ((orbitPullbackRight U V W hUW hVW).1 q)) :=
          congrArg (pointPresentation Y (f.1 (g'.1 w))).1 q.2
        _ = _ := hpY.symm
    exact (Classical.choose_spec (h.2 _ _ hq)).1
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · apply eX.injective
      exact (hc a).1.symm.trans ((congrArg g'.1 hab).trans (hc b).1)
    · apply eY'.injective
      exact (hc a).2.symm.trans ((congrArg f'.1 hab).trans (hc b).2)
  · intro z
    let a := eX.symm (g'.1 z)
    let b := eY'.symm (f'.1 z)
    have ha : pX.1 a = g'.1 z := eX.apply_symm_apply _
    have hb : pY'.1 b = f'.1 z := eY'.apply_symm_apply _
    have hab : (projection G U W hUW).1 a = (projection G V W hVW).1 b := by
      apply MulAction.injective_ofQuotientStabilizer G (f.1 (g'.1 w))
      calc
        _ = f.1 (pX.1 a) := (congrArg (fun m => m.1 a)
          (pointPresentation_projection f (g'.1 w))).symm
        _ = f.1 (g'.1 z) := congrArg f.1 ha
        _ = g.1 (f'.1 z) := h.1 z
        _ = g.1 (pY'.1 b) := congrArg g.1 hb.symm
        _ = _ := congrArg (fun m => m.1 b)
          (pointPresentation_projection_to g (f'.1 w) (f.1 (g'.1 w))
            (h.1 w).symm hVW)

    let q : (OrbitPullback U V W hUW hVW).carrier := ⟨(a, b), hab⟩
    refine ⟨q, ?_⟩
    obtain ⟨z₀, hz₀, hu⟩ := h.2 (g'.1 z) (f'.1 z) (h.1 z)
    apply (hu _ ?_).trans (hu z ⟨rfl, rfl⟩).symm
    exact ⟨(hc q).1.trans ha, (hc q).2.trans hb⟩

private theorem extensionMackey_of_induction (A : DoubleFunctor G)
    (hA : HasInductionFormula G A) : ExtensionMackey A := by
  apply extensionMackey_of_connected A
  intro X Y X' Y' g' f' f g hX hY' h
  classical
  obtain hE | hN := isEmpty_or_nonempty X'.carrier
  · letI : IsEmpty X'.carrier := hE
    apply AddMonoidHom.ext
    intro a
    apply funext
    intro j
    let y := orbitAnchor Y' j
    have hnone : ¬ ∃ x, f.1 x = g.1 y := by
      rintro ⟨x, hx⟩
      obtain ⟨w, _, _⟩ := h.2 x y hx
      exact isEmptyElim w
    have hzero : extensionPush A f a (orbitMap g j) = 0 := by
      apply extensionPush_eq_zero_at A f a (orbitMap g j)
      intro i
      let x := orbitAnchor X i
      have htag : orbitMap f i = Quotient.mk'' (f.1 x) :=
        (orbitMap_eq f i x (orbitAnchor_tag X i)).symm
      have hgj : orbitMap g j = Quotient.mk'' (g.1 y) :=
        (orbitMap_eq g j y (orbitAnchor_tag Y' j)).symm
      rw [htag, hgj]
      intro heq
      obtain ⟨s, hs⟩ := Quotient.exact heq
      apply hnone
      refine ⟨s⁻¹ • x, ?_⟩
      rw [f.2, ← hs, inv_smul_smul]
    change extensionPush A f' (extensionPull A g' a) j =
      A.pull (orbitComponentMor g j) (extensionPush A f a (orbitMap g j))
    rw [hzero, map_zero]
    let E : BSet G := X'
    have hs : Subsingleton (extensionObj A E) :=
      ⟨fun q r => by
        funext o
        exact isEmptyElim (orbitAnchor E o)⟩
    exact (congrArg (fun q : extensionObj A E => extensionPush A f' q j)
      (Subsingleton.elim (extensionPull A g' a) 0)).trans
        (congrArg (fun q => q j) (map_zero (extensionPush A f')))
  · letI : Nonempty X'.carrier := hN
    let w : X'.carrier := Classical.choice hN
    have hswap : IsCartesianSq G Y' Y X' X f' g' g f := by
      constructor
      · intro z
        exact (h.1 z).symm
      · intro b a hba
        simpa only [and_comm] using h.2 a b hba.symm
    let U := pointStabilizer Y' (f'.1 w)
    let V := pointStabilizer X (g'.1 w)
    let W := pointStabilizer Y (g.1 (f'.1 w))
    let hUW : U ≤ W := pointStabilizer_map_le g (f'.1 w)
    let hVW : V ≤ W := by
      intro s hs
      change s • g.1 (f'.1 w) = g.1 (f'.1 w)
      rw [← h.1 w]
      change s • f.1 (g'.1 w) = f.1 (g'.1 w)
      rw [← f.2, hs]
    let l := orbitPullbackLeft U V W hUW hVW
    let r := orbitPullbackRight U V W hUW hVW
    let pY' := pointPresentation Y' (f'.1 w)
    let pX := pointPresentation X (g'.1 w)
    let c := connectedSquareFromPullback f' g' g f hswap w
    have hc : Function.Bijective c.1 :=
      connectedSquareFromPullback_bijective f' g' g f hswap hY' hX w
    let ci := bSetInverse c hc
    have hcompat (q : (OrbitPullback U V W hUW hVW).carrier) :
        g.1 (pY'.1 (l.1 q)) = f.1 (pX.1 (r.1 q)) := by
      have hy := congrArg (fun m => m.1 (l.1 q))
        (pointPresentation_projection g (f'.1 w))
      have hx := congrArg (fun m => m.1 (r.1 q))
        (pointPresentation_projection_to f (g'.1 w) (g.1 (f'.1 w))
          (h.1 w) hVW)
      exact hy.trans ((congrArg (pointPresentation Y (g.1 (f'.1 w))).1 q.2).trans hx.symm)
    have hcl : c ≫ f' = l ≫ pY' := by
      apply Subtype.ext
      funext q
      change f'.1 (c.1 q) = pY'.1 (l.1 q)
      unfold c connectedSquareFromPullback
      dsimp only
      exact (Classical.choose_spec (hswap.2 _ _ (hcompat q))).1.1
    have hcr : c ≫ g' = r ≫ pX := by
      apply Subtype.ext
      funext q
      change g'.1 (c.1 q) = pX.1 (r.1 q)
      unfold c connectedSquareFromPullback
      dsimp only
      exact (Classical.choose_spec (hswap.2 _ _ (hcompat q))).1.2
    have hpY : pY' ≫ g = projection G U W hUW ≫
        pointPresentation Y (g.1 (f'.1 w)) := by
      exact pointPresentation_projection g (f'.1 w)
    have hpX : pX ≫ f = projection G V W hVW ≫
        pointPresentation Y (g.1 (f'.1 w)) := by
      exact pointPresentation_projection_to f (g'.1 w) (g.1 (f'.1 w))
        (h.1 w) hVW
    apply AddMonoidHom.ext
    intro a
    simp only [AddMonoidHom.comp_apply]
    have hcan := DFunLike.congr_fun
      (canonical_pullback_mackey A hA U V W hUW hVW)
      (extensionPull A pX a)
    have hciso := DFunLike.congr_fun (extensionPushPull_of_bijective A c hc)
      (extensionPull A g' a)
    have hcompPush := DFunLike.congr_fun (extensionPush_comp A c f')
      (extensionPull A c (extensionPull A g' a))
    have hcompPull := DFunLike.congr_fun (extensionPull_comp A c g') a
    have hlpush := DFunLike.congr_fun (extensionPush_comp A l pY')
      (extensionPull A r (extensionPull A pX a))
    have hrpull := DFunLike.congr_fun (extensionPull_comp A r pX) a
    have hcan' := congrArg (extensionPush A pY') hcan
    have pyb := pointPresentation_bijective Y' hY' (f'.1 w)
    have pxb := pointPresentation_bijective X hX (g'.1 w)
    have hpYiso := DFunLike.congr_fun
      (extensionPushPull_of_bijective A pY' pyb)
      (extensionPull A g (extensionPush A f a))
    have hpXiso := DFunLike.congr_fun
      (extensionPushPull_of_bijective A pX pxb) a
    calc
      extensionPush A f' (extensionPull A g' a) =
          extensionPush A f' (extensionPush A c
            (extensionPull A c (extensionPull A g' a))) :=
        congrArg (extensionPush A f') hciso.symm
      _ = extensionPush A (c ≫ f')
          (extensionPull A (c ≫ g') a) :=
        hcompPush.symm.trans (congrArg (extensionPush A (c ≫ f')) hcompPull.symm)
      _ = extensionPush A (l ≫ pY')
          (extensionPull A (r ≫ pX) a) := by rw [hcl, hcr]
      _ = extensionPush A pY'
          (extensionPush A l (extensionPull A r (extensionPull A pX a))) :=
        (congrArg (extensionPush A (l ≫ pY')) hrpull).trans hlpush
      _ = extensionPush A pY'
          (extensionPull A (projection G U W hUW)
            (extensionPush A (projection G V W hVW)
              (extensionPull A pX a))) := hcan'
      _ = extensionPush A pY'
          (extensionPull A pY'
            (extensionPull A g (extensionPush A f a))) := by
        let pY := pointPresentation Y (g.1 (f'.1 w))
        have pYinj : Function.Injective pY.1 :=
          MulAction.injective_ofQuotientStabilizer G (g.1 (f'.1 w))
        let z := extensionPush A (projection G V W hVW) (extensionPull A pX a)
        have hz : extensionPush A pY z = extensionPush A f a := by
          calc
            extensionPush A pY z =
                extensionPush A (projection G V W hVW ≫ pY)
                  (extensionPull A pX a) :=
              (DFunLike.congr_fun
                (extensionPush_comp A (projection G V W hVW) pY)
                (extensionPull A pX a)).symm
            _ = extensionPush A (pX ≫ f) (extensionPull A pX a) := by rw [hpX]
            _ = extensionPush A f
                (extensionPush A pX (extensionPull A pX a)) :=
              DFunLike.congr_fun (extensionPush_comp A pX f) _
            _ = extensionPush A f a := congrArg (extensionPush A f) hpXiso
        apply congrArg (extensionPush A pY')
        calc
          extensionPull A (projection G U W hUW) z =
              extensionPull A (projection G U W hUW)
                (extensionPull A pY (extensionPush A pY z)) := by
            congr 1
            exact (DFunLike.congr_fun
              (extensionPullPush_of_injective A pY pYinj) z).symm
          _ = extensionPull A (projection G U W hUW ≫ pY)
                (extensionPush A pY z) :=
            (DFunLike.congr_fun
              (extensionPull_comp A (projection G U W hUW) pY) _).symm
          _ = extensionPull A (pY' ≫ g) (extensionPush A pY z) := by rw [hpY]
          _ = extensionPull A pY' (extensionPull A g (extensionPush A pY z)) :=
            DFunLike.congr_fun (extensionPull_comp A pY' g) _
          _ = extensionPull A pY' (extensionPull A g (extensionPush A f a)) := by rw [hz]
      _ = extensionPull A g (extensionPush A f a) := by
        simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using hpYiso


end Sec6B.IV_6_ex11
end Neukirch_ANT_IV_6_Ex11

namespace Neukirch_ANT_IV_6_Ex11
namespace Sec6B.IV_6_ex11

open CategoryTheory LeanNTBench.ClassField
open LeanNTBench.ClassField.Sec6B.IV_6_common
open OrbitFunctor
open scoped BigOperators

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private abbrev OI (X : BSet G) := MulAction.orbitRel.Quotient G X.carrier

private noncomputable instance (X : BSet G) : Fintype (OI X) :=
  Fintype.ofFinite _

private noncomputable def orbitPartCarrier (X : BSet G) (S : Finset (OI X)) :
    SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk'' x : OI X) ∈ S}
  smul_mem' g x hx := by
    have htag : (Quotient.mk'' (g • x) : OI X) = Quotient.mk'' x :=
      Quotient.sound' ⟨g, rfl⟩
    change (Quotient.mk'' (g • x) : OI X) ∈ S
    rw [htag]
    exact hx

private noncomputable def orbitPart (X : BSet G) (S : Finset (OI X)) : BSet G where
  carrier := orbitPartCarrier X S
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

private def orbitPartInclusion (X : BSet G) (S : Finset (OI X)) :
    orbitPart X S ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

private noncomputable def orbitToPart (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∈ S) :
    orbit G (orbitStabilizer X o) ⟶ orbitPart X S :=
  ⟨fun q => ⟨(orbitComponentInclusion X o).1 q, by
      have htag : (Quotient.mk'' ((orbitComponentInclusion X o).1 q) : OI X) = o :=
        (orbitComponentInclusion_image X o _).1 ⟨q, rfl⟩
      change (Quotient.mk'' ((orbitComponentInclusion X o).1 q) : OI X) ∈ S
      rwa [htag]⟩,
    fun s q => Subtype.ext ((orbitComponentInclusion X o).2 s q)⟩

private noncomputable def orbitPartInsertLeft (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∉ S) : orbit G (orbitStabilizer X o) ⟶ orbitPart X (Finset.cons o S ho) :=
  by
    classical
    exact orbitToPart X (Finset.cons o S ho) o (Finset.mem_cons_self o S)

private def orbitPartInsertRight (X : BSet G) (S : Finset (OI X)) (o : OI X) (ho : o ∉ S) :
    orbitPart X S ⟶ orbitPart X (Finset.cons o S ho) :=
  by
    classical
    exact ⟨fun x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩, fun _ _ => rfl⟩

private theorem orbitPartInsert_disjoint (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∉ S) :
    IsDisjointUnion G (orbit G (orbitStabilizer X o)) (orbitPart X S)
      (orbitPart X (Finset.cons o S ho)) (orbitPartInsertLeft X S o ho)
      (orbitPartInsertRight X S o ho) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    apply orbitComponentInclusion_injective X o
    exact congrArg Subtype.val h
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun z : (orbitPart X (Finset.cons o S ho)).carrier => z.1) h
  · intro z
    by_cases hz : (Quotient.mk'' z.1 : OI X) = o
    · left
      obtain ⟨q, hq⟩ := (orbitComponentInclusion_image X o z.1).2 hz
      exact ⟨q, Subtype.ext hq⟩
    · right
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      change (Quotient.mk'' z.1 : OI X) ∈ S
      have hm : (Quotient.mk'' z.1 : OI X) ∈ Finset.cons o S ho := z.2
      rw [Finset.mem_cons] at hm
      exact hm.resolve_left hz
  · intro q y h
    have htag : (Quotient.mk'' y.1 : OI X) = o := by
      rw [← orbitComponentInclusion_image X o]
      exact ⟨q, congrArg Subtype.val h⟩
    exact ho (htag ▸ y.2)

private theorem orbitPart_empty_subsingleton (B : GModulation G) (X : BSet G) :
    Subsingleton (B.obj (orbitPart X ∅)) := by
  constructor
  intro a b
  let E := orbitPart X ∅
  have hempty (x : E.carrier) : False := by
    have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
    simpa using hx
  have hu : IsDisjointUnion G E E E (𝟙 E) (𝟙 E) := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro z
      exact False.elim (hempty z)
    · intro x
      exact False.elim (hempty x)
  have hs := (B.additive (𝟙 E) (𝟙 E) hu).2 (a, b)
  obtain ⟨c, hc⟩ := hs
  have ha : c = a := by
    have := congrArg Prod.fst hc
    simpa [B.pull_id] using this
  have hb : c = b := by
    have := congrArg Prod.snd hc
    simpa [B.pull_id] using this
  exact ha.symm.trans hb

private noncomputable def orbitPartPullTuple (B : GModulation G) (X : BSet G)
    (S : Finset (OI X)) :
    B.obj (orbitPart X S) → (∀ o : {o : OI X // o ∈ S}, B.obj (orbit G (orbitStabilizer X o.1))) :=
  fun b o => B.pull (orbitToPart X S o.1 o.2) b

private theorem orbitPartPullTuple_bijective (B : GModulation G) (X : BSet G)
    (S : Finset (OI X)) : Function.Bijective (orbitPartPullTuple B X S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro a b _
        exact (orbitPart_empty_subsingleton B X).elim a b
      · intro f
        exact ⟨0, by funext o; exact False.elim (Finset.notMem_empty o.1 o.2)⟩
  | @insert o S ho ih =>
      rw [← Finset.cons_eq_insert o S ho]
      let L := orbitPartInsertLeft X S o ho
      let R := orbitPartInsertRight X S o ho
      have hadd := B.additive (orbitPartInsertLeft X S o ho)
        (orbitPartInsertRight X S o ho) (orbitPartInsert_disjoint X S o ho)
      let split : B.obj (orbitPart X (Finset.cons o S ho)) →
          B.obj (orbit G (orbitStabilizer X o)) × B.obj (orbitPart X S) :=
        fun b => (B.pull L b, B.pull R b)
      have hsplit : Function.Bijective split := hadd
      let tail : B.obj (orbitPart X S) →
          (∀ p : {p : OI X // p ∈ S}, B.obj (orbit G (orbitStabilizer X p.1))) :=
        orbitPartPullTuple B X S
      have htail : Function.Bijective tail := ih
      let pack : B.obj (orbit G (orbitStabilizer X o)) ×
          (∀ p : {p : OI X // p ∈ S}, B.obj (orbit G (orbitStabilizer X p.1))) →
          (∀ p : {p : OI X // p ∈ Finset.cons o S ho},
            B.obj (orbit G (orbitStabilizer X p.1))) := fun z p =>
        if hpo : p.1 = o then hpo.symm ▸ z.1
        else z.2 ⟨p.1, (Finset.mem_cons.mp p.2).resolve_left hpo⟩
      have hpack : Function.Bijective pack := by
        constructor
        · intro a b hab
          apply Prod.ext
          · have h := congr_fun hab ⟨o, Finset.mem_cons_self o S⟩
            simpa [pack] using h
          · funext p
            have h := congr_fun hab ⟨p.1, Finset.mem_cons_of_mem p.2⟩
            have hne : p.1 ≠ o := fun hp => ho (hp ▸ p.2)
            simpa only [pack, dif_neg hne] using h
        · intro f
          let z0 := f ⟨o, Finset.mem_cons_self o S⟩
          let zS : ∀ p : {p : OI X // p ∈ S},
              B.obj (orbit G (orbitStabilizer X p.1)) :=
            fun p => f ⟨p.1, Finset.mem_cons_of_mem p.2⟩
          refine ⟨(z0, zS), ?_⟩
          funext p
          simp only [pack]
          split_ifs with hp
          · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
            subst p
            rfl
          · rfl
      have hcomposite : Function.Bijective
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) :=
        hpack.comp ((Function.bijective_id.prodMap htail).comp hsplit)
      rw [show orbitPartPullTuple B X (Finset.cons o S ho) =
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) from ?_]
      · exact hcomposite
      · funext b p
        simp only [orbitPartPullTuple, split, tail, pack]
        split_ifs with hp
        · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
          subst p
          rfl
        · have hpS : p.1 ∈ S := (Finset.mem_cons.mp p.2).resolve_left hp
          change B.pull (orbitToPart X (Finset.cons o S ho) p.1 p.2) b =
            B.pull (orbitToPart X S p.1 hpS) (B.pull R b)
          have hc : orbitToPart X S p.1 hpS ≫ R =
              orbitToPart X (Finset.cons o S ho) p.1 p.2 := by
            apply Subtype.ext
            rfl
          have hcomp := DFunLike.congr_fun (B.pull_comp (orbitToPart X S p.1 hpS) R) b
          rw [hc] at hcomp
          exact hcomp

private def orbitPartEmptyTo (X Y : BSet G) : orbitPart X ∅ ⟶ Y :=
  ⟨fun x => False.elim (by
      have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
      simpa using hx),
    fun _ x => False.elim (by
      have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
      simpa using hx)⟩

private theorem self_cartesian_of_injective {X Z : BSet G} (i : X ⟶ Z)
    (hi : Function.Injective i.1) :
    IsCartesianSq G X Z X X (𝟙 X) (𝟙 X) i i := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a b hab
  refine ⟨a, ⟨rfl, hi hab⟩, ?_⟩
  intro w hw
  exact hw.1

private theorem disjoint_cartesian_empty (X : BSet G) {L R Z : BSet G}
    (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) :
    IsCartesianSq G R Z (orbitPart X ∅) L
      (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i := by
  refine ⟨fun x => False.elim (by
    have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
    simpa using hx), ?_⟩
  intro a b hab
  exact False.elim (h b a hab.symm)

private theorem pull_push_self_of_injective (B : GModulation G) {X Z : BSet G}
    (i : X ⟶ Z) (hi : Function.Injective i.1) :
    (B.pull i).comp (B.push i) = AddMonoidHom.id _ := by
  have hm := B.mackey (𝟙 X) (𝟙 X) i i (self_cartesian_of_injective i hi)
  symm
  simpa only [B.pull_id, B.push_id, AddMonoidHom.comp_id,
    AddMonoidHom.id_comp] using hm

private theorem pull_push_disjoint_eq_zero (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) (a : B.obj R) :
    B.pull i (B.push j a) = 0 := by
  have hm := DFunLike.congr_fun
    (B.mackey (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i
      (disjoint_cartesian_empty X i j h)) a
  change B.push (orbitPartEmptyTo X L) (B.pull (orbitPartEmptyTo X R) a) =
    B.pull i (B.push j a) at hm
  have hz : B.pull (orbitPartEmptyTo X R) a = 0 :=
    (orbitPart_empty_subsingleton B X).elim _ 0
  rw [hz, map_zero] at hm
  simpa using hm.symm

private theorem disjointPush_bijective (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : IsDisjointUnion G L R Z i j) :
    Function.Bijective (fun z : B.obj L × B.obj R => B.push i z.1 + B.push j z.2) := by
  let split : B.obj Z → B.obj L × B.obj R := fun c => (B.pull i c, B.pull j c)
  let join : B.obj L × B.obj R → B.obj Z :=
    fun z => B.push i z.1 + B.push j z.2
  have hs : Function.Bijective split := B.additive i j h
  have hsj : Function.LeftInverse split join := by
    intro z
    apply Prod.ext
    · change B.pull i (B.push i z.1 + B.push j z.2) = z.1
      rw [map_add, show B.pull i (B.push i z.1) = z.1 from
          DFunLike.congr_fun (pull_push_self_of_injective B i h.1) z.1,
        pull_push_disjoint_eq_zero B X i j h.2.2.2 z.2, add_zero]
    · change B.pull j (B.push i z.1 + B.push j z.2) = z.2
      rw [map_add, pull_push_disjoint_eq_zero B X j i
        (fun r l => (h.2.2.2 l r).symm) z.1,
        show B.pull j (B.push j z.2) = z.2 from
          DFunLike.congr_fun (pull_push_self_of_injective B j h.2.1) z.2,
        zero_add]
  exact ⟨hsj.injective, fun c => ⟨split c, hs.1 (hsj (split c))⟩⟩

private noncomputable def orbitPartFullTo (X : BSet G) : orbitPart X Finset.univ ⟶ X :=
  orbitPartInclusion X Finset.univ

private noncomputable def orbitPartFullFrom (X : BSet G) : X ⟶ orbitPart X Finset.univ :=
  ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ => rfl⟩

private theorem orbitPartFull_left (X : BSet G) :
    orbitPartFullFrom X ≫ orbitPartFullTo X = 𝟙 X := by
  apply Subtype.ext
  rfl

private theorem orbitPartFull_right (X : BSet G) :
    orbitPartFullTo X ≫ orbitPartFullFrom X = 𝟙 (orbitPart X Finset.univ) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  apply Subtype.ext
  rfl

private theorem orbitPartFull_pull_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (B.pull (orbitPartFullTo X)) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  let f := B.pull (orbitPartFullTo X)
  let g := B.pull (orbitPartFullFrom X)
  have hfg : f.comp g = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullTo X)).comp (B.pull (orbitPartFullFrom X)) = _
    rw [← B.pull_comp, orbitPartFull_right, B.pull_id]
  have hgf : g.comp f = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullFrom X)).comp (B.pull (orbitPartFullTo X)) = _
    rw [← B.pull_comp, orbitPartFull_left, B.pull_id]
  exact ⟨fun a b h => by
      have := congrArg g h
      have ha := DFunLike.congr_fun hgf a
      have hb := DFunLike.congr_fun hgf b
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        ha.symm.trans (this.trans hb),
    fun b => ⟨g b, by
      exact DFunLike.congr_fun hfg b⟩⟩

private noncomputable def allOrbitPullTuple (B : GModulation G) (X : BSet G) :
    B.obj X → (∀ o : OI X, B.obj (orbit G (orbitStabilizer X o))) :=
  fun b o => B.pull (orbitComponentInclusion X o) b

private theorem allOrbitPullTuple_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (allOrbitPullTuple B X) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  let p := B.pull (orbitPartFullTo X)
  let t := orbitPartPullTuple B X Finset.univ
  let drop : (∀ o : {o : OI X // o ∈ (Finset.univ : Finset (OI X))},
      B.obj (orbit G (orbitStabilizer X o.1))) →
      (∀ o : OI X, B.obj (orbit G (orbitStabilizer X o))) :=
    fun a o => a ⟨o, Finset.mem_univ o⟩
  have hdrop : Function.Bijective drop := by
    constructor
    · intro a b h
      funext o
      have := congr_fun h o.1
      simpa only [drop] using this
    · intro a
      exact ⟨fun o => a o.1, by funext o; rfl⟩
  have hc : allOrbitPullTuple B X = fun b => drop (t (p b)) := by
    funext b o
    change B.pull (orbitComponentInclusion X o) b =
      B.pull (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (B.pull (orbitPartFullTo X) b)
    have hp := DFunLike.congr_fun
      (B.pull_comp (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (orbitPartFullTo X)) b
    have hm : orbitToPart X Finset.univ o (Finset.mem_univ o) ≫
        orbitPartFullTo X = orbitComponentInclusion X o := by
      apply Subtype.ext
      rfl
    rw [hm] at hp
    exact hp
  rw [hc]
  exact hdrop.comp ((orbitPartPullTuple_bijective B X Finset.univ).comp
    (orbitPartFull_pull_bijective B X))

private theorem comparison_pull_component (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (X : BSet G) (a : extensionObj A X) (i : OrbitIndex X) :
    B'.pull (orbitComponentInclusion X i) (extensionComparisonApp A B' e' X a) =
      (e' (orbitStabilizer X i)).symm (a i) := by
  classical
  letI : Fintype (OrbitIndex X) := Fintype.ofFinite _
  unfold extensionComparisonApp
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum, Finset.sum_eq_single i]
  · exact DFunLike.congr_fun
      (pull_push_self_of_injective B' (orbitComponentInclusion X i)
        (orbitComponentInclusion_injective X i)) _
  · intro j _ hji
    apply pull_push_disjoint_eq_zero B' X
      (orbitComponentInclusion X i) (orbitComponentInclusion X j)
    intro qi qj heq
    apply hji
    have hi : (Quotient.mk'' ((orbitComponentInclusion X i).1 qi) : OI X) = i :=
      (orbitComponentInclusion_image X i _).1 ⟨qi, rfl⟩
    have hj : (Quotient.mk'' ((orbitComponentInclusion X j).1 qj) : OI X) = j :=
      (orbitComponentInclusion_image X j _).1 ⟨qj, rfl⟩
    exact (hi.symm.trans ((congrArg Quotient.mk'' heq).trans hj)).symm
  · simp

private theorem extensionComparisonApp_bijective (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (X : BSet G) : Function.Bijective (extensionComparisonApp A B' e' X) := by
  let coords : extensionObj A X →
      (∀ i : OrbitIndex X, B'.obj (orbit G (orbitStabilizer X i))) :=
    fun a i => (e' (orbitStabilizer X i)).symm (a i)
  have hcoords : Function.Bijective coords :=
    (Equiv.piCongrRight (fun i => (e' (orbitStabilizer X i)).symm.toEquiv)).bijective
  have hc : allOrbitPullTuple B' X ∘ extensionComparisonApp A B' e' X = coords := by
    funext a i
    exact comparison_pull_component A B' e' X a i
  have hcomp : Function.Bijective
      (allOrbitPullTuple B' X ∘ extensionComparisonApp A B' e' X) := by
    rw [hc]
    exact hcoords
  exact ⟨fun a b h => hcomp.1 (congrArg (allOrbitPullTuple B' X) h),
    fun b => by
      obtain ⟨c, hc⟩ := hcomp.2 (allOrbitPullTuple B' X b)
      exact ⟨c, (allOrbitPullTuple_bijective B' X).1 hc⟩⟩

private theorem extensionComparisonApp_natural_pull (A : DoubleFunctor G)
    (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') {X Y : BSet G} (f : X ⟶ Y) :
    (extensionComparisonApp A B' e' X).comp (extensionPull A f) =
      (B'.pull f).comp (extensionComparisonApp A B' e' Y) := by
  apply AddMonoidHom.ext
  intro a
  apply (allOrbitPullTuple_bijective B' X).1
  funext i
  change B'.pull (orbitComponentInclusion X i)
      (extensionComparisonApp A B' e' X (extensionPull A f a)) =
    B'.pull (orbitComponentInclusion X i)
      (B'.pull f (extensionComparisonApp A B' e' Y a))
  rw [comparison_pull_component]
  have hright :
      B'.pull (orbitComponentInclusion X i)
          (B'.pull f (extensionComparisonApp A B' e' Y a)) =
        B'.pull (orbitComponentMor f i)
          (B'.pull (orbitComponentInclusion Y (orbitMap f i))
            (extensionComparisonApp A B' e' Y a)) := by
    have hleft := congrArg (fun q => q (extensionComparisonApp A B' e' Y a))
      (B'.pull_comp (orbitComponentInclusion X i) f)
    have hright := congrArg (fun q => q (extensionComparisonApp A B' e' Y a))
      (B'.pull_comp (orbitComponentMor f i)
        (orbitComponentInclusion Y (orbitMap f i)))
    rw [orbitComponentInclusion_natural] at hright
    exact hleft.symm.trans hright
  rw [hright, comparison_pull_component]
  change (e' (orbitStabilizer X i)).symm
      (A.pull (orbitComponentMor f i) (a (orbitMap f i))) =
    B'.pull (orbitComponentMor f i)
      ((e' (orbitStabilizer Y (orbitMap f i))).symm (a (orbitMap f i)))
  apply (e' (orbitStabilizer X i)).injective
  simpa using (he'.2 (orbitStabilizer X i)
    (orbitStabilizer Y (orbitMap f i)) (orbitComponentMor f i)
    ((e' (orbitStabilizer Y (orbitMap f i))).symm (a (orbitMap f i)))).symm


private theorem extensionModulation_extends (A : DoubleFunctor G)
    (hm : ExtensionMackey A) :
    Extends G A (extensionModulation A hm) (extensionOrbitEquiv A) := by
  constructor
  · intro U V f x
    exact extensionOrbitEquiv_push A U V f x
  · intro U V f x
    exact extensionOrbitEquiv_pull A U V f x

private noncomputable def extensionComparisonHom (A : DoubleFunctor G)
    (hm : ExtensionMackey A) (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') :
    GModulationHom G (extensionModulation A hm) B' where
  app := extensionComparisonApp A B' e'
  natural_pull := extensionComparisonApp_natural_pull A B' e' he'
  natural_push := extensionComparisonApp_natural_push A B' e' he'

private theorem extensionComparisonHom_bijective (A : DoubleFunctor G)
    (hm : ExtensionMackey A) (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') (X : BSet G) :
    Function.Bijective ((extensionComparisonHom A hm B' e' he').app X) := by
  exact extensionComparisonApp_bijective A B' e' X

private theorem extensionComparisonHom_orbit (A : DoubleFunctor G)
    (hm : ExtensionMackey A) (B' : GModulation G)
    (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U)
    (he' : Extends G A B' e') (U : OpenSubgroup G)
    (x : (extensionModulation A hm).obj (orbit G U)) :
    e' U ((extensionComparisonHom A hm B' e' he').app (orbit G U) x) =
      extensionOrbitEquiv A U x := by
  change e' U (extensionComparisonApp A B' e' (orbit G U) x) = _
  rw [extensionComparisonApp_orbit A B' e' he' U x]
  exact (e' U).apply_symm_apply _

/-- Once the orbitwise construction satisfies the Mackey identity, its
comparison with every other extension gives the uniqueness package in the
exercise statement. -/
private theorem statement_of_extensionMackey (A : DoubleFunctor G)
    (hm : ExtensionMackey A) :
    ∃ (B : GModulation G)
      (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U),
      Extends G A B e ∧
      ∀ (B' : GModulation G)
        (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U),
        Extends G A B' e' →
        ∃ η : GModulationHom G B B',
          (∀ X : BSet G, Function.Bijective (η.app X)) ∧
          ∀ (U : OpenSubgroup G) (x : B.obj (orbit G U)),
            e' U (η.app (orbit G U) x) = e U x := by
  refine ⟨extensionModulation A hm, extensionOrbitEquiv A,
    extensionModulation_extends A hm, ?_⟩
  intro B' e' he'
  refine ⟨extensionComparisonHom A hm B' e' he', ?_, ?_⟩
  · exact extensionComparisonHom_bijective A hm B' e' he'
  · exact extensionComparisonHom_orbit A hm B' e' he'


/-- Neukirch IV.6 Exercise 11: an orbit double functor satisfying the
double-coset induction formula extends uniquely to a modulation. -/
theorem statement
    (A : DoubleFunctor G) (hA : HasInductionFormula G A) :
    ∃ (B : GModulation G)
      (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U),
      Extends G A B e ∧
      ∀ (B' : GModulation G)
        (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U),
        Extends G A B' e' →
        ∃ η : GModulationHom G B B',
          (∀ X : BSet G, Function.Bijective (η.app X)) ∧
          ∀ (U : OpenSubgroup G) (x : B.obj (orbit G U)),
            e' U (η.app (orbit G U) x) = e U x := by
  exact statement_of_extensionMackey A (extensionMackey_of_induction A hA)

end Sec6B.IV_6_ex11
end Neukirch_ANT_IV_6_Ex11
