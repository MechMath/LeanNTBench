import Common.ClassField.Modulation

/-! Regular covers used to complete a modulation on every finite `G`-set,
including disconnected ones. -/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common CategoryTheory LeanNTBench.LocalField

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The regular cover of `X` at the finite quotient `G/N`. -/
noncomputable def regularCover (N : OpenNormalSubgroup G) (X : BSet G) : BSet G where
  carrier := (G ⧸ N.toSubgroup) × X.carrier
  fin := inferInstance
  act := inferInstance
  cont := by
    intro p
    have hset : {σ : G | σ • p = p} =
        {σ : G | σ • p.1 = p.1} ∩ {σ : G | σ • p.2 = p.2} := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.smul_def]
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · intro h
        exact Prod.ext h.1 h.2
    rw [hset]
    exact ((quotObj G N.toSubgroup N.isOpen).cont p.1).inter (X.cont p.2)

/-- Projection from a regular cover to its base. -/
def regularProjection (N : OpenNormalSubgroup G) (X : BSet G) :
    regularCover G N X ⟶ X :=
  ⟨Prod.snd, fun _ _ => rfl⟩

/-- A map of bases induces a map of regular covers at the same level. -/
def regularMap (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    regularCover G N X ⟶ regularCover G N Y :=
  ⟨fun p => (p.1, f.1 p.2), fun σ p => by
    exact Prod.ext rfl (f.2 σ p.2)⟩

theorem regularSquare (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    IsCartesianSq G X Y (regularCover G N X) (regularCover G N Y)
      (regularProjection G N X) (regularMap G N f) f
      (regularProjection G N Y) := by
  constructor
  · intro p
    rfl
  · intro x p hp
    refine ⟨(p.1, x), ?_, ?_⟩
    · exact ⟨rfl, Prod.ext rfl hp⟩
    · intro q hq
      have h2 : (q.1, f.1 q.2) = (p.1, p.2) := hq.2
      exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Y.carrier => z.1) h2) hq.1

/-- The same pullback square with its vertical and horizontal maps exchanged. -/
theorem regularSquareSwap (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    IsCartesianSq G (regularCover G N Y) Y (regularCover G N X) X
      (regularMap G N f) (regularProjection G N X)
      (regularProjection G N Y) f := by
  constructor
  · intro p
    rfl
  · intro p x hp
    refine ⟨(p.1, x), ?_, ?_⟩
    · exact ⟨Prod.ext rfl hp.symm, rfl⟩
    · intro q hq
      have h1 : (q.1, f.1 q.2) = (p.1, p.2) := hq.1
      exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Y.carrier => z.1) h1) hq.2

/-- A finer finite quotient maps its regular cover to a coarser one. -/
noncomputable def regularRefine (M N : OpenNormalSubgroup G) (hMN : M ≤ N) (X : BSet G) :
    regularCover G M X ⟶ regularCover G N X :=
  ⟨fun p => (QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id G)
      (by simpa using hMN) p.1, p.2), by
    intro σ p
    apply Prod.ext
    · rcases p with ⟨q, x⟩
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change (QuotientGroup.mk (σ * g) : G ⧸ N.toSubgroup) =
          (QuotientGroup.mk σ : G ⧸ N.toSubgroup) * QuotientGroup.mk g
        rfl
    · rfl⟩

theorem regularRefine_projection (M N : OpenNormalSubgroup G)
    (hMN : M ≤ N) (X : BSet G) :
    regularRefine G M N hMN X ≫ regularProjection G N X =
      regularProjection G M X := by
  apply Subtype.ext
  funext p
  rfl

/-- The genuine norm image of the regular cover at one finite quotient. -/
noncomputable def regularNormSubgroup (A : GModulation G) (N : OpenNormalSubgroup G)
    (X : BSet G) : AddSubgroup (A.obj X) :=
  (A.push (regularProjection G N X)).range

theorem regularNormSubgroup_antitone (A : GModulation G)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N) (X : BSet G) :
    regularNormSubgroup G A M X ≤ regularNormSubgroup G A N X := by
  rw [regularNormSubgroup, regularNormSubgroup]
  rintro _ ⟨a, rfl⟩
  refine ⟨A.push (regularRefine G M N hMN X) a, ?_⟩
  have h := congrArg (fun f => A.push f) (regularRefine_projection G M N hMN X)
  change A.push (regularRefine G M N hMN X ≫ regularProjection G N X) =
    A.push (regularProjection G M X) at h
  rw [A.push_comp] at h
  exact congrArg (fun f => f a) h

/-- Norm quotients indexed by all finite regular covers, on every `B(G)` object. -/
noncomputable def regularNormSystem (A : GModulation G) (X : BSet G) :
    QuotientSystem (A.obj X) (OrderDual (OpenNormalSubgroup G)) where
  subgroup N := regularNormSubgroup G A N.ofDual X
  antitone := by
    intro i j hij
    exact regularNormSubgroup_antitone G A j.ofDual i.ofDual hij X

/-- The regular-cover completion of `A(X)`, including disconnected `X`. -/
noncomputable abbrev regularNormCompletion (A : GModulation G) (X : BSet G) :=
  (regularNormSystem G A X).Completion

/-- The canonical map from `A(X)` to its regular-cover completion. -/
noncomputable def regularNormCompletionMap (A : GModulation G) (X : BSet G) :
    A.obj X →+ regularNormCompletion G A X :=
  (regularNormSystem G A X).toCompletion

/-- Push on regular-cover norm quotients for an arbitrary `B(G)` morphism. -/
noncomputable def regularNormPushSystem (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) :
    QuotientSystem.Hom (regularNormSystem G A X) (regularNormSystem G A Y) where
  index := id
  index_mono := monotone_id
  map := A.push f
  respects := by
    intro N
    change regularNormSubgroup G A N.ofDual X ≤
      (regularNormSubgroup G A N.ofDual Y).comap (A.push f)
    rintro _ ⟨a, rfl⟩
    refine ⟨A.push (regularMap G N.ofDual f) a, ?_⟩
    have h : regularProjection G N.ofDual X ≫ f =
        regularMap G N.ofDual f ≫ regularProjection G N.ofDual Y := by
      apply Subtype.ext
      funext p
      rfl
    have hp := congrArg (fun g => A.push g) h
    change A.push (regularProjection G N.ofDual X ≫ f) =
      A.push (regularMap G N.ofDual f ≫ regularProjection G N.ofDual Y) at hp
    rw [A.push_comp, A.push_comp] at hp
    exact (congrArg (fun g => g a) hp).symm

/-- Pull on regular-cover norm quotients follows from the Mackey square. -/
noncomputable def regularNormPullSystem (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) :
    QuotientSystem.Hom (regularNormSystem G A Y) (regularNormSystem G A X) where
  index := id
  index_mono := monotone_id
  map := A.pull f
  respects := by
    intro N
    change regularNormSubgroup G A N.ofDual Y ≤
      (regularNormSubgroup G A N.ofDual X).comap (A.pull f)
    rintro _ ⟨a, rfl⟩
    refine ⟨A.pull (regularMap G N.ofDual f) a, ?_⟩
    have h := A.mackey (regularMap G N.ofDual f)
      (regularProjection G N.ofDual X)
      (regularProjection G N.ofDual Y) f
      (regularSquareSwap G N.ofDual f)
    exact congrArg (fun g => g a) h

/-- Canonical push on the objectwise regular norm completion. -/
noncomputable def regularNormCompletionPush (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) : regularNormCompletion G A X →+ regularNormCompletion G A Y :=
  (regularNormPushSystem G A f).completion

/-- Canonical pull on the objectwise regular norm completion. -/
noncomputable def regularNormCompletionPull (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) : regularNormCompletion G A Y →+ regularNormCompletion G A X :=
  (regularNormPullSystem G A f).completion

@[simp] theorem regularNormCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : A.obj X) :
    regularNormCompletionPush G A f (regularNormCompletionMap G A X a) =
      regularNormCompletionMap G A Y (A.push f a) :=
  (regularNormPushSystem G A f).completion_toCompletion a

@[simp] theorem regularNormCompletionPull_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : A.obj Y) :
    regularNormCompletionPull G A f (regularNormCompletionMap G A Y a) =
      regularNormCompletionMap G A X (A.pull f a) :=
  (regularNormPullSystem G A f).completion_toCompletion a

theorem regularNormCompletionPush_id (A : GModulation G) (X : BSet G) :
    regularNormCompletionPush G A (𝟙 X) = AddMonoidHom.id _ := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push (𝟙 X)) _) (x.1 N) = x.1 N
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.push_id, AddMonoidHom.id_apply]

theorem regularNormCompletionPull_id (A : GModulation G) (X : BSet G) :
    regularNormCompletionPull G A (𝟙 X) = AddMonoidHom.id _ := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.pull (𝟙 X)) _) (x.1 N) = x.1 N
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.pull_id, AddMonoidHom.id_apply]

theorem regularNormCompletionPush_comp (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    regularNormCompletionPush G A (f ≫ g) =
      (regularNormCompletionPush G A g).comp (regularNormCompletionPush G A f) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push (f ≫ g)) _) (x.1 N) =
    (QuotientAddGroup.map _ _ (A.push g) _)
      ((QuotientAddGroup.map _ _ (A.push f) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.push_comp, AddMonoidHom.comp_apply]

theorem regularNormCompletionPull_comp (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    regularNormCompletionPull G A (f ≫ g) =
      (regularNormCompletionPull G A f).comp (regularNormCompletionPull G A g) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.pull (f ≫ g)) _) (x.1 N) =
    (QuotientAddGroup.map _ _ (A.pull f) _)
      ((QuotientAddGroup.map _ _ (A.pull g) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.pull_comp, AddMonoidHom.comp_apply]

theorem regularNormCompletion_mackey (A : GModulation G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    (regularNormCompletionPush G A f').comp (regularNormCompletionPull G A g') =
      (regularNormCompletionPull G A g).comp (regularNormCompletionPush G A f) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push f') _)
      ((QuotientAddGroup.map _ _ (A.pull g') _) (x.1 N)) =
    (QuotientAddGroup.map _ _ (A.pull g) _)
      ((QuotientAddGroup.map _ _ (A.push f) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simp only [QuotientAddGroup.map_mk]
    exact congrArg (fun b : A.obj Y' => QuotientAddGroup.mk b)
      (congrArg (fun m => m a) (A.mackey g' f' f g h))

/-- Regular covers preserve disjoint-union diagrams of finite `G`-sets. -/
theorem regularIsDisjointUnion (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    IsDisjointUnion G (regularCover G N X) (regularCover G N Y)
      (regularCover G N Z) (regularMap G N i) (regularMap G N j) := by
  rcases h with ⟨hi, hj, hcover, hdisj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hp : (a.1, i.1 a.2) = (b.1, i.1 b.2) := hab
    exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.1) hp)
      (hi (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.2) hp))
  · intro a b hab
    have hp : (a.1, j.1 a.2) = (b.1, j.1 b.2) := hab
    exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.1) hp)
      (hj (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.2) hp))
  · intro z
    rcases hcover z.2 with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨(z.1, x), Prod.ext rfl hx⟩
    · exact Or.inr ⟨(z.1, y), Prod.ext rfl hy⟩
  · intro a b hab
    exact hdisj a.2 b.2 (congrArg Prod.snd hab)

theorem regularNorm_mem_iff (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (b : A.obj Z) :
    b ∈ regularNormSubgroup G A N Z ↔
      A.pull i b ∈ regularNormSubgroup G A N X ∧
      A.pull j b ∈ regularNormSubgroup G A N Y := by
  have hi := A.mackey (regularMap G N i) (regularProjection G N X)
    (regularProjection G N Z) i (regularSquareSwap G N i)
  have hj := A.mackey (regularMap G N j) (regularProjection G N Y)
    (regularProjection G N Z) j (regularSquareSwap G N j)
  have hbase := A.additive i j h
  have hreg := A.additive (regularMap G N i) (regularMap G N j)
    (regularIsDisjointUnion G N i j h)
  constructor
  · rintro ⟨c, rfl⟩
    constructor
    · refine ⟨A.pull (regularMap G N i) c, ?_⟩
      exact congrArg (fun m => m c) hi
    · refine ⟨A.pull (regularMap G N j) c, ?_⟩
      exact congrArg (fun m => m c) hj
  · rintro ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
    obtain ⟨c, hc⟩ := hreg.2 (cx, cy)
    refine ⟨c, ?_⟩
    apply hbase.1
    apply Prod.ext
    · calc
        A.pull i ((A.push (regularProjection G N Z)) c) =
          A.push (regularProjection G N X) (A.pull (regularMap G N i) c) :=
            congrArg (fun m => m c) hi.symm
        _ = A.push (regularProjection G N X) cx := by
          exact congrArg (A.push (regularProjection G N X)) (congrArg Prod.fst hc)
        _ = A.pull i b := hcx
    · calc
        A.pull j ((A.push (regularProjection G N Z)) c) =
          A.push (regularProjection G N Y) (A.pull (regularMap G N j) c) :=
            congrArg (fun m => m c) hj.symm
        _ = A.push (regularProjection G N Y) cy := by
          exact congrArg (A.push (regularProjection G N Y)) (congrArg Prod.snd hc)
        _ = A.pull j b := hcy

/-- The two restriction maps identify each regular norm quotient of a disjoint
union with the product of the quotients of its summands. -/
noncomputable def regularLevelPair (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    (A.obj Z ⧸ regularNormSubgroup G A N Z) →+
      (A.obj X ⧸ regularNormSubgroup G A N X) ×
      (A.obj Y ⧸ regularNormSubgroup G A N Y) :=
  ((regularNormPullSystem G A i).level (OrderDual.toDual N)).prod
    ((regularNormPullSystem G A j).level (OrderDual.toDual N))

theorem regularLevelPair_bijective (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (regularLevelPair G A N i j h) := by
  have hbase := A.additive i j h
  have hnorm := regularNorm_mem_iff G A N i j h
  constructor
  · intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b =>
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        apply (hnorm (a - b)).2
        constructor
        · rw [map_sub]
          apply QuotientAddGroup.eq_iff_sub_mem.mp
          exact congrArg Prod.fst hab
        · rw [map_sub]
          apply QuotientAddGroup.eq_iff_sub_mem.mp
          exact congrArg Prod.snd hab
  · intro q
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective
      (regularNormSubgroup G A N X) q.1
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective
      (regularNormSubgroup G A N Y) q.2
    obtain ⟨z, hz⟩ := hbase.2 (x, y)
    refine ⟨QuotientAddGroup.mk z, ?_⟩
    apply Prod.ext
    · exact (congrArg QuotientAddGroup.mk (congrArg Prod.fst hz)).trans hx
    · exact (congrArg QuotientAddGroup.mk (congrArg Prod.snd hz)).trans hy

/-- The quotient-level pair commutes with refinement. -/
theorem regularLevelPair_transition (A : GModulation G)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j)
    (q : (regularNormSystem G A Z).Level (OrderDual.toDual M)) :
    regularLevelPair G A N i j h
      ((regularNormSystem G A Z).transition hMN q) =
      ((regularNormSystem G A X).transition hMN
        (regularLevelPair G A M i j h q).1,
       (regularNormSystem G A Y).transition hMN
        (regularLevelPair G A M i j h q).2) := by
  induction q using QuotientAddGroup.induction_on with
  | _ a => rfl

/-- Restriction of a completed modulation to the two summands. -/
noncomputable def regularCompletionPair (A : GModulation G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z) :
    regularNormCompletion G A Z →+
      regularNormCompletion G A X × regularNormCompletion G A Y :=
  (regularNormCompletionPull G A i).prod
    (regularNormCompletionPull G A j)

theorem regularCompletionPair_bijective (A : GModulation G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (regularCompletionPair G A i j) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext N
    apply (regularLevelPair_bijective G A N.ofDual i j h).1
    exact Prod.ext (congrArg (fun q => q.1.1 N) hab)
      (congrArg (fun q => q.2.1 N) hab)
  · intro q
    let z : ∀ N : OrderDual (OpenNormalSubgroup G),
        (regularNormSystem G A Z).Level N := fun N =>
      Classical.choose ((regularLevelPair_bijective G A N.ofDual i j h).2
        (q.1.1 N, q.2.1 N))
    have hz (N : OrderDual (OpenNormalSubgroup G)) :
        regularLevelPair G A N.ofDual i j h (z N) =
          (q.1.1 N, q.2.1 N) :=
      Classical.choose_spec ((regularLevelPair_bijective G A N.ofDual i j h).2
        (q.1.1 N, q.2.1 N))
    have hcompat : (fun N => z N) ∈ (regularNormSystem G A Z).compatible := by
      intro N M hNM
      apply (regularLevelPair_bijective G A N.ofDual i j h).1
      rw [show regularLevelPair G A N.ofDual i j h
          ((regularNormSystem G A Z).transition hNM (z M)) =
          ((regularNormSystem G A X).transition hNM
            (regularLevelPair G A M.ofDual i j h (z M)).1,
           (regularNormSystem G A Y).transition hNM
            (regularLevelPair G A M.ofDual i j h (z M)).2) from
        regularLevelPair_transition G A M.ofDual N.ofDual hNM i j h (z M), hz M, hz N]
      exact Prod.ext (q.1.2 hNM) (q.2.2 hNM)
    refine ⟨⟨z, hcompat⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext N
    · exact congrArg Prod.fst (hz N)
    · exact congrArg Prod.snd (hz N)

/-- The regular-cover norm completion is a modulation on all finite `G`-sets. -/
noncomputable def regularNormCompletionModulation (A : GModulation G) :
    GModulation G where
  obj X := AddCommGrpCat.of (regularNormCompletion G A X)
  pull f := regularNormCompletionPull G A f
  push f := regularNormCompletionPush G A f
  pull_id X := regularNormCompletionPull_id G A X
  push_id X := regularNormCompletionPush_id G A X
  pull_comp f g := regularNormCompletionPull_comp G A f g
  push_comp f g := regularNormCompletionPush_comp G A f g
  additive i j h := regularCompletionPair_bijective G A i j h
  mackey g' f' f g h := regularNormCompletion_mackey G A g' f' f g h

/-- The canonical maps into regular-cover completion preserve pull and push. -/
noncomputable def regularNormCompletionHom (A : GModulation G) :
    GModulationHom G A (regularNormCompletionModulation G A) where
  app X := regularNormCompletionMap G A X
  natural_pull := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact (regularNormCompletionPull_map G A f a).symm
  natural_push := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact (regularNormCompletionPush_map G A f a).symm

/-- For a connected `X` fixed by `N`, the regular cover retracts over `X`
onto any pointed orbit cover `G/N → X`. -/
noncomputable def regularConnectedRetract (N : OpenNormalSubgroup G)
    (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularCover G N X ⟶ quotObj G N.toSubgroup N.isOpen := by
  letI : MulAction (G ⧸ N.toSubgroup) X.carrier := quotientAction G N.toSubgroup X hN
  have horbit (y : X.carrier) : ∃ q : G ⧸ N.toSubgroup, q • x = y := by
    obtain ⟨g, hg⟩ := hX.2 x y
    exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩
  let s : X.carrier → G ⧸ N.toSubgroup := fun y => Classical.choose (horbit y)
  have hs (y : X.carrier) : s y • x = y := Classical.choose_spec (horbit y)
  let r : (G ⧸ N.toSubgroup) × X.carrier → G ⧸ N.toSubgroup :=
    fun p => p.1 * s (p.1⁻¹ • p.2)
  refine ⟨r, ?_⟩
  intro g p
  change r ((QuotientGroup.mk g) * p.1, g • p.2) =
    (QuotientGroup.mk g) * r p
  have hact : g • p.2 = (QuotientGroup.mk g : G ⧸ N.toSubgroup) • p.2 := by
    exact (quotientAction_mk G N.toSubgroup X hN g p.2).symm
  rw [hact]
  dsimp [r]
  simp only [mul_inv_rev, mul_smul, inv_smul_smul, mul_assoc]

theorem regularConnectedRetract_comm (N : OpenNormalSubgroup G)
    (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularConnectedRetract G N X hX hN x ≫
        quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x)) =
      regularProjection G N X := by
  apply Subtype.ext
  funext p
  change quotientPointMap G N.toSubgroup x
      (hN.trans (actionKernel_le_stabilizer G X x))
      ((regularConnectedRetract G N X hX hN x).1 p) = p.2
  letI : MulAction (G ⧸ N.toSubgroup) X.carrier := quotientAction G N.toSubgroup X hN
  have hmap (q : G ⧸ N.toSubgroup) (y : X.carrier) :
      quotientPointMap G N.toSubgroup y
        (hN.trans (actionKernel_le_stabilizer G X y)) q = q • y := rfl
  rw [hmap]
  unfold regularConnectedRetract
  dsimp
  have hsection : ∀ y : X.carrier,
      (Classical.choose (by
        obtain ⟨g, hg⟩ := hX.2 x y
        exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩ :
        ∃ q : G ⧸ N.toSubgroup, q • x = y)) • x = y := by
    intro y
    exact Classical.choose_spec (by
      obtain ⟨g, hg⟩ := hX.2 x y
      exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩ :
        ∃ q : G ⧸ N.toSubgroup, q • x = y)
  rw [mul_smul, hsection, smul_inv_smul]

/-- The pointed orbit cover is a component of the regular cover. -/
def regularConnectedSection (N : OpenNormalSubgroup G) (X : BSet G)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    quotObj G N.toSubgroup N.isOpen ⟶ regularCover G N X :=
  ⟨fun q => (q, quotientPointMap G N.toSubgroup x
      (hN.trans (actionKernel_le_stabilizer G X x)) q), by
    intro g q
    apply Prod.ext
    · rfl
    · exact (quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x))).2 g q⟩

theorem regularConnectedSection_comm (N : OpenNormalSubgroup G) (X : BSet G)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularConnectedSection G N X hN x ≫ regularProjection G N X =
      quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x)) := by
  apply Subtype.ext
  funext q
  rfl

/-- At a quotient fixing connected `X`, the norm image from the entire
regular cover is exactly the norm image from one pointed orbit component. -/
theorem regularNorm_eq_pointedNorm (A : GModulation G)
    (N : OpenNormalSubgroup G) (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularNormSubgroup G A N X =
      (A.push (quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x)))).range := by
  apply le_antisymm
  · rintro b ⟨a, rfl⟩
    refine ⟨A.push (regularConnectedRetract G N X hX hN x) a, ?_⟩
    have hc := congrArg (fun f => A.push f)
      (regularConnectedRetract_comm G N X hX hN x)
    change A.push (regularConnectedRetract G N X hX hN x ≫
        quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x))) =
        A.push (regularProjection G N X) at hc
    rw [A.push_comp] at hc
    exact congrArg (fun f => f a) hc
  · rintro b ⟨a, rfl⟩
    refine ⟨A.push (regularConnectedSection G N X hN x) a, ?_⟩
    have hc := congrArg (fun f => A.push f)
      (regularConnectedSection_comm G N X hN x)
    change A.push (regularConnectedSection G N X hN x ≫ regularProjection G N X) =
        A.push (quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x))) at hc
    rw [A.push_comp] at hc
    exact congrArg (fun f => f a) hc

/-- A finite normal quotient simultaneously trivializing a connected base
and any given Galois cover. -/
noncomputable def coverKernel (X : BSet G) {c : NormCover G X} :
    OpenNormalSubgroup G :=
  { toOpenSubgroup :=
      { toSubgroup := commonActionKernel G c X
        isOpen' := commonActionKernel_isOpen G c }
    isNormal' := inferInstance }

theorem coverKernel_le_base (X : BSet G) {c : NormCover G X} :
    (coverKernel G X (c := c)).toSubgroup ≤ actionKernel G X :=
  inf_le_left

theorem coverKernel_le_source (X : BSet G) {c : NormCover G X} :
    (coverKernel G X (c := c)).toSubgroup ≤ actionKernel G c.source :=
  inf_le_right

/-- The regular norm subgroup at the common action kernel lies inside the
norm image of any connected Galois cover. -/
theorem regularNorm_le_coverNorm (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    regularNormSubgroup G A (coverKernel G X (c := c)) X ≤
      normSubgroup G A c := by
  let N := coverKernel G X (c := c)
  let x := Classical.choice hX.1
  have hx : N.toSubgroup ≤ MulAction.stabilizer G x :=
    (coverKernel_le_base G X (c := c)).trans
      (actionKernel_le_stabilizer G X x)
  let f : quotObj G N.toSubgroup N.isOpen ⟶ c.source :=
    quotientPointMor G N.toSubgroup N.isOpen (c.pointAbove G x)
      ((coverKernel_le_source G X (c := c)).trans
        (actionKernel_le_stabilizer G c.source (c.pointAbove G x)))
  have hf : f ≫ c.map = quotientPointMor G N.toSubgroup N.isOpen x hx := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change c.map.1 (g • c.pointAbove G x) = g • x
      rw [c.map.2, c.map_pointAbove]
  rw [regularNorm_eq_pointedNorm G A N X hX (coverKernel_le_base G X (c := c)) x]
  rintro b ⟨a, rfl⟩
  refine ⟨A.push f a, ?_⟩
  have hp := congrArg (fun m => A.push m) hf
  change A.push (f ≫ c.map) = A.push (quotientPointMor G N.toSubgroup N.isOpen x hx) at hp
  rw [A.push_comp] at hp
  exact congrArg (fun m => m a) hp

/-- The open normal action kernel of a finite `G`-set. -/
def actionKernelOpenNormal (X : BSet G) : OpenNormalSubgroup G :=
  { toOpenSubgroup :=
      { toSubgroup := actionKernel G X
        isOpen' := actionKernel_isOpen G X }
    isNormal' := inferInstance }

/-- A pointed Galois cover associated to an open normal subgroup fixing `X`. -/
noncomputable def pointedNormCover (X : BSet G) (hX : IsConn G X)
    (N : OpenNormalSubgroup G) (hN : N.toSubgroup ≤ actionKernel G X) :
    NormCover G X :=
  let x := Classical.choice hX.1
  { source := quotObj G N.toSubgroup N.isOpen
    map := quotientPointMor G N.toSubgroup N.isOpen x
      (hN.trans (actionKernel_le_stabilizer G X x))
    galois := quotientPointMor_isGalois G N.toSubgroup N.isOpen hX x
      (hN.trans (actionKernel_le_stabilizer G X x)) }

/-- Every regular norm quotient is refined by a connected pointed Galois
cover, after intersecting its subgroup with the action kernel of `X`. -/
theorem pointedNorm_le_regularNorm (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (N : OpenNormalSubgroup G) :
    normSubgroup G A (pointedNormCover G X hX
      (N ⊓ actionKernelOpenNormal G X) (by
        exact inf_le_right)) ≤ regularNormSubgroup G A N X := by
  let M := N ⊓ actionKernelOpenNormal G X
  have hM : M.toSubgroup ≤ actionKernel G X := inf_le_right
  have hMN : M ≤ N := inf_le_left
  change (A.push (pointedNormCover G X hX M hM).map).range ≤
    regularNormSubgroup G A N X
  rw [show (A.push (pointedNormCover G X hX M hM).map).range =
      regularNormSubgroup G A M X from
    (regularNorm_eq_pointedNorm G A M X hX hM (Classical.choice hX.1)).symm]
  exact regularNormSubgroup_antitone G A M N hMN X

/-- Evaluation of a regular norm family at the common-kernel refinement of
each connected Galois cover. -/
noncomputable def regularToConnectedSystem (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    QuotientSystem.Hom (regularNormSystem G A X)
      (normQuotientSystem G A X) where
  index c := OrderDual.toDual (coverKernel G X (c := c))
  index_mono := by
    intro c d hcd
    exact commonActionKernel_antitone G (X := X) hcd
  map := AddMonoidHom.id _
  respects := by
    intro c
    change regularNormSubgroup G A (coverKernel G X (c := c)) X ≤
      (normSubgroup G A c).comap (AddMonoidHom.id _)
    exact regularNorm_le_coverNorm G A X hX c

noncomputable def regularToConnected (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    regularNormCompletion G A X →+ normCompletion G A X :=
  (regularToConnectedSystem G A X hX).completion

@[simp] theorem regularToConnected_map (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    regularToConnected G A X hX (regularNormCompletionMap G A X a) =
      normCompletionMap G A X a :=
  (regularToConnectedSystem G A X hX).completion_toCompletion a

theorem pointedNormCover_refines (X : BSet G) (hX : IsConn G X)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N)
    (hM : M.toSubgroup ≤ actionKernel G X)
    (hN : N.toSubgroup ≤ actionKernel G X) :
    pointedNormCover G X hX N hN ≤ pointedNormCover G X hX M hM := by
  let f : (pointedNormCover G X hX M hM).source ⟶
      (pointedNormCover G X hX N hN).source :=
    ⟨QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id G)
      (by simpa using hMN), by
      intro g q
      induction q using QuotientGroup.induction_on with
      | _ a => rfl⟩
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ a => rfl

/-- The pointed-cover refinement indexed by all regular quotients. -/
noncomputable def pointedIndex (X : BSet G) (hX : IsConn G X)
    (N : OrderDual (OpenNormalSubgroup G)) : NormCover G X :=
  pointedNormCover G X hX
    (N.ofDual ⊓ actionKernelOpenNormal G X) inf_le_right

theorem pointedIndex_mono (X : BSet G) (hX : IsConn G X) :
    Monotone (pointedIndex G X hX) := by
  intro N M hNM
  exact pointedNormCover_refines G X hX
    (M.ofDual ⊓ actionKernelOpenNormal G X)
    (N.ofDual ⊓ actionKernelOpenNormal G X)
    (inf_le_inf_right _ hNM) inf_le_right inf_le_right

/-- Evaluation of a connected Galois norm family on pointed covers refining
each regular quotient. -/
noncomputable def connectedToRegularSystem (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    QuotientSystem.Hom (normQuotientSystem G A X)
      (regularNormSystem G A X) where
  index := pointedIndex G X hX
  index_mono := pointedIndex_mono G X hX
  map := AddMonoidHom.id _
  respects := by
    intro N
    change normSubgroup G A (pointedIndex G X hX N) ≤
      (regularNormSubgroup G A N.ofDual X).comap (AddMonoidHom.id _)
    exact pointedNorm_le_regularNorm G A X hX N.ofDual

noncomputable def connectedToRegular (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    normCompletion G A X →+ regularNormCompletion G A X :=
  (connectedToRegularSystem G A X hX).completion

@[simp] theorem connectedToRegular_map (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    connectedToRegular G A X hX (normCompletionMap G A X a) =
      regularNormCompletionMap G A X a :=
  (connectedToRegularSystem G A X hX).completion_toCompletion a

theorem actionKernel_quotient_le (N : OpenNormalSubgroup G) :
    actionKernel G (quotObj G N.toSubgroup N.isOpen) ≤ N.toSubgroup := by
  intro g hg
  have hfix : ∀ q : (quotObj G N.toSubgroup N.isOpen).carrier, g • q = q := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hg
  have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) = 1 := by
    have hs := hfix (QuotientGroup.mk (1 : G))
    have hact : g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
        QuotientGroup.mk g := by
      calc
        g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
            QuotientGroup.mk (g • (1 : G)) :=
          MulAction.Quotient.smul_mk N.toSubgroup g 1
        _ = QuotientGroup.mk g := by simp
    change g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
      (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) at hs
    rw [hact] at hs
    simpa using hs
  exact (QuotientGroup.eq_one_iff g).mp hq

theorem coverKernel_pointed_le (X : BSet G) (hX : IsConn G X)
    (N : OpenNormalSubgroup G) :
    coverKernel G X (c := pointedIndex G X hX (OrderDual.toDual N)) ≤ N := by
  have hsource := coverKernel_le_source G X
    (c := pointedIndex G X hX (OrderDual.toDual N))
  have hq := actionKernel_quotient_le G (N ⊓ actionKernelOpenNormal G X)
  exact hsource.trans (hq.trans inf_le_left)

theorem connectedToRegular_regularToConnected (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    (connectedToRegular G A X hX).comp (regularToConnected G A X hX) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext N
  let C := coverKernel G X (c := pointedIndex G X hX N)
  have hNC : N ≤ OrderDual.toDual C := coverKernel_pointed_le G X hX N.ofDual
  calc
    ((connectedToRegular G A X hX) ((regularToConnected G A X hX) a)).1 N =
        (regularNormSystem G A X).transition hNC (a.1 (OrderDual.toDual C)) := by
      change ((connectedToRegularSystem G A X hX).level N)
          (((regularToConnectedSystem G A X hX).level (pointedIndex G X hX N))
            (a.1 (OrderDual.toDual C))) =
        (regularNormSystem G A X).transition hNC (a.1 (OrderDual.toDual C))
      induction a.1 (OrderDual.toDual C) using QuotientAddGroup.induction_on with
      | _ b =>
        change (QuotientAddGroup.mk ((AddMonoidHom.id _) b) :
            (regularNormSystem G A X).Level N) = QuotientAddGroup.mk b
        rfl
    _ = a.1 N := a.2 hNC

theorem pointedIndex_coverKernel_refines (X : BSet G) (hX : IsConn G X)
    (c : NormCover G X) :
    c ≤ pointedIndex G X hX
      (OrderDual.toDual (coverKernel G X (c := c))) := by
  let M := coverKernel G X (c := c) ⊓ actionKernelOpenNormal G X
  let x := Classical.choice hX.1
  have hMX : M.toSubgroup ≤ actionKernel G X := inf_le_right
  have hMC : M.toSubgroup ≤ actionKernel G c.source :=
    (inf_le_left).trans (coverKernel_le_source G X (c := c))
  let f : (pointedIndex G X hX
      (OrderDual.toDual (coverKernel G X (c := c)))).source ⟶ c.source :=
    quotientPointMor G M.toSubgroup M.isOpen (c.pointAbove G x)
      (hMC.trans (actionKernel_le_stabilizer G c.source (c.pointAbove G x)))
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change c.map.1 (g • c.pointAbove G x) = g • x
    rw [c.map.2, c.map_pointAbove]

theorem regularToConnected_connectedToRegular (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    (regularToConnected G A X hX).comp (connectedToRegular G A X hX) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext c
  let N := coverKernel G X (c := c)
  let p := pointedIndex G X hX (OrderDual.toDual N)
  have hcp : c ≤ p := pointedIndex_coverKernel_refines G X hX c
  calc
    ((regularToConnected G A X hX) ((connectedToRegular G A X hX) a)).1 c =
        (normQuotientSystem G A X).transition hcp (a.1 p) := by
      change ((regularToConnectedSystem G A X hX).level c)
          (((connectedToRegularSystem G A X hX).level (OrderDual.toDual N))
            (a.1 p)) =
        (normQuotientSystem G A X).transition hcp (a.1 p)
      induction a.1 p using QuotientAddGroup.induction_on with
      | _ b =>
        change (QuotientAddGroup.mk ((AddMonoidHom.id _) b) :
            (normQuotientSystem G A X).Level c) = QuotientAddGroup.mk b
        rfl
    _ = a.1 c := a.2 hcp

/-- On a connected object, regular-cover completion is canonically the
inverse limit over all connected Galois covers. -/
noncomputable def regularConnectedEquiv (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    regularNormCompletion G A X ≃+ normCompletion G A X where
  toFun := regularToConnected G A X hX
  invFun := connectedToRegular G A X hX
  left_inv a := by
    have h := congrArg (fun f : regularNormCompletion G A X →+
        regularNormCompletion G A X => f a)
      (connectedToRegular_regularToConnected G A X hX)
    exact h
  right_inv a := by
    have h := congrArg (fun f : normCompletion G A X →+
        normCompletion G A X => f a)
      (regularToConnected_connectedToRegular G A X hX)
    exact h
  map_add' := map_add (regularToConnected G A X hX)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
