import Common.ClassField.OrbitAbelianizationDecomposition
import Common.ClassField.OrbitSubobjects

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

noncomputable def orbitSourcePartAction {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : SubMulAction G X'.carrier where
  carrier := {w | g'.1 w ∈ MulAction.orbit G o.out}
  smul_mem' := by
    intro σ w hw
    obtain ⟨τ, hτ⟩ := hw
    refine ⟨σ * τ, ?_⟩
    change τ • o.out = g'.1 w at hτ
    change (σ * τ) • o.out = g'.1 (σ • w)
    rw [mul_smul, hτ, g'.2]

noncomputable def orbitSourcePart {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : BSet G where
  carrier := orbitSourcePartAction G g' o
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

def orbitSourcePartInclusion {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : orbitSourcePart G g' o ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def orbitSourcePartLeft {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) :
    orbitSourcePart G g' o ⟶ orbitSubobject G X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

theorem orbitSourcePart_cartesian {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) :
    IsCartesianSq G (orbitSubobject G X o) X (orbitSourcePart G g' o) X'
      (orbitSourcePartLeft G g' o) (orbitSourcePartInclusion G g' o)
      (orbitSubobjectInclusion G X o) g' := by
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

theorem orbitSourcePart_main_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : orbitIndex G X) :
    IsCartesianSq G (orbitSubobject G X o) Y (orbitSourcePart G g' o) Y'
      (orbitSourcePartLeft G g' o)
      (orbitSourcePartInclusion G g' o ≫ f')
      (orbitSubobjectInclusion G X o ≫ f) g := by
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
noncomputable def orbitSquarePartAction {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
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
noncomputable def orbitSquarePart {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') : BSet G where
  carrier := orbitSquarePartAction G g' f' o p
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

def orbitSquarePartInclusion {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def orbitSquarePartLeft {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSubobject G X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2.1⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

def orbitSquarePartRight {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSubobject G Y' p :=
  ⟨fun w => ⟨f'.1 w.1, w.2.2⟩, fun s w => Subtype.ext (f'.2 s w.1)⟩

def orbitSquarePartToSource {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSourcePart G g' o :=
  ⟨fun w => ⟨w.1, w.2.1⟩, fun _ _ => rfl⟩

theorem orbitSquarePart_target_cartesian {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    IsCartesianSq G (orbitSourcePart G g' o) Y'
      (orbitSquarePart G g' f' o p) (orbitSubobject G Y' p)
      (orbitSquarePartToSource G g' f' o p)
      (orbitSquarePartRight G g' f' o p)
      (orbitSourcePartInclusion G g' o ≫ f')
      (orbitSubobjectInclusion G Y' p) := by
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
      exact congrArg (fun t : (orbitSourcePart G g' o).carrier => t.1) hz.1

theorem orbitSquarePart_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    IsCartesianSq G (orbitSubobject G X o) Y
      (orbitSquarePart G g' f' o p) (orbitSubobject G Y' p)
      (orbitSquarePartLeft G g' f' o p) (orbitSquarePartRight G g' f' o p)
      (orbitSubobjectInclusion G X o ≫ f)
      (orbitSubobjectInclusion G Y' p ≫ g) := by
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

set_option maxHeartbeats 1000000 in
theorem orbitPullInclusions_ext
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X : BSet G) (a b : orbitAbelianization G X)
    (h : ∀ o : orbitIndex G X,
      orbitAbelianizationPull G (orbitSubobjectInclusion G X o) a =
        orbitAbelianizationPull G (orbitSubobjectInclusion G X o) b) : a = b := by
  apply orbitPointProjection_ext G X
  intro x
  let o : orbitIndex G X := Quotient.mk _ x
  let x' : (orbitSubobject G X o).carrier :=
    ⟨x, Quotient.exact (Quotient.out_eq o).symm⟩
  let i := orbitSubobjectInclusion G X o
  have hi : i.1 x' = x := rfl
  have hx := congrArg (fun z => orbitPointProjection G (orbitSubobject G X o) x' z) (h o)
  change orbitPointProjection G (orbitSubobject G X o) x'
      (orbitAbelianizationPull G i a) =
    orbitPointProjection G (orbitSubobject G X o) x'
      (orbitAbelianizationPull G i b) at hx
  rw [orbitPointProjection_pull G i x' a,
    orbitPointProjection_pull G i x' b] at hx
  have hc := DFunLike.congr_fun (pointAbelianizationPushPull_of_injective G i
    (orbitSubobjectInclusion_injective G X o) x')
  have hx' := congrArg (pointAbelianizationPush G i x') hx
  change (pointAbelianizationPush G i x').comp (pointAbelianizationPull G i x')
      (orbitPointProjection G X (i.1 x') a) =
    (pointAbelianizationPush G i x').comp (pointAbelianizationPull G i x')
      (orbitPointProjection G X (i.1 x') b) at hx'
  rw [pointAbelianizationPushPull_of_injective G i
    (orbitSubobjectInclusion_injective G X o) x'] at hx'
  simpa only [AddMonoidHom.id_apply, hi] using hx'

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
