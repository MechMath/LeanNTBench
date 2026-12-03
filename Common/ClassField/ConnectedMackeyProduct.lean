import Common.ClassField.ConnectedMackeyFibers
import Common.ClassField.TopologicalTransferMackey
import Common.ClassField.ConnectedPullNaturality
import Common.ClassField.OrbitPointPush
import Common.ClassField.MackeyEmptyFiber

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointMackey_transfer_product {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (x : X.carrier) (y : Y'.carrier)
    (hy : g.1 y = f.1 x) (a : MulAction.stabilizer G x) :
    let K := MulAction.stabilizer G (g.1 y)
    let H := MulAction.stabilizer G y
    let J := (MulAction.stabilizer G x).subgroupOf K
    let φ : H.subgroupOf K →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g y)).toMonoidHom
    letI : (H.subgroupOf K).FiniteIndex :=
      subgroupOf_finiteIndex G K H (Y.cont (g.1 y)) (Y'.cont y)
    letI : Fintype (MulAction.orbitRel.Quotient J (K ⧸ H.subgroupOf K)) := Fintype.ofFinite _
    pointAbelianizationPull G g y (QuotientGroup.mk
      (⟨a.1, mackeyPointStabilizerLe G f g x y hy a.2⟩ : K)) =
      ∏ o : MulAction.orbitRel.Quotient J (K ⧸ H.subgroupOf K),
        MonoidHom.transfer (φ.comp (cosetStabilizerConjugation (H.subgroupOf K) J o.out))
          ((Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y hy)).symm a) := by
  dsimp only
  let K := MulAction.stabilizer G (g.1 y)
  let H := MulAction.stabilizer G y
  let J := (MulAction.stabilizer G x).subgroupOf K
  let φ : H.subgroupOf K →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g y)).toMonoidHom
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (g.1 y)) (Y'.cont y)
  exact transfer_mackey_orbits (H.subgroupOf K) J φ
    ((Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y hy)).symm a)

theorem orbitPointProjection_push_mk_of_eq {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) (y : Y.carrier)
    (hy : y = f.1 x) (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      QuotientGroup.mk (⟨b.1, by rw [hy]; exact (stabilizer_le_map G f x) b.2⟩ :
        MulAction.stabilizer G y) := by
  subst y
  rw [orbitPointProjection_push_connected G hX f x a, hb]
  rfl

theorem orbitPointProjection_pull_push_mk {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (hX : IsConn G X)
    (x : X.carrier) (y : Y'.carrier) (hy : g.1 y = f.1 x)
    (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G Y' y
      (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) =
    pointAbelianizationPull G g y (QuotientGroup.mk
      (⟨b.1, mackeyPointStabilizerLe G f g x y hy b.2⟩ :
        MulAction.stabilizer G (g.1 y))) := by
  rw [orbitPointProjection_pull,
    orbitPointProjection_push_mk_of_eq G f hX x (g.1 y) hy a b hb]

theorem orbitPointProjection_mk_transport (X : BSet G)
    (x z : X.carrier) (hx : z = x) (a : orbitAbelianization G X)
    (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G X z a = QuotientGroup.mk
      (⟨b.1, by rw [hx]; exact b.2⟩ : MulAction.stabilizer G z) := by
  subst z
  exact hb

/-- It suffices to check the cartesian identity on stabilizer generators
at points in the image; empty fibers contribute zero. -/
theorem orbitAbelianization_mackey_of_point_generators {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hgen : ∀ (x : X.carrier) (y : Y'.carrier), g.1 y = f.1 x →
      ∀ (a : orbitAbelianization G X) (b : MulAction.stabilizer G x),
        orbitPointProjection G X x a = QuotientGroup.mk b →
        orbitPointProjection G Y' y
          (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
        orbitPointProjection G Y' y
          (orbitAbelianizationPull G g (orbitAbelianizationPush G f a))) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext G Y'
  intro y
  by_cases hy : ∃ x, f.1 x = g.1 y
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
      ((orbitPointProjection G X x a).toMul)
    exact hgen x y hx.symm a b hb.symm
  · exact orbitAbelianization_mackey_empty_fiber G g' f' f g h y hy a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
