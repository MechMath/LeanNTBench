import Common.ClassField.InjectionMackey
import Common.ClassField.VerticalInjectionMackey
import Common.ClassField.OrbitAbelianizationDecomposition
import Common.ClassField.OrbitMackeyRestriction

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Mackey base change on connected horizontal source and connected vertical
source implies base change on all finite continuous `G`-sets. -/
theorem orbitAbelianization_mackey_of_connected
    (hconn : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsConn G X → IsConn G Y' →
      IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f))
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  apply orbitPullInclusions_ext G Y'
  intro p
  let j := orbitSubobjectInclusion G Y' p
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  have hsum := orbitAbelianization_sum_orbits G X a
  rw [← hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  let i := orbitSubobjectInclusion G X o
  let S := orbitSourcePart G g' o
  let k := orbitSourcePartInclusion G g' o
  let l := orbitSourcePartLeft G g' o
  let T := orbitSquarePart G g' f' o p
  let kt := orbitSquarePartToSource G g' f' o p
  let r := orbitSquarePartRight G g' f' o p
  let lt := orbitSquarePartLeft G g' f' o p
  have hs := orbitSourcePart_cartesian G g' o
  have hm := orbitSourcePart_main_cartesian G g' f' f g h o
  have ht := orbitSquarePart_target_cartesian G g' f' o p
  have hc := orbitSquarePart_cartesian G g' f' f g h o p
  have hinj := DFunLike.congr_fun
    (orbitAbelianization_mackey_of_injective G l k i g' hs
      (orbitSubobjectInclusion_injective G X o))
  have hmain := DFunLike.congr_fun
    (orbitAbelianization_mackey_of_vertical_injective G kt r
      (k ≫ f') j ht (orbitSubobjectInclusion_injective G Y' p))
  have hconnected := DFunLike.congr_fun
    (hconn lt r (i ≫ f) (j ≫ g)
      (orbitSubobject_connected G X o) (orbitSubobject_connected G Y' p) hc)
  let z := orbitAbelianizationPull G i a
  have hkl : kt ≫ l = lt := rfl
  have hkf : k ≫ f' = (k ≫ f') := rfl
  calc
    orbitAbelianizationPull G j
        (((orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g'))
          (orbitAbelianizationPush G i z)) =
      orbitAbelianizationPull G j
          (orbitAbelianizationPush G f'
          (orbitAbelianizationPush G k (orbitAbelianizationPull G l z))) := by
            change orbitAbelianizationPull G j
              (orbitAbelianizationPush G f'
                (orbitAbelianizationPull G g' (orbitAbelianizationPush G i z))) = _
            rw [show orbitAbelianizationPull G g' (orbitAbelianizationPush G i z) =
              orbitAbelianizationPush G k (orbitAbelianizationPull G l z) from
                (hinj z).symm]
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPush G (k ≫ f') (orbitAbelianizationPull G l z)) := by
          congr 1
          exact DFunLike.congr_fun (orbitAbelianizationPush_comp G k f') _
    _ = orbitAbelianizationPush G r
        (orbitAbelianizationPull G kt (orbitAbelianizationPull G l z)) := by
          exact (hmain (orbitAbelianizationPull G l z)).symm
    _ = orbitAbelianizationPush G r (orbitAbelianizationPull G lt z) := by
          congr 1
          rw [← hkl]
          exact (DFunLike.congr_fun (orbitAbelianizationPull_comp G kt l) z).symm
    _ = orbitAbelianizationPull G (j ≫ g)
        (orbitAbelianizationPush G (i ≫ f) z) := hconnected z
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPull G g
          (orbitAbelianizationPush G (i ≫ f) z)) := by
          have hp := DFunLike.congr_fun (orbitAbelianizationPull_comp G j g)
            (orbitAbelianizationPush G (i ≫ f) z)
          exact hp
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPull G g
          (orbitAbelianizationPush G f (orbitAbelianizationPush G i z))) := by
          congr 2
          exact (DFunLike.congr_fun (orbitAbelianizationPush_comp G i f) z).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
