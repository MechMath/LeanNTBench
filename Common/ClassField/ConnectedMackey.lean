import Common.ClassField.ConnectedMackeyProduct
import Common.ClassField.ConnectedMackeyPushSum
import Common.ClassField.ConnectedMackeyTerm

/-! Cartesian base change for orbitwise abelianization on connected source
and target, obtained from the transfer double-coset formula. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000 in
theorem orbitAbelianization_mackey_connected {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply orbitAbelianization_mackey_of_point_generators G g' f' f g h
  intro x y hy a b hb
  rw [orbitPointProjection_pull_push_mk G f g hX x y hy a b hb]
  have hsum := connectedMackey_push_sum G g' f' f g h hX hY' x y hy
    (orbitAbelianizationPull G g' a)
  have hprod := pointMackey_transfer_product G f g x y hy b
  rw [hsum, hprod]
  apply Finset.sum_congr rfl
  intro o ho
  exact connectedMackeyTerm_of_projection G g' f' f g h hY' x y hy o.out a b hb

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
