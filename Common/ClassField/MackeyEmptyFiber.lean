import Common.ClassField.InjectionMackey

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- If the chosen target point is not hit by the lower horizontal map,
both sides of the Mackey identity vanish at that point. -/
theorem orbitAbelianization_mackey_empty_fiber {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (y : Y'.carrier) (hy : ¬ ∃ x, f.1 x = g.1 y) (a : orbitAbelianization G X) :
    orbitPointProjection G Y' y
        (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
      orbitPointProjection G Y' y
        (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) := by
  have hy' : ¬ ∃ w, f'.1 w = y := by
    rintro ⟨w, hw⟩
    exact hy ⟨g'.1 w, (h.1 w).trans (congrArg g.1 hw)⟩
  rw [orbitPointProjection_push_eq_zero G f' y _
    (orbitIndexMap_ne_of_not_mem_range G f' y hy')]
  rw [orbitPointProjection_pull, orbitPointProjection_push_eq_zero G f (g.1 y) a
    (orbitIndexMap_ne_of_not_mem_range G f (g.1 y) hy), map_zero]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
