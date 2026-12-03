import Common.ClassField.GlobalMackeyReduction

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def piAbModulationOfConnectedMackey
    (hm : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f)) :
    GModulation G where
  obj := orbitAbelianizationObj G
  pull := orbitAbelianizationPull G
  push := orbitAbelianizationPush G
  pull_id := orbitAbelianizationPull_id G
  push_id := orbitAbelianizationPush_id G
  pull_comp := orbitAbelianizationPull_comp G
  push_comp := fun f g => (orbitAbelianizationPush_comp G f g).symm
  additive := orbitAbelianization_additive G
  mackey := hm

theorem piAbModulationOfConnectedMackey_isPiAb
    (hm : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f)) :
    IsPiAbModulation G (piAbModulationOfConnectedMackey G hm)
      (fun X hX x => connectedPointEvaluation G X hX x) := by
  constructor
  · intro X hX x σ a
    exact connectedPointEvaluation_conj G X hX x σ a
  · intro X Y hX hY f x
    constructor
    · intro a
      exact connectedPointEvaluation_pull G hX hY f x a
    · intro a
      exact connectedPointEvaluation_push G hX hY f x a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
