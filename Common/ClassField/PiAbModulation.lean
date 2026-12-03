import Common.ClassField.ConnectedMackey
import Common.ClassField.PiAbAssembly

/-! The canonical `πᵃᵇ`-modulation on finite continuous `G`-sets. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The canonical `πᵃᵇ`-modulation: on a finite continuous `G`-set it is
    the product, over its orbits, of the topological abelianizations of point
    stabilizers. Pull is transfer and push is induced by stabilizer inclusion. -/
noncomputable def piAbModulation : GModulation G :=
  piAbModulationOfConnectedMackey G <|
    orbitAbelianization_mackey_of_connected G <| by
      intro X Y X' Y' g' f' f g hX hY' h
      exact orbitAbelianization_mackey_connected G g' f' f g h hX hY'

/-- The canonical modulation has the required point-stabilizer description on
    every connected finite continuous `G`-set. -/
theorem piAbModulation_isPiAb :
    IsPiAbModulation G (piAbModulation G)
      (fun X hX x => connectedPointEvaluation G X hX x) := by
  unfold piAbModulation
  apply piAbModulationOfConnectedMackey_isPiAb G
  intro X Y X' Y' g' f' f g h
  exact orbitAbelianization_mackey_of_connected G
    (fun g' f' f g hX hY' h =>
      orbitAbelianization_mackey_connected G g' f' f g h hX hY')
    g' f' f g h

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
