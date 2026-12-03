import Common.ClassField.OrbitAbelianizationMapLaws

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Actual transfers between point stabilizers compose along equivariant
maps. No transfer functor or composition axiom is supplied as input. -/
theorem pointAbelianizationPull_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    pointAbelianizationPull G (f ≫ g) x =
      (pointAbelianizationPull G f x).comp (pointAbelianizationPull G g (f.1 x)) := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPull_tower G
      (MulAction.stabilizer G (g.1 (f.1 x)))
      (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
      (stabilizer_le_map G g (f.1 x)) (stabilizer_le_map G f x)
      (Z.cont (g.1 (f.1 x))) (Y.cont (f.1 x)) (X.cont x)) a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
