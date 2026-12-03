import Common.ClassField.TransferComposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

@[simp] theorem orbitTopAbelianizationPull_self (U : Subgroup G)
    (hU : IsOpen (U : Set G)) :
    orbitTopAbelianizationPull G U U le_rfl hU hU =
      MonoidHom.id (TopologicalAbelianization U) := by
  ext x
  exact orbitTransferRaw_self G U _ x

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
