import Common.ClassField.OrbitAbelianizationMaps
import Common.ClassField.OrbitTransferIdentity

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

@[simp] theorem pointAbelianizationPush_id (X : BSet G) (x : X.carrier) :
    pointAbelianizationPush G (𝟙 X) x = AddMonoidHom.id _ := by
  ext a
  rfl

@[simp] theorem pointAbelianizationPull_id (X : BSet G) (x : X.carrier) :
    pointAbelianizationPull G (𝟙 X) x = AddMonoidHom.id _ := by
  unfold pointAbelianizationPull
  have h := orbitTopAbelianizationPull_self G (MulAction.stabilizer G x) (X.cont x)
  exact congrArg MonoidHom.toAdditive h

theorem pointAbelianizationPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    pointAbelianizationPush G (f ≫ g) x =
      (pointAbelianizationPush G g (f.1 x)).comp (pointAbelianizationPush G f x) := by
  ext a
  rfl

@[simp] theorem orbitAbelianizationPull_id (X : BSet G) :
    orbitAbelianizationPull G (𝟙 X) = AddMonoidHom.id (orbitAbelianization G X) := by
  apply AddMonoidHom.ext
  intro a
  funext o
  induction o using Quotient.inductionOn with | h x =>
    change orbitComponentPull G (𝟙 X) (Quotient.mk _ x) (a _) = a _
    unfold orbitComponentPull
    rw [pointAbelianizationPull_id]
    dsimp only [orbitIndexMap, Quotient.map, Quotient.liftOn, Quotient.lift]
    erw [pointConjEquiv_refl]
    rfl

@[simp] theorem orbitAbelianizationPush_id (X : BSet G) :
    orbitAbelianizationPush G (𝟙 X) = AddMonoidHom.id (orbitAbelianization G X) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext j
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
  rw [Finset.sum_eq_single j]
  · unfold orbitComponentPush
    induction j using Quotient.inductionOn with | h x =>
      dsimp only [orbitIndexMap, Quotient.map, Quotient.liftOn, Quotient.lift]
      erw [dif_pos rfl]
      rw [pointAbelianizationPush_id]
      erw [pointConjEquiv_refl]
      rfl
  · intro o _ h
    simp [orbitIndexMap_id, h]
  · simp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
