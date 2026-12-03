import Common.ClassField.OrbitAbelianizationMapLaws
import Common.ClassField.OrbitDecomposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitTopAbelianizationPushPull_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (he : U = V) :
    (orbitTopAbelianizationPush G U V h).comp
        (orbitTopAbelianizationPull G U V h hU hV) = MonoidHom.id _ := by
  subst V
  rw [orbitTopAbelianizationPush_self, orbitTopAbelianizationPull_self]
  rfl

theorem orbitTopAbelianizationPullPush_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (he : U = V) :
    (orbitTopAbelianizationPull G U V h hU hV).comp
        (orbitTopAbelianizationPush G U V h) = MonoidHom.id _ := by
  subst V
  rw [orbitTopAbelianizationPush_self, orbitTopAbelianizationPull_self]
  rfl

/-- An equivariant injection does not change point stabilizers, so its
actual inclusion and transfer maps cancel. -/
theorem pointAbelianizationPushPull_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    (pointAbelianizationPush G f x).comp (pointAbelianizationPull G f x) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPushPull_of_eq G _ _ (stabilizer_le_map G f x)
      (Y.cont (f.1 x)) (X.cont x) (stabilizer_eq_of_injective G f hf x)) a

theorem pointAbelianizationPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    (pointAbelianizationPull G f x).comp (pointAbelianizationPush G f x) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPullPush_of_eq G _ _ (stabilizer_le_map G f x)
      (Y.cont (f.1 x)) (X.cont x) (stabilizer_eq_of_injective G f hf x)) a

theorem orbitComponentPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (o : orbitIndex G X) :
    (orbitComponentPull G f o).comp (orbitComponentPush G f o) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  change pointAbelianizationPull G f _
    ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm
      (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)
        (pointAbelianizationPush G f _ a))) = a
  rw [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (pointAbelianizationPullPush_of_injective G f hf _) a

theorem orbitAbelianizationPush_at_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : orbitAbelianization G X) (o : orbitIndex G X) :
    orbitAbelianizationPush G f a (orbitIndexMap G f o) = orbitComponentPush G f o (a o) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  unfold orbitAbelianizationPush
  exact finiteDependentPush_at_of_injective _ _ _ (orbitIndexMap_injective G f hf) _ a o

theorem orbitAbelianizationPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) :
    (orbitAbelianizationPull G f).comp (orbitAbelianizationPush G f) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  funext o
  change orbitComponentPull G f o
    (orbitAbelianizationPush G f a (orbitIndexMap G f o)) = a o
  rw [orbitAbelianizationPush_at_of_injective G f hf]
  exact DFunLike.congr_fun (orbitComponentPullPush_of_injective G f hf o) (a o)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
