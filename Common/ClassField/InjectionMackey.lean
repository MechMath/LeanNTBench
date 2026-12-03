import Common.ClassField.OrbitInjectionMaps
import Common.ClassField.OrbitPointPush
import Common.ClassField.ConnectedPullNaturality
import Common.ClassField.OrbitAbelianizationAdditivity

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitIndexMap_ne_of_not_mem_range {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (h : ¬ ∃ x, f.1 x = y) (o : orbitIndex G X) :
    orbitIndexMap G f o ≠ Quotient.mk _ y := by
  induction o using Quotient.inductionOn with | h x =>
    intro ho
    obtain ⟨s, hs⟩ := Quotient.exact ho
    change s • y = f.1 x at hs
    apply h
    refine ⟨s⁻¹ • x, ?_⟩
    rw [f.2, ← hs, inv_smul_smul]

theorem cartesian_horizontal_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (hf : Function.Injective f.1) :
    Function.Injective f'.1 := by
  intro a b hab
  have hh : g'.1 a = g'.1 b :=
    hf ((h.1 a).trans ((congrArg g.1 hab).trans (h.1 b).symm))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hh.symm, hab.symm⟩).symm

/-- Mackey base change for an inclusion of invariant subobjects. This lets
the full construction reduce arbitrary sources to connected orbit pieces. -/
theorem orbitAbelianization_mackey_of_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (hf : Function.Injective f.1) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  have hf' := cartesian_horizontal_injective G g' f' f g h hf
  have hs : g' ≫ f = f' ≫ g := Subtype.ext (funext h.1)
  have hcomm (b : orbitAbelianization G Y) :
      orbitAbelianizationPull G g' (orbitAbelianizationPull G f b) =
        orbitAbelianizationPull G f' (orbitAbelianizationPull G g b) := by
    calc
      _ = orbitAbelianizationPull G (g' ≫ f) b :=
        (DFunLike.congr_fun (orbitAbelianizationPull_comp G g' f) b).symm
      _ = orbitAbelianizationPull G (f' ≫ g) b := congrArg (fun k => orbitAbelianizationPull G k b) hs
      _ = _ := DFunLike.congr_fun (orbitAbelianizationPull_comp G f' g) b
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext
  intro y
  change orbitPointProjection G Y' y (orbitAbelianizationPush G f'
    (orbitAbelianizationPull G g' a)) = orbitPointProjection G Y' y
      (orbitAbelianizationPull G g (orbitAbelianizationPush G f a))
  by_cases hy : ∃ w, f'.1 w = y
  · obtain ⟨w, rfl⟩ := hy
    have hp : orbitAbelianizationPull G f'
        (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
        orbitAbelianizationPull G f'
          (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) := by
      rw [← hcomm]
      rw [show orbitAbelianizationPull G f' (orbitAbelianizationPush G f'
          (orbitAbelianizationPull G g' a)) = orbitAbelianizationPull G g' a from
        DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G f' hf') _]
      rw [show orbitAbelianizationPull G f (orbitAbelianizationPush G f a) = a from
        DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G f hf) a]
    apply (pointPull_bijective_of_injective G f' hf' w).1
    simpa only [orbitPointProjection_pull] using
      congrArg (orbitPointProjection G X' w) hp
  · have hfy : ¬ ∃ x, f.1 x = g.1 y := by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw, _⟩ := h.2 x y hx
      exact hy ⟨w, hw.2⟩
    rw [orbitPointProjection_push_eq_zero G f' y _
      (orbitIndexMap_ne_of_not_mem_range G f' y hy)]
    rw [orbitPointProjection_pull, orbitPointProjection_push_eq_zero G f (g.1 y) a
      (orbitIndexMap_ne_of_not_mem_range G f (g.1 y) hfy), map_zero]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
