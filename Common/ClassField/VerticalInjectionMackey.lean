import Common.ClassField.InjectionMackey

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem cartesian_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) : Function.Injective g'.1 := by
  intro a b hab
  have hfy : f'.1 a = f'.1 b :=
    hg ((h.1 a).symm.trans ((congrArg f.1 hab).trans (h.1 b)))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hab.symm, hfy.symm⟩).symm

theorem orbitComponentPushPull_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (o : orbitIndex G X) :
    (orbitComponentPush G f o).comp (orbitComponentPull G f o) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  change pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)
    (pointAbelianizationPush G f _ (pointAbelianizationPull G f _
      ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a))) = a
  rw [show pointAbelianizationPush G f _
      (pointAbelianizationPull G f _
        ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a)) =
      (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a from
    DFunLike.congr_fun (pointAbelianizationPushPull_of_injective G f hf _) _]
  exact AddEquiv.apply_symm_apply _ a

theorem orbitAbelianizationPushPull_at_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : orbitAbelianization G Y) (o : orbitIndex G X) :
    orbitAbelianizationPush G f (orbitAbelianizationPull G f a)
        (orbitIndexMap G f o) = a (orbitIndexMap G f o) := by
  rw [orbitAbelianizationPush_at_of_injective G f hf]
  exact DFunLike.congr_fun (orbitComponentPushPull_of_injective G f hf o) _

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem cartesian_orbit_preimage_of_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (y : Y'.carrier) (o : orbitIndex G X)
    (ho : orbitIndexMap G f o = Quotient.mk _ (g.1 y)) :
    ∃ w : orbitIndex G X', orbitIndexMap G g' w = o := by
  induction o using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := Quotient.exact ho
    change s • g.1 y = f.1 x at hs
    have hxy : f.1 (s⁻¹ • x) = g.1 y := by
      rw [f.2, ← hs, inv_smul_smul]
    obtain ⟨w, hw, _⟩ := h.2 (s⁻¹ • x) y hxy
    refine ⟨Quotient.mk _ w, ?_⟩
    apply Quotient.sound
    exact ⟨s⁻¹, hw.1.symm⟩

theorem finiteDependentPush_at_congr {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J)
    (p : ∀ i, A i →+ B (f i)) (a b : ∀ i, A i) (j : J)
    (h : ∀ i, f i = j → a i = b i) :
    finiteDependentPush A B f p a j = finiteDependentPush A B f p b j := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem orbitAbelianizationPush_restrict_cartesian_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : orbitAbelianization G X)
    (y : Y'.carrier) :
    orbitAbelianizationPush G f
        (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
        (Quotient.mk _ (g.1 y)) =
      orbitAbelianizationPush G f a (Quotient.mk _ (g.1 y)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  apply finiteDependentPush_at_congr
  intro o ho
  obtain ⟨w, hw⟩ :=
    cartesian_orbit_preimage_of_vertical_injective G g' f' f g h y o ho
  rw [← hw]
  exact orbitAbelianizationPushPull_at_of_injective G g' hg' a w

theorem orbitAbelianizationPull_push_restrict_cartesian_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : orbitAbelianization G X) :
    orbitAbelianizationPull G g
        (orbitAbelianizationPush G f
          (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))) =
      orbitAbelianizationPull G g (orbitAbelianizationPush G f a) := by
  funext o
  change orbitComponentPull G g o
      (orbitAbelianizationPush G f
        (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
        (orbitIndexMap G g o)) =
    orbitComponentPull G g o
      (orbitAbelianizationPush G f a (orbitIndexMap G g o))
  induction o using Quotient.inductionOn with | h y =>
    change orbitComponentPull G g (Quotient.mk _ y)
        (orbitAbelianizationPush G f
          (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
          (Quotient.mk _ (g.1 y))) =
      orbitComponentPull G g (Quotient.mk _ y)
        (orbitAbelianizationPush G f a (Quotient.mk _ (g.1 y)))
    rw [orbitAbelianizationPush_restrict_cartesian_image G g' f' f g h hg' a y]

/-- Mackey base change when the vertical map on targets is injective. -/
theorem orbitAbelianization_mackey_of_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  have hg' := cartesian_vertical_injective G g' f' f g h hg
  have hs : g' ≫ f = f' ≫ g := Subtype.ext (funext h.1)
  apply AddMonoidHom.ext
  intro a
  simp only [AddMonoidHom.comp_apply]
  have hr := orbitAbelianizationPull_push_restrict_cartesian_image
    G g' f' f g h hg' a
  let b := orbitAbelianizationPull G g' a
  calc
    orbitAbelianizationPush G f' b =
        orbitAbelianizationPull G g
          (orbitAbelianizationPush G g (orbitAbelianizationPush G f' b)) := by
      symm
      exact DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G g hg) _
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G (f' ≫ g) b) := by
      congr 1
      exact DFunLike.congr_fun (orbitAbelianizationPush_comp G f' g) b
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G (g' ≫ f) b) := by rw [hs]
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G f (orbitAbelianizationPush G g' b)) := by
      congr 1
      exact (DFunLike.congr_fun (orbitAbelianizationPush_comp G g' f) b).symm
    _ = orbitAbelianizationPull G g (orbitAbelianizationPush G f a) := hr

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
