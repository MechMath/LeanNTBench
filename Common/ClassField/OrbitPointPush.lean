import Common.ClassField.OrbitPointProjection
import Common.ClassField.OrbitPushComposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- For a connected source, projection of push at the image point agrees with
the inclusion of point stabilizers; the target need not be connected. -/
theorem orbitPointProjection_push_connected {X Y : BSet G}
    (hX : IsConn G X) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G X) :
    orbitPointProjection G Y (f.1 x) (orbitAbelianizationPush G f a) =
      pointAbelianizationPush G f x (orbitPointProjection G X x a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hro : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hsp : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hp : orbitIndexMap G f o = p := rfl
  have hsum : (orbitAbelianizationPush G f a) (orbitIndexMap G f o) =
      orbitComponentPush G f o (a o) := by
    letI := orbitIndex_subsingleton G X hX
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single o]
    · simp
    · intro q _ hq
      have hqo : q = o := Subsingleton.elim q o
      exact (hq hqo).elim
    · simp
  change pointConjEquiv G s (f.1 x) hsp ((orbitAbelianizationPush G f a) p) =
    pointAbelianizationPush G f x (pointConjEquiv G r x hro (a o))
  change pointConjEquiv G s (f.1 x) hsp
    ((orbitAbelianizationPush G f a) (orbitIndexMap G f o)) = _
  rw [hsum]
  change pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) = _
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hro
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have htrans := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsp hfrx)
    (pointAbelianizationPush G f r (a o))
  rw [show pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) =
      pointConjEquiv G (f.1 r) (f.1 x) hfrx
        (pointAbelianizationPush G f r (a o)) from htrans]
  exact (DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hro hfrx) (a o)).symm


theorem orbitPointProjection_push_eq_zero {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (a : orbitAbelianization G X)
    (h : ∀ o : orbitIndex G X, orbitIndexMap G f o ≠ Quotient.mk _ y) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) = 0 := by
  classical
  have hz : orbitAbelianizationPush G f a (Quotient.mk _ y) = 0 := by
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply Finset.sum_eq_zero
    intro o _
    simp only [dif_neg (h o)]
  unfold orbitPointProjection
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hz]
  exact map_zero _

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
