import Common.ClassField.ConnectedEvaluationNaturality
import Common.ClassField.OrbitPointProjection
import Common.ClassField.OrbitConjugationTransfer
import Common.ClassField.OrbitPullComposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem orbitPointProjection_pull_of_conj {X Y : BSet G}
    (f : X ⟶ Y)
    (hnat : ∀ (x y : X.carrier)
      (hxy : MulAction.orbitRel G X.carrier x y)
      (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)),
      (pointAbelianizationPull G f y).comp
          (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom =
        (pointConjEquiv G x y hxy).toAddMonoidHom.comp
          (pointAbelianizationPull G f x))
    (x : X.carrier) (a : orbitAbelianization G Y) :
    orbitPointProjection G X x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (orbitPointProjection G Y (f.1 x) a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hrx : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hsfx : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hrx
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have ht := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsfx hfrx)
    ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))
  have hn := DFunLike.congr_fun (hnat r x hrx hfrx)
    ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))
  change pointConjEquiv G r x hrx
      (pointAbelianizationPull G f r
        ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) =
    pointAbelianizationPull G f x (pointConjEquiv G s (f.1 x) hsfx (a p))
  have hn' : pointAbelianizationPull G f x
      (pointConjEquiv G (f.1 r) (f.1 x) hfrx
        ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) =
      pointConjEquiv G r x hrx
        (pointAbelianizationPull G f r
          ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) := by
    simpa only [AddMonoidHom.comp_apply] using hn
  have ht' : pointConjEquiv G (f.1 r) (f.1 x) hfrx
      ((pointConjEquiv G (f.1 r) s hfrs).symm (a p)) =
      pointConjEquiv G s (f.1 x) hsfx (a p) := by
    simpa only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply] using ht.symm
  exact hn'.symm.trans (congrArg (pointAbelianizationPull G f x) ht')

theorem orbitPointProjection_pull {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G Y) :
    orbitPointProjection G X x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (orbitPointProjection G Y (f.1 x) a) :=
  orbitPointProjection_pull_of_conj G f (pointAbelianizationPull_conj G f) x a

theorem connectedPointEvaluation_pull {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G Y) :
    connectedPointEvaluation G X hX x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (connectedPointEvaluation G Y hY (f.1 x) a) := by
  simpa only [← orbitPointProjection_connected G X hX x,
    ← orbitPointProjection_connected G Y hY (f.1 x)] using
    orbitPointProjection_pull G f x a

theorem orbitAbelianizationPull_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    orbitAbelianizationPull G (f ≫ g) =
      (orbitAbelianizationPull G f).comp (orbitAbelianizationPull G g) := by
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext G X
  intro x
  calc
    orbitPointProjection G X x (orbitAbelianizationPull G (f ≫ g) a) =
        pointAbelianizationPull G (f ≫ g) x
          (orbitPointProjection G Z (g.1 (f.1 x)) a) :=
            orbitPointProjection_pull G (f ≫ g) x a
    _ = pointAbelianizationPull G f x
          (pointAbelianizationPull G g (f.1 x)
            (orbitPointProjection G Z (g.1 (f.1 x)) a)) := by
              rw [pointAbelianizationPull_comp]
              rfl
    _ = pointAbelianizationPull G f x
          (orbitPointProjection G Y (f.1 x) (orbitAbelianizationPull G g a)) := by
            rw [orbitPointProjection_pull G g (f.1 x) a]
    _ = orbitPointProjection G X x
          ((orbitAbelianizationPull G f).comp (orbitAbelianizationPull G g) a) := by
            simpa only [AddMonoidHom.comp_apply] using
              (orbitPointProjection_pull G f x (orbitAbelianizationPull G g a)).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
