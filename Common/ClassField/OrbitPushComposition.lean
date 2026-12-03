import Common.ClassField.OrbitConjugationNaturality
import Common.ClassField.OrbitAbelianizationMapLaws

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000 in
theorem orbitComponentPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (o : orbitIndex G X) :
    HEq ((orbitComponentPush G g (orbitIndexMap G f o)).comp (orbitComponentPush G f o))
      (orbitComponentPush G (f ≫ g) o) := by
  induction o using Quotient.inductionOn with | h x =>
    apply heq_of_eq
    apply AddMonoidHom.ext
    intro a
    let r := orbitRepresentative G X (Quotient.mk _ x)
    let s := orbitRepresentative G Y (orbitIndexMap G f (Quotient.mk _ x))
    let t := orbitRepresentative G Z (orbitIndexMap G g (orbitIndexMap G f (Quotient.mk _ x)))
    have hfs := orbitRepresentative_map_related G f (Quotient.mk _ x)
    have hgs := orbitRepresentative_map_related G g (orbitIndexMap G f (Quotient.mk _ x))
    have hgf : MulAction.orbitRel G Z.carrier (g.1 (f.1 r)) (g.1 s) := by
      obtain ⟨v, hv⟩ := hfs
      exact ⟨v, (g.2 v _).symm.trans (congrArg g.1 hv)⟩
    have hn := DFunLike.congr_fun (pointAbelianizationPush_conj G g (f.1 r) s hfs hgf)
      (pointAbelianizationPush G f r a)
    change pointConjEquiv G (g.1 s) t hgs
      (pointAbelianizationPush G g s
        (pointConjEquiv G (f.1 r) s hfs (pointAbelianizationPush G f r a))) = _
    rw [show pointAbelianizationPush G g s
        (pointConjEquiv G (f.1 r) s hfs (pointAbelianizationPush G f r a)) =
        pointConjEquiv G (g.1 (f.1 r)) (g.1 s) hgf
          (pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a)) from hn]
    have hc := DFunLike.congr_fun (pointConjEquiv_trans G _ _ _ hgf hgs
      (orbitRepresentative_map_related G (f ≫ g) (Quotient.mk _ x)))
      (pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a))
    change _ = _ at hc
    rw [show pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a) =
      pointAbelianizationPush G (f ≫ g) r a from
      (DFunLike.congr_fun (pointAbelianizationPush_comp G f g r) a).symm] at hc
    erw [show pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a) =
      pointAbelianizationPush G (f ≫ g) r a from
      (DFunLike.congr_fun (pointAbelianizationPush_comp G f g r) a).symm]
    exact hc

set_option maxHeartbeats 2000000 in
theorem orbitAbelianizationPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (orbitAbelianizationPush G g).comp (orbitAbelianizationPush G f) =
      orbitAbelianizationPush G (f ≫ g) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  letI : Fintype (orbitIndex G Y) := Fintype.ofFinite _
  unfold orbitAbelianizationPush
  rw [finiteDependentPush_comp]
  have hi := orbitIndexMap_comp G f g
  have hp : HEq (fun o => (orbitComponentPush G g (orbitIndexMap G f o)).comp
      (orbitComponentPush G f o)) (orbitComponentPush G (f ≫ g)) := by
    apply Function.hfunext rfl
    intro o o' hoo
    cases hoo
    exact orbitComponentPush_comp G f g o
  exact finiteDependentPush_congr _ _ _ _ hi.symm hp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
