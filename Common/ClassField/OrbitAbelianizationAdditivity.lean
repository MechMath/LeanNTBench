import Common.ClassField.OrbitAbelianizationMapLaws
import Common.ClassField.OrbitDecomposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Transfer is bijective if the two actual stabilizers coincide. -/
theorem orbitPull_bijective_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (heq : U = V) :
    Function.Bijective (orbitTopAbelianizationPull G U V h hU hV) := by
  subst V
  have hm := orbitTopAbelianizationPull_self G U hU
  simpa only [hm] using (Function.bijective_id : Function.Bijective (id :
    TopologicalAbelianization U → TopologicalAbelianization U))

/-- Inclusions of invariant subsets restrict by an equivalence on each orbit. -/
theorem pointPull_bijective_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    Function.Bijective (pointAbelianizationPull G f x) := by
  exact orbitPull_bijective_of_eq G _ _ _ (Y.cont _) (X.cont _)
    (stabilizer_eq_of_injective G f hf x)

set_option maxHeartbeats 1000000 in
theorem orbitComponentPull_bijective_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (o : orbitIndex G X) :
    Function.Bijective (orbitComponentPull G f o) := by
  exact (pointPull_bijective_of_injective G f hf _).comp
    (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm.bijective

/-- Splitting a finite G-set into disjoint invariant parts splits its
orbitwise abelianization by the actual restriction maps. -/
noncomputable def orbitAbelianizationDisjointEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    orbitAbelianization G Z ≃ orbitAbelianization G X × orbitAbelianization G Y := by
  let e := orbitIndexDisjointUnionEquiv G i j h
  let P := fun o : orbitIndex G Z => Additive (TopologicalAbelianization
    ↥(MulAction.stabilizer G (orbitRepresentative G Z o)))
  let ex : (∀ o : orbitIndex G X, P (orbitIndexMap G i o)) ≃ orbitAbelianization G X :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (orbitComponentPull G i o)
      (orbitComponentPull_bijective_of_injective G i h.1 o))
  let ey : (∀ o : orbitIndex G Y, P (orbitIndexMap G j o)) ≃ orbitAbelianization G Y :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (orbitComponentPull G j o)
      (orbitComponentPull_bijective_of_injective G j h.2.1 o))
  exact ((Equiv.piCongrLeft P e).symm.trans (Equiv.sumPiEquivProdPi (fun o => P (e o)))).trans
    (Equiv.prodCongr ex ey)

theorem orbitAbelianization_additive {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun a : orbitAbelianization G Z =>
      (orbitAbelianizationPull G i a, orbitAbelianizationPull G j a)) := by
  exact (orbitAbelianizationDisjointEquiv G i j h).bijective

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
