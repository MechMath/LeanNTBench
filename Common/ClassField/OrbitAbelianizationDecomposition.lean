import Common.ClassField.OrbitSubobjects
import Common.ClassField.OrbitInjectionMaps
import Common.ClassField.OrbitPointPush
import Common.ClassField.ConnectedPullNaturality

/-! Decomposition into connected orbit contributions, using the actual
push and pull maps. This reduces global structural identities to orbit pieces. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitAbelianization_sum_orbits (X : BSet G) (a : orbitAbelianization G X) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    ∑ o : orbitIndex G X,
      orbitAbelianizationPush G (orbitSubobjectInclusion G X o)
        (orbitAbelianizationPull G (orbitSubobjectInclusion G X o) a) = a := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  apply orbitPointProjection_ext
  intro x
  rw [map_sum, Finset.sum_eq_single (Quotient.mk _ x)]
  · let o : orbitIndex G X := Quotient.mk _ x
    let x' : (orbitSubobject G X o).carrier := ⟨x,
      Quotient.exact (Quotient.out_eq o).symm⟩
    let i := orbitSubobjectInclusion G X o
    have hx : i.1 x' = x := rfl
    have hp := orbitPointProjection_push_connected G
      (orbitSubobject_connected G X o) i x' (orbitAbelianizationPull G i a)
    change orbitPointProjection G X x (orbitAbelianizationPush G i
      (orbitAbelianizationPull G i a)) = orbitPointProjection G X x a
    rw [← hx, hp, orbitPointProjection_pull]
    exact DFunLike.congr_fun
      (pointAbelianizationPushPull_of_injective G i
        (orbitSubobjectInclusion_injective G X o) x') _
  · intro o _ ho
    apply orbitPointProjection_push_eq_zero
    intro p
    rw [orbitSubobjectInclusion_index]
    exact ho
  · simp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
