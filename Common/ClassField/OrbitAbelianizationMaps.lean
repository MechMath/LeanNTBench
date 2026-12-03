import Common.ClassField.OrbitAbelianizationConj
import Common.ClassField.FiniteOrbitPush

/-! Component maps for the actual orbitwise stabilizer abelianizations. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Inclusion of stabilizers along an equivariant map, before changing orbit
representatives. -/
noncomputable def pointAbelianizationPush {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x))) :=
  (orbitTopAbelianizationPush G _ _ (stabilizer_le_map G f x)).toAdditive


/-- Transfer along the actual inclusion of point stabilizers. -/
noncomputable def pointAbelianizationPull {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x))) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) :=
  (orbitTopAbelianizationPull G _ _ (stabilizer_le_map G f x)
    (Y.cont (f.1 x)) (X.cont x)).toAdditive


/-- Push on one orbit, expressed at the chosen representatives. -/
noncomputable def orbitComponentPush {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (orbitRepresentative G X o))) →+
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G Y (orbitIndexMap G f o)))) :=
  (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).toAddMonoidHom.comp
    (pointAbelianizationPush G f (orbitRepresentative G X o))

/-- Pull on one orbit uses transfer after the change of representative. -/
noncomputable def orbitComponentPull {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G Y (orbitIndexMap G f o)))) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (orbitRepresentative G X o))) :=
  (pointAbelianizationPull G f (orbitRepresentative G X o)).comp
    (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm.toAddMonoidHom

/-- The actual contravariant homomorphism on the product over orbits. -/
noncomputable def orbitAbelianizationPull {X Y : BSet G} (f : X ⟶ Y) :
    orbitAbelianization G Y →+ orbitAbelianization G X where
  toFun a o := orbitComponentPull G f o (a (orbitIndexMap G f o))
  map_zero' := by funext o; exact map_zero (orbitComponentPull G f o)
  map_add' a b := by funext o; exact map_add (orbitComponentPull G f o) _ _

/-- The covariant homomorphism adds the contributions of all source orbits
mapping into a fixed target orbit. -/
noncomputable def orbitAbelianizationPush {X Y : BSet G} (f : X ⟶ Y) :
    orbitAbelianization G X →+ orbitAbelianization G Y := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  exact finiteDependentPush
    (fun o : orbitIndex G X => Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o))))
    (fun o : orbitIndex G Y => Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G Y o))))
    (orbitIndexMap G f) (orbitComponentPush G f)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
