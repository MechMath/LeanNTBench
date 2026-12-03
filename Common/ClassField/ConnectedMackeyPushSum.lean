import Common.ClassField.ConnectedMackeyFibers
import Common.ClassField.OrbitPushPointFormula

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def connectedMackeyAllOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      orbitIndex G X' :=
  (connectedMackeyGroupOrbitEquiv G g' f' f g h hY' x y' hy).trans
    (Equiv.subtypeUnivEquiv (by
      intro o
      letI := orbitIndex_subsingleton G X hX
      exact Subsingleton.elim _ _))

theorem connectedMackeyAllOrbitEquiv_rep {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (o : MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))) :
    (Quotient.mk _
      (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1 :
        orbitIndex G X') = connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy o := by
  have he : connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy
      (Quotient.mk _ o.out) = connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy o :=
    congrArg _ (Quotient.out_eq o)
  exact he

theorem connectedMackey_push_sum {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) (a : orbitAbelianization G X') :
    let I := MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    letI : Finite I := Finite.of_equiv (orbitIndex G X')
      (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy).symm
    letI : Fintype I := Fintype.ofFinite _
    orbitPointProjection G Y' y' (orbitAbelianizationPush G f' a) =
      ∑ o : I,
        let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1
        pointConjEquiv G (f'.1 w) y'
          ⟨(o.out.out : G),
            (connectedMackeyFiber_image G g' f' f g h hY' x y' hy o.out).symm⟩
          (pointAbelianizationPush G f' w (orbitPointProjection G X' w a)) := by
  classical
  let I := MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
  letI : Finite I := Finite.of_equiv (orbitIndex G X')
    (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy).symm
  letI : Fintype I := Fintype.ofFinite _
  exact orbitPointProjection_push_sum_equiv G f' hY' y' a
    (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy)
    (fun o => (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1)
    (connectedMackeyAllOrbitEquiv_rep G g' f' f g h hX hY' x y' hy)
    (fun o => ⟨(o.out.out : G),
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy o.out).symm⟩)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
