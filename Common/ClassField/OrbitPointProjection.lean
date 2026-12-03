import Common.ClassField.OrbitAbelianizationConj

/-! Point evaluations of the concrete orbitwise abelianization. These do
not require connectedness and determine every element of the orbit product. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def orbitPointProjection (X : BSet G) (x : X.carrier) :
    orbitAbelianization G X →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) :=
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  let hr : MulAction.orbitRel G X.carrier r x := Quotient.exact (Quotient.out_eq o)
  { toFun := fun a => pointConjEquiv G r x hr (a o)
    map_zero' := map_zero _
    map_add' := fun a b => map_add _ (a o) (b o) }

theorem orbitPointProjection_connected (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) :
    orbitPointProjection G X x = (connectedPointEvaluation G X hX x).toAddMonoidHom := rfl

/-- Values at points separate elements of the orbit product, including the
empty G-set. This reduces identities of global maps to pointwise identities. -/
theorem orbitPointProjection_ext (X : BSet G) (a b : orbitAbelianization G X)
    (h : ∀ x : X.carrier, orbitPointProjection G X x a = orbitPointProjection G X x b) :
    a = b := by
  funext o
  induction o using Quotient.inductionOn with | h x =>
    let r := orbitRepresentative G X (Quotient.mk _ x)
    have hr : MulAction.orbitRel G X.carrier r x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk _ x))
    exact (pointConjEquiv G r x hr).injective (h x)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
