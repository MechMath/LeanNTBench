import Common.ClassField.OrbitPointPush

/-! Pointwise fiber-sum formula for push, needed to compare the constructed
global maps with the orbit-indexed Mackey transfer formula. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointConjEquiv_cast {X : BSet G} {I : Type*} (r : I → X.carrier)
    (i j : I) (z : X.carrier) (h : i = j)
    (hj : MulAction.orbitRel G X.carrier (r j) z)
    (hi : MulAction.orbitRel G X.carrier (r i) z)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (r i)))) :
    pointConjEquiv G (r j) z hj
        (cast (congrArg (fun k => Additive (TopologicalAbelianization
          ↥(MulAction.stabilizer G (r k)))) h) a) =
      pointConjEquiv G (r i) z hi a := by
  subst j
  rfl

theorem orbitPointProjection_push_sum {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    (hfy : ∀ o : orbitIndex G X,
      MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ o : orbitIndex G X,
        pointConjEquiv G (f.1 (orbitRepresentative G X o)) y (hfy o)
          (pointAbelianizationPush G f (orbitRepresentative G X o) (a o)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  letI := orbitIndex_subsingleton G Y hY
  let p : orbitIndex G Y := Quotient.mk _ y
  let r := orbitRepresentative G Y p
  have hry : MulAction.orbitRel G Y.carrier r y := Quotient.exact (Quotient.out_eq p)
  change pointConjEquiv G r y hry (orbitAbelianizationPush G f a p) = _
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  have hop : orbitIndexMap G f o = p := Subsingleton.elim _ _
  simp only [dif_pos hop]
  have ht := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 (orbitRepresentative G X o))
      (orbitRepresentative G Y (orbitIndexMap G f o)) y
      (orbitRepresentative_map_related G f o)
      (hop.symm ▸ hry) (hfy o))
    (pointAbelianizationPush G f (orbitRepresentative G X o) (a o))
  have hc := pointConjEquiv_cast G (orbitRepresentative G Y)
    (orbitIndexMap G f o) p y hop hry (hop.symm ▸ hry) (orbitComponentPush G f o (a o))
  convert hc.trans ht using 1
  congr 1
  apply eq_of_heq
  simp only [eqRec_heq_iff_heq, heq_cast_iff_heq]
  rfl

theorem orbitPushTerm_at_point {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) (x : X.carrier)
    (hx : (Quotient.mk _ x : orbitIndex G X) = o)
    (y : Y.carrier)
    (hr : MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y)
    (hy : MulAction.orbitRel G Y.carrier (f.1 x) y) (a : orbitAbelianization G X) :
    pointConjEquiv G (f.1 (orbitRepresentative G X o)) y hr
        (pointAbelianizationPush G f (orbitRepresentative G X o) (a o)) =
      pointConjEquiv G (f.1 x) y hy
        (pointAbelianizationPush G f x (orbitPointProjection G X x a)) := by
  subst o
  let r := orbitRepresentative G X (Quotient.mk _ x)
  have hrx : MulAction.orbitRel G X.carrier r x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk _ x))
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨s, hs⟩ := hrx
    exact ⟨s, (f.2 s x).symm.trans (congrArg f.1 hs)⟩
  have hn := DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hrx hfrx)
    (a (Quotient.mk _ x))
  have ht := DFunLike.congr_fun (pointConjEquiv_trans G (f.1 r) (f.1 x) y hfrx hy hr)
    (pointAbelianizationPush G f r (a (Quotient.mk _ x)))
  change _ = pointConjEquiv G (f.1 x) y hy
    (pointAbelianizationPush G f x (pointConjEquiv G r x hrx (a (Quotient.mk _ x))))
  rw [show pointAbelianizationPush G f x (pointConjEquiv G r x hrx (a (Quotient.mk _ x))) =
    pointConjEquiv G (f.1 r) (f.1 x) hfrx
      (pointAbelianizationPush G f r (a (Quotient.mk _ x))) from hn]
  exact ht.symm

theorem orbitPointProjection_push_sum_representatives {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    (xs : orbitIndex G X → X.carrier)
    (hxs : ∀ o, (Quotient.mk _ (xs o) : orbitIndex G X) = o)
    (hfy : ∀ o, MulAction.orbitRel G Y.carrier (f.1 (xs o)) y) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ o : orbitIndex G X, pointConjEquiv G (f.1 (xs o)) y (hfy o)
        (pointAbelianizationPush G f (xs o) (orbitPointProjection G X (xs o) a)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  have hr (o) : MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y :=
    hY.2 y (f.1 (orbitRepresentative G X o))
  rw [orbitPointProjection_push_sum G f hY y a hr]
  apply Finset.sum_congr rfl
  intro o _
  exact orbitPushTerm_at_point G f o (xs o) (hxs o) y (hr o) (hfy o) a

/-- Reindex the pointwise push formula by any finite set enumerating the
source orbits, for example the subgroup orbits in the Mackey formula. -/
theorem orbitPointProjection_push_sum_equiv {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    {I : Type*} [Fintype I] (e : I ≃ orbitIndex G X)
    (xs : I → X.carrier)
    (hxs : ∀ i, (Quotient.mk _ (xs i) : orbitIndex G X) = e i)
    (hfy : ∀ i, MulAction.orbitRel G Y.carrier (f.1 (xs i)) y) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ i : I, pointConjEquiv G (f.1 (xs i)) y (hfy i)
        (pointAbelianizationPush G f (xs i) (orbitPointProjection G X (xs i) a)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  rw [orbitPointProjection_push_sum_representatives G f hY y a
    (fun o => xs (e.symm o))
    (fun o => (hxs (e.symm o)).trans (e.apply_symm_apply o)) (fun o => hfy (e.symm o))]
  exact e.symm.sum_comp (fun i => pointConjEquiv G (f.1 (xs i)) y (hfy i)
    (pointAbelianizationPush G f (xs i) (orbitPointProjection G X (xs i) a)))

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
