import Common.ClassField.OrbitDecomposition

/-! Orbit decompositions used to construct the Mackey maps on stabilizer
abelianizations. A fiber over a point carries its actual stabilizer action. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

abbrev pointFiber {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :=
  {x : X.carrier // f.1 x = y}

instance pointFiberAction {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction (MulAction.stabilizer G y) (pointFiber G f y) where
  smul s x := ⟨s.1 • x.1, by rw [f.2, x.2]; exact s.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul s t x := Subtype.ext (mul_smul s.1 t.1 x.1)

/-- Inclusion of the fiber induces an injection of stabilizer orbits into
the ambient group orbits. -/
def pointFiberOrbitMap {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) →
      orbitIndex G X :=
  Quotient.map Subtype.val (by
    rintro a b ⟨s, hs⟩
    exact ⟨s.1, congrArg Subtype.val hs⟩)

theorem pointFiberOrbitMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) : Function.Injective (pointFiberOrbitMap G f y) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨s, hs⟩ := Quotient.exact hab
      change s • b.1 = a.1 at hs
      have hy : s • y = y := by
        calc
          s • y = s • f.1 b.1 := congrArg (s • ·) b.2.symm
          _ = f.1 (s • b.1) := (f.2 s b.1).symm
          _ = f.1 a.1 := congrArg f.1 hs
          _ = y := a.2
      apply Quotient.sound
      exact ⟨⟨s, hy⟩, Subtype.ext hs⟩

theorem pointFiberOrbitMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    Function.Surjective (pointFiberOrbitMap G f y) := by
  intro o
  induction o using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := hY.2 (f.1 x) y
    refine ⟨Quotient.mk _ ⟨s • x, (f.2 s x).trans hs⟩, ?_⟩
    apply Quotient.sound
    exact ⟨s, rfl⟩

theorem pointFiberOrbitMap_over {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier)
    (o : MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y)) :
    orbitIndexMap G f (pointFiberOrbitMap G f y o) = Quotient.mk _ y := by
  induction o using Quotient.inductionOn with | h x =>
    exact congrArg (Quotient.mk _) x.2

/-- Without connectedness, the same fiber orbits are exactly the ambient
orbits whose image is the orbit of the chosen target point. -/
noncomputable def pointFiberOrbitEquivOver {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      {o : orbitIndex G X // orbitIndexMap G f o = Quotient.mk _ y} :=
  Equiv.ofBijective
    (fun o => ⟨pointFiberOrbitMap G f y o, pointFiberOrbitMap_over G f y o⟩) (by
      constructor
      · intro a b hab
        exact pointFiberOrbitMap_injective G f y (congrArg Subtype.val hab)
      · rintro ⟨o, ho⟩
        induction o using Quotient.inductionOn with | h x =>
          obtain ⟨s, hs⟩ := Quotient.exact ho
          change s • y = f.1 x at hs
          have hx : f.1 (s⁻¹ • x) = y := by
            rw [f.2, ← hs, inv_smul_smul]
          refine ⟨Quotient.mk _ ⟨s⁻¹ • x, hx⟩, ?_⟩
          apply Subtype.ext
          apply Quotient.sound
          exact ⟨s⁻¹, rfl⟩)

/-- Over a connected target, every ambient orbit meets the chosen fiber,
and its intersection is exactly one orbit under the point stabilizer. -/
noncomputable def pointFiberOrbitEquiv {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      orbitIndex G X :=
  Equiv.ofBijective (pointFiberOrbitMap G f y)
    ⟨pointFiberOrbitMap_injective G f y, pointFiberOrbitMap_surjective G f hY y⟩

/-- A cartesian square identifies the fibers of its horizontal maps. -/
noncomputable def cartesianPointFiberEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier) :
    pointFiber G f' y ≃ pointFiber G f (g.1 y) :=
  Equiv.ofBijective (fun w => ⟨g'.1 w.1, by rw [h.1, w.2]⟩) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a.1) y (by rw [h.1, a.2])
      exact (hu a.1 ⟨rfl, a.2⟩).trans
        (hu b.1 ⟨(congrArg Subtype.val hab).symm, b.2⟩).symm
    · intro a
      obtain ⟨w, hw, _⟩ := h.2 a.1 y a.2
      exact ⟨⟨w, hw.2⟩, Subtype.ext hw.1⟩)

@[simp] theorem cartesianPointFiberEquiv_apply {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (w : pointFiber G f' y) :
    (cartesianPointFiberEquiv G g' f' f g h y w).1 = g'.1 w.1 := rfl

/-- The fiber identification respects the stabilizer action through the
inclusion induced by the vertical map. -/
theorem cartesianPointFiberEquiv_smul {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (s : MulAction.stabilizer G y) (w : pointFiber G f' y) :
    cartesianPointFiberEquiv G g' f' f g h y (s • w) =
      (⟨s.1, (g.2 s.1 y).symm.trans (congrArg g.1 s.2)⟩ :
        MulAction.stabilizer G (g.1 y)) •
        cartesianPointFiberEquiv G g' f' f g h y w := by
  apply Subtype.ext
  exact g'.2 s.1 w.1

/-- In a cartesian square the stabilizer is the intersection of the two
projected stabilizers, as required for the double-coset transfer formula. -/
theorem cartesian_stabilizer_eq_inf {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (w : X'.carrier) :
    MulAction.stabilizer G w =
      MulAction.stabilizer G (g'.1 w) ⊓ MulAction.stabilizer G (f'.1 w) := by
  ext s
  change s • w = w ↔ s • g'.1 w = g'.1 w ∧ s • f'.1 w = f'.1 w
  constructor
  · intro hs
    exact ⟨(g'.2 s w).symm.trans (congrArg g'.1 hs),
      (f'.2 s w).symm.trans (congrArg f'.1 hs)⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨v, hv, hu⟩ := h.2 (g'.1 w) (f'.1 w) (h.1 w)
    exact (hu (s • w) ⟨(g'.2 s w).trans ha, (f'.2 s w).trans hb⟩).trans
      (hu w ⟨rfl, rfl⟩).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
