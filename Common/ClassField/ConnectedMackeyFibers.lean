import Common.ClassField.ConnectedFiberCosets
import Common.ClassField.OrbitFiberDecomposition
import Common.ClassField.OrbitConjugationTransfer

/-! The coset space in the transfer Mackey formula is the fiber of the
opposite horizontal map in a cartesian square. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Exchange the horizontal maps in a cartesian square. -/
theorem cartesianSq_swap {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    IsCartesianSq G Y' Y X' X f' g' g f := by
  refine ⟨?_, ?_⟩
  · intro w
    exact (h.1 w).symm
  · intro y x hyx
    obtain ⟨w, hw, hu⟩ := h.2 x y hyx.symm
    refine ⟨w, ⟨hw.2, hw.1⟩, ?_⟩
    intro v hv
    exact hu v ⟨hv.2, hv.1⟩

def pointFiberTransport {X Y : BSet G} (f : X ⟶ Y)
    {y z : Y.carrier} (h : y = z) : pointFiber G f y ≃ pointFiber G f z where
  toFun w := ⟨w.1, w.2.trans h⟩
  invFun w := ⟨w.1, w.2.trans h.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- When the upper target is connected, the cosets indexing transfer
identify with the fiber of the other projection in the pullback. -/
noncomputable def connectedMackeyFiberCosetEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')) ≃
        pointFiber G g' x :=
  (connectedFiberCosetEquiv G g hY' y').trans
    ((pointFiberTransport G g hy).trans
      (cartesianPointFiberEquiv G f' g' g f
        (cartesianSq_swap G g' f' f g h) x).symm)

def mackeyFiberInclusion {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.stabilizer G x →* MulAction.stabilizer G (g.1 y') where
  toFun s := ⟨s.1, by
    rw [hy]
    exact (stabilizer_le_map G f x) s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem connectedMackeyFiberCosetEquiv_smul {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) (s : MulAction.stabilizer G x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
        (mackeyFiberInclusion G f g x y' hy s • q) =
      s • connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q := by
  let E := cartesianPointFiberEquiv G f' g' g f
    (cartesianSq_swap G g' f' f g h) x
  apply E.injective
  change E ((connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy)
      (mackeyFiberInclusion G f g x y' hy s • q)) =
    E (s • (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q))
  rw [cartesianPointFiberEquiv_smul]
  dsimp only [E]
  simp only [connectedMackeyFiberCosetEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  apply Subtype.ext
  change ((connectedFiberCosetEquiv G g hY' y')
      (mackeyFiberInclusion G f g x y' hy s • q)).1 =
    s.1 • ((connectedFiberCosetEquiv G g hY' y') q).1
  exact congrArg Subtype.val (connectedFiberCosetEquiv_smul G g hY' y'
    (mackeyFiberInclusion G f g x y' hy s) q)

/-- The Mackey orbit index is the set of source orbits lying over the
chosen point in the cartesian square. -/
noncomputable def connectedMackeyOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
    MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      {o : orbitIndex G X' // orbitIndexMap G g' o = Quotient.mk _ x} := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let E := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
  let Eorbit : MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (pointFiber G g' x) :=
    Quotient.congr E (by
      intro a b
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s, ?_⟩
        have heq := connectedMackeyFiberCosetEquiv_smul
          G g' f' f g h hY' x y' hy s b
        change E (s • b) = s • E b at heq
        exact heq.symm.trans (congrArg E hs)
      · rintro ⟨s, hs⟩
        refine ⟨s, ?_⟩
        apply E.injective
        have heq := connectedMackeyFiberCosetEquiv_smul
          G g' f' f g h hY' x y' hy s b
        change E (s • b) = s • E b at heq
        exact heq.trans hs)
  exact Eorbit.trans (pointFiberOrbitEquivOver G g' x)

theorem connectedMackeyStabilizer {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
    MulAction.stabilizer (MulAction.stabilizer G x) q =
      (MulAction.stabilizer G
        (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1).subgroupOf
          (MulAction.stabilizer G x) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let E := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
  ext s
  change s • q = q ↔ s.1 • (E q).1 = (E q).1
  constructor
  · intro hs
    have heq := congrArg E hs
    have hsmul := connectedMackeyFiberCosetEquiv_smul
      G g' f' f g h hY' x y' hy s q
    change E (s • q) = s • E q at hsmul
    exact congrArg Subtype.val (hsmul.symm.trans heq)
  · intro hs
    apply E.injective
    have hsmul := connectedMackeyFiberCosetEquiv_smul
      G g' f' f g h hY' x y' hy s q
    change E (s • q) = s • E q at hsmul
    exact hsmul.trans (Subtype.ext hs)

theorem connectedFiberCosetEquiv_apply_out {X Y : BSet G}
    (g : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (q : (MulAction.stabilizer G (g.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 x))) :
    (connectedFiberCosetEquiv G g hX x q).1 = (q.out : G) • x := by
  conv_lhs => rw [← Quotient.out_eq' q]
  rfl

/-- The image of the fiber point under `f'` is the translate of `y'`
specified by its Mackey coset. -/
theorem connectedMackeyFiber_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1 =
      (q.out : G) • y' := by
  let E := cartesianPointFiberEquiv G f' g' g f
    (cartesianSq_swap G g' f' f g h) x
  have hE := E.apply_symm_apply
    ((pointFiberTransport G g hy) (connectedFiberCosetEquiv G g hY' y' q))
  have hv := congrArg Subtype.val hE
  change f'.1 ((connectedMackeyFiberCosetEquiv
    G g' f' f g h hY' x y' hy q).1) = _ at hv
  exact hv.trans
    (connectedFiberCosetEquiv_apply_out G g hY' y' q)

/-- The subgroup-of-the-middle-group action used by the group Mackey
formula has the same orbits as the point stabilizer action. -/
noncomputable def mackeySubgroupOrbitEquiv {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
    (letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
     MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  apply Quotient.congrRight
  intro a b
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨(Subgroup.subgroupOfEquivOfLe (by
      intro t ht
      rw [hy]
      exact (stabilizer_le_map G f x) ht)) s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨(Subgroup.subgroupOfEquivOfLe (by
      intro t ht
      rw [hy]
      exact (stabilizer_le_map G f x) ht)).symm s, hs⟩

noncomputable def connectedMackeyGroupOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      {o : orbitIndex G X' // orbitIndexMap G g' o = Quotient.mk _ x} :=
  (mackeySubgroupOrbitEquiv G f g x y' hy).trans
    (connectedMackeyOrbitEquiv G g' f' f g h hY' x y' hy)

theorem mackeyPointStabilizerLe {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (g.1 y') := by
  rw [hy]
  exact stabilizer_le_map G f x

/-- The stabilizer used by the group transfer formula is the geometric
point stabilizer inside `stab(x)`. -/
theorem connectedMackeySubgroupStabilizer_map {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    (MulAction.stabilizer
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y'))) q).map
        (Subgroup.subgroupOfEquivOfLe
          (mackeyPointStabilizerLe G f g x y' hy)).toMonoidHom =
      (MulAction.stabilizer G
        (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1).subgroupOf
          (MulAction.stabilizer G x) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  have hst := connectedMackeyStabilizer G g' f' f g h hY' x y' hy q
  ext s
  rw [Subgroup.mem_map_equiv]
  change e.symm s • q = q ↔ _
  change s • q = q ↔ _
  exact (Subgroup.ext_iff.mp hst) s

/-- Conjugation by the coset representative identifies the image-point
stabilizer with the chosen target-point stabilizer. -/
noncomputable def mackeyGeometricConjugation {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    MulAction.stabilizer G
      (f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1) ≃*
        MulAction.stabilizer G y' :=
  (MulAction.stabilizerEquivStabilizer
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q)).symm

@[simp] theorem mackeyGeometricConjugation_coe {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : MulAction.stabilizer G
      (f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1)) :
    ((mackeyGeometricConjugation G g' f' f g h hY' x y' hy q a :
        MulAction.stabilizer G y') : G) =
      (q.out : G)⁻¹ * a.1 * (q.out : G) := by
  simp only [mackeyGeometricConjugation,
    MulAction.stabilizerEquivStabilizer_symm_apply, MulAut.conj_apply]
  rw [inv_inv]

theorem mackeyGeometricPush_conj_mk {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : MulAction.stabilizer G
      (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w (QuotientGroup.mk a)) =
      QuotientGroup.mk
        (mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨a.1, (stabilizer_le_map G f' w) a.2⟩) := by
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let hσ : (q.out : G) • y' = f'.1 w :=
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
  let b : MulAction.stabilizer G (f'.1 w) :=
    ⟨a.1, (stabilizer_le_map G f' w) a.2⟩
  change pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩ (QuotientGroup.mk b) = _
  rw [pointConjEquiv_apply_mk_of_smul G (f'.1 w) y' (q.out : G) hσ
    ⟨q.out, hσ⟩ b]
  congr 1

theorem mackeyGeometricPush_conj {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    (pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩).toAddMonoidHom.comp
        (pointAbelianizationPush G f' w) =
      (topAbelianizationMap
        ((mackeyGeometricConjugation G g' f' f g h hY' x y' hy q).toMonoidHom.comp
          { toFun := fun a => ⟨a.1, (stabilizer_le_map G f' w) a.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl })
        (by
          change Continuous (fun a : MulAction.stabilizer G w =>
            (⟨(q.out : G)⁻¹ * a.1 * (q.out : G), _⟩ :
              MulAction.stabilizer G y'))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
      ).toAdditive := by
  dsimp only
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientGroup.induction_on with | H a =>
    exact mackeyGeometricPush_conj_mk G g' f' f g h hY' x y' hy q a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
