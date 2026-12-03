import Common.ClassField.ConnectedMackeyFibers
import Common.ClassField.TopologicalTransferMackey
import Common.ClassField.ConnectedPullNaturality

/-! Identification of an individual group-theoretic Mackey factor with
the pull-push factor attached to the corresponding cartesian fiber orbit. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem connectedMackeyTransferTerm_raw {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    let K := MulAction.stabilizer G (g.1 y')
    let J := MulAction.stabilizer G x
    let H := MulAction.stabilizer G y'
    let J' := J.subgroupOf K
    let S := MulAction.stabilizer J' q
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let T := (MulAction.stabilizer G w).subgroupOf J
    let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
    let φS : S →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        ((Subgroup.subgroupOfEquivOfLe (by
          intro a ha
          exact (stabilizer_le_map G g y') ha)).toMonoidHom.comp
            (cosetStabilizerConjugation (H.subgroupOf K) J' q))
    let φT : T →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a b => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    ∀ (hS : S.FiniteIndex) (hT : T.FiniteIndex),
      (letI : S.FiniteIndex := hS
       letI : T.FiniteIndex := hT
       (MonoidHom.transfer φS).comp e.symm.toMonoidHom =
         MonoidHom.transfer φT) := by
  dsimp only
  intro hS hT
  let K := MulAction.stabilizer G (g.1 y')
  let J := MulAction.stabilizer G x
  let H := MulAction.stabilizer G y'
  let J' := J.subgroupOf K
  let S := MulAction.stabilizer J' q
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let T := (MulAction.stabilizer G w).subgroupOf J
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  have hmap : S.map e.toMonoidHom = T :=
    connectedMackeySubgroupStabilizer_map G g' f' f g h hY' x y' hy q
  let φS : S →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      ((Subgroup.subgroupOfEquivOfLe (by
        intro a ha
        exact (stabilizer_le_map G g y') ha)).toMonoidHom.comp
          (cosetStabilizerConjugation (H.subgroupOf K) J' q))
  let φT : T →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
        map_one' := by
          change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
              (1 : MulAction.stabilizer G (f'.1 w)) = 1
          exact map_one _
        map_mul' := fun a b => by
          apply Subtype.ext
          simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
          group }
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (g.1 y')) (Y'.cont y')
  letI : S.FiniteIndex := hS
  letI : T.FiniteIndex := hT
  letI : (S.map e.toMonoidHom).FiniteIndex := hmap ▸ inferInstance
  let φmap : S.map e.toMonoidHom →* TopologicalAbelianization H :=
    φT.comp (MulEquiv.subgroupCongr hmap).toMonoidHom
  have hcoeff : φmap.comp (e.subgroupMap S).toMonoidHom = φS := by
    ext a
    apply congrArg (QuotientGroup.mk : H → TopologicalAbelianization H)
    apply Subtype.ext
    simp only [MonoidHom.comp_apply]
    rfl
  have hnat := transfer_equiv e S φmap
  rw [hcoeff] at hnat
  have hcongr : MonoidHom.transfer φmap = MonoidHom.transfer φT :=
    transfer_subgroup_congr hmap φT
  apply MonoidHom.ext
  intro a
  have ha := DFunLike.congr_fun hnat (e.symm a)
  change φmap.transfer (e (e.symm a)) = φS.transfer (e.symm a) at ha
  rw [e.apply_symm_apply, hcongr] at ha
  exact ha.symm

theorem connectedMackeyGeometricTerm {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (b : MulAction.stabilizer G
      (g'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1)) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G (g'.1 w))
    let φT : T →* TopologicalAbelianization (MulAction.stabilizer G y') :=
      (QuotientGroup.mk' ((commutator (MulAction.stabilizer G y')).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a c => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
      (X.cont (g'.1 w)) (X'.cont w)
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (pointAbelianizationPull G g' w (QuotientGroup.mk b))) =
      MonoidHom.transfer φT b := by
  dsimp only
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let hσ : (q.out : G) • y' = f'.1 w :=
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
  let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G (g'.1 w))
  let φ0 : T →* TopologicalAbelianization (MulAction.stabilizer G w) :=
    (QuotientGroup.mk' ((commutator (MulAction.stabilizer G w)).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g' w)).toMonoidHom
  let ψ : TopologicalAbelianization (MulAction.stabilizer G w) →*
      TopologicalAbelianization (MulAction.stabilizer G y') :=
    topAbelianizationMap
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
  let φT := ψ.comp φ0
  letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
    (X.cont (g'.1 w)) (X'.cont w)
  have hpull : pointAbelianizationPull G g' w (QuotientGroup.mk b) =
      MonoidHom.transfer φ0 b := by
    change orbitTopAbelianizationPull G _ _ (stabilizer_le_map G g' w)
        (X.cont (g'.1 w)) (X'.cont w) (QuotientGroup.mk b) = _
    simpa only [φ0] using orbitTopAbelianizationPull_mk G
      (MulAction.stabilizer G (g'.1 w)) (MulAction.stabilizer G w)
      (stabilizer_le_map G g' w) (X.cont (g'.1 w)) (X'.cont w) b
  have hpush := DFunLike.congr_fun
    (mackeyGeometricPush_conj G g' f' f g h hY' x y' hy q)
    (pointAbelianizationPull G g' w (QuotientGroup.mk b))
  change (((pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩).toAddMonoidHom.comp
      (pointAbelianizationPush G f' w))
        (pointAbelianizationPull G g' w (QuotientGroup.mk b))) =
      MonoidHom.transfer (ψ.comp φ0) b
  rw [hpush, hpull]
  exact DFunLike.congr_fun (transfer_map T φ0 ψ) b

/-- The geometric factor with its transfer ambient written at the chosen
point `x`.  This is the form used by the group-theoretic Mackey product. -/
theorem connectedMackeyGeometricTerm_at_x {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (z : X.carrier)
    (hz : g'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1 = z)
    (b : MulAction.stabilizer G z) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let bw : MulAction.stabilizer G (g'.1 w) :=
      ⟨b.1, by
        rw [hz]
        exact b.2⟩
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G z)
    let φT : T →* TopologicalAbelianization (MulAction.stabilizer G y') :=
      (QuotientGroup.mk' ((commutator (MulAction.stabilizer G y')).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a c => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
      (X.cont z) (X'.cont w)
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (pointAbelianizationPull G g' w (QuotientGroup.mk bw))) =
      MonoidHom.transfer φT b := by
  subst z
  exact connectedMackeyGeometricTerm G g' f' f g h hY'
    x y' hy q b

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem orbitPointProjection_mk_transport {X : BSet G}
    (x z : X.carrier) (hx : z = x) (a : orbitAbelianization G X)
    (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G X z a = QuotientGroup.mk
      (⟨b.1, by rw [hx]; exact b.2⟩ : MulAction.stabilizer G z) := by
  subst z
  exact hb

theorem connectedMackeyTerm_of_projection {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    let K := MulAction.stabilizer G (g.1 y')
    let J := MulAction.stabilizer G x
    let H := MulAction.stabilizer G y'
    let J' := J.subgroupOf K
    let S := MulAction.stabilizer J' q
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
    let φS : S →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        ((Subgroup.subgroupOfEquivOfLe (by
          intro c hc
          exact (stabilizer_le_map G g y') hc)).toMonoidHom.comp
            (cosetStabilizerConjugation (H.subgroupOf K) J' q))
    letI : (H.subgroupOf K).FiniteIndex := subgroupOf_finiteIndex G K H
      (Y.cont (g.1 y')) (Y'.cont y')
    letI : S.FiniteIndex := cosetStabilizerFiniteIndex (H.subgroupOf K) J' q
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (orbitPointProjection G X' w (orbitAbelianizationPull G g' a))) =
      MonoidHom.transfer φS (e.symm b) := by
  dsimp only
  let K := MulAction.stabilizer G (g.1 y')
  let J := MulAction.stabilizer G x
  let H := MulAction.stabilizer G y'
  let J' := J.subgroupOf K
  let S := MulAction.stabilizer J' q
  let wq := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q
  let w := wq.1
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  let T := (MulAction.stabilizer G w).subgroupOf J
  let bw : MulAction.stabilizer G (g'.1 w) :=
    ⟨b.1, by rw [wq.property]; exact b.2⟩
  let φS : S →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      ((Subgroup.subgroupOfEquivOfLe (by
        intro c hc
        exact (stabilizer_le_map G g y') hc)).toMonoidHom.comp
          (cosetStabilizerConjugation (H.subgroupOf K) J' q))
  let φT : T →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      { toFun := fun c => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨c.1.1, (stabilizer_le_map G f' w) c.2⟩
        map_one' := by
          change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
              (1 : MulAction.stabilizer G (f'.1 w)) = 1
          exact map_one _
        map_mul' := fun c d => by
          apply Subtype.ext
          simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
          group }
  letI : (H.subgroupOf K).FiniteIndex := subgroupOf_finiteIndex G K H
    (Y.cont (g.1 y')) (Y'.cont y')
  letI : S.FiniteIndex := cosetStabilizerFiniteIndex (H.subgroupOf K) J' q
  letI : T.FiniteIndex := subgroupOf_finiteIndex G J (MulAction.stabilizer G w)
    (X.cont x) (X'.cont w)
  have hproj : orbitPointProjection G X' w (orbitAbelianizationPull G g' a) =
      pointAbelianizationPull G g' w (QuotientGroup.mk bw) := by
    rw [orbitPointProjection_pull]
    have htransport : orbitPointProjection G X (g'.1 w) a = QuotientGroup.mk bw := by
      exact orbitPointProjection_mk_transport G x (g'.1 w) wq.property a b hb
    rw [htransport]
  have hgeom := connectedMackeyGeometricTerm_at_x G g' f' f g h hY' x y' hy q
    x wq.property b
  have hraw := connectedMackeyTransferTerm_raw G g' f' f g h hY' x y' hy q
    inferInstance inferInstance
  change _ = MonoidHom.transfer φS (e.symm b)
  rw [hproj]
  exact hgeom.trans (DFunLike.congr_fun hraw b).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
