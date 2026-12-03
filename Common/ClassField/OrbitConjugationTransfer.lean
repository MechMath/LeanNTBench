import Common.ClassField.ConnectedEvaluationNaturality

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The choice-independent orbit map is conjugation by any specified element
which carries the first point to the second. -/
theorem pointConjEquiv_eq_conj {X : BSet G} (x : X.carrier) (σ : G)
    (hxy : MulAction.orbitRel G X.carrier x (σ • x))
    (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointConjEquiv G x (σ • x) hxy b =
      (orbitTopAbelianizationConj G x σ).toAdditive b := by
  induction b using Quotient.inductionOn with | h b =>
    rw [pointConjEquiv_apply_mk]
    let τ := Classical.choose hxy
    have hτ : τ • (σ • x) = x := Classical.choose_spec hxy
    have hk : σ * τ ∈ MulAction.stabilizer G (σ • x) := by
      change (σ * τ) • (σ • x) = σ • x
      rw [mul_smul, hτ]
    let k : ↥(MulAction.stabilizer G (σ • x)) := ⟨σ * τ, hk⟩
    let c : ↥(MulAction.stabilizer G (σ • x)) := stabilizerConj G x σ b
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, c, stabilizerConj, MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * c * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G (σ • x))) = QuotientGroup.mk c
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem stabilizer_subgroupOf_map_conj {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (σ : G) :
    ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))).map
        (MulAction.stabilizerEquivStabilizer
          (show f.1 (σ • x) = σ • f.1 x from f.2 σ x)).toMonoidHom =
      (MulAction.stabilizer G (σ • x)).subgroupOf
        (MulAction.stabilizer G (f.1 (σ • x))) := by
  let e := MulAction.stabilizerEquivStabilizer
    (show f.1 (σ • x) = σ • f.1 x from f.2 σ x)
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (e a : G) ∈ MulAction.stabilizer G (σ • x)
    have hxa : (a : G) ∈ MulAction.stabilizer G x := ha
    change (e a : G) • (σ • x) = σ • x
    rw [MulAction.stabilizerEquivStabilizer_apply]
    simp only [MulAut.conj_apply]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (σ • ·) hxa
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    change ((e.symm b : G) ∈ MulAction.stabilizer G x)
    have hby : (b : G) ∈ MulAction.stabilizer G (σ • x) := hb
    change (e.symm b : G) • x = x
    rw [MulAction.stabilizerEquivStabilizer_symm_apply]
    simp only [MulAut.conj_apply]
    simp only [mul_smul, inv_inv]
    rw [hby]
    exact inv_smul_smul σ x

theorem pointConjEquiv_eq_stabilizerEquiv {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) (σ : G) (hσ : y = σ • x)
    (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointConjEquiv G x y hxy b =
      (topAbelianizationEquiv (MulAction.stabilizerEquivStabilizer hσ)
        (by
          change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
            (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G y)))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
        (by
          change Continuous (fun a : ↥(MulAction.stabilizer G y) =>
            (⟨σ⁻¹ * a.1 * σ, _⟩ : ↥(MulAction.stabilizer G x)))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)).toAdditive b := by
  induction b using Quotient.inductionOn with | h b =>
    rw [pointConjEquiv_apply_mk]
    let τ := Classical.choose hxy
    have hτ : τ • y = x := Classical.choose_spec hxy
    have hk : σ * τ ∈ MulAction.stabilizer G y := by
      change (σ * τ) • y = y
      rw [mul_smul, hτ]
      exact hσ.symm
    let k : ↥(MulAction.stabilizer G y) := ⟨σ * τ, hk⟩
    let c : ↥(MulAction.stabilizer G y) :=
      MulAction.stabilizerEquivStabilizer hσ b
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k]
      simp only [c, MulAction.stabilizerEquivStabilizer_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * c * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G y)) = QuotientGroup.mk c
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c

private theorem transfer_equiv_subgroup_eq {K L B : Type*}
    [Group K] [Group L] [CommGroup B]
    (e : K ≃* L) (H : Subgroup K) (J : Subgroup L)
    [H.FiniteIndex] [J.FiniteIndex]
    (he : H.map e.toMonoidHom = J) (φ : J →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer
        (φ.comp ((MulEquiv.subgroupCongr he).toMonoidHom.comp
          (e.subgroupMap H).toMonoidHom)) := by
  subst J
  simpa only [MonoidHom.comp_assoc] using
    (transfer_equiv e H φ)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem orbitTransferRaw_equiv
    (U V U' V' : Subgroup G) (hVU : V ≤ U) (hV'U' : V' ≤ U')
    (hFI : (V.subgroupOf U).FiniteIndex)
    (hFI' : (V'.subgroupOf U').FiniteIndex)
    (eU : U ≃* U') (eV : V ≃* V') (heV : Continuous eV)
    (hmap : (V.subgroupOf U).map eU.toMonoidHom = V'.subgroupOf U')
    (hcompat : ∀ a : V.subgroupOf U,
      (eU a : G) = (eV ((Subgroup.subgroupOfEquivOfLe hVU) a) : G))
    (a : U) :
    orbitTransferRaw G U' V' hV'U' hFI' (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G U V hVU hFI a) := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  letI : (V'.subgroupOf U').FiniteIndex := hFI'
  let H := V.subgroupOf U
  let J := V'.subgroupOf U'
  let φ : J →* TopologicalAbelianization V' :=
    (QuotientGroup.mk' ((commutator V').topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hV'U').toMonoidHom
  let ψ : H →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let t : TopologicalAbelianization V →* TopologicalAbelianization V' :=
    topAbelianizationMap eV.toMonoidHom heV
  have hc : φ.comp ((MulEquiv.subgroupCongr hmap).toMonoidHom.comp
      (eU.subgroupMap H).toMonoidHom) = t.comp ψ := by
    ext b
    change (QuotientGroup.mk
      ((Subgroup.subgroupOfEquivOfLe hV'U')
        ((MulEquiv.subgroupCongr hmap) (eU.subgroupMap H b))) :
          TopologicalAbelianization V') =
      t (QuotientGroup.mk ((Subgroup.subgroupOfEquivOfLe hVU) b))
    rw [topAbelianizationMap_mk]
    congr 1
    apply Subtype.ext
    exact hcompat b
  have ht := transfer_equiv_subgroup_eq eU H J hmap φ
  have hm := transfer_map H ψ t
  change MonoidHom.transfer φ (eU a) = t (MonoidHom.transfer ψ a)
  calc
    MonoidHom.transfer φ (eU a) =
        MonoidHom.transfer (φ.comp
          ((MulEquiv.subgroupCongr hmap).toMonoidHom.comp
            (eU.subgroupMap H).toMonoidHom)) a :=
              DFunLike.congr_fun ht a
    _ = MonoidHom.transfer (t.comp ψ) a := by rw [hc]
    _ = t (MonoidHom.transfer ψ a) := (DFunLike.congr_fun hm a).symm

theorem pointAbelianizationPull_conj_smul {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (σ : G)
    (hxy : MulAction.orbitRel G X.carrier x (σ • x))
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 (σ • x))) :
    (pointAbelianizationPull G f (σ • x)).comp
        (pointConjEquiv G (f.1 x) (f.1 (σ • x)) hfy).toAddMonoidHom =
      (pointConjEquiv G x (σ • x) hxy).toAddMonoidHom.comp
        (pointAbelianizationPull G f x) := by
  let eU := MulAction.stabilizerEquivStabilizer (f.2 σ x)
  let eV := MulAction.stabilizerEquivStabilizer
    (show (σ • x) = σ • x from rfl)
  have heV : Continuous eV := by
    change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
      (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G (σ • x))))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hm := stabilizer_subgroupOf_map_conj G f x σ
  have hc (a : (MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))) :
      (eU a : G) = (eV ((Subgroup.subgroupOfEquivOfLe
        (stabilizer_le_map G f x)) a) : G) := by
    simp only [eU, eV, MulAction.stabilizerEquivStabilizer_apply,
      MulAut.conj_apply]
    rfl
  have hraw (a : ↥(MulAction.stabilizer G (f.1 x))) :
      orbitTransferRaw G (MulAction.stabilizer G (f.1 (σ • x)))
        (MulAction.stabilizer G (σ • x))
        (stabilizer_le_map G f (σ • x))
        (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G (MulAction.stabilizer G (f.1 x))
          (MulAction.stabilizer G x) (stabilizer_le_map G f x)
          (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) a) :=
    orbitTransferRaw_equiv G _ _ _ _ (stabilizer_le_map G f x)
      (stabilizer_le_map G f (σ • x))
      (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _))
      (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _))
      eU eV heV hm hc a
  apply AddMonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointAbelianizationPull G f (σ • x)
      (pointConjEquiv G (f.1 x) (f.1 (σ • x)) hfy (QuotientGroup.mk a)) =
      pointConjEquiv G x (σ • x) hxy
        (pointAbelianizationPull G f x (QuotientGroup.mk a))
    rw [pointConjEquiv_eq_stabilizerEquiv G _ _ hfy σ (f.2 σ x)]
    rw [pointConjEquiv_eq_stabilizerEquiv G _ _ hxy σ rfl]
    change orbitTransferRaw G (MulAction.stabilizer G (f.1 (σ • x)))
        (MulAction.stabilizer G (σ • x))
        (stabilizer_le_map G f (σ • x))
        (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G (MulAction.stabilizer G (f.1 x))
          (MulAction.stabilizer G x) (stabilizer_le_map G f x)
          (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) a)
    exact hraw a

theorem pointAbelianizationPull_conj {X Y : BSet G} (f : X ⟶ Y)
    (x y : X.carrier) (hxy : MulAction.orbitRel G X.carrier x y)
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)) :
    (pointAbelianizationPull G f y).comp
        (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom =
      (pointConjEquiv G x y hxy).toAddMonoidHom.comp
        (pointAbelianizationPull G f x) := by
  obtain ⟨τ, hτ⟩ := hxy
  let σ := τ⁻¹
  have hy : y = σ • x := by
    calc
      y = τ⁻¹ • (τ • y) := (inv_smul_smul τ y).symm
      _ = τ⁻¹ • x := congrArg (τ⁻¹ • ·) hτ
  subst y
  exact pointAbelianizationPull_conj_smul G f x σ ⟨τ, hτ⟩ hfy

/-- Concrete quotient representative of a specified change of base point. -/
theorem pointConjEquiv_apply_mk_of_smul {X : BSet G}
    (x y : X.carrier) (σ : G) (hσ : σ • y = x)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (a : ↥(MulAction.stabilizer G x)) :
    pointConjEquiv G x y hxy (QuotientGroup.mk a) =
      QuotientGroup.mk
        (⟨σ⁻¹ * a.1 * σ, by
          change (σ⁻¹ * a.1 * σ) • y = y
          simp only [mul_smul]
          rw [hσ, show (a : G) • x = x from a.2]
          simpa only [hσ] using (inv_smul_smul σ y)⟩ : ↥(MulAction.stabilizer G y)) := by
  have hy : y = σ⁻¹ • x := by
    calc
      y = σ⁻¹ • (σ • y) := (inv_smul_smul σ y).symm
      _ = σ⁻¹ • x := congrArg (σ⁻¹ • ·) hσ
  rw [pointConjEquiv_eq_stabilizerEquiv G x y hxy σ⁻¹ hy]
  change (QuotientGroup.mk (MulAction.stabilizerEquivStabilizer hy a) :
    TopologicalAbelianization ↥(MulAction.stabilizer G y)) = _
  congr 1
  apply Subtype.ext
  simp only [MulAction.stabilizerEquivStabilizer_apply, MulAut.conj_apply, inv_inv]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
