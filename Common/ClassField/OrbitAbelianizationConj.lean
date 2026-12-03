import Common.ClassField.OrbitAbelianization

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Conjugation identifies the abelianized stabilizers of points in one
orbit; the group element is extracted from the orbit relation. -/
noncomputable def pointConjEquiv {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) ≃+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G y)) := by
  let σ : G := Classical.choose hxy
  have hσ : σ • y = x := Classical.choose_spec hxy
  let e := (MulAction.stabilizerEquivStabilizer hσ.symm).symm
  have he : Continuous e := by
    change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
      (⟨σ⁻¹ * a.1 * σ, _⟩ : ↥(MulAction.stabilizer G y)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hes : Continuous e.symm := by
    change Continuous (fun a : ↥(MulAction.stabilizer G y) =>
      (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G x)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact (topAbelianizationEquiv e he hes).toAdditive

theorem pointConjEquiv_apply_mk {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (a : ↥(MulAction.stabilizer G x)) :
    pointConjEquiv G x y hxy (QuotientGroup.mk a) =
      QuotientGroup.mk
        ((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm a) := by
  rfl

theorem pointConjEquiv_refl {X : BSet G} (x : X.carrier)
    (hxx : MulAction.orbitRel G X.carrier x x) :
    pointConjEquiv G x x hxx = AddEquiv.refl _ := by
  apply AddEquiv.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    rw [pointConjEquiv_apply_mk]
    let σ := Classical.choose hxx
    have hσ : σ • x = x := Classical.choose_spec hxx
    have hs : σ ∈ MulAction.stabilizer G x := hσ
    have he : (MulAction.stabilizerEquivStabilizer
        (Classical.choose_spec hxx).symm).symm a =
        (⟨σ⁻¹, by simpa using hs⟩ : ↥(MulAction.stabilizer G x)) * a *
          ⟨σ, hs⟩ := by
      apply Subtype.ext
      simp [MulAction.stabilizerEquivStabilizer_symm_apply, σ]
    rw [he]
    have hinv : (⟨σ, hs⟩ : ↥(MulAction.stabilizer G x)) =
        (⟨σ⁻¹, by simpa using hs⟩ : ↥(MulAction.stabilizer G x))⁻¹ := by
      apply Subtype.ext
      simp
    rw [hinv]
    exact topAbelianization_mk_conj (⟨σ⁻¹, by simpa using hs⟩ :
      ↥(MulAction.stabilizer G x)) a

theorem pointConjEquiv_trans {X : BSet G} (x y z : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (hyz : MulAction.orbitRel G X.carrier y z)
    (hxz : MulAction.orbitRel G X.carrier x z) :
    (pointConjEquiv G x y hxy).trans (pointConjEquiv G y z hyz) =
      pointConjEquiv G x z hxz := by
  apply AddEquiv.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointConjEquiv G y z hyz (pointConjEquiv G x y hxy
      (QuotientGroup.mk a)) = pointConjEquiv G x z hxz (QuotientGroup.mk a)
    rw [pointConjEquiv_apply_mk, pointConjEquiv_apply_mk,
      pointConjEquiv_apply_mk]
    let σ := Classical.choose hxy
    let τ := Classical.choose hyz
    let υ := Classical.choose hxz
    have hσ : σ • y = x := Classical.choose_spec hxy
    have hτ : τ • z = y := Classical.choose_spec hyz
    have hυ : υ • z = x := Classical.choose_spec hxz
    have hk : υ⁻¹ * (σ * τ) ∈ MulAction.stabilizer G z := by
      change (υ⁻¹ * (σ * τ)) • z = z
      rw [mul_smul, mul_smul, hτ, hσ, ← hυ]
      exact inv_smul_smul υ z
    let k : ↥(MulAction.stabilizer G z) := ⟨υ⁻¹ * (σ * τ), hk⟩
    let b : ↥(MulAction.stabilizer G z) :=
      (MulAction.stabilizerEquivStabilizer hυ.symm).symm a
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm
        ((MulAction.stabilizerEquivStabilizer hσ.symm).symm a) = k⁻¹ * b * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, b]
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * b * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G z)) = QuotientGroup.mk b
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ b

theorem pointConjEquiv_choice {X : BSet G} (x y : X.carrier)
    (h h' : MulAction.orbitRel G X.carrier x y) :
    pointConjEquiv G x y h = pointConjEquiv G x y h' := by
  have hyy : MulAction.orbitRel G X.carrier y y := ⟨1, by simp⟩
  have ht := pointConjEquiv_trans G x y y h hyy h'
  rw [pointConjEquiv_refl] at ht

/-- The constructed orbit product identifies with the topological
abelianization of the stabilizer at any point of a connected object. -/
noncomputable def connectedPointEvaluation (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) :
    orbitAbelianization G X ≃+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) := by
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hr : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  exact (connectedOrbitEvaluation G X hX o).trans
    (pointConjEquiv G r x hr)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
