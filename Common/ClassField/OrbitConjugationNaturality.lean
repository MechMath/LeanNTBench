import Common.ClassField.OrbitAbelianizationMaps

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointAbelianizationPush_conj {X Y : BSet G} (f : X ⟶ Y)
    (x y : X.carrier) (hxy : MulAction.orbitRel G X.carrier x y)
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)) :
    (pointAbelianizationPush G f y).comp
        (pointConjEquiv G x y hxy).toAddMonoidHom =
      (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom.comp
        (pointAbelianizationPush G f x) := by
  apply AddMonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointAbelianizationPush G f y
      (pointConjEquiv G x y hxy (QuotientGroup.mk a)) =
      pointConjEquiv G (f.1 x) (f.1 y) hfy
        (pointAbelianizationPush G f x (QuotientGroup.mk a))
    rw [pointConjEquiv_apply_mk]
    change (QuotientGroup.mk
      (⟨_, (stabilizer_le_map G f y)
        (((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm a).2)⟩ :
        ↥(MulAction.stabilizer G (f.1 y)))) =
      pointConjEquiv G (f.1 x) (f.1 y) hfy
        (QuotientGroup.mk (⟨_, (stabilizer_le_map G f x) a.2⟩ :
          ↥(MulAction.stabilizer G (f.1 x))))
    rw [pointConjEquiv_apply_mk]
    let σ := Classical.choose hxy
    let τ := Classical.choose hfy
    have hσ : σ • y = x := Classical.choose_spec hxy
    have hτ : τ • f.1 y = f.1 x := Classical.choose_spec hfy
    have hk : τ⁻¹ * σ ∈ MulAction.stabilizer G (f.1 y) := by
      change (τ⁻¹ * σ) • f.1 y = f.1 y
      rw [mul_smul, ← f.2, hσ, ← hτ]
      exact inv_smul_smul τ (f.1 y)
    let k : ↥(MulAction.stabilizer G (f.1 y)) := ⟨τ⁻¹ * σ, hk⟩
    let b : ↥(MulAction.stabilizer G (f.1 y)) :=
      (MulAction.stabilizerEquivStabilizer hτ.symm).symm
        ⟨a.1, (stabilizer_le_map G f x) a.2⟩
    have he : (⟨_, (stabilizer_le_map G f y)
        (((MulAction.stabilizerEquivStabilizer hσ.symm).symm a).2)⟩ :
          ↥(MulAction.stabilizer G (f.1 y))) =
        k⁻¹ * b * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, b, MulAut.conj]
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * b * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 y))) = QuotientGroup.mk b
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ b

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
