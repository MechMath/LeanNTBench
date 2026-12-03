import Common.PAdicHodge.FontaineObjects
import Common.PAdicHodge.ValuedAutomorphism
import Mathlib.FieldTheory.Galois.Infinite

/-! The actual action of the absolute Galois group of a p-adic subfield on C_p,
obtained by extending its isometric action on the algebraic closure. This fixes
the action used to form Fontaine period-ring representations; no invariant or
comparison theorem is assumed. -/
namespace LeanNTBench.PAdicHodge

noncomputable section
open UniformSpace Filter Topology
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Algebraic automorphisms preserve the unique extended p-adic norm. -/
theorem padicGalois_isometry (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : Isometry σ := by
  apply AddMonoidHomClass.isometry_of_norm σ
  intro x
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm

/-- Extend the actual Galois automorphism to the metric completion C_p. -/
def completedGaloisAut (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : ℂ_[p] ≃+* ℂ_[p] :=
  Completion.mapRingEquiv σ.toRingEquiv
    (padicGalois_isometry p K σ).continuous
    (padicGalois_isometry p K σ.symm).continuous

@[simp]
theorem completedGaloisAut_coe (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : PadicAlgCl p) : completedGaloisAut p K σ (x : ℂ_[p]) = (σ x : ℂ_[p]) := by
  exact Completion.mapRingHom_coe (padicGalois_isometry p K σ).continuous x

theorem completedGaloisAut_isometry (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    Isometry (completedGaloisAut p K σ) :=
  (padicGalois_isometry p K σ).completion_map

/-- The extension fixes the original p-adic subfield. -/
@[simp]
theorem completedGaloisAut_algebraMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : K) :
    completedGaloisAut p K σ (algebraMap K ℂ_[p] x) = algebraMap K ℂ_[p] x := by
  rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p) ℂ_[p]]
  change completedGaloisAut p K σ ((algebraMap K (PadicAlgCl p) x : PadicAlgCl p) : ℂ_[p]) = _
  rw [completedGaloisAut_coe, σ.commutes]
  rfl

/-- Extension is compatible with the group law, by density of the algebraic closure. -/
def completedGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (ℂ_[p] ≃+* ℂ_[p]) where
  toFun := completedGaloisAut p K
  map_one' := by
    apply RingEquiv.ext
    have he : (completedGaloisAut p K 1 : ℂ_[p] → ℂ_[p]) = id :=
      Completion.ext (completedGaloisAut_isometry p K 1).continuous continuous_id (by
        intro x; simp)
    exact congrFun he
  map_mul' σ τ := by
    apply RingEquiv.ext
    have he : (completedGaloisAut p K (σ*τ) : ℂ_[p] → ℂ_[p]) =
        (completedGaloisAut p K σ) ∘ (completedGaloisAut p K τ) :=
      Completion.ext (completedGaloisAut_isometry p K (σ*τ)).continuous
        ((completedGaloisAut_isometry p K σ).continuous.comp
          (completedGaloisAut_isometry p K τ).continuous) (by
            intro x; simp [AlgEquiv.mul_apply])
    exact congrFun he

private theorem completedValuation_eq_nnnorm (x : ℂ_[p]) : Valued.v x = ‖x‖₊ := by
  apply NNReal.coe_injective
  change ((Valued.v x : ℝ≥0) : ℝ) = ‖x‖
  rw [PadicComplex.norm_eq_norm p]
  simp only [Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  erw [Valuation.embedding_restrict (PadicComplex.valued p).v x]

/-- The completed action preserves the actual valuation used by Fontaine's rings. -/
theorem completedGaloisAut_valuation (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ℂ_[p]) :
    Valued.v (completedGaloisAut p K σ x) = Valued.v x := by
  rw [completedValuation_eq_nnnorm, completedValuation_eq_nnnorm]
  apply NNReal.coe_injective
  exact (completedGaloisAut_isometry p K σ).norm_map_of_map_zero
    (map_zero (completedGaloisAut p K σ)) x

/-- The source Galois group maps canonically into valuation-preserving automorphisms.
Composing with the Fontaine functors gives the actual actions on O_Cp, its
mod-p quotient, tilt, Witt vectors, and rationalized Witt vectors. -/
def completedGaloisValuedHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
      ValuedFontaine.valuedAutomorphismGroup ℂ_[p] where
  toFun σ := ⟨completedGaloisAut p K σ, completedGaloisAut_valuation p K σ⟩
  map_one' := Subtype.ext (completedGaloisHom p K).map_one
  map_mul' σ τ := Subtype.ext ((completedGaloisHom p K).map_mul σ τ)

/-- The extended Galois action is jointly continuous for the Krull and p-adic topologies. -/
theorem completedGaloisAut_continuous :
    Continuous (fun z : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) × ℂ_[p] =>
      completedGaloisAut p K z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨σ,x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := Completion.denseRange_coe.exists_dist_lt x (show 0 < ε/4 by positivity)
  let U : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) := {τ | τ a = σ a}
  have hU : IsOpen U := by
    have ho := stabilizer_isOpen_of_isIntegral (K := K) a
    convert ho.preimage (show Continuous (fun τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p =>
      σ⁻¹ * τ) from continuous_const.mul continuous_id) using 1
    ext τ
    change τ a = σ a ↔ (σ⁻¹ * τ) a = a
    change τ a = σ a ↔ σ.symm (τ a) = a
    exact σ.symm_apply_eq.symm
  have hσU : σ ∈ U := rfl
  have hev : ∀ᶠ z : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) × ℂ_[p] in 𝓝 (σ,x),
      z.1 ∈ U := continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hσU)
  have hey : ∀ᶠ z : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) × ℂ_[p] in 𝓝 (σ,x),
      dist z.2 x < ε/2 :=
    (continuous_snd.continuousAt (x := (σ,x))).preimage_mem_nhds
      (Metric.ball_mem_nhds x (show 0 < ε/2 by positivity))
  filter_upwards [hev,hey] with z hz hy
  have he : completedGaloisAut p K z.1 (a : ℂ_[p]) =
      completedGaloisAut p K σ (a : ℂ_[p]) := by
    rw [completedGaloisAut_coe,completedGaloisAut_coe]
    exact congrArg (fun b : PadicAlgCl p => (b : ℂ_[p])) hz
  calc
    dist (completedGaloisAut p K z.1 z.2) (completedGaloisAut p K σ x)
      ≤ dist (completedGaloisAut p K z.1 z.2) (completedGaloisAut p K z.1 (a : ℂ_[p])) +
        dist (completedGaloisAut p K z.1 (a : ℂ_[p])) (completedGaloisAut p K σ x) :=
      dist_triangle _ _ _
    _ = dist z.2 (a : ℂ_[p]) + dist (a : ℂ_[p]) x := by
      rw [(completedGaloisAut_isometry p K z.1).dist_eq,he,
        (completedGaloisAut_isometry p K σ).dist_eq]
    _ ≤ dist z.2 x + dist x (a : ℂ_[p]) + dist (a : ℂ_[p]) x := by
      linarith [dist_triangle z.2 x (a : ℂ_[p])]
    _ < ε := by rw [dist_comm (a : ℂ_[p]) x]; linarith

/-- The actual absolute Galois action on the integer ring of C_p. -/
def fontaineIntegersGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Fontaine.Integers p ≃+* Fontaine.Integers p) :=
  (ValuedFontaine.valuedAutomorphismIntegersHom ℂ_[p]).comp (completedGaloisValuedHom p K)

/-- The actual absolute Galois action on the tilt of C_p. -/
def fontaineTiltGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Fontaine.Tilt p ≃+* Fontaine.Tilt p) :=
  (ValuedFontaine.valuedAutomorphismTiltHom ℂ_[p] p).comp (completedGaloisValuedHom p K)

/-- The actual absolute Galois action on Fontaine's Witt ring. -/
def fontaineAInfGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Fontaine.AInf p ≃+* Fontaine.AInf p) :=
  (ValuedFontaine.valuedAutomorphismAInfHom ℂ_[p] p).comp (completedGaloisValuedHom p K)

/-- The actual absolute Galois action on the rationalized Witt ring. -/
def fontaineAInfInvertPGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
      (ValuedFontaine.AInfInvertP ℂ_[p] p ≃+* ValuedFontaine.AInfInvertP ℂ_[p] p) :=
  (ValuedFontaine.valuedAutomorphismAInfInvertPHom ℂ_[p] p).comp (completedGaloisValuedHom p K)

/-- The actual absolute Galois action on the theta-adic completed period ring.
Its definition uses the equivariance of theta and the induced compatible actions
on its kernel-power quotients; no invariant-ring conclusion is assumed. -/
def fontaineDeRhamPlusGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
      (ValuedFontaine.deRhamPlus ℂ_[p] p ≃+* ValuedFontaine.deRhamPlus ℂ_[p] p) :=
  (ValuedFontaine.valuedAutomorphismDeRhamPlusHom ℂ_[p] p).comp
    (completedGaloisValuedHom p K)

/-- The period-ring action extends the canonical action on rational Witt vectors. -/
@[simp]
theorem fontaineDeRhamPlusGaloisHom_toDeRhamPlus
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ValuedFontaine.AInfInvertP ℂ_[p] p) :
    fontaineDeRhamPlusGaloisHom p K σ (ValuedFontaine.toDeRhamPlus ℂ_[p] p x) =
      ValuedFontaine.toDeRhamPlus ℂ_[p] p (fontaineAInfInvertPGaloisHom p K σ x) :=
  ValuedFontaine.valuedAutomorphismDeRhamPlus_toDeRhamPlus ℂ_[p] p
    (completedGaloisValuedHom p K σ) x

end
end LeanNTBench.PAdicHodge
