import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.FieldTheory.Galois.Infinite
import Common.PAdicHodge.ValuedAutomorphism

/-! The completed algebraic closure of a general complete nonarchimedean
base field. No finite-degree assumption over Q_p or finite residue field is
used. The norm is the unique spectral extension of the base norm. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open UniformSpace Filter Topology
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The actual algebraic closure with its spectral norm. -/
def Algebraic := AlgebraicClosure K
instance algebraicField : Field (Algebraic K) := inferInstanceAs (Field (AlgebraicClosure K))
instance algebraicAlgebra : Algebra K (Algebraic K) :=
  inferInstanceAs (Algebra K (AlgebraicClosure K))
instance algebraicIsAlgebraic : Algebra.IsAlgebraic K (Algebraic K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))
instance algebraicIsAlgClosed : IsAlgClosed (Algebraic K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))
instance algebraicNormedField : NontriviallyNormedField (Algebraic K) :=
  spectralNorm.nontriviallyNormedField K (Algebraic K)
instance algebraicNormedAlgebra : NormedAlgebra K (Algebraic K) :=
  spectralNorm.normedAlgebra K (Algebraic K)
instance algebraicUltrametric : IsUltrametricDist (Algebraic K) :=
  IsUltrametricDist.of_normedAlgebra K

/-- Completion of the actual normed algebraic closure of K. -/
abbrev Completed := Completion (Algebraic K)
instance completedUltrametric : IsUltrametricDist (Completed K) :=
  IsUltrametricDist.of_normedAlgebra K
instance completedValued : Valued (Completed K) ℝ≥0 := NormedField.toValued
instance completedNontriviallyNormedField : NontriviallyNormedField (Completed K) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K (Completed K) x, by simpa only [norm_algebraMap'] using hx⟩
instance algebraicCharZero [CharZero K] : CharZero (Algebraic K) :=
  (RingHom.charZero_iff (algebraMap K (Algebraic K)).injective).mp inferInstance
instance completedCharZero [CharZero K] : CharZero (Completed K) :=
  (RingHom.charZero_iff (algebraMap K (Completed K)).injective).mp inferInstance
instance completedIsAlgClosed [CharZero K] : IsAlgClosed (Completed K) :=
  IsAlgClosed.of_denseRange (K := Algebraic K) Completion.denseRange_coe

/-- Actual K-automorphisms are isometric for the uniquely extended norm. -/
theorem galois_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) : Isometry σ := by
  apply AddMonoidHomClass.isometry_of_norm σ
  intro x
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Canonical extension to the completed algebraic closure. -/
def completedGaloisAut (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Completed K ≃+* Completed K :=
  Completion.mapRingEquiv σ.toRingEquiv (galois_isometry K σ).continuous
    (galois_isometry K σ.symm).continuous

@[simp]
theorem completedGaloisAut_coe (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    completedGaloisAut K σ (x : Completed K) = (σ x : Completed K) :=
  Completion.mapRingHom_coe (galois_isometry K σ).continuous x

theorem completedGaloisAut_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Isometry (completedGaloisAut K σ) := (galois_isometry K σ).completion_map

/-- The action preserves the actual norm valuation on the completed closure. -/
theorem completedGaloisAut_valuation (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : Completed K) : Valued.v (completedGaloisAut K σ x) = Valued.v x := by
  change ‖completedGaloisAut K σ x‖₊ = ‖x‖₊
  apply NNReal.coe_injective
  exact (completedGaloisAut_isometry K σ).norm_map_of_map_zero
    (map_zero (completedGaloisAut K σ)) x

/-- The extension fixes the original base field. -/
@[simp]
theorem completedGaloisAut_algebraMap (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : K) :
    completedGaloisAut K σ (algebraMap K (Completed K) x) = algebraMap K (Completed K) x := by
  rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
  change completedGaloisAut K σ ((algebraMap K (Algebraic K) x : Algebraic K) : Completed K) = _
  rw [completedGaloisAut_coe, σ.commutes]
  rfl

/-- Extension is compatible with the group law, by density of the algebraic closure. -/
def completedGaloisHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →* (Completed K ≃+* Completed K) where
  toFun := completedGaloisAut K
  map_one' := by
    apply RingEquiv.ext
    have he : (completedGaloisAut K 1 : Completed K → Completed K) = id :=
      Completion.ext (completedGaloisAut_isometry K 1).continuous continuous_id (by
        intro x; simp)
    exact congrFun he
  map_mul' σ τ := by
    apply RingEquiv.ext
    have he : (completedGaloisAut K (σ*τ) : Completed K → Completed K) =
        (completedGaloisAut K σ) ∘ (completedGaloisAut K τ) :=
      Completion.ext (completedGaloisAut_isometry K (σ*τ)).continuous
        ((completedGaloisAut_isometry K σ).continuous.comp
          (completedGaloisAut_isometry K τ).continuous) (by
            intro x; simp [AlgEquiv.mul_apply])
    exact congrFun he

/-- The source Galois group maps canonically into valuation-preserving automorphisms.
Composing with the Fontaine functors gives the actual actions on O_C, its
mod-p quotient, tilt, Witt vectors, and rationalized Witt vectors. -/
def completedGaloisValuedHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →*
      ValuedFontaine.valuedAutomorphismGroup (Completed K) where
  toFun σ := ⟨completedGaloisAut K σ, completedGaloisAut_valuation K σ⟩
  map_one' := Subtype.ext (completedGaloisHom K).map_one
  map_mul' σ τ := Subtype.ext ((completedGaloisHom K).map_mul σ τ)



/-- The extended Galois action is jointly continuous for the Krull and norm topologies. -/
theorem completedGaloisAut_continuous :
    Continuous (fun z : (Algebraic K ≃ₐ[K] Algebraic K) × Completed K =>
      completedGaloisAut K z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨σ,x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := Completion.denseRange_coe.exists_dist_lt x (show 0 < ε/4 by positivity)
  let U : Set (Algebraic K ≃ₐ[K] Algebraic K) := {τ | τ a = σ a}
  have hU : IsOpen U := by
    have ho := stabilizer_isOpen_of_isIntegral (K := K) a
    convert ho.preimage (show Continuous (fun τ : Algebraic K ≃ₐ[K] Algebraic K =>
      σ⁻¹ * τ) from continuous_const.mul continuous_id) using 1
    ext τ
    change τ a = σ a ↔ (σ⁻¹ * τ) a = a
    change τ a = σ a ↔ σ.symm (τ a) = a
    exact σ.symm_apply_eq.symm
  have hσU : σ ∈ U := rfl
  have hev : ∀ᶠ z : (Algebraic K ≃ₐ[K] Algebraic K) × Completed K in 𝓝 (σ,x),
      z.1 ∈ U := continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hσU)
  have hey : ∀ᶠ z : (Algebraic K ≃ₐ[K] Algebraic K) × Completed K in 𝓝 (σ,x),
      dist z.2 x < ε/2 :=
    (continuous_snd.continuousAt (x := (σ,x))).preimage_mem_nhds
      (Metric.ball_mem_nhds x (show 0 < ε/2 by positivity))
  filter_upwards [hev,hey] with z hz hy
  have he : completedGaloisAut K z.1 (a : Completed K) =
      completedGaloisAut K σ (a : Completed K) := by
    rw [completedGaloisAut_coe,completedGaloisAut_coe]
    exact congrArg (fun b : Algebraic K => (b : Completed K)) hz
  calc
    dist (completedGaloisAut K z.1 z.2) (completedGaloisAut K σ x)
      ≤ dist (completedGaloisAut K z.1 z.2) (completedGaloisAut K z.1 (a : Completed K)) +
        dist (completedGaloisAut K z.1 (a : Completed K)) (completedGaloisAut K σ x) :=
      dist_triangle _ _ _
    _ = dist z.2 (a : Completed K) + dist (a : Completed K) x := by
      rw [(completedGaloisAut_isometry K z.1).dist_eq,he,
        (completedGaloisAut_isometry K σ).dist_eq]
    _ ≤ dist z.2 x + dist x (a : Completed K) + dist (a : Completed K) x := by
      linarith [dist_triangle z.2 x (a : Completed K)]
    _ < ε := by rw [dist_comm (a : Completed K) x]; linarith


/-- The completed norm restricts to the original norm on the base. -/
@[simp]
theorem completed_valuation_algebraMap (x : K) :
    Valued.v (algebraMap K (Completed K) x) = ‖x‖₊ := by
  change ‖algebraMap K (Completed K) x‖₊ = ‖x‖₊
  exact NNReal.coe_injective (norm_algebraMap' (Completed K) x)

variable (p : ℕ) [Fact p.Prime] [CharZero K] [Fact (‖(p : K)‖ < 1)]

instance completedPrimeNonzero : Fact (Valued.v (p : Completed K) ≠ 0) :=
  ⟨by simp only [ne_eq, map_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero⟩

instance completedPrimeSmall : Fact (Valued.v (p : Completed K) < 1) := ⟨by
  rw [← map_natCast (algebraMap K (Completed K)), completed_valuation_algebraMap]
  exact (Fact.out : ‖(p : K)‖ < 1)⟩

/-- The canonical absolute Galois action on the actual theta-adic period ring. -/
def deRhamPlusGaloisHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →*
      (ValuedFontaine.deRhamPlus (Completed K) p ≃+*
        ValuedFontaine.deRhamPlus (Completed K) p) :=
  (ValuedFontaine.valuedAutomorphismDeRhamPlusHom (Completed K) p).comp
    (completedGaloisValuedHom K)

end
end LeanNTBench.PAdicHodge.GeneralBase
