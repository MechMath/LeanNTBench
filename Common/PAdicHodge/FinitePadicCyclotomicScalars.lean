import Common.PAdicHodge.FinitePadicDeRhamLift
import Common.PAdicHodge.CyclotomicLocalization

/-! Finite base-field scalars on the concrete cyclotomic localization and its
filtration. All scalar maps come from the residue-normalized etale lift. -/
namespace LeanNTBench.PAdicHodge.Fontaine
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]

/-- The finite base-field map on B_dR^+[1/t]. -/
def finitePadicToCyclotomicDeRham : K →+* cyclotomicDeRham p :=
  (toCyclotomicDeRham p).comp (finitePadicDeRhamLift p K)

instance finitePadicCyclotomicAlgebra : Algebra K (cyclotomicDeRham p) :=
  (finitePadicToCyclotomicDeRham p K).toAlgebra

instance finitePadicCyclotomicScalarTower : IsScalarTower ℚ_[p] K (cyclotomicDeRham p) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change toCyclotomicDeRham p (padicToDeRhamPlus p x) =
    toCyclotomicDeRham p (finitePadicDeRhamLift p K (algebraMap ℚ_[p] K x))
  rw [finitePadicDeRhamLift_commutes]

/-- The actual t-power filtration as K-subspaces of the localization. -/
def cyclotomicFiltrationK (i : ℤ) : Submodule K (cyclotomicDeRham p) where
  __ := cyclotomicFiltration p i
  smul_mem' c x hx := by
    obtain ⟨b, rfl⟩ := (mem_cyclotomicFiltration p i x).mp hx
    apply (mem_cyclotomicFiltration p i _).mpr
    refine ⟨finitePadicDeRhamLift p K c * b, ?_⟩
    rw [(toCyclotomicDeRham p).map_mul, Algebra.smul_def]
    change (((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) : cyclotomicDeRham p) *
        (toCyclotomicDeRham p (finitePadicDeRhamLift p K c) * toCyclotomicDeRham p b) =
      toCyclotomicDeRham p (finitePadicDeRhamLift p K c) *
        ((((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) : cyclotomicDeRham p) *
          toCyclotomicDeRham p b)
    exact mul_left_comm _ _ _

/-- These subspaces form a decreasing filtration. -/
theorem cyclotomicFiltrationK_succ_le (i : ℤ) :
    cyclotomicFiltrationK p K (i+1) ≤ cyclotomicFiltrationK p K i :=
  cyclotomicFiltrationQp_succ_le p i

end
end LeanNTBench.PAdicHodge.Fontaine
