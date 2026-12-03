import Common.PAdicHodge.CohenInfiniteGalois
import Common.PAdicHodge.CohenResidueAutEquiv

/-! The actual Galois identification over the specified residue field E. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- Lifting automorphisms of the specified separable closure to the actual
maximal unramified Cohen field. -/
def cohenUnramifiedGaloisEquiv : SeparableGaloisGroup E ≃* UnramifiedGaloisGroup O := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  exact ((unramifiedGaloisResidueEquiv p E O D).trans
    (cohenResidueAutEquiv p E O D)).symm

theorem cohenUnramifiedGaloisEquiv_residue
    (σ : SeparableGaloisGroup E) (x : unramifiedCohenRing O) :
    cohenResidueIdentification p E O D
      (unramifiedResidueMap p O
        (unramifiedGaloisMap O (cohenUnramifiedGaloisEquiv p E O D σ) x)) =
    σ (cohenResidueIdentification p E O D (unramifiedResidueMap p O x)) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  let q := (unramifiedGaloisResidueEquiv p E O D).trans (cohenResidueAutEquiv p E O D)
  have h := cohenResidueAutEquiv_compatible p E O D
    (unramifiedGaloisResidueEquiv p E O D (q.symm σ)) (unramifiedResidueMap p O x)
  have hσ : cohenResidueAutEquiv p E O D
      (unramifiedGaloisResidueEquiv p E O D (q.symm σ)) = σ := q.apply_symm_apply σ
  rw [hσ] at h
  exact h.symm

end
end LeanNTBench.PAdicHodge
