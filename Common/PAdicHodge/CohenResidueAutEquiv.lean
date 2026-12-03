import Common.PAdicHodge.CohenResidueIdentification
import Common.PAdicHodge.KrullAutBaseEquiv

/-! The topological automorphism-group identification on the actual Cohen
residue field, using the specified identification of the base residue with E. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

def cohenResidueAutEquiv :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    (unramifiedResidueRing p O ≃ₐ[IsLocalRing.ResidueField O] unramifiedResidueRing p O) ≃*
      SeparableGaloisGroup E := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  exact krullAutBaseEquiv D.residueEquiv (cohenResidueIdentification p E O D)
    (cohenResidueIdentification_algebraMap p E O D)

theorem cohenResidueAutEquiv_continuous :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Continuous (cohenResidueAutEquiv p E O D) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI := unramifiedCohenResidue_isSeparable p E O D
  exact krullAutBaseEquiv_continuous D.residueEquiv (cohenResidueIdentification p E O D)
    (cohenResidueIdentification_algebraMap p E O D)

theorem cohenResidueAutEquiv_symm_continuous :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Continuous (cohenResidueAutEquiv p E O D).symm := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  exact krullAutBaseEquiv_symm_continuous D.residueEquiv (cohenResidueIdentification p E O D)
    (cohenResidueIdentification_algebraMap p E O D)

theorem cohenResidueAutEquiv_compatible :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    ∀ (σ : unramifiedResidueRing p O ≃ₐ[IsLocalRing.ResidueField O]
        unramifiedResidueRing p O) (x : unramifiedResidueRing p O),
      cohenResidueAutEquiv p E O D σ (cohenResidueIdentification p E O D x) =
        cohenResidueIdentification p E O D (σ x) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  intro σ x
  change cohenResidueIdentification p E O D
    (σ ((cohenResidueIdentification p E O D).symm (cohenResidueIdentification p E O D x))) = _
  rw [RingEquiv.symm_apply_apply]

end
end LeanNTBench.PAdicHodge
