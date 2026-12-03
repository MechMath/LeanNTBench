import Common.PAdicHodge.CohenGaloisIdentification
import Common.PAdicHodge.CohenInfiniteGaloisTopology

/-! The residue/Galois presentation is constructed from the Cohen-ring
input, rather than being an additional interface assumed by NT-0155. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- The actual residue and topological Galois identifications, with their
base/action compatibilities. This contains no Fontaine descent assertions. -/
def constructedCohenResiduePresentation : CohenResiduePresentation p E O D where
  residue := cohenResidueIdentification p E O D
  base := cohenResidueIdentification_base p E O D
  galois := cohenUnramifiedGaloisEquiv p E O D
  galois_continuous := by
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    exact (unramifiedGaloisResidueEquiv_symm_continuous p E O D).comp
      (cohenResidueAutEquiv_symm_continuous p E O D)
  galois_inverse_continuous := by
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    exact (cohenResidueAutEquiv_continuous p E O D).comp
      (unramifiedGaloisResidueEquiv_continuous p E O D)
  galois_residue := cohenUnramifiedGaloisEquiv_residue p E O D

end
end LeanNTBench.PAdicHodge
