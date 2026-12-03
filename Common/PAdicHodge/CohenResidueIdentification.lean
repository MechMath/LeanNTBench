import Common.PAdicHodge.CohenResidueRootLift
import Common.PAdicHodge.CohenResiduePresentation

/-! Identification of the actual unramified residue quotient with the
specified field E's separable closure, respecting the Cohen residue map. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- The E-algebra structure transported through the specified base residue
identification. -/
abbrev cohenResidueEAlgebra : Algebra E (unramifiedResidueRing p O) := by
  letI := unramifiedCohenResidueAlgebra p E O D
  exact ((algebraMap (IsLocalRing.ResidueField O) (unramifiedResidueRing p O)).comp
    D.residueEquiv.symm.toRingHom).toAlgebra

/-- The actual residue field identified with the selected separable closure
of E. This identification is noncanonical, as in the source construction. -/
def cohenResidueIdentificationAlgEquiv :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := cohenResidueEAlgebra p E O D
    unramifiedResidueRing p O ≃ₐ[E] SeparableClosure E := by
  let U := unramifiedResidueRing p O
  letI : Field U := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI : Algebra E U := cohenResidueEAlgebra p E O D
  letI : Algebra.IsSeparable (IsLocalRing.ResidueField O) U :=
    unramifiedCohenResidue_isSeparable p E O D
  have he : (algebraMap E U).comp D.residueEquiv.toRingHom =
      (RingEquiv.refl U).toRingHom.comp (algebraMap (IsLocalRing.ResidueField O) U) := by
    ext x
    change algebraMap (IsLocalRing.ResidueField O) U
      (D.residueEquiv.symm (D.residueEquiv x)) = _
    rw [D.residueEquiv.symm_apply_apply]
    rfl
  letI : Algebra.IsSeparable E U :=
    Algebra.IsSeparable.of_equiv_equiv D.residueEquiv (RingEquiv.refl U) he
  letI : IsSepClosure E U :=
    ⟨unramifiedCohenResidue_isSepClosed O p E D, inferInstance⟩
  exact IsSepClosure.equiv E U (SeparableClosure E)

def cohenResidueIdentification : unramifiedResidueRing p O ≃+* SeparableClosure E := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := cohenResidueEAlgebra p E O D
  exact (cohenResidueIdentificationAlgEquiv p E O D).toRingEquiv

theorem cohenResidueIdentification_base (a : O) :
    cohenResidueIdentification p E O D
      (unramifiedResidueMap p O (algebraMap O (unramifiedCohenRing O) a)) =
    algebraMap E (SeparableClosure E) (D.residueEquiv (IsLocalRing.residue O a)) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI := cohenResidueEAlgebra p E O D
  have h := (cohenResidueIdentificationAlgEquiv p E O D).commutes
    (D.residueEquiv (IsLocalRing.residue O a))
  change cohenResidueIdentification p E O D
    (algebraMap (IsLocalRing.ResidueField O) (unramifiedResidueRing p O)
      (D.residueEquiv.symm (D.residueEquiv (IsLocalRing.residue O a)))) = _ at h
  rw [D.residueEquiv.symm_apply_apply] at h
  exact h

theorem cohenResidueIdentification_algebraMap (x : IsLocalRing.ResidueField O) :
    letI := unramifiedCohenResidueAlgebra p E O D
    cohenResidueIdentification p E O D
      (algebraMap (IsLocalRing.ResidueField O) (unramifiedResidueRing p O) x) =
    algebraMap E (SeparableClosure E) (D.residueEquiv x) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI := cohenResidueEAlgebra p E O D
  have h := (cohenResidueIdentificationAlgEquiv p E O D).commutes (D.residueEquiv x)
  change cohenResidueIdentification p E O D
    (algebraMap (IsLocalRing.ResidueField O) (unramifiedResidueRing p O)
      (D.residueEquiv.symm (D.residueEquiv x))) = _ at h
  rw [D.residueEquiv.symm_apply_apply] at h
  exact h

end
end LeanNTBench.PAdicHodge
