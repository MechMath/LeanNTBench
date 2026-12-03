import Common.PAdicHodge.CohenUnionSeparated
import Common.PAdicHodge.SeparatedEtaleUnique
import Common.PAdicHodge.CohenResiduePresentation

/-! Constructing the previously supplied Frobenius presentation on the actual
unramified ring. Only the still separate residue/Galois identification is used. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

theorem unramifiedCohenFrobenius_unique
    (ψ : unramifiedCohenRing O →+* unramifiedCohenRing O)
    (hbase : ∀ a : O, ψ (algebraMap O (unramifiedCohenRing O) a) =
      algebraMap O (unramifiedCohenRing O) (D.frobeniusLift a))
    (hres : ∀ x, Ideal.Quotient.mk (Ideal.span {(p : unramifiedCohenRing O)}) (ψ x) =
      (Ideal.Quotient.mk (Ideal.span {(p : unramifiedCohenRing O)}) x) ^ p) :
    ψ = unramifiedCohenFrobenius p E O D := by
  haveI := unramifiedCohen_isHausdorff p E O D
  apply RingHom.ext
  intro x
  obtain ⟨L, y, rfl⟩ := exists_finiteToUnramifiedCohen O x
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  let j := finiteToUnramifiedCohen O L
  have h := separatedEtale_semilinear_unique
    (Ideal.span {(p : unramifiedCohenRing O)}) D.frobeniusLift
    (ψ.comp j.toRingHom) ((unramifiedCohenFrobenius p E O D).comp j.toRingHom)
    (fun a => by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      j.commutes]; exact hbase a)
    (fun a => by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      j.commutes]; exact unramifiedCohenFrobenius_base p E O D a)
    (by
      apply RingHom.ext
      intro z
      exact (hres (j z)).trans (unramifiedCohenFrobenius_residue p E O D (j z)).symm)
  exact RingHom.congr_fun h y

/-- Frobenius is no longer extra presentation data: it is constructed from
CohenData, with its uniqueness proved. -/
def constructedCohenFrobeniusPresentation
    (P : CohenResiduePresentation p E O D) : CohenFrobeniusPresentation p E O D P where
  map := unramifiedCohenFrobenius p E O D
  defining := ⟨unramifiedCohenFrobenius_base p E O D, fun x => by
    have h := congrArg P.residue (unramifiedCohenFrobenius_residue p E O D x)
    simpa only [map_pow] using h⟩
  unique ψ h := unramifiedCohenFrobenius_unique p E O D ψ h.1 (fun x => by
    apply P.residue.injective
    simpa only [map_pow] using h.2 x)

end
end LeanNTBench.PAdicHodge
