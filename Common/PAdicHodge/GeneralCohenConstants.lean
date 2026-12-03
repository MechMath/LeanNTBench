import Common.PAdicHodge.PerfectNilpotentSection
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-! Construct the coefficient section of a mixed-characteristic complete
DVR with perfect residue field through its reduction modulo p. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [CharP (IsLocalRing.ResidueField O) p]
variable [PerfectRing (IsLocalRing.ResidueField O) p]

omit [Fact (Nat.Prime p)] [CharZero O]
  [PerfectRing (IsLocalRing.ResidueField O) p] in
private theorem p_ideal_le_maximal :
    Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O := by
  rw [Ideal.span_singleton_le_iff_mem]
  apply (IsLocalRing.residue_eq_zero_iff (p : O)).mp
  simpa only [map_natCast] using
    (CharP.cast_eq_zero (IsLocalRing.ResidueField O) p)

/-- Reduction from `O/p` to the actual residue field. -/
def modPToResidue :
    O ⧸ Ideal.span {(p : O)} →+* IsLocalRing.ResidueField O :=
  Ideal.quotientMap (IsLocalRing.maximalIdeal O) (RingHom.id O)
    (p_ideal_le_maximal p O)

omit [Fact (Nat.Prime p)] [CharZero O]
  [PerfectRing (IsLocalRing.ResidueField O) p] in
theorem modPToResidue_surjective :
    Function.Surjective (modPToResidue p O) :=
  Ideal.quotientMap_surjective Function.surjective_id

omit [IsDomain O] [IsDiscreteValuationRing O]
  [CharP (IsLocalRing.ResidueField O) p]
  [PerfectRing (IsLocalRing.ResidueField O) p] in
private theorem p_ideal_ne_bot : (Ideal.span {(p : O)} : Ideal O) ≠ ⊥ := by
  intro h
  have hp : (p : O) = 0 := by
    have hm : (p : O) ∈ Ideal.span {(p : O)} := Ideal.mem_span_singleton_self _
    rw [h] at hm
    simpa using hm
  exact (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)) (Nat.cast_eq_zero.mp hp)

omit [PerfectRing (IsLocalRing.ResidueField O) p] in
/-- The kernel of `O/p → k` is killed by a uniform Frobenius power. -/
lemma modPToResidue_kernel_frobenius_nilpotent :
    ∃ n : ℕ, ∀ x : O ⧸ Ideal.span {(p : O)},
      modPToResidue p O x = 0 → x ^ (p ^ n) = 0 := by
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal O
    (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal O))
    (Ideal.span {(p : O)}) (p_ideal_ne_bot p O)
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ IsLocalRing.maximalIdeal O := by
    change IsLocalRing.residue O a = 0 at hx
    exact (IsLocalRing.residue_eq_zero_iff a).mp hx
  have hle : n ≤ p ^ n :=
    (Nat.lt_pow_self (Nat.Prime.one_lt (Fact.out : Nat.Prime p))).le
  have hpower : a ^ (p ^ n) ∈ Ideal.span {(p : O)} := by
    rw [hn]
    exact (Ideal.pow_le_pow_right hle) (Ideal.pow_mem_pow ha _)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpower

instance modP_charP : CharP (O ⧸ Ideal.span {(p : O)}) p where
  cast_eq_zero_iff n := by
    constructor
    · intro hn
      apply (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p n).mp
      have h := congrArg (modPToResidue p O) hn
      simpa only [map_natCast, map_zero] using h
    · rintro ⟨m, rfl⟩
      rw [Nat.cast_mul]
      have hp : (p : O ⧸ Ideal.span {(p : O)}) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [hp, zero_mul]

/-- Canonical residue-field section across the nilpotent thickening `O/p → k`. -/
def residueModPSection :
    IsLocalRing.ResidueField O →+* O ⧸ Ideal.span {(p : O)} := by
  let e := modPToResidue_kernel_frobenius_nilpotent p O
  let n := Classical.choose e
  have hn := Classical.choose_spec e
  exact perfectNilpotentSection p _ _ (modPToResidue p O)
    (modPToResidue_surjective p O) n hn

theorem residueModPSection_rightInverse (x : IsLocalRing.ResidueField O) :
    modPToResidue p O (residueModPSection p O x) = x := by
  unfold residueModPSection
  exact perfectNilpotentSection_rightInverse p _ _
    (modPToResidue p O) (modPToResidue_surjective p O) _ _ x

/-- The actual residue-field action on `O/p` through its canonical section. -/
instance modPResidueAlgebra :
    Algebra (IsLocalRing.ResidueField O)
      (O ⧸ Ideal.span {(p : O)}) :=
  (residueModPSection p O).toAlgebra

private instance p_not_unit : Fact (¬ IsUnit (p : O)) := ⟨by
  intro hp
  have hm : (p : O) ∈ IsLocalRing.maximalIdeal O :=
    p_ideal_le_maximal p O (Ideal.mem_span_singleton_self _)
  exact ((IsLocalRing.mem_maximalIdeal _).mp hm) hp⟩

/-- The residue field embeds canonically in the Frobenius inverse limit of
`O/p`, using the nilpotent-thickening section. -/
def residueToTilt : IsLocalRing.ResidueField O →+* PreTilt O p :=
  (Perfection.lift p (IsLocalRing.ResidueField O)
    (O ⧸ Ideal.span {(p : O)})) (residueModPSection p O)

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The Cohen coefficient map is constructed from the actual residue field,
not supplied as an arbitrary ring homomorphism. -/
def canonicalCohenMap : WittVector p (IsLocalRing.ResidueField O) →+* O :=
  (WittVector.fontaineTheta O p).comp (WittVector.map (residueToTilt p O))

/-- The constructed coefficient map induces the identity on residue fields. -/
theorem canonicalCohenMap_teichmuller_residue
    (x : IsLocalRing.ResidueField O) :
    IsLocalRing.residue O
      (canonicalCohenMap p O (WittVector.teichmuller p x)) = x := by
  unfold canonicalCohenMap
  rw [RingHom.comp_apply, WittVector.map_teichmuller,
    WittVector.fontaineTheta_teichmuller]
  have h := PreTilt.mk_untilt_eq_coeff_zero (residueToTilt p O x)
  have hs := congrArg (modPToResidue p O) h
  have hc : PreTilt.coeff 0 (residueToTilt p O x) =
      residueModPSection p O x := rfl
  rw [hc] at hs
  rw [residueModPSection_rightInverse] at hs
  exact hs

/-- Reduction of the constructed Cohen map is the usual zeroth Witt
coefficient on every Witt vector. -/
theorem canonicalCohenMap_residue :
    (IsLocalRing.residue O).comp (canonicalCohenMap p O) =
      WittVector.constantCoeff := by
  apply WittVector.eq_of_apply_teichmuller_eq
  · exact ⟨1, by simp⟩
  · intro x
    exact canonicalCohenMap_teichmuller_residue p O x

/-- Before passing to the residue field, the coefficient map modulo `p`
is exactly the canonical perfect-residue section. -/
theorem canonicalCohenMap_modP :
    (Ideal.Quotient.mk (Ideal.span {(p : O)})).comp (canonicalCohenMap p O) =
      (residueModPSection p O).comp WittVector.constantCoeff := by
  apply WittVector.eq_of_apply_teichmuller_eq
  · exact ⟨1, by
      rw [pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _)⟩
  · intro x
    change Ideal.Quotient.mk _
      (canonicalCohenMap p O (WittVector.teichmuller p x)) =
        residueModPSection p O x
    unfold canonicalCohenMap
    rw [RingHom.comp_apply, WittVector.map_teichmuller,
      WittVector.fontaineTheta_teichmuller]
    exact PreTilt.mk_untilt_eq_coeff_zero (residueToTilt p O x)

end
end LeanNTBench.PAdicHodge
