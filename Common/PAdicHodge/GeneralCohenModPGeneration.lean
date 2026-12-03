import Common.PAdicHodge.GeneralCohenConstants
import Common.PAdicHodge.NilpotentPrincipalGeneration
import Common.LocalField.AdicFiniteGeneration
import Mathlib.RingTheory.WittVector.Complete

/-! The ramification-degree powers of a uniformizer generate `O/p` over
the actual perfect residue field via the canonical Cohen section. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [CharP (IsLocalRing.ResidueField O) p]
variable [PerfectRing (IsLocalRing.ResidueField O) p]

/-- The actual ramification degree gives a finite spanning list modulo `p`. -/
theorem exists_modP_powerSpan_eq_top :
    ∃ (π : O) (e : ℕ),
      powerSpan (IsLocalRing.ResidueField O) (O ⧸ Ideal.span {(p : O)})
        ((Ideal.Quotient.mk (Ideal.span {(p : O)})) π) e = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  have hp : (Ideal.span {(p : O)} : Ideal O) ≠ ⊥ := by
    intro h
    have hm' : (p : O) ∈ Ideal.span {(p : O)} := Ideal.mem_span_singleton_self _
    rw [h] at hm'
    have hz : (p : O) = 0 := by simpa using hm'
    exact (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)) (Nat.cast_eq_zero.mp hz)
  obtain ⟨e, he⟩ := exists_maximalIdeal_pow_eq_of_principal O
    (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal O))
    (Ideal.span {(p : O)}) hp
  let R := O ⧸ Ideal.span {(p : O)}
  let q := modPToResidue p O
  let πbar : R := Ideal.Quotient.mk _ π
  have hker : RingHom.ker q = Ideal.span {πbar} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∈ Ideal.span {π} := by
        rw [← hm]
        exact (IsLocalRing.residue_eq_zero_iff a).mp hx
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      rw [hb]
      change Ideal.Quotient.mk _ (π * b) ∈ Ideal.span {πbar}
      rw [map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      change IsLocalRing.residue O π = 0
      exact (IsLocalRing.residue_eq_zero_iff π).mpr
        (hm.symm ▸ Ideal.mem_span_singleton_self π)
  have hpow : πbar ^ e = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [he, hm]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) e
  exact ⟨π, e, powerSpan_eq_top _ _ q (by
    apply RingHom.ext
    intro x
    exact residueModPSection_rightInverse p O x) πbar hker e hpow⟩

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- A complete mixed-characteristic DVR is finite over its canonical Cohen
coefficient ring. -/
theorem finite_over_canonicalCohenMap :
    letI : Algebra (WittVector p (IsLocalRing.ResidueField O)) O :=
      (canonicalCohenMap p O).toAlgebra
    Module.Finite (WittVector p (IsLocalRing.ResidueField O)) O := by
  classical
  let k := IsLocalRing.ResidueField O
  let W := WittVector p k
  let R := O ⧸ Ideal.span {(p : O)}
  letI : Algebra W O := (canonicalCohenMap p O).toAlgebra
  letI : Algebra k R := modPResidueAlgebra p O
  let I : Ideal W := Ideal.span {(p : W)}
  obtain ⟨π, e, hspan⟩ := exists_modP_powerSpan_eq_top p O
  let v : Fin e → R := fun i => (Ideal.Quotient.mk _ π) ^ (i : ℕ)
  have hset : {x : R | ∃ i : ℕ, i < e ∧ x =
      (Ideal.Quotient.mk (Ideal.span {(p : O)}) π) ^ i} = Set.range v := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
  have hv : Submodule.span k (Set.range v) = ⊤ := by
    change Submodule.span k (Set.range v) = ⊤
    change Submodule.span k {x : R | ∃ i : ℕ, i < e ∧ x =
      (Ideal.Quotient.mk (Ideal.span {(p : O)}) π) ^ i} = ⊤ at hspan
    rw [hset] at hspan
    exact hspan
  have hsurj : Function.Surjective (Fintype.linearCombination k v) :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination k v).mp hv
  let f : (Fin e → W) →ₗ[W] O :=
    Fintype.linearCombination W (fun i => π ^ (i : ℕ))
  have hmod : Function.Surjective ((Submodule.mkQ (I • ⊤)).comp f) := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • ⊤) y
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk _ x)
    let a : Fin e → W := fun i => Classical.choose
      (WittVector.constantCoeff_surjective p (c i))
    have ha (i : Fin e) : WittVector.constantCoeff (a i) = c i :=
      Classical.choose_spec (WittVector.constantCoeff_surjective p (c i))
    have hmap : (Ideal.Quotient.mk (Ideal.span {(p : O)})) (f a) =
        Fintype.linearCombination k v c := by
      simp only [f, Fintype.linearCombination_apply, map_sum]
      congr 1
      ext i
      simp only [Algebra.smul_def, map_mul, map_pow, v]
      have hco := congrArg (fun g : W →+* R => g (a i))
        (canonicalCohenMap_modP p O)
      change (Ideal.Quotient.mk (Ideal.span {(p : O)}))
        (canonicalCohenMap p O (a i)) =
        residueModPSection p O (WittVector.constantCoeff (a i)) at hco
      rw [ha i] at hco
      simpa only [RingHom.toAlgebra, Algebra.smul_def] using congrArg
        (fun z : R => z * (Ideal.Quotient.mk (Ideal.span {(p : O)}) π) ^ (i : ℕ)) hco
    have hmem : f a - x ∈ I • (⊤ : Submodule W O) := by
      rw [Ideal.smul_top_eq_map]
      change f a - x ∈ (I.map (algebraMap W O)).restrictScalars W
      have hI : I.map (algebraMap W O) = Ideal.span {(p : O)} := by
        simp only [I, Ideal.map_span, Set.image_singleton]
        exact congrArg (fun z : O => Ideal.span {z})
          (map_natCast (algebraMap W O) p)
      rw [hI]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, hmap, hc, sub_self])
    refine ⟨a, ?_⟩
    apply sub_eq_zero.mp
    change (Submodule.mkQ (I • ⊤)) (f a) -
      (Submodule.mkQ (I • ⊤)) x = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero (I • ⊤)).mpr hmem
  have hI : I.map (algebraMap W O) = Ideal.span {(p : O)} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z : O => Ideal.span {z})
      (map_natCast (algebraMap W O) p)
  letI : IsPrecomplete I W := (inferInstance : IsAdicComplete I W).toIsPrecomplete
  letI : IsHausdorff I O := IsHausdorff.map_algebraMap_iff.mp (hI.symm ▸
    (inferInstance : IsHausdorff (Ideal.span {(p : O)}) O))
  exact LeanNTBench.LocalField.finite_of_mod_ideal_surjective I f hmod

end
end LeanNTBench.PAdicHodge
