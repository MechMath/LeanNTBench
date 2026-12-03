import Common.LocalField.ArtinSchreierWittCharacter

/-! The actual Witt displacement is a group character, making its root
field abelian as required by the norm-residue symbol's domain. -/
namespace LeanNTBench.LocalField
noncomputable section
variable (p : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]
  (n : ℕ) (x : TruncatedWittVector p n K)
private abbrev L := artinSchreierWittRootField p K n x

private theorem truncatedWittMap_fixes_constants
    (σ : L p K n x ≃ₐ[K] L p K n x) (a : primeFieldTruncatedWitt p n) :
    truncatedWittMap σ.toRingEquiv.toRingHom
      (primeFieldTruncatedWittMap p n (L p K n x) a) =
      primeFieldTruncatedWittMap p n (L p K n x) a := by
  apply TruncatedWittVector.ext
  intro i
  simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
  exact RingHom.congr_fun (Subsingleton.elim
    (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) (L p K n x)))
    (ZMod.castHom (dvd_refl p) (L p K n x))) (a.coeff i)

/-- The Galois displacement adds under composition. -/
theorem artinSchreierWittCharacter_mul
    (σ τ : L p K n x ≃ₐ[K] L p K n x) :
    artinSchreierWittCharacter p K n x (σ * τ) =
      artinSchreierWittCharacter p K n x σ + artinSchreierWittCharacter p K n x τ := by
  apply primeFieldTruncatedWittMap_injective p n (L p K n x)
  rw [map_add, artinSchreierWittCharacter_spec,
    artinSchreierWittCharacter_spec, artinSchreierWittCharacter_spec]
  have hf := truncatedWittMap_fixes_constants p K n x σ
    (artinSchreierWittCharacter p K n x τ)
  rw [artinSchreierWittCharacter_spec] at hf
  have hc : artinSchreierWittConjugate p K n x (σ * τ) =
      truncatedWittMap σ.toRingEquiv.toRingHom (artinSchreierWittConjugate p K n x τ) := by
    apply TruncatedWittVector.ext
    intro i
    simp only [artinSchreierWittConjugate, truncatedWittMap_coeff]
    rfl
  unfold artinSchreierWittDisplacement at hf ⊢
  rw [map_sub] at hf
  rw [hc]
  change _ - _ = (truncatedWittMap σ.toRingEquiv.toRingHom
    (artinSchreierWittRootInField p K n x) - _) + _
  rw [← hf]
  abel

/-- The actual injective character into the additive constant Witt group. -/
def artinSchreierWittCharacterHom :
    (L p K n x ≃ₐ[K] L p K n x) →* Multiplicative (primeFieldTruncatedWitt p n) where
  toFun σ := Multiplicative.ofAdd (artinSchreierWittCharacter p K n x σ)
  map_one' := by
    change artinSchreierWittCharacter p K n x 1 = 0
    have h := artinSchreierWittCharacter_mul p K n x 1 1
    apply add_left_cancel (a := artinSchreierWittCharacter p K n x 1)
    simpa using h.symm
  map_mul' σ τ := congrArg Multiplicative.ofAdd (artinSchreierWittCharacter_mul p K n x σ τ)

/-- The actual ASW root extension is abelian. -/
instance artinSchreierWittRootField_isMulCommutative :
    IsMulCommutative (L p K n x ≃ₐ[K] L p K n x) := by
  refine ⟨⟨fun σ τ => ?_⟩⟩
  apply artinSchreierWittCharacter_injective p K n x
  rw [artinSchreierWittCharacter_mul, artinSchreierWittCharacter_mul, add_comm]

end
end LeanNTBench.LocalField
