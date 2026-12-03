import Common.LocalField.ArtinSchreierWittRoots

/-! Galois displacement of a concrete Artin--Schreier--Witt root. -/

namespace LeanNTBench.LocalField

noncomputable section

variable (p : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]
  (n : ℕ) (x : TruncatedWittVector p n K)

private abbrev L := artinSchreierWittRootField p K n x

/-- The actual action of an automorphism of `K(ξ)` on the Witt root. -/
def artinSchreierWittConjugate (σ : L p K n x ≃ₐ[K] L p K n x) :
    TruncatedWittVector p n (L p K n x) :=
  truncatedWittMap σ.toRingEquiv.toRingHom
    (artinSchreierWittRootInField p K n x)

/-- The root displacement under an actual field automorphism. -/
def artinSchreierWittDisplacement (σ : L p K n x ≃ₐ[K] L p K n x) :
    TruncatedWittVector p n (L p K n x) :=
  artinSchreierWittConjugate p K n x σ -
    artinSchreierWittRootInField p K n x

/-- The Galois displacement is fixed by Witt Frobenius. -/
theorem artinSchreierWittDisplacement_ker
    (σ : L p K n x ≃ₐ[K] L p K n x) :
    truncatedArtinSchreierWitt p n (L p K n x)
      (artinSchreierWittDisplacement p K n x σ) = 0 := by
  rw [artinSchreierWittDisplacement, map_sub]
  rw [artinSchreierWittConjugate,
    ← truncatedWittMap_artinSchreierWitt,
    artinSchreierWittRootInField_eq]
  have hbase : truncatedWittMap σ.toRingEquiv.toRingHom
      (truncatedWittMap (algebraMap K (L p K n x)) x) =
      truncatedWittMap (algebraMap K (L p K n x)) x := by
    apply TruncatedWittVector.ext
    intro i
    simp [truncatedWittMap_coeff, σ.commutes]
  rw [hbase]
  change (truncatedWittMap (algebraMap K (L p K n x)) x) -
    (truncatedWittMap (algebraMap K (L p K n x)) x) = 0
  exact sub_self _

/-- The unique constant Witt vector describing Galois displacement. -/
def artinSchreierWittCharacter (σ : L p K n x ≃ₐ[K] L p K n x) :
    primeFieldTruncatedWitt p n :=
  Classical.choose ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (L p K n x))
      (artinSchreierWittDisplacement p K n x σ)).mpr
      (artinSchreierWittDisplacement_ker p K n x σ))

theorem artinSchreierWittCharacter_spec
    (σ : L p K n x ≃ₐ[K] L p K n x) :
    primeFieldTruncatedWittMap p n (L p K n x)
      (artinSchreierWittCharacter p K n x σ) =
      artinSchreierWittDisplacement p K n x σ := by
  exact Classical.choose_spec ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (L p K n x))
      (artinSchreierWittDisplacement p K n x σ)).mpr
      (artinSchreierWittDisplacement_ker p K n x σ))

/-- The displacement character detects automorphisms because the root
coordinates generate the field. -/
theorem artinSchreierWittCharacter_injective :
    Function.Injective (artinSchreierWittCharacter p K n x) := by
  intro σ τ h
  have hdisp : artinSchreierWittDisplacement p K n x σ =
      artinSchreierWittDisplacement p K n x τ := by
    rw [← artinSchreierWittCharacter_spec,
      ← artinSchreierWittCharacter_spec, h]
  have hroot : artinSchreierWittConjugate p K n x σ =
      artinSchreierWittConjugate p K n x τ := by
    calc
      artinSchreierWittConjugate p K n x σ =
          artinSchreierWittDisplacement p K n x σ +
            artinSchreierWittRootInField p K n x := by
              exact (sub_add_cancel _ _).symm
      _ = artinSchreierWittDisplacement p K n x τ +
            artinSchreierWittRootInField p K n x := by rw [hdisp]
      _ = artinSchreierWittConjugate p K n x τ := by
        exact sub_add_cancel _ _
  have hhom : σ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext K
    intro a ha
    obtain ⟨i, rfl⟩ := ha
    have hi := congrArg (TruncatedWittVector.coeff i) hroot
    simpa only [artinSchreierWittConjugate, truncatedWittMap_coeff] using hi
  apply AlgEquiv.ext
  intro b
  exact congrArg (fun f : L p K n x →ₐ[K] L p K n x => f b) hhom

/-- The chosen Artin--Schreier--Witt root field is stable under every
`K`-embedding of the algebraic closure. -/
theorem artinSchreierWittRootField_normal :
    Normal K (L p K n x) := by
  apply IntermediateField.normal_iff_forall_map_le.mpr
  intro σ
  apply IntermediateField.map_le_iff_le_comap.mpr
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y ⟨i, rfl⟩
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n x
  let φ := truncatedWittMap σ.toRingHom ξ
  have hroot : truncatedArtinSchreierWitt p n (AlgebraicClosure K) ξ =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x :=
    artinSchreierWittRootInAlgebraicClosure_eq p K n x
  have hbase : truncatedWittMap σ.toRingHom
      (truncatedWittMap (algebraMap K (AlgebraicClosure K)) x) =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x := by
    apply TruncatedWittVector.ext
    intro j
    simp [truncatedWittMap_coeff, σ.commutes]
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K)
      (φ - ξ) = 0 := by
    rw [map_sub, ← truncatedWittMap_artinSchreierWitt]
    rw [hroot, hbase]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n
      (AlgebraicClosure K))) (φ - ξ)).mpr hker
  have hξ : truncatedWittMap (L p K n x).subtype
      (artinSchreierWittRootInField p K n x) = ξ := by
    apply TruncatedWittVector.ext
    intro j
    rw [truncatedWittMap_coeff]
    rfl
  have hconst : truncatedWittMap (L p K n x).subtype
      (primeFieldTruncatedWittMap p n (L p K n x) c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    apply TruncatedWittVector.ext
    intro j
    rw [truncatedWittMap_coeff, primeFieldTruncatedWittMap,
      truncatedWittMap_coeff, primeFieldTruncatedWittMap,
      truncatedWittMap_coeff]
    have hfac : (L p K n x).subtype.comp
        (ZMod.castHom (dvd_refl p) (L p K n x)) =
        ZMod.castHom (dvd_refl p) (AlgebraicClosure K) :=
      RingHom.ext_zmod _ _
    exact congrArg (fun f : ZMod p →+* AlgebraicClosure K => f (c.coeff j)) hfac
  have hφ : φ = truncatedWittMap (L p K n x).subtype
      (primeFieldTruncatedWittMap p n (L p K n x) c +
        artinSchreierWittRootInField p K n x) := by
    calc
      φ = (φ - ξ) + ξ := (sub_add_cancel _ _).symm
      _ = primeFieldTruncatedWittMap p n (AlgebraicClosure K) c + ξ := by
        rw [hc]
      _ = truncatedWittMap (L p K n x).subtype
          (primeFieldTruncatedWittMap p n (L p K n x) c +
            artinSchreierWittRootInField p K n x) := by
          rw [map_add, hconst, hξ]
  have hi := congrArg (TruncatedWittVector.coeff i) hφ
  rw [truncatedWittMap_coeff] at hi
  change σ.toRingHom (ξ.coeff i) ∈ L p K n x
  rw [hi]
  exact Subtype.property _

/-- The coordinate field is separable: solve the same Witt equation in the
separable closure, then compare its solution with the chosen algebraic-closure
solution. Their difference is a prime-field Witt constant. -/
theorem artinSchreierWittRootField_isSeparable :
    Algebra.IsSeparable K (L p K n x) := by
  apply (IntermediateField.isSeparable_adjoin_iff_isSeparable
    K (AlgebraicClosure K)).mpr
  rintro y ⟨i, rfl⟩
  let E := SeparableClosure K
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n x
  obtain ⟨η, hη⟩ := truncatedArtinSchreierWitt_surjective p E n
    (truncatedWittMap (algebraMap K E) x)
  let η' := truncatedWittMap (separableClosure K (AlgebraicClosure K)).subtype η
  have hη' : truncatedArtinSchreierWitt p n (AlgebraicClosure K) η' =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x := by
    dsimp only [η']
    rw [← truncatedWittMap_artinSchreierWitt, hη]
    apply TruncatedWittVector.ext
    intro j
    simp [truncatedWittMap_coeff]
  have hξ : truncatedArtinSchreierWitt p n (AlgebraicClosure K) ξ =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x :=
    artinSchreierWittRootInAlgebraicClosure_eq p K n x
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K)
      (ξ - η') = 0 := by
    rw [map_sub, hξ, hη']
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n
      (AlgebraicClosure K))) (ξ - η')).mpr hker
  have hconst : truncatedWittMap
      (separableClosure K (AlgebraicClosure K)).subtype
        (primeFieldTruncatedWittMap p n E c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    apply TruncatedWittVector.ext
    intro j
    rw [truncatedWittMap_coeff, primeFieldTruncatedWittMap,
      truncatedWittMap_coeff, primeFieldTruncatedWittMap,
      truncatedWittMap_coeff]
    have hfac : (separableClosure K (AlgebraicClosure K)).subtype.comp
        (ZMod.castHom (dvd_refl p) E) =
        ZMod.castHom (dvd_refl p) (AlgebraicClosure K) :=
      RingHom.ext_zmod _ _
    exact congrArg (fun f : ZMod p →+* AlgebraicClosure K => f (c.coeff j)) hfac
  have hξ' : ξ = truncatedWittMap
      (separableClosure K (AlgebraicClosure K)).subtype
        (primeFieldTruncatedWittMap p n E c + η) := by
    calc
      ξ = (ξ - η') + η' := (sub_add_cancel _ _).symm
      _ = primeFieldTruncatedWittMap p n (AlgebraicClosure K) c + η' := by
        rw [hc]
      _ = truncatedWittMap
          (separableClosure K (AlgebraicClosure K)).subtype
            (primeFieldTruncatedWittMap p n E c + η) := by
          rw [map_add, hconst]
  have hi := congrArg (TruncatedWittVector.coeff i) hξ'
  rw [truncatedWittMap_coeff] at hi
  apply (mem_separableClosure_iff).mp
  change ξ.coeff i ∈ separableClosure K (AlgebraicClosure K)
  rw [hi]
  exact Subtype.property _

instance artinSchreierWittRootField_isGalois :
    IsGalois K (L p K n x) where
  to_isSeparable := artinSchreierWittRootField_isSeparable p K n x
  to_normal := artinSchreierWittRootField_normal p K n x


end

end LeanNTBench.LocalField
