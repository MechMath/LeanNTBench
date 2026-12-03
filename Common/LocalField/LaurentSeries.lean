import Mathlib

namespace LeanNTBench.LocalField
noncomputable section
open scoped WithZero
variable (κ : Type*) [Field κ]

instance laurentValuativeRel : ValuativeRel (LaurentSeries κ) :=
  ValuativeRel.ofValuation (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰)

instance laurentValuationCompatible :
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).Compatible :=
  Valuation.Compatible.ofValuation _

instance laurentValuativeTopology : IsValuativeTopology (LaurentSeries κ) := by
  apply IsValuativeTopology.of_zero
  intro s
  have h := (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).exists_setOf_restrict_le_iff 0 s
  simp only [sub_zero] at h
  exact (Valued.is_topological_valuation (R := LaurentSeries κ) s).trans h

/-- The actual Laurent valuation ring consists exactly of power series. -/
def powerSeriesEquivLaurentIntegers :
    PowerSeries κ ≃+* (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
  RingEquiv.ofBijective
    ((HahnSeries.ofPowerSeries ℤ κ).codRestrict _ (fun f =>
      (LaurentSeries.val_le_one_iff_eq_coe κ _).2 ⟨f, rfl⟩))
    ⟨fun x y h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), by
      intro x
      obtain ⟨f, hf⟩ := (LaurentSeries.val_le_one_iff_eq_coe κ x).1 x.2
      exact ⟨f, Subtype.ext hf⟩⟩

instance laurentIntegerDVR :
    IsDiscreteValuationRing (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (powerSeriesEquivLaurentIntegers κ)

instance laurentFiniteResidue [Finite κ] :
    Finite (IsLocalRing.ResidueField
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer) :=
  Finite.of_equiv κ
    ((IsLocalRing.ResidueField.mapEquiv (powerSeriesEquivLaurentIntegers κ)).symm.trans
      (PowerSeries.residueFieldOfPowerSeries (k := κ))).symm.toEquiv

instance laurentValuationNontrivial :
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).IsNontrivial := by
  obtain ⟨x, hx⟩ := LaurentSeries.valuation_surjective κ (WithZero.exp (-1))
  exact ⟨x, by simp [hx], by simp [hx]⟩

instance laurentRelNontrivial : ValuativeRel.IsNontrivial (LaurentSeries κ) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰)).2 inferInstance

noncomputable instance laurentValuationRankOne :
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).RankOne := by
  apply Nonempty.some
  apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
  exact MulArchimedean.comap
    (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰)) ).toMonoidHom
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

instance laurentIntegerComplete :
    CompleteSpace (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
  (Valued.isClosed_integer (LaurentSeries κ)).completeSpace_coe

instance laurentIntegerCompact [Finite κ] :
    CompactSpace (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
  (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField).2
    ⟨inferInstance, inferInstance, inferInstance⟩

instance laurentLocallyCompact [Finite κ] : LocallyCompactSpace (LaurentSeries κ) := by
  have hc : IsCompact (X := LaurentSeries κ)
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer :=
    by
      simpa only [Set.image_univ, Subtype.range_coe_subtype] using
        (isCompact_univ.image (continuous_subtype_val : Continuous
          (Subtype.val : (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer → LaurentSeries κ)))
  exact hc.locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_integer (LaurentSeries κ)).mem_nhds
      (show (0 : LaurentSeries κ) ∈ (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).integer
        from zero_mem _))

instance laurentLocalField [Finite κ] : IsNonarchimedeanLocalField (LaurentSeries κ) where
  toIsValuativeTopology := inferInstance
  toLocallyCompactSpace := inferInstance
  toIsNontrivial := inferInstance

end
end LeanNTBench.LocalField
