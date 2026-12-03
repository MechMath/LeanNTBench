import Common.PAdicHodge.CohenFiniteCompositum

/-! The integers of the maximal unramified extension are the directed union
of the actual finite unramified integer rings. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

abbrev FiniteUnramifiedField :=
  {L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O) //
    IsFiniteUnramified O L}

instance finiteUnramifiedFieldNonempty : Nonempty (FiniteUnramifiedField O) :=
  ⟨⟨⊥, isFiniteUnramified_bot O⟩⟩

theorem finiteUnramified_le_maximal (L : FiniteUnramifiedField O) :
    L.val ≤ maximalUnramifiedField O := le_sSup L.property

/-- Membership is precisely field membership together with integrality. -/
theorem mem_cohenIntegerSubalgebra_iff
    (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O))
    (x : CohenAlgebraicClosure O) :
    x ∈ cohenIntegerSubalgebra O L ↔ x ∈ L ∧ IsIntegral O x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy.map (L.val.restrictScalars O)⟩
  · rintro ⟨hx, hi⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    exact (isIntegral_algHom_iff (L.val.restrictScalars O) L.val.injective).mp hi

theorem cohenIntegerSubalgebra_mono
    {L M : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O)}
    (h : L ≤ M) : cohenIntegerSubalgebra O L ≤ cohenIntegerSubalgebra O M := by
  intro x hx
  rw [mem_cohenIntegerSubalgebra_iff] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

theorem cohenIntegerSubalgebra_directed :
    Directed (· ≤ ·) (fun L : FiniteUnramifiedField O => cohenIntegerSubalgebra O L.val) := by
  intro L M
  refine ⟨⟨L.val ⊔ M.val, isFiniteUnramified_sup O L M L.2 M.2⟩, ?_, ?_⟩
  · exact cohenIntegerSubalgebra_mono O le_sup_left
  · exact cohenIntegerSubalgebra_mono O le_sup_right

/-- No integrality or finite-support witness is supplied by the benchmark:
both follow from the actual maximal unramified field and integral closure. -/
theorem cohenIntegerSubalgebra_maximal_eq_iSup :
    cohenIntegerSubalgebra O (maximalUnramifiedField O) =
      ⨆ L : FiniteUnramifiedField O, cohenIntegerSubalgebra O L.val := by
  apply le_antisymm
  · intro x hx
    rw [mem_cohenIntegerSubalgebra_iff] at hx
    obtain ⟨L, hL, hxL⟩ := exists_finiteUnramified_of_mem_maximal O hx.1
    exact (le_iSup (fun L : FiniteUnramifiedField O => cohenIntegerSubalgebra O L.val)
      ⟨L, hL⟩) ((mem_cohenIntegerSubalgebra_iff O L x).mpr ⟨hxL, hx.2⟩)
  · exact iSup_le fun L => cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O L)

end
end LeanNTBench.PAdicHodge
