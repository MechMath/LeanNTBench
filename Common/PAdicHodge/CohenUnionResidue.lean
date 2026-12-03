import Common.PAdicHodge.CohenUnionFrobenius

/-! The constructed union Frobenius has the actual p-power residue action. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- Canonical inclusion of a finite integer ring into the maximal one. -/
def finiteToUnramifiedCohen (L : FiniteUnramifiedField O) :
    integralClosure O L.val →ₐ[O] unramifiedCohenRing O :=
  (cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)).symm.toAlgHom.comp
    ((Subalgebra.inclusion (cohenIntegerSubalgebra_mono O
      (finiteUnramified_le_maximal O L))).comp
      (cohenIntegerSubalgebraEquiv O L.val).toAlgHom)

theorem unramifiedCohenFrobenius_finite (L : FiniteUnramifiedField O)
    (x : integralClosure O L.val) :
    unramifiedCohenFrobenius p E O D (finiteToUnramifiedCohen O L x) =
      finiteToUnramifiedCohen O L (finiteCohenFrobenius p E O L.val D L.2 x) := by
  let e := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  apply e.injective
  apply Subtype.ext
  change ((e.toRingEquiv (e.toRingEquiv.symm _)) : CohenAlgebraicClosure O) = _
  rw [e.toRingEquiv.apply_symm_apply]
  have h := cohenUnionFrobeniusToClosure_finite p E O D L
    ((cohenIntegerSubalgebraEquiv O L.val) x)
  change cohenUnionFrobeniusToClosure p E O D _ =
    ((cohenIntegerSubalgebraEquiv O L.val)
      (finiteCohenFrobenius p E O L.val D L.2
        ((cohenIntegerSubalgebraEquiv O L.val).symm
          ((cohenIntegerSubalgebraEquiv O L.val) x))) : CohenAlgebraicClosure O) at h
  rw [(cohenIntegerSubalgebraEquiv O L.val).symm_apply_apply] at h
  change cohenUnionFrobeniusToClosure p E O D
      (e (e.symm ((Subalgebra.inclusion
        (cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O L)))
        ((cohenIntegerSubalgebraEquiv O L.val) x)))) =
    ((e (e.symm ((Subalgebra.inclusion
      (cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O L)))
      ((cohenIntegerSubalgebraEquiv O L.val)
        (finiteCohenFrobenius p E O L.val D L.2 x))))) : CohenAlgebraicClosure O)
  simp only [e.apply_symm_apply]
  exact h


/-- Every integer has an actual integral representative at a finite level. -/
theorem exists_finiteToUnramifiedCohen (x : unramifiedCohenRing O) :
    ∃ (L : FiniteUnramifiedField O) (y : integralClosure O L.val),
      finiteToUnramifiedCohen O L y = x := by
  let e := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  obtain ⟨hxF, hxI⟩ := (mem_cohenIntegerSubalgebra_iff O _ (e x)).mp (e x).2
  obtain ⟨L, hL, hxL⟩ := exists_finiteUnramified_of_mem_maximal O hxF
  let z : cohenIntegerSubalgebra O L :=
    ⟨e x, (mem_cohenIntegerSubalgebra_iff O L _).mpr ⟨hxL, hxI⟩⟩
  refine ⟨⟨L, hL⟩, (cohenIntegerSubalgebraEquiv O L).symm z, ?_⟩
  apply e.injective
  apply Subtype.ext
  simp [finiteToUnramifiedCohen, e, z]

/-- Reduction modulo p of the glued Frobenius is p-th power. -/
theorem unramifiedCohenFrobenius_residue (x : unramifiedCohenRing O) :
    Ideal.Quotient.mk (Ideal.span {(p : unramifiedCohenRing O)})
      (unramifiedCohenFrobenius p E O D x) =
    (Ideal.Quotient.mk (Ideal.span {(p : unramifiedCohenRing O)}) x) ^ p := by
  obtain ⟨L, y, rfl⟩ := exists_finiteToUnramifiedCohen O x
  rw [unramifiedCohenFrobenius_finite]
  let j := finiteToUnramifiedCohen O L
  have hm : (Ideal.span {(p : integralClosure O L.val)}).map j.toRingHom =
      Ideal.span {(p : unramifiedCohenRing O)} := by simp [Ideal.map_span]
  let q := Ideal.quotientMap (Ideal.span {(p : unramifiedCohenRing O)}) j.toRingHom
    (Ideal.map_le_iff_le_comap.mp hm.le)
  have h := congrArg q (finiteCohenFrobenius_residue p E O L.val D L.2 y)
  simpa only [map_pow] using h

end
end LeanNTBench.PAdicHodge
