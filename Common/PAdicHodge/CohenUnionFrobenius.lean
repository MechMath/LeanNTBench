import Common.PAdicHodge.CohenIntegerUnion
import Common.PAdicHodge.FiniteCohenLift

/-! Frobenius on the actual directed union of finite unramified Cohen rings. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- Transport the constructed finite Frobenius to its actual embedded ring. -/
def embeddedCohenFrobenius (L : FiniteUnramifiedField O) :
    cohenIntegerSubalgebra O L.val →+* cohenIntegerSubalgebra O L.val :=
  (cohenIntegerSubalgebraEquiv O L.val).toRingHom.comp
    ((finiteCohenFrobenius p E O L.val D L.2).comp
      (cohenIntegerSubalgebraEquiv O L.val).symm.toRingHom)

/-- Naturality holds even when the containment is specified on integer rings. -/
theorem embeddedCohenFrobenius_natural (L M : FiniteUnramifiedField O)
    (h : cohenIntegerSubalgebra O L.val ≤ cohenIntegerSubalgebra O M.val) :
    (Subalgebra.inclusion h).toRingHom.comp (embeddedCohenFrobenius p E O D L) =
      (embeddedCohenFrobenius p E O D M).comp (Subalgebra.inclusion h).toRingHom := by
  let eL := cohenIntegerSubalgebraEquiv O L.val
  let eM := cohenIntegerSubalgebraEquiv O M.val
  let j := eM.symm.toAlgHom.comp ((Subalgebra.inclusion h).comp eL.toAlgHom)
  have hn := finiteCohenFrobenius_natural p E O L.val D L.2 M.val M.2 j
  apply RingHom.ext
  intro x
  have hx := congrArg eM (RingHom.congr_fun hn (eL.symm x))
  simpa [j, eL, eM, embeddedCohenFrobenius] using hx

/-- The same embedded rings viewed over integers allow semilinear maps to
be glued without changing the base-ring algebra structure. -/
def cohenIntegerZAlgebra
    (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O)) :
    Subalgebra ℤ (CohenAlgebraicClosure O) :=
  (cohenIntegerSubalgebra O L).restrictScalars ℤ

def embeddedCohenFrobeniusToClosure (L : FiniteUnramifiedField O) :
    cohenIntegerZAlgebra O L.val →ₐ[ℤ] CohenAlgebraicClosure O :=
  { ((cohenIntegerSubalgebra O L.val).val.toRingHom.comp
      (embeddedCohenFrobenius p E O D L)) with
    commutes' := fun n => by
      simp only [eq_intCast]
      exact map_intCast ((cohenIntegerSubalgebra O L.val).val.toRingHom.comp
        (embeddedCohenFrobenius p E O D L)) n }

theorem embeddedCohenFrobeniusToClosure_compatible
    (L M : FiniteUnramifiedField O)
    (h : cohenIntegerZAlgebra O L.val ≤ cohenIntegerZAlgebra O M.val) :
    embeddedCohenFrobeniusToClosure p E O D L =
      (embeddedCohenFrobeniusToClosure p E O D M).comp (Subalgebra.inclusion h) := by
  apply AlgHom.ext
  intro x
  exact congrArg Subtype.val
    (RingHom.congr_fun (embeddedCohenFrobenius_natural p E O D L M h) x)

theorem cohenIntegerZAlgebra_directed :
    Directed (· ≤ ·) (fun L : FiniteUnramifiedField O => cohenIntegerZAlgebra O L.val) :=
  cohenIntegerSubalgebra_directed O

theorem cohenIntegerZAlgebra_maximal_le_iSup :
    cohenIntegerZAlgebra O (maximalUnramifiedField O) ≤
      ⨆ L : FiniteUnramifiedField O, cohenIntegerZAlgebra O L.val := by
  intro x hx
  obtain ⟨hxF, hxI⟩ := (mem_cohenIntegerSubalgebra_iff O _ x).mp hx
  obtain ⟨L, hL, hxL⟩ := exists_finiteUnramified_of_mem_maximal O hxF
  exact (le_iSup (fun L : FiniteUnramifiedField O => cohenIntegerZAlgebra O L.val)
    ⟨L, hL⟩) ((mem_cohenIntegerSubalgebra_iff O L x).mpr ⟨hxL, hxI⟩)

/-- The glued Frobenius, with codomain temporarily the algebraic closure. -/
def cohenUnionFrobeniusToClosure :
    cohenIntegerZAlgebra O (maximalUnramifiedField O) →ₐ[ℤ] CohenAlgebraicClosure O :=
  Subalgebra.iSupLift (fun L : FiniteUnramifiedField O => cohenIntegerZAlgebra O L.val)
    (cohenIntegerZAlgebra_directed O) (embeddedCohenFrobeniusToClosure p E O D)
    (embeddedCohenFrobeniusToClosure_compatible p E O D) _
    (cohenIntegerZAlgebra_maximal_le_iSup O)

/-- The glued map agrees with each finite Frobenius on its actual elements. -/
theorem cohenUnionFrobeniusToClosure_finite (L : FiniteUnramifiedField O)
    (x : cohenIntegerZAlgebra O L.val) :
    cohenUnionFrobeniusToClosure p E O D
      ⟨x, cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O L) x.2⟩ =
      embeddedCohenFrobeniusToClosure p E O D L x := by
  exact Subalgebra.iSupLift_mk
    (fun M : FiniteUnramifiedField O => cohenIntegerZAlgebra O M.val)
    (i := L) (dir := cohenIntegerZAlgebra_directed O)
    (f := embeddedCohenFrobeniusToClosure p E O D)
    (hf := embeddedCohenFrobeniusToClosure_compatible p E O D)
    (hT := cohenIntegerZAlgebra_maximal_le_iSup O) x _

/-- The glued map lands in the actual maximal unramified integer ring. -/
theorem cohenUnionFrobeniusToClosure_mem
    (x : cohenIntegerZAlgebra O (maximalUnramifiedField O)) :
    cohenUnionFrobeniusToClosure p E O D x ∈
      cohenIntegerZAlgebra O (maximalUnramifiedField O) := by
  obtain ⟨hxF, hxI⟩ := (mem_cohenIntegerSubalgebra_iff O _ (x : CohenAlgebraicClosure O)).mp x.2
  obtain ⟨L, hL, hxL⟩ := exists_finiteUnramified_of_mem_maximal O hxF
  let i : FiniteUnramifiedField O := ⟨L, hL⟩
  have hx : (x : CohenAlgebraicClosure O) ∈ cohenIntegerZAlgebra O i.val :=
    (mem_cohenIntegerSubalgebra_iff O L _).mpr ⟨hxL, hxI⟩
  rw [cohenUnionFrobeniusToClosure, Subalgebra.iSupLift_of_mem
    (fun L : FiniteUnramifiedField O => cohenIntegerZAlgebra O L.val) (i := i) x hx]
  exact cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O i)
    (embeddedCohenFrobenius p E O D i ⟨x, hx⟩).property

/-- Actual Frobenius on the uncompleted maximal unramified Cohen ring.
Its finite lifts and their compatibility have all been constructed. -/
def unramifiedCohenFrobenius : unramifiedCohenRing O →+* unramifiedCohenRing O :=
  let e := (cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)).toRingEquiv
  let f : cohenIntegerSubalgebra O (maximalUnramifiedField O) →+*
      cohenIntegerSubalgebra O (maximalUnramifiedField O) :=
    (cohenUnionFrobeniusToClosure p E O D).toRingHom.codRestrict
      (cohenIntegerSubalgebra O (maximalUnramifiedField O)).toSubring
      (cohenUnionFrobeniusToClosure_mem p E O D)
  e.symm.toRingHom.comp (f.comp e.toRingHom)

/-- The constructed union Frobenius extends the chosen base Frobenius. -/
theorem unramifiedCohenFrobenius_base (a : O) :
    unramifiedCohenFrobenius p E O D (algebraMap O (unramifiedCohenRing O) a) =
      algebraMap O (unramifiedCohenRing O) (D.frobeniusLift a) := by
  let L : FiniteUnramifiedField O := ⟨⊥, isFiniteUnramified_bot O⟩
  let e := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  apply e.injective
  apply Subtype.ext
  change ((e.toRingEquiv (e.toRingEquiv.symm _)) : CohenAlgebraicClosure O) = _
  rw [e.toRingEquiv.apply_symm_apply]
  change cohenUnionFrobeniusToClosure p E O D
    (e (algebraMap O (unramifiedCohenRing O) a)) = _
  rw [e.commutes]
  have h := cohenUnionFrobeniusToClosure_finite p E O D L
    (algebraMap O (cohenIntegerSubalgebra O L.val) a)
  change cohenUnionFrobeniusToClosure p E O D
      (algebraMap O (cohenIntegerSubalgebra O (maximalUnramifiedField O)) a) = _ at h
  rw [h]
  change ((cohenIntegerSubalgebraEquiv O L.val)
    (finiteCohenFrobenius p E O L.val D L.2
      ((cohenIntegerSubalgebraEquiv O L.val).symm
        (algebraMap O (cohenIntegerSubalgebra O L.val) a))) : CohenAlgebraicClosure O) = _
  rw [(cohenIntegerSubalgebraEquiv O L.val).symm.commutes,
    finiteCohenFrobenius_base, (cohenIntegerSubalgebraEquiv O L.val).commutes,
    e.commutes]
  rfl

/-- Frobenius on the actual period ring is induced on the p-adic completion. -/
def constructedPeriodFrobenius : cohenPeriodRing p O →+* cohenPeriodRing p O :=
  LeanNTBench.LocalField.primeAdicMap p (unramifiedCohenFrobenius p E O D)

end
end LeanNTBench.PAdicHodge
