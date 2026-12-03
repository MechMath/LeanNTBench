import Common.PAdicHodge.CohenPeriodRing

/-! The canonical p-adic scalars in a complete Cohen ring are compatible
with its map to the actual period ring. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open LeanNTBench.LocalField
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- The canonical Z_p-algebra on the complete Cohen ring. -/
@[reducible] def cohenPadicAlgebra : Algebra ℤ_[p] O := by
  haveI := D.complete
  exact (padicScalarMap (R := O) p).toAlgebra

/-- The two canonical p-adic scalar maps agree in the period ring. -/
theorem cohenPadicScalar_period (a : ℤ_[p]) :
    letI := cohenPadicAlgebra p E O D
    algebraMap O (cohenPeriodRing p O) (algebraMap ℤ_[p] O a) =
      algebraMap ℤ_[p] (cohenPeriodRing p O) a := by
  letI := cohenPadicAlgebra p E O D
  haveI := D.complete
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  change Ideal.Quotient.mk _ (algebraMap O (unramifiedCohenRing O)
    (padicScalarMap (R := O) p a)) = _
  let j := algebraMap O (unramifiedCohenRing O)
  have hm : (primeIdeal (R := O) p ^ n).map j =
      primeIdeal (R := unramifiedCohenRing O) p ^ n := by
    simp [primeIdeal, Ideal.map_pow, Ideal.map_span]
  let q := Ideal.quotientMap (primeIdeal (R := unramifiedCohenRing O) p ^ n) j
    (Ideal.map_le_iff_le_comap.mp hm.le)
  have h := congrArg q (IsAdicComplete.mk_liftRingHom (primeIdeal (R := O) p)
    (fun n => (primePowerScalarMap p n).comp (PadicInt.toZModPow n))
    (padicScalar_compatible p) n a)
  have hs : q.comp (primePowerScalarMap (R := O) p n) =
      primePowerScalarMap (R := unramifiedCohenRing O) p n := Subsingleton.elim _ _
  change q (Ideal.Quotient.mk _ (padicScalarMap (R := O) p a)) = _ at h
  simp only [RingHom.comp_apply] at h
  rw [show q (primePowerScalarMap (R := O) p n (PadicInt.toZModPow n a)) =
      primePowerScalarMap (R := unramifiedCohenRing O) p n (PadicInt.toZModPow n a)
      from RingHom.congr_fun hs _] at h
  exact h.trans (eval_padicCompletionScalarMap p n a).symm

/-- The coefficient actions form the actual scalar tower used by tensor maps. -/
@[reducible] def cohenPeriodPadicTower :
    letI := cohenPadicAlgebra p E O D
    IsScalarTower ℤ_[p] O (cohenPeriodRing p O) := by
  letI := cohenPadicAlgebra p E O D
  exact IsScalarTower.of_algebraMap_eq (fun a => (cohenPadicScalar_period p E O D a).symm)

end
end LeanNTBench.PAdicHodge
