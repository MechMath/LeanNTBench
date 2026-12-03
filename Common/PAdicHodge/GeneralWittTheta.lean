import Common.PAdicHodge.FontainePeriodObjects
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-! Compatibility of actual Witt constants with Fontaine's theta map. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- The Teichmuller lift of a constant agrees with the independently given
coefficient map into the valuation ring. -/
theorem theta_wittConstants_teichmuller
    (h : WittVector p k →+* Integers C) (x : k) :
    theta C p (wittConstants C p k h (WittVector.teichmuller p x)) =
      h (WittVector.teichmuller p x) := by
  rw [wittConstants, WittVector.map_teichmuller, theta_teichmuller]
  apply Perfection.teichmuller_spec
  intro n
  let y := ((frobeniusEquiv k p).symm^[n]) x
  refine ⟨h (WittVector.teichmuller p y), ?_, ?_⟩
  · have hq : (WittVector.quotientPEquiv (p := p) (k := k)).symm y =
        Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)})
          (WittVector.teichmuller p y) := by
      apply (WittVector.quotientPEquiv (p := p) (k := k)).injective
      rw [RingEquiv.apply_symm_apply]
      change y = (WittVector.teichmuller p y).coeff 0
      exact (WittVector.teichmuller_coeff_zero p y).symm
    change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
        (h (WittVector.teichmuller p y)) =
      (Ideal.quotientMap (Ideal.span {(p : Integers C)}) h (by
        rw [Ideal.span_singleton_le_iff_mem]
        change h (p : WittVector p k) ∈ Ideal.span {(p : Integers C)}
        simpa only [map_natCast] using
          Ideal.mem_span_singleton_self (p : Integers C)))
        ((WittVector.quotientPEquiv (p := p) (k := k)).symm y)
    rw [hq]
    rfl
  · have hy : y ^ p ^ n = x := by
      simp [y]
    simp [← map_pow, hy]

/-- The Fontaine theta map restricts to the given coefficient map on all
Witt constants, not merely on Teichmuller representatives. -/
theorem theta_wittConstants
    (h : WittVector p k →+* Integers C) :
    (theta C p).comp (wittConstants C p k h) = h := by
  apply RingHom.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq
    (I := Ideal.span {(p : Integers C)})).mpr
  intro n
  let q : Integers C →+* Integers C ⧸ Ideal.span {(p : Integers C)} ^ n :=
    Ideal.Quotient.mk _
  have hp : IsNilpotent (p : Integers C ⧸ Ideal.span {(p : Integers C)} ^ n) := by
    refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have heq : q.comp ((theta C p).comp (wittConstants C p k h)) = q.comp h :=
    WittVector.eq_of_apply_teichmuller_eq _ _ hp (fun y => by
      exact congrArg q (theta_wittConstants_teichmuller C p k h y))
  rw [smul_eq_mul, Ideal.mul_top]
  rw [SModEq.idealQuotientMk]
  exact (show q ((theta C p).comp (wittConstants C p k h) x) = q (h x) from
    congrArg (fun f : WittVector p k →+* _ => f x) heq)

/-- The source's maximal unramified coefficient field `W(k)[1/p]`. -/
abbrev WittCoefficientField := Localization.Away (p : WittVector p k)

/-- Actual rational Witt constants in `A_inf[1/p]`. -/
def wittConstantsQ (h : WittVector p k →+* Integers C) :
    WittCoefficientField p k →+* AInfInvertP C p :=
  Localization.awayLift
    ((algebraMap (AInf C p) (AInfInvertP C p)).comp (wittConstants C p k h))
    (p : WittVector p k) (by
      simpa only [RingHom.comp_apply, map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (p : AInf C p))

/-- The ordinary inclusion of the same coefficient field into `C`. -/
def wittCoefficientToC (h : WittVector p k →+* Integers C) :
    WittCoefficientField p k →+* C :=
  Localization.awayLift
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).comp h)
    (p : WittVector p k) (by
      apply isUnit_iff_ne_zero.mpr
      simp only [map_natCast]
      intro hp
      exact (Fact.out : Valued.v (p : C) ≠ 0) (hp ▸ map_zero _))

/-- Rational Fontaine theta is compatible with the actual coefficient map. -/
theorem thetaQ_wittConstantsQ (h : WittVector p k →+* Integers C) :
    (thetaQ C p).comp (wittConstantsQ C p k h) = wittCoefficientToC C p k h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p k))
  ext x
  change thetaQ C p (wittConstantsQ C p k h (algebraMap _ _ x)) =
    wittCoefficientToC C p k h (algebraMap _ _ x)
  rw [wittConstantsQ, wittCoefficientToC,
    IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  change thetaQ C p (algebraMap _ _ (wittConstants C p k h x)) = (h x : C)
  unfold thetaQ
  rw [IsLocalization.Away.lift_eq]
  change ((theta C p (wittConstants C p k h x) : Integers C) : C) = (h x : C)
  rw [← RingHom.comp_apply, theta_wittConstants]

end
end LeanNTBench.PAdicHodge.ValuedFontaine
