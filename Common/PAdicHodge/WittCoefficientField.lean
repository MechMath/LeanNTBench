import Common.PAdicHodge.GeneralWittTheta
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.NumberTheory.Padics.RingHoms

/-! The coefficient object W(k)[1/p] is an actual field when k is a perfect
field. This supplies the base scalar field for general de Rham period objects. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped nonZeroDivisors NNReal
variable (p : ℕ) [Fact p.Prime]
variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

instance wittCoefficientIsFractionRing :
    IsFractionRing (WittVector p k) (WittCoefficientField p k) := by
  apply IsLocalization.of_le (Submonoid.powers (p : WittVector p k))
    (nonZeroDivisors (WittVector p k))
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p k))
  · intro x hx
    obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x (nonZeroDivisors.ne_zero hx)
    rw [map_mul, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (p : WittVector p k)).pow n |>.mul
      (u.isUnit.map (algebraMap (WittVector p k) (WittCoefficientField p k)))

/-- The field structure comes from the actual localization, not a supplied axiom. -/
instance wittCoefficientField : Field (WittCoefficientField p k) :=
  IsFractionRing.toField (WittVector p k)

/-- Comparison with the fraction-field convention for K_0. -/
def wittCoefficientFractionEquiv :
    WittCoefficientField p k ≃+* FractionRing (WittVector p k) :=
  (IsLocalization.algEquiv (nonZeroDivisors (WittVector p k))
    (WittCoefficientField p k) (FractionRing (WittVector p k))).toRingEquiv

/-- The prime field of the perfect residue field. -/
def primeFieldToWittResidue : ZMod p →+* k :=
  ZMod.castHom (dvd_refl p) k

/-- The canonical integral p-adic constants in W(k)[1/p]. -/
def padicIntToWittCoefficient : ℤ_[p] →+* WittCoefficientField p k :=
  (algebraMap (WittVector p k) (WittCoefficientField p k)).comp
    ((WittVector.map (primeFieldToWittResidue p k)).comp
      (WittVector.equiv p).symm.toRingHom)

private theorem padicIntToWittCoefficient_isUnit
    (x : ℤ_[p]) (hx : x ≠ 0) :
    IsUnit (padicIntToWittCoefficient p k x) := by
  nth_rw 1 [PadicInt.unitCoeff_spec hx]
  rw [map_mul, map_pow, map_natCast]
  have hu : IsUnit (p : WittCoefficientField p k) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit
      (p : WittVector p k) : IsUnit ((algebraMap (WittVector p k)
        (WittCoefficientField p k)) p))
  exact ((PadicInt.unitCoeff hx).isUnit.map (padicIntToWittCoefficient p k)).mul
    (hu.pow _)

/-- The canonical p-adic coefficient field embedding into W(k)[1/p]. -/
def padicToWittCoefficient : ℚ_[p] →+* WittCoefficientField p k :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) fun x =>
    padicIntToWittCoefficient_isUnit p k x
      (mem_nonZeroDivisors_iff_ne_zero.mp x.property)

@[simp]
theorem padicToWittCoefficient_coe (x : ℤ_[p]) :
    padicToWittCoefficient p k x = padicIntToWittCoefficient p k x :=
  IsLocalization.lift_eq _ x

/-- The scalar structure used for general de Rham coefficients K₀. -/
instance : Algebra ℚ_[p] (WittCoefficientField p k) :=
  (padicToWittCoefficient p k).toAlgebra

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- Canonical integral p-adic constants in the general Fontaine period ring. -/
def padicIntToAInfInvertP : ℤ_[p] →+* AInfInvertP C p :=
  (algebraMap (AInf C p) (AInfInvertP C p)).comp
    ((WittVector.map (ZMod.castHom (dvd_refl p) (Tilt C p))).comp
      (WittVector.equiv p).symm.toRingHom)

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
private theorem padicIntToAInfInvertP_isUnit
    (x : ℤ_[p]) (hx : x ≠ 0) :
    IsUnit (padicIntToAInfInvertP p C x) := by
  nth_rw 1 [PadicInt.unitCoeff_spec hx]
  rw [map_mul, map_pow, map_natCast]
  have hu : IsUnit (p : AInfInvertP C p) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit
      (p : AInf C p) : IsUnit ((algebraMap (AInf C p) (AInfInvertP C p)) p))
  exact ((PadicInt.unitCoeff hx).isUnit.map (padicIntToAInfInvertP p C)).mul
    (hu.pow _)

/-- Canonical rational p-adic constants in the general Fontaine period ring. -/
def padicToAInfInvertP : ℚ_[p] →+* AInfInvertP C p :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) fun x =>
    padicIntToAInfInvertP_isUnit p C x
      (mem_nonZeroDivisors_iff_ne_zero.mp x.property)

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
@[simp]
theorem padicToAInfInvertP_coe (x : ℤ_[p]) :
    padicToAInfInvertP p C x = padicIntToAInfInvertP p C x :=
  IsLocalization.lift_eq _ x

instance : Algebra ℚ_[p] (AInfInvertP C p) :=
  (padicToAInfInvertP p C).toAlgebra

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- The coefficient map carries the canonical prime-field constants to the
canonical constants of the tilt. -/
private theorem constantsToTilt_primeField
    (h : WittVector p k →+* Integers C) :
    (constantsToTilt C p k h).comp (primeFieldToWittResidue p k) =
      ZMod.castHom (dvd_refl p) (Tilt C p) := by
  exact Subsingleton.elim _ _

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
private theorem wittConstants_primeField
    (h : WittVector p k →+* Integers C) :
    (wittConstants C p k h).comp
      (WittVector.map (primeFieldToWittResidue p k)) =
      WittVector.map (ZMod.castHom (dvd_refl p) (Tilt C p)) := by
  apply RingHom.ext
  intro x
  ext n
  simp only [RingHom.comp_apply, WittVector.map_coeff]
  exact congrArg (fun f : ZMod p →+* Tilt C p => f (x.coeff n))
    (constantsToTilt_primeField p k C h)

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- Rational Witt constants preserve the canonical integral p-adic scalars. -/
theorem wittConstantsQ_padicInt
    (h : WittVector p k →+* Integers C) (x : ℤ_[p]) :
    wittConstantsQ C p k h (padicIntToWittCoefficient p k x) =
      padicIntToAInfInvertP p C x := by
  simp only [padicIntToWittCoefficient, padicIntToAInfInvertP,
    RingHom.comp_apply, wittConstantsQ, IsLocalization.Away.lift_eq]
  exact congrArg (algebraMap (AInf C p) (AInfInvertP C p))
    (congrArg (fun f : WittVector p (ZMod p) →+* AInf C p =>
      f ((WittVector.equiv p).symm x)) (wittConstants_primeField p k C h))

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- The actual coefficient embedding is linear for canonical p-adic scalars. -/
theorem wittConstantsQ_padic
    (h : WittVector p k →+* Integers C) :
    (wittConstantsQ C p k h).comp (padicToWittCoefficient p k) =
      padicToAInfInvertP p C := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
  ext x
  change wittConstantsQ C p k h (padicToWittCoefficient p k (x : ℚ_[p])) =
    padicToAInfInvertP p C (x : ℚ_[p])
  rw [padicToWittCoefficient_coe, padicToAInfInvertP_coe]
  exact wittConstantsQ_padicInt p k C h x

/-- The actual Witt coefficient map supplies the coefficient algebra on the
general Fontaine period ring. -/
@[reducible] def wittCoefficientAInfAlgebra
    (h : WittVector p k →+* Integers C) :
    Algebra (WittCoefficientField p k) (AInfInvertP C p) :=
  (wittConstantsQ C p k h).toAlgebra

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- Canonical p-adic constants and actual Witt coefficients act compatibly. -/
theorem wittCoefficientAInfTower
    (h : WittVector p k →+* Integers C) :
    letI := wittCoefficientAInfAlgebra p k C h
    IsScalarTower ℚ_[p] (WittCoefficientField p k) (AInfInvertP C p) := by
  letI := wittCoefficientAInfAlgebra p k C h
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (RingHom.congr_fun (wittConstantsQ_padic p k C h) x).symm

/-- The same canonical p-adic scalars in the ambient field, via the actual
Witt coefficient embedding. -/
def padicToCoefficientAmbient
    (h : WittVector p k →+* Integers C) : ℚ_[p] →+* C :=
  (wittCoefficientToC C p k h).comp (padicToWittCoefficient p k)

/-- Scalar action on the ambient field supplied by its Witt coefficients. -/
@[reducible] def coefficientAmbientPadicAlgebra
    (h : WittVector p k →+* Integers C) : Algebra ℚ_[p] C :=
  (padicToCoefficientAmbient p k C h).toAlgebra

omit [CompleteSpace C] [Fact (Valued.v (p : C) < 1)] in
/-- The actual coefficient field inclusion forms a p-adic scalar tower. -/
theorem wittCoefficientAmbientTower
    (h : WittVector p k →+* Integers C) :
    letI := (wittCoefficientToC C p k h).toAlgebra
    letI := coefficientAmbientPadicAlgebra p k C h
    IsScalarTower ℚ_[p] (WittCoefficientField p k) C := by
  letI := (wittCoefficientToC C p k h).toAlgebra
  letI := coefficientAmbientPadicAlgebra p k C h
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

omit [CompleteSpace C] [Fact (Valued.v (p : C) < 1)] in
/-- The rationalized coefficient map is an embedding into the actual field C. -/
theorem wittCoefficientToC_injective (h : WittVector p k →+* Integers C) :
    Function.Injective (wittCoefficientToC C p k h) :=
  (wittCoefficientToC C p k h).injective

/-- The coefficient field embeds in the rational Witt period ring. -/
theorem wittConstantsQ_injective (h : WittVector p k →+* Integers C) :
    Function.Injective (wittConstantsQ C p k h) := by
  intro x y hxy
  apply wittCoefficientToC_injective p k C h
  have htheta := thetaQ_wittConstantsQ C p k h
  have hx := congrArg (fun f : WittCoefficientField p k →+* C => f x) htheta
  have hy := congrArg (fun f : WittCoefficientField p k →+* C => f y) htheta
  exact hx.symm.trans ((congrArg (thetaQ C p) hxy).trans hy)

end
end LeanNTBench.PAdicHodge.ValuedFontaine
