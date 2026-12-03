import Mathlib
import Common.NumberField.IdeleIdeal
import Mathlib.NumberTheory.RamificationInertia.Inertia

/-!
Relative norm of nonzero fractional ideals of number fields. At each prime
`w` of `L`, the prime below it occurs with its actual inertia degree. This
module provides the object needed to state Neukirch VI.2, Exercise 3.
-/

namespace LeanNTBench.NumberField

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- The norm of a nonzero fractional ideal, defined prime by prime. -/
def relativeIdealNorm
    (I : (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L)ˣ) :
    (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers K)) K)ˣ :=
  ∏ᶠ w : HeightOneSpectrum (_root_.NumberField.RingOfIntegers L),
    (Units.mk0 ((w.under (_root_.NumberField.RingOfIntegers K)).asIdeal :
        FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers K)) K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        (w.under (_root_.NumberField.RingOfIntegers K)).ne_bot)) ^
      (((w.under (_root_.NumberField.RingOfIntegers K)).asIdeal.inertiaDeg w.asIdeal : ℤ) *
        FractionalIdeal.count L w
          (I : FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L))

private theorem finite_relativeIdealNorm_support
    (I : (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L)ˣ) :
    Function.HasFiniteMulSupport (fun w : HeightOneSpectrum
        (_root_.NumberField.RingOfIntegers L) =>
      (Units.mk0 ((w.under (_root_.NumberField.RingOfIntegers K)).asIdeal :
          FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers K)) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr
          (w.under (_root_.NumberField.RingOfIntegers K)).ne_bot)) ^
        (((w.under (_root_.NumberField.RingOfIntegers K)).asIdeal.inertiaDeg w.asIdeal : ℤ) *
          FractionalIdeal.count L w
            (I : FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L))) := by
  change {w : HeightOneSpectrum (_root_.NumberField.RingOfIntegers L) | _ ≠ 1}.Finite
  apply Filter.eventually_cofinite.mp
  filter_upwards [FractionalIdeal.finite_factors
    (I : FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L)]
    with w hw
  simp [hw]

/-- The relative norm of nonzero fractional ideals is multiplicative. -/
def relativeIdealNormHom :
    (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L)ˣ →*
      (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers K)) K)ˣ where
  toFun := relativeIdealNorm K L
  map_one' := by simp [relativeIdealNorm, FractionalIdeal.count_one]
  map_mul' I J := by
    have hcount (w : HeightOneSpectrum (_root_.NumberField.RingOfIntegers L)) :
        FractionalIdeal.count L w ((I * J :
          (FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L)ˣ) :
          FractionalIdeal (nonZeroDivisors (_root_.NumberField.RingOfIntegers L)) L) =
        FractionalIdeal.count L w (I : _) + FractionalIdeal.count L w (J : _) := by
      exact FractionalIdeal.count_mul L w (Units.ne_zero I) (Units.ne_zero J)
    simp only [relativeIdealNorm, hcount, mul_add, zpow_add]
    exact finprod_mul_distrib (finite_relativeIdealNorm_support K L I)
      (finite_relativeIdealNorm_support K L J)

end

end LeanNTBench.NumberField
