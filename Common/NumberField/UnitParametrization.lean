import Mathlib
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Basic

/-! Totally positive units and their basis for Neukirch VI.1 Exercises 5-6. -/

namespace LeanNTBench.NumberField

open _root_.NumberField
open scoped _root_.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- A unit is totally positive when every real embedding of the number field
takes it to a positive real number. -/
def TotallyPositiveUnits : Subgroup (NumberField.RingOfIntegers K)ˣ where
  carrier := {u | ∀ φ : K →+* ℝ,
    0 < φ (algebraMap (NumberField.RingOfIntegers K) K
      (u : NumberField.RingOfIntegers K))}
  one_mem' := by
    intro φ
    simp
  mul_mem' := by
    intro a b ha hb φ
    simpa using mul_pos (ha φ) (hb φ)
  inv_mem' := by
    intro a ha φ
    simpa using inv_pos.mpr (ha φ)

/-- An actual `ℤ`-basis of the group of totally positive units: the image of
the standard basis of `ℤ^t` gives Neukirch's `ε₁,…,εₜ`. -/
structure PositiveUnitBasis (t : ℕ) where
  equiv : (Fin t → ℤ) ≃+ Additive (TotallyPositiveUnits K)

/-- The `i`-th totally positive unit associated with a chosen basis. -/
noncomputable def PositiveUnitBasis.unit {t : ℕ} (B : PositiveUnitBasis K t)
    (i : Fin t) : TotallyPositiveUnits K :=
  B.equiv (Pi.single i 1)

/-- A positive real number raised to a real exponent, as a unit. -/
noncomputable def positiveRealPower (z : ℝ) (hz : 0 < z) (r : ℝ) : ℝˣ :=
  have _ := hz
  Units.mk0 (Real.exp (r * Real.log z)) (Real.exp_ne_zero _)

theorem positiveRealPower_one (z : ℝ) (hz : 0 < z) :
    (positiveRealPower z hz 1 : ℝ) = z := by
  simp [positiveRealPower, Real.exp_log hz]

/-- A nonzero complex number raised to a real exponent using the principal
complex logarithm. Integer exponent one recovers the original number. -/
noncomputable def complexRealPower (z : ℂˣ) (r : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((r : ℂ) * Complex.log z)) (Complex.exp_ne_zero _)

theorem complexRealPower_one (z : ℂˣ) :
    (complexRealPower z 1 : ℂ) = z := by
  simp [complexRealPower, Complex.exp_log, Units.ne_zero]

/-- The real-parameter component of the extended power of a totally positive
unit at a specified archimedean place. -/
noncomputable def archimedeanUnitPower
    (u : TotallyPositiveUnits K) (r : ℝ)
    (v : _root_.NumberField.InfinitePlace K) : v.Completionˣ := by
  classical
  let uK : K := algebraMap (NumberField.RingOfIntegers K) K
    (u.1 : NumberField.RingOfIntegers K)
  by_cases hv : NumberField.InfinitePlace.IsReal v
  · let z : ℝ := NumberField.InfinitePlace.embedding_of_isReal hv uK
    have hz : 0 < z := u.2 _
    exact Units.map
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom
      (positiveRealPower z hz r)
  · let hc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv
    let z : ℂˣ := Units.map
      (v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)) u.1
    exact Units.map
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).symm.toRingHom
      (complexRealPower z r)

/-- The archimedean part of the `Ẑ × ℝ` power of a totally positive unit.
The `Ẑ` parameter controls finite places; this definition fixes the actual
real-parameter action at all infinite places. -/
noncomputable def archimedeanUnitPowerIdele
    (u : TotallyPositiveUnits K) (r : ℝ) :
    (_root_.NumberField.InfiniteAdeleRing K)ˣ :=
  (MulEquiv.piUnits).symm (fun v => archimedeanUnitPower K u r v)

/-- Unit-circle phase at a complex place, exactly `exp(2πiy)`. -/
noncomputable def complexPhase (y : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I))
    (Complex.exp_ne_zero _)

/-- Integer phase parameters give the identity, explaining the `ℤ^s` part
of the lattice in Neukirch VI.1 Exercise 6(ii). -/
theorem complexPhase_int (n : ℤ) : complexPhase (n : ℝ) = 1 := by
  apply Units.ext
  change Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) = 1
  convert Complex.exp_int_mul_two_pi_mul_I n using 1
  push_cast
  congr 1
  ring

/-- The idèle supported at one complex infinite place, with component
`exp(2πiy)` there and `1` at every other infinite place. -/
noncomputable def complexPhaseIdele
    (v : {v : _root_.NumberField.InfinitePlace K // NumberField.InfinitePlace.IsComplex v})
    (y : ℝ) : (_root_.NumberField.InfiniteAdeleRing K)ˣ := by
  classical
  exact (MulEquiv.piUnits).symm (fun w =>
    if h : w = v.1 then
      h ▸ Units.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2).symm.toRingHom
        (complexPhase y)
    else 1)

/-- The complex-place phase idèle has trivial finite component. -/
noncomputable def complexPhaseFullIdele
    (v : {v : _root_.NumberField.InfinitePlace K // NumberField.InfinitePlace.IsComplex v})
    (y : ℝ) :
    (_root_.NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ :=
  MulEquiv.prodUnits.symm (complexPhaseIdele K v y, 1)

end LeanNTBench.NumberField
