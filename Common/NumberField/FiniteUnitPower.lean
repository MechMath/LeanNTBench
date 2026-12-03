import Common.NumberField.FiniteLocalUnits
import Common.NumberField.UnitParametrization
import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-! Profinite powers of totally positive units in the actual finite ideles. -/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace LeanNTBench.NumberField

open _root_.NumberField _root_.IsDedekindDomain
open scoped WithZero

variable (K : Type) [Field K] [NumberField K]
  (v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K))

/-- A global unit lies in the integer-unit group at every finite place. -/
def localUnitOfGlobal (u : TotallyPositiveUnits K) : localIntegerUnits K v := by
  let uLocal : (v.adicCompletionIntegers K)ˣ :=
    Units.map (algebraMap (_root_.NumberField.RingOfIntegers K)
      (v.adicCompletionIntegers K)) u.1
  let uField : (v.adicCompletion K)ˣ :=
    Units.map (Subring.subtype (v.adicCompletionIntegers K).toSubring) uLocal
  refine ⟨uField, ?_⟩
  exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr
    (by simpa only [uField] using
      (Valuation.Integers.valuation_unit
        (Valuation.valuationSubring.integers (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))
        uLocal))

/-- The finite part of the `Ẑ × ℝ` power of a totally positive unit. -/
def finiteUnitProfinitePower
    (u : TotallyPositiveUnits K) (x : ZHatGroup) :
    (_root_.IsDedekindDomain.FiniteAdeleRing
      (_root_.NumberField.RingOfIntegers K) K)ˣ := by
  classical
  let components : (v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)) →
      (v.adicCompletion K)ˣ :=
    fun v => (localUnitProfinitePower K v (localUnitOfGlobal K v u) x).1
  refine RestrictedProduct.mkUnit components ?_
  exact Filter.Eventually.of_forall fun v =>
    (localUnitProfinitePower K v (localUnitOfGlobal K v u) x).2

/-- The `Ẑ × ℝ`-power of a totally positive global unit: finite profinite
power and the prescribed archimedean real power. -/
def globalUnitExtendedPower
    (u : TotallyPositiveUnits K) (exponents : ZHatGroup × ℝ) :
    (_root_.NumberField.AdeleRing (_root_.NumberField.RingOfIntegers K) K)ˣ :=
  MulEquiv.prodUnits.symm
    (archimedeanUnitPowerIdele K u exponents.2,
      finiteUnitProfinitePower K u exponents.1)

/-- The actual idèle `α` in Neukirch VI.1 Ex6, built from the selected
positive-unit basis and an enumeration of the complex infinite places. -/
def parameterizedIdele {s t : ℕ} (B : PositiveUnitBasis K t)
    (C : Fin s ≃ {w : _root_.NumberField.InfinitePlace K //
      _root_.NumberField.InfinitePlace.IsComplex w})
    (p : (Fin t → ZHatGroup × ℝ) × (Fin s → ℝ)) :
    (_root_.NumberField.AdeleRing (_root_.NumberField.RingOfIntegers K) K)ˣ :=
  (Finset.univ.prod fun i : Fin t =>
    globalUnitExtendedPower K (PositiveUnitBasis.unit K B i) (p.1 i)) *
  (Finset.univ.prod fun j : Fin s =>
    complexPhaseFullIdele K (C j) (p.2 j))

end LeanNTBench.NumberField
