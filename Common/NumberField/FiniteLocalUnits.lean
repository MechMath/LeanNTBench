import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Common.NumberField.ProfinitePower
import Common.NumberField.AdicResidueField

/-! Topology of local unit groups needed for finite idele exponentiation. -/

namespace LeanNTBench.NumberField

open _root_.NumberField
open _root_.IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K))

/-- The `v`-adic completion is totally disconnected: its norm is ultrametric. -/
noncomputable instance : TotallyDisconnectedSpace (v.adicCompletion K) := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  infer_instance

/-- The local integer ring inherits total disconnectedness from the completion. -/
noncomputable instance : TotallyDisconnectedSpace (v.adicCompletionIntegers K) :=
  inferInstance

/-- The actual group of units in the local valuation ring, viewed inside
the multiplicative group of the completed field. -/
noncomputable abbrev localIntegerUnits : Subgroup (v.adicCompletion K)ˣ :=
  (v.adicCompletionIntegers K).units

/-- Every local integer unit has valuation one. -/
theorem localIntegerUnits_valuation_one
    (u : localIntegerUnits K v) :
    Valued.v (u.1 : v.adicCompletion K) = 1 :=
  (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mp u.2

/-- The local unit group is totally disconnected as a subtype of the
ultrametric completion's unit group. -/
noncomputable instance : TotallyDisconnectedSpace (localIntegerUnits K v) := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  have h : TotallyDisconnectedSpace (v.adicCompletion K) := inferInstance
  have hu : TotallyDisconnectedSpace (v.adicCompletion K)ˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp ?_
  · infer_instance
  · exact isTotallyDisconnected_of_totallyDisconnectedSpace _

/-- The local integer ring is compact because its residue field is canonically
the finite quotient of the global integers by the prime ideal. -/
theorem compactLocalIntegers :
    CompactSpace (v.adicCompletionIntegers K) := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  haveI : Finite (_root_.NumberField.RingOfIntegers K ⧸ v.asIdeal) := inferInstance
  have hInteger : (v.adicCompletionIntegers K).toSubring =
      Valued.integer (v.adicCompletion K) := by
    ext x
    rfl
  haveI : Finite (Valued.ResidueField (v.adicCompletion K)) := by
    simpa only [Valued.ResidueField, hInteger] using
      (inferInstance : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
  letI : IsDiscreteValuationRing (v.adicCompletionIntegers K) := inferInstance
  have hcomplete : CompleteSpace (v.adicCompletionIntegers K) := by
    exact (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
  letI : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) :=
    inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K))
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField).mpr
    ⟨hcomplete, inferInstance, inferInstance⟩

/-- The local integer unit group is compact. -/
theorem compactLocalIntegerUnits :
    CompactSpace (localIntegerUnits K v) := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  letI : CompactSpace (v.adicCompletionIntegers K) :=
    compactLocalIntegers K v
  let X := v.adicCompletion K
  have hInteger : IsCompact (v.adicCompletionIntegers K : Set X) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have hSphere : IsCompact {x : X | Valued.v.restrict x = 1} := by
    apply hInteger.of_isClosed_subset
      (Valued.isClosed_sphere X 1)
    intro x hx
    change Valued.v x ≤ 1
    change Valued.v.restrict x = 1 at hx
    have hx' : Valued.v x = 1 := by
      simpa only [Valuation.restrict_eq_one_iff] using hx
    exact hx'.le
  let f : localIntegerUnits K v → X := fun u => u.1.1
  have hf : Topology.IsEmbedding f :=
    Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal)
  have hrange : Set.range f = {x : X | Valued.v.restrict x = 1} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      simpa only [Valuation.restrict_eq_one_iff] using
        (localIntegerUnits_valuation_one K v u)
    · intro hx
      have hx0 : x ≠ 0 := by
        intro hzero
        simp [hzero] at hx
      let u : Xˣ := Units.mk0 x hx0
      have hu : u ∈ localIntegerUnits K v :=
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr
          (by simpa only [Valuation.restrict_eq_one_iff] using hx)
      exact ⟨⟨u, hu⟩, rfl⟩
  have h : IsCompact (Set.univ : Set (localIntegerUnits K v)) := by
    apply hf.isCompact_iff.mpr
    simpa [Set.image_univ, hrange] using hSphere
  exact isCompact_univ_iff.mp h

/-- The actual local unit group is profinite. -/
noncomputable def localUnitProfinite : ProfiniteGrp := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  letI : CompactSpace (localIntegerUnits K v) :=
    compactLocalIntegerUnits K v
  exact ProfiniteGrp.of (localIntegerUnits K v)

/-- `Ẑ`-power of a genuine local integer unit, defined by the profinite
completion's universal property. -/
noncomputable def localUnitProfinitePower
    (u : localIntegerUnits K v) (x : ZHatGroup) :
    localIntegerUnits K v := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  letI : CompactSpace (localIntegerUnits K v) :=
    compactLocalIntegerUnits K v
  exact profinitePower (localUnitProfinite K v) u x

end LeanNTBench.NumberField
