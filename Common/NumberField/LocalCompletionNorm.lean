import Common.NumberField.AdicCompletionBaseChange
import Common.NumberField.LocalCompletionRescaledNorm
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Integral

namespace LeanNTBench.NumberField

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.NumberField

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

private instance localAlgebra : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
  (adicCompletionComap (K := K) (L := L) v w).toAlgebra

private instance localContinuousSMul :
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  exact continuousSMul_of_algebraMap _ _ UniformSpace.Completion.continuous_map

private instance localScalarTower :
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  exact (adicCompletionComap_algebraMap (K := K) (L := L) v w x).symm

private instance localFinite : Module.Finite (v.adicCompletion K) (w.adicCompletion L) := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  letI : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
    localContinuousSMul K L v w
  letI : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    localScalarTower K L v w
  infer_instance

private instance localIntegersAlgebra :
    Algebra (v.adicCompletionIntegers K) (w.adicCompletion L) :=
  ((adicCompletionComap (K := K) (L := L) v w).comp
    (ValuationSubring.subtype (v.adicCompletionIntegers K) :
      (v.adicCompletionIntegers K) →+* (v.adicCompletion K))).toAlgebra

private instance localIntegersTower :
    IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K)
      (w.adicCompletion L) := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  letI : Algebra (v.adicCompletionIntegers K) (w.adicCompletion L) :=
    localIntegersAlgebra K L v w
  apply IsScalarTower.of_algebraMap_eq'
  ext z
  rfl

/-- The local field norm from `L_w` to `K_v`. -/
def localCompletionNorm : (w.adicCompletion L)ˣ →* (v.adicCompletion K)ˣ :=
  Units.map (Algebra.norm (v.adicCompletion K))

/-- Integral input has integral local field norm. -/
theorem localCompletionNorm_mem_integers_of_integral (x : (w.adicCompletion L)ˣ)
    (hx : IsIntegral (v.adicCompletionIntegers K) (x : w.adicCompletion L)) :
    ((localCompletionNorm K L v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  letI : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
    localContinuousSMul K L v w
  letI : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    localScalarTower K L v w
  letI : IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K)
      (w.adicCompletion L) := localIntegersTower K L v w
  have hnorm : IsIntegral (v.adicCompletionIntegers K)
      (Algebra.norm (v.adicCompletion K) (x : w.adicCompletion L)) :=
    Algebra.isIntegral_norm (v.adicCompletion K) hx
  exact (Valuation.Integers.isIntegral_iff_v_le_one
    (adicCompletionIntegers.integers (R := 𝓞 K) (K := K) (v := v))).mp hnorm

/-- The local norm preserves integer units. -/
theorem localCompletionNorm_mem_integer_units (x : (w.adicCompletion L)ˣ)
    (hx : x ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units) :
    localCompletionNorm K L v w x ∈
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion L) := localAlgebra K L v w
  letI : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
    localContinuousSMul K L v w
  letI : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    localScalarTower K L v w
  rw [Submonoid.mem_units_iff] at hx ⊢
  constructor
  · exact localCompletionNorm_mem_integers_of_integral K L v w x
      (adicCompletionIntegers_isIntegral K L v w x hx.1)
  · have hi : IsIntegral (v.adicCompletionIntegers K)
        ((x⁻¹ : (w.adicCompletion L)ˣ) : w.adicCompletion L) :=
      by
        have h := adicCompletionIntegers_isIntegral K L v w
          ((x : w.adicCompletion L)⁻¹)
          (by simpa only [Units.val_inv_eq_inv_val] using hx.2)
        simpa only [Units.val_inv_eq_inv_val] using h
    exact localCompletionNorm_mem_integers_of_integral K L v w x⁻¹ hi

end

end LeanNTBench.NumberField
