import Mathlib
import Common.NumberField.IdeleIdeal

/-!
The absolute norm of an idele is the product of the normalized local
absolute values: the weighted norm at infinite places and the prime ideal
norm to the negative finite-place order. This defines the object appearing
in Neukirch VI.2, Exercise 2, without assuming its extension identities.
-/

namespace LeanNTBench.NumberField

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  _root_.NumberField.InfinitePlace.Completion
open scoped nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The actual absolute norm of a number-field idele. -/
def ideleAbsNorm (a : IdeleGroup (_root_.NumberField.RingOfIntegers K) K) : ℝ :=
  ‖(a : _root_.NumberField.AdeleRing (_root_.NumberField.RingOfIntegers K) K).1‖ *
    ∏ᶠ v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K),
      (Ideal.absNorm v.asIdeal : ℝ) ^
        (-(ideleOrder (_root_.NumberField.RingOfIntegers K) K a v))

private theorem infiniteNorm_mul
    (x y : _root_.NumberField.InfiniteAdeleRing K) :
    ‖x * y‖ = ‖x‖ * ‖y‖ := by
  change (∏ v, ‖x v * y v‖ ^ v.mult) =
    (∏ v, ‖x v‖ ^ v.mult) * ∏ v, ‖y v‖ ^ v.mult
  calc
    (∏ v, ‖x v * y v‖ ^ v.mult) =
        ∏ v, (‖x v‖ ^ v.mult) * (‖y v‖ ^ v.mult) := by
          apply Finset.prod_congr rfl
          intro v hv
          letI : NormedField v.Completion :=
            _root_.NumberField.InfinitePlace.Completion.instNormedField v
          let E := _root_.NumberField.InfinitePlace.Completion.extensionEmbedding v
          have hn (z : v.Completion) : ‖E z‖ = ‖z‖ :=
            (_root_.NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
              (map_zero E) z
          have hm : ‖x v * y v‖ = ‖x v‖ * ‖y v‖ := by
            calc
              ‖x v * y v‖ = ‖E (x v * y v)‖ := (hn _).symm
              _ = ‖E (x v) * E (y v)‖ := by rw [map_mul]
              _ = ‖E (x v)‖ * ‖E (y v)‖ := norm_mul _ _
              _ = ‖x v‖ * ‖y v‖ := by rw [hn, hn]
          rw [hm, mul_pow]
    _ = _ := Finset.prod_mul_distrib

private theorem finite_ideleAbsNorm_support
    (a : IdeleGroup (_root_.NumberField.RingOfIntegers K) K) :
    HasFiniteMulSupport (fun v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^
        (-(ideleOrder (_root_.NumberField.RingOfIntegers K) K a v))) := by
  change {v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K) | _ ≠ 1}.Finite
  apply Filter.eventually_cofinite.mp
  filter_upwards [eventually_ideleOrder_zero
    (_root_.NumberField.RingOfIntegers K) K a] with v hv
  simp [hv]

/-- The absolute idele norm is a multiplicative map. -/
def ideleAbsNormHom :
    IdeleGroup (_root_.NumberField.RingOfIntegers K) K →* ℝ where
  toFun := ideleAbsNorm K
  map_one' := by
    have hInf : ‖(1 : _root_.NumberField.InfiniteAdeleRing K)‖ = 1 := by
      change (∏ v : _root_.NumberField.InfinitePlace K,
        ‖(1 : v.Completion)‖ ^ v.mult) = 1
      apply Finset.prod_eq_one
      intro v hv
      letI : NormedField v.Completion :=
        _root_.NumberField.InfinitePlace.Completion.instNormedField v
      let E := _root_.NumberField.InfinitePlace.Completion.extensionEmbedding v
      have hn : ‖E (1 : v.Completion)‖ = ‖(1 : v.Completion)‖ :=
        (_root_.NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
          (map_zero E) 1
      have hOne : ‖(1 : v.Completion)‖ = 1 := by
        rw [← hn, map_one, norm_one]
      rw [hOne, one_pow]
    change ‖(1 : _root_.NumberField.InfiniteAdeleRing K)‖ *
      (∏ᶠ v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K),
        (Ideal.absNorm v.asIdeal : ℝ) ^
          (-(ideleOrder (_root_.NumberField.RingOfIntegers K) K 1 v))) = 1
    simp [hInf]
  map_mul' a b := by
    simp only [ideleAbsNorm, ideleOrder_mul, neg_add]
    change ‖(a.val.1 * b.val.1)‖ * _ = _
    rw [infiniteNorm_mul]
    have hbase (v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)) :
        (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      have hp : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (lt_trans Nat.zero_lt_one
          (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm v))
      exact ne_of_gt hp
    have hsplit (v : HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)) :
        (Ideal.absNorm v.asIdeal : ℝ) ^
          (-ideleOrder (_root_.NumberField.RingOfIntegers K) K a v +
            -ideleOrder (_root_.NumberField.RingOfIntegers K) K b v) =
        (Ideal.absNorm v.asIdeal : ℝ) ^
            (-ideleOrder (_root_.NumberField.RingOfIntegers K) K a v) *
          (Ideal.absNorm v.asIdeal : ℝ) ^
            (-ideleOrder (_root_.NumberField.RingOfIntegers K) K b v) :=
      zpow_add₀ (hbase v) _ _
    simp_rw [hsplit]
    rw [finprod_mul_distrib (finite_ideleAbsNorm_support K a)
      (finite_ideleAbsNorm_support K b)]
    ring

end

end LeanNTBench.NumberField
