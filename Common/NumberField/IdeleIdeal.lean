import Common.NumberField.Idele
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
The fractional ideal associated to an idele, obtained from its finite-place
orders. This is statement vocabulary for Neukirch VI.2; it does not assert
compatibility with any extension or norm map.
-/

namespace LeanNTBench.NumberField

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors

noncomputable section

set_option maxHeartbeats 1000000

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The normalized additive order of an element in a local completion. -/
def completionOrder (v : HeightOneSpectrum R) (x : v.adicCompletion K) : ℤ :=
  - WithZero.log (Valued.v x)

/-- The finite-place order of an idele. -/
def ideleOrder (a : IdeleGroup R K) (v : HeightOneSpectrum R) : ℤ :=
  completionOrder R K v ((a : NumberField.AdeleRing R K).2 v)

private theorem idele_component_ne_zero (a : IdeleGroup R K)
    (v : HeightOneSpectrum R) :
    (a : NumberField.AdeleRing R K).2 v ≠ 0 := by
  have h := congrArg (fun z : NumberField.AdeleRing R K => z.2 v) a.val_inv
  exact left_ne_zero_of_mul_eq_one h

@[simp] theorem ideleOrder_one (v : HeightOneSpectrum R) :
    ideleOrder R K (1 : IdeleGroup R K) v = 0 := by
  change - WithZero.log (Valued.v (1 : v.adicCompletion K)) = 0
  simp

theorem ideleOrder_mul (a b : IdeleGroup R K) (v : HeightOneSpectrum R) :
    ideleOrder R K (a * b) v = ideleOrder R K a v + ideleOrder R K b v := by
  change - WithZero.log (Valued.v
      ((a : NumberField.AdeleRing R K).2 v * (b : NumberField.AdeleRing R K).2 v)) = _
  rw [map_mul, WithZero.log_mul
    ((Valuation.ne_zero_iff _).2 (idele_component_ne_zero R K a v))
    ((Valuation.ne_zero_iff _).2 (idele_component_ne_zero R K b v)), neg_add]
  rfl

theorem eventually_ideleOrder_zero (a : IdeleGroup R K) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ideleOrder R K a v = 0 := by
  have h₁ := ((a.val : NumberField.AdeleRing R K).2).2
  have h₂ := ((a.inv : NumberField.AdeleRing R K).2).2
  filter_upwards [h₁, h₂] with v hv hv'
  have hprod : (a.val : NumberField.AdeleRing R K).2 v *
      (a.inv : NumberField.AdeleRing R K).2 v = 1 := by
    have h := congrArg (fun z : NumberField.AdeleRing R K => z.2 v) a.val_inv
    exact h
  have hp : Valued.v ((a.val : NumberField.AdeleRing R K).2 v) *
      Valued.v ((a.inv : NumberField.AdeleRing R K).2 v) = 1 := by
    rw [← map_mul, hprod, map_one]
  have heq : Valued.v ((a.val : NumberField.AdeleRing R K).2 v) = 1 := by
    apply le_antisymm hv
    calc
      (1 : ℤᵐ⁰) = Valued.v ((a.val : NumberField.AdeleRing R K).2 v) *
          Valued.v ((a.inv : NumberField.AdeleRing R K).2 v) := hp.symm
      _ ≤ Valued.v ((a.val : NumberField.AdeleRing R K).2 v) * 1 :=
        mul_le_mul_right hv' _
      _ = _ := mul_one _
  simp [ideleOrder, completionOrder, heq]

/-- The fractional ideal attached to an idele, as a product over its finite
places. Each prime factor is a unit in the fractional-ideal monoid. -/
def ideleIdeal (a : IdeleGroup R K) :
    (FractionalIdeal (nonZeroDivisors R) K)ˣ :=
  ∏ᶠ v : HeightOneSpectrum R,
    (Units.mk0 (v.asIdeal : FractionalIdeal (nonZeroDivisors R) K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) ^ ideleOrder R K a v

private theorem finite_ideleIdeal_support (a : IdeleGroup R K) :
    HasFiniteMulSupport (fun v : HeightOneSpectrum R =>
      (Units.mk0 (v.asIdeal : FractionalIdeal (nonZeroDivisors R) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) ^ ideleOrder R K a v) := by
  change {v : HeightOneSpectrum R | _ ≠ 1}.Finite
  apply Filter.eventually_cofinite.mp
  filter_upwards [eventually_ideleOrder_zero R K a] with v hv
  simp [hv]

/-- The finite-place ideal map is multiplicative. -/
def ideleIdealHom : IdeleGroup R K →* (FractionalIdeal (nonZeroDivisors R) K)ˣ where
  toFun := ideleIdeal R K
  map_one' := by simp [ideleIdeal]
  map_mul' a b := by
    simp only [ideleIdeal, ideleOrder_mul, zpow_add]
    exact finprod_mul_distrib (finite_ideleIdeal_support R K a)
      (finite_ideleIdeal_support R K b)

end

end LeanNTBench.NumberField
