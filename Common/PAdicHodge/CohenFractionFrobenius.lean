import Common.PAdicHodge.CohenPeriodRing
import Common.PAdicHodge.IntegralDualObjects

/-! Frobenius on the actual coefficient module Frac(O)/O, needed to describe
the torsion dual in the integral Fontaine equivalence. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

theorem cohenFrobenius_injective : Function.Injective D.frobeniusLift := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  have hp : Irreducible (p : O) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : O)).mpr D.maximalIdeal_eq
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hp
  have hu : D.frobeniusLift (u : O) ≠ 0 := (u.isUnit.map D.frobeniusLift).ne_zero
  have hpow : (p : O) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact (mul_ne_zero hu hpow) (by simpa only [map_mul, map_pow, map_natCast] using hx)

/-- Extension of the specified Frobenius to the actual fraction field. -/
def cohenFractionFrobenius : FractionRing O →+* FractionRing O :=
  IsFractionRing.map (cohenFrobenius_injective p E O D)

@[simp] theorem cohenFractionFrobenius_algebraMap (a : O) :
    cohenFractionFrobenius p E O D (algebraMap O (FractionRing O) a) =
      algebraMap O (FractionRing O) (D.frobeniusLift a) := by
  unfold cohenFractionFrobenius IsFractionRing.map
  exact IsLocalization.map_eq _ a

/-- The fraction-field Frobenius regarded as a semilinear map over O. -/
def cohenFractionFrobeniusLinear : FractionRing O →ₛₗ[D.frobeniusLift] FractionRing O where
  toFun := cohenFractionFrobenius p E O D
  map_add' := map_add _
  map_smul' r x := by
    simp only [Algebra.smul_def, map_mul, cohenFractionFrobenius_algebraMap]

/-- The induced Frobenius on Frac(O)/O; no duality comparison is assumed. -/
def cohenFractionModuleFrobenius : FractionModule O →ₛₗ[D.frobeniusLift] FractionModule O :=
  (LinearMap.range (Algebra.linearMap O (FractionRing O))).mapQ _
    (cohenFractionFrobeniusLinear p E O D) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨D.frobeniusLift a, (cohenFractionFrobenius_algebraMap p E O D a).symm⟩)

end
end LeanNTBench.PAdicHodge
