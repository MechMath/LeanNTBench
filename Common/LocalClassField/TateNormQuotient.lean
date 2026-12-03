/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/TateH0/Main.lean for Mathlib v4.29.1.
-/
import Common.LocalClassField.TateNormImage
import Common.LocalClassField.AdditiveQuotient

set_option autoImplicit false

namespace LeanNTBench.LocalClassField

open CyclicCohomology ClassFieldTheory

noncomputable section

/-- The fixed-unit equivalence descends to the two actual norm quotients. -/
def invariantUnitsQuotientEquivFieldNormQuotient (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) ≃ₗ[ℤ]
      (Additive Kˣ ⧸ (additiveFieldNormSubgroup K L).toIntSubmodule) := by
  letI := AlgEquiv.fintype K L
  exact Submodule.Quotient.equiv
    (unitsTateH0NormSubmodule K L)
    ((additiveFieldNormSubgroup K L).toIntSubmodule)
    (invariantsUnitsEquivBaseUnits K L)
    (invariantsUnitsEquivBaseUnits_map_tateNormSubmodule K L)

/-- The additive norm quotient is the additive form of the multiplicative
field-norm quotient. -/
def additiveNormQuotientKerEquiv (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    (Additive Kˣ ⧸ (additiveFieldNormSubgroup K L).toIntSubmodule) ≃+
      (Additive Kˣ ⧸ (MonoidHom.toAdditive (fieldNormClass K L)).ker) :=
  QuotientAddGroup.quotientAddEquivOfEq
    (additiveFieldNormSubgroup_eq_ker_quotient_map K L)

/-- The quotient map by the field norm subgroup is surjective. -/
theorem fieldNormClass_surjective (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Function.Surjective (MonoidHom.toAdditive (fieldNormClass K L)) := by
  change Function.Surjective (QuotientGroup.mk' (fieldNormSubgroup K L))
  exact QuotientGroup.mk'_surjective _

def additiveFieldNormClass (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Additive Kˣ →+ Additive (FieldNormQuotient K L) :=
  MonoidHom.toAdditive (fieldNormClass K L)

/-- Specialization of the group-level additive quotient equivalence to the
actual field norm subgroup. -/
def additiveNormQuotientEquiv (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    (Additive Kˣ ⧸ (additiveFieldNormSubgroup K L).toIntSubmodule) ≃+
      Additive (FieldNormQuotient K L) :=
  additiveQuotientEquiv Kˣ (fieldNormSubgroup K L)

/- The genuine degree-zero Tate quotient for cyclic field units is the field
norm quotient. This uses only actual units and actual field norms. -/
attribute [local instance] IsCyclic.commGroup in
def tateHZeroIsoFieldNormQuotient (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateHZero (Rep.ofAlgebraAutOnUnits K L) g ≅
      ModuleCat.of ℤ (Additive (FieldNormQuotient K L)) :=
  (tateUnitsH0IsoInvariantsQuotient K L g hg) ≪≫
    (invariantUnitsQuotientEquivFieldNormQuotient K L).toModuleIso ≪≫
    (additiveNormQuotientEquiv K L).toIntLinearEquiv.toModuleIso

end
end LeanNTBench.LocalClassField
