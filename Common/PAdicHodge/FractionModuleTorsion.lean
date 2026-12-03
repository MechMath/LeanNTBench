import Common.PAdicHodge.IntegralDualObjects

/-! The annihilated pieces of Frac(R)/R are actual cyclic modules. This
supplies the finite coefficient objects used by integral torsion duality. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable (R : Type*) [CommRing R] [IsDomain R]

/-- Sending r to r/a modulo R, with its actual a-torsion codomain. -/
def fractionTorsionMap (a : R) (ha : a ≠ 0) :
    R →ₗ[R] Submodule.torsionBy R (FractionModule R) a := by
  let S := LinearMap.range (Algebra.linearMap R (FractionRing R))
  let t : R →ₗ[R] FractionRing R := {
    toFun r := algebraMap R (FractionRing R) r / algebraMap R (FractionRing R) a
    map_add' r s := by simp only [map_add, add_div]
    map_smul' r s := by simp [Algebra.smul_def, mul_div_assoc] }
  let f := S.mkQ.comp t
  refine f.codRestrict _ ?_
  intro r
  change a • S.mkQ (t r) = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨r, ?_⟩
  simp only [Algebra.linearMap_apply, Algebra.smul_def, t, LinearMap.coe_mk,
    AddHom.coe_mk]
  have haK : algebraMap R (FractionRing R) a ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne ha
  field_simp

theorem fractionTorsionMap_surjective (a : R) (ha : a ≠ 0) :
    Function.Surjective (fractionTorsionMap R a ha) := by
  let S := LinearMap.range (Algebra.linearMap R (FractionRing R))
  intro x
  obtain ⟨y, hy⟩ := S.mkQ_surjective x.val
  have hm : a • y ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (a • y) = 0
    rw [map_smul, hy]
    exact x.property
  obtain ⟨r, hr⟩ := hm
  refine ⟨r, ?_⟩
  apply Subtype.ext
  dsimp only [fractionTorsionMap, LinearMap.codRestrict_apply, LinearMap.comp_apply]
  change S.mkQ (algebraMap R (FractionRing R) r / algebraMap R (FractionRing R) a) = x.val
  rw [← hy]
  apply congrArg S.mkQ
  simp only [Algebra.linearMap_apply, Algebra.smul_def] at hr
  rw [hr, mul_div_cancel_left₀]
  exact by simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne ha

/-- Each nonzero-annihilated part is finite over the base ring. -/
theorem fractionModule_torsionBy_finite (a : R) (ha : a ≠ 0) :
    Module.Finite R (Submodule.torsionBy R (FractionModule R) a) :=
  Module.Finite.of_surjective (fractionTorsionMap R a ha)
    (fractionTorsionMap_surjective R a ha)

end
end LeanNTBench.PAdicHodge
