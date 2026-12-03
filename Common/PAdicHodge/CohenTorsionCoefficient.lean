import Common.PAdicHodge.CohenFractionFrobenius
import Common.PAdicHodge.FractionModuleTorsion

/-! The actual Frobenius-fixed generators of the finite annihilated pieces
of Frac(O)/O, used in constructing the torsion-dual operator. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- The class of 1/p^n in the actual fraction module. -/
def cohenTorsionCoefficient (n : ℕ) : FractionModule O :=
  (LinearMap.range (Algebra.linearMap O (FractionRing O))).mkQ
    (1 / (p : FractionRing O) ^ n)

theorem cohenTorsionCoefficient_annihilated (n : ℕ) :
    (p : O) ^ n • cohenTorsionCoefficient p O n = 0 := by
  let S := LinearMap.range (Algebra.linearMap O (FractionRing O))
  change (p : O) ^ n • S.mkQ (1 / (p : FractionRing O) ^ n) = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨1, ?_⟩
  simp only [Algebra.linearMap_apply, map_one, Algebra.smul_def, map_pow, map_natCast]
  have hp : (p : FractionRing O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

theorem cohenTorsionCoefficient_frobenius (n : ℕ) :
    cohenFractionModuleFrobenius p E O D (cohenTorsionCoefficient p O n) =
      cohenTorsionCoefficient p O n := by
  change Submodule.Quotient.mk
      (cohenFractionFrobenius p E O D (1 / (p : FractionRing O) ^ n)) = _
  simp only [map_div₀, map_one, map_pow, map_natCast]
  rfl

/-- Every p^n-torsion coefficient is a scalar multiple of the actual
Frobenius-fixed class 1/p^n. -/
theorem cohenTorsionCoefficient_generates (n : ℕ) (x : FractionModule O)
    (hx : (p : O) ^ n • x = 0) :
    ∃ r : O, r • cohenTorsionCoefficient p O n = x := by
  have hp : (p : O) ^ n ≠ 0 := pow_ne_zero n
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨r, hr⟩ := fractionTorsionMap_surjective O ((p : O) ^ n) hp ⟨x, hx⟩
  refine ⟨r, ?_⟩
  have h := congrArg Subtype.val hr
  change (LinearMap.range (Algebra.linearMap O (FractionRing O))).mkQ
      (algebraMap O (FractionRing O) r / algebraMap O (FractionRing O) ((p : O) ^ n)) = x at h
  rw [← h]
  unfold cohenTorsionCoefficient
  rw [← map_smul]
  congr 1
  simp [Algebra.smul_def, div_eq_mul_inv]

end
end LeanNTBench.PAdicHodge
