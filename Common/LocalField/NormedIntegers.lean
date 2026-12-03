import Mathlib

/-! The unit-ball valuation ring of a nonarchimedean normed field and its
functorial map along an isometric field embedding. -/

namespace LeanNTBench.LocalField

noncomputable section

/-- The actual closed unit ball of a nonarchimedean normed field. -/
def normedIntegers (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  neg_mem' hx := by simpa using hx
  mul_mem' hx hy := by
    change ‖_ * _‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (by simp)

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

/-- An isometric embedding preserves the unit ball. -/
def normedIntegersMap (ι : K →+* L) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    normedIntegers K →+* normedIntegers L where
  toFun a := ⟨ι a.1, by change ‖ι a.1‖ ≤ 1; rw [hι]; exact a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- A unit of the closed unit ball is precisely an element of norm one. -/
theorem normedIntegers_isUnit_iff (x : normedIntegers K) :
    IsUnit x ↔ ‖(x : K)‖ = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy' : (x : K) * (y : K) = 1 := congrArg Subtype.val hxy
    have hnorm : ‖(x : K)‖ * ‖(y : K)‖ = 1 := by
      rw [← norm_mul, hxy', norm_one]
    have hle : ‖(x : K)‖ * ‖(y : K)‖ ≤ ‖(x : K)‖ := by
      simpa using mul_le_mul_of_nonneg_left y.2 (norm_nonneg (x : K))
    exact le_antisymm x.2 (by nlinarith)
  · intro hx
    have hx0 : (x : K) ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hx
      norm_num at hx
    let y : normedIntegers K := ⟨(x : K)⁻¹, by
      change ‖(x : K)⁻¹‖ ≤ 1
      simp [norm_inv, hx]⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨y, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hx0

/-- In a nonarchimedean field, the closed unit ball is a local ring. -/
instance normedIntegers_isLocalRing : IsLocalRing (normedIntegers K) := by
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro a b hab
  by_cases ha : ‖(a : K)‖ = 1
  · exact Or.inl ((normedIntegers_isUnit_iff a).mpr ha)
  by_cases hb : ‖(b : K)‖ = 1
  · exact Or.inr ((normedIntegers_isUnit_iff b).mpr hb)
  have ha' : ‖(a : K)‖ < 1 := lt_of_le_of_ne a.2 ha
  have hb' : ‖(b : K)‖ < 1 := lt_of_le_of_ne b.2 hb
  have hsum : ‖(a : K) + (b : K)‖ < 1 :=
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha' hb')
  have hu := (normedIntegers_isUnit_iff (a + b)).mp hab
  exact False.elim (by simpa using ne_of_lt hsum hu)

/-- An isometric embedding induces a local homomorphism of unit-ball rings. -/
instance normedIntegersMap_isLocalHom (ι : K →+* L) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    IsLocalHom (normedIntegersMap ι hι) where
  map_nonunit x hx := by
    apply (normedIntegers_isUnit_iff x).mpr
    have h := (normedIntegers_isUnit_iff (normedIntegersMap ι hι x)).mp hx
    simpa [normedIntegersMap, hι] using h

/-- Restriction of an isometric field isomorphism to the actual valuation rings. -/
def normedIntegersEquiv (σ : K ≃+* L) (hσ : ∀ a, ‖σ a‖ = ‖a‖) :
    normedIntegers K ≃+* normedIntegers L := by
  have hsymm : ∀ b : L, ‖σ.symm b‖ = ‖b‖ := by
    intro b
    have h := hσ (σ.symm b)
    simpa using h.symm
  exact RingEquiv.ofRingHom
    (normedIntegersMap σ.toRingHom hσ)
    (normedIntegersMap σ.symm.toRingHom hsymm)
    (by ext x; simp [normedIntegersMap])
    (by ext x; simp [normedIntegersMap])

end

end LeanNTBench.LocalField
