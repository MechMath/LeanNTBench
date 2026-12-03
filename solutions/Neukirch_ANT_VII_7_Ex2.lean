/- @problem
id:          NT-0366
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 7.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_7_Ex2.lean
status:      in-review
targets:     exercise_7_2
interface:   Common.NumberField.IdealNumbers
issue:       https://github.com/EonMath/LeanNTBench/issues/375
upstream:
reviewed_by:
defects:
-/
import Common.NumberField.IdealNumbers

namespace Neukirch_ANT_VII_7_Ex2

open NumberField NumberField.IdealNumbers
open scoped nonZeroDivisors

private lemma split_one (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) (a b d : IdealNumber K R)
    (hd : IsGcd K R d a b) :
    ∃ u v : K, u ∈ ((value K R (a * d⁻¹)).val) ∧
      v ∈ ((value K R (b * d⁻¹)).val) ∧ u + v = 1 := by
  have hsum : (value K R (a * d⁻¹)).val ⊔ (value K R (b * d⁻¹)).val = 1 := by
    simp only [map_mul, map_inv, Units.val_mul]
    rw [FractionalIdeal.sup_eq_add, ← add_mul, ← FractionalIdeal.sup_eq_add, ← hd]
    exact (value K R d).val_inv
  have hmem : (1 : K) ∈ (value K R (a * d⁻¹)).val ⊔ (value K R (b * d⁻¹)).val := by
    rw [hsum]; exact FractionalIdeal.one_mem_one _
  change (1 : K) ∈ ((↑((value K R (a * d⁻¹)).val) : Submodule (𝓞 K) K) ⊔
      (↑((value K R (b * d⁻¹)).val) : Submodule (𝓞 K) K)) at hmem
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hmem
  exact ⟨u,v,hu,hv,huv⟩

private lemma integral_coeff (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) (a d : IdealNumber K R) (u : K) (hu : u ≠ 0)
    (hmem : u ∈ (value K R (a * d⁻¹)).val) :
    IsIntegral K R (fromField K R (Units.mk0 u hu) * (d * a⁻¹)) := by
  have hle := FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem
  have hm := mul_le_mul_right hle ((value K R (d * a⁻¹)).val)
  have hc : (value K R (d * a⁻¹)).val * (value K R (a * d⁻¹)).val = 1 := by
    rw [← Units.val_mul, ← map_mul]
    simp [mul_assoc, mul_left_comm]
  rw [hc] at hm
  change ((value K R (fromField K R (Units.mk0 u hu) * (d * a⁻¹))).val) ≤ 1
  rw [map_mul, Units.val_mul]
  have hv : (value K R (fromField K R (Units.mk0 u hu))).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) u := by
    exact coe_toPrincipalIdeal (Units.mk0 u hu)
  rw [hv, mul_comm]
  exact hm
private lemma choose_coeff (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) (a d : IdealNumber K R) (u : K)
    (hu : u ∈ (value K R (a * d⁻¹)).val) :
    ∃ x : Option (IdealNumber K R), IsIntegralOrZero K R x ∧
      coordinatesWithZero K R x * coordinatesRing K R a =
        diagonalRing K u * coordinatesRing K R d ∧
      ∀ x', x = some x' → Similar K R x' (d * a⁻¹) := by
  classical
  by_cases hu0 : u = 0
  · subst u
    exact ⟨none, trivial, by simp [coordinatesWithZero], by simp⟩
  · let e : Kˣ := Units.mk0 u hu0
    refine ⟨some (fromField K R e * (d * a⁻¹)), integral_coeff K R a d u hu0 hu, ?_, ?_⟩
    · ext σ
      change ((diagonal K e σ : ℂˣ) * ((coordinates K R d σ) *
        (coordinates K R a σ)⁻¹) : ℂˣ).val * (coordinates K R a σ : ℂ) =
        σ u * (coordinates K R d σ : ℂ)
      simp [diagonal, e, mul_assoc, Units.ne_zero]
    · intro x' hx
      cases Option.some.inj hx
      exact ⟨e,rfl⟩


/-- Neukirch VII.7, Exercise 2.  For ideal integers `a`, `b`, and their
ideal-theoretic gcd `d`, there are ideal integers or zero `x`, `y` with
`d = x*a + y*b` in the complex embedding coordinates.  Each nonzero
coefficient lies in the similarity class of the corresponding quotient. -/
theorem exercise_7_2
    (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) (a b d : IdealNumber K R)
    (ha : IsIntegral K R a) (hb : IsIntegral K R b)
    (hd : IsGcd K R d a b) :
    ∃ x y : Option (IdealNumber K R),
      IsIntegralOrZero K R x ∧ IsIntegralOrZero K R y ∧
      coordinatesRing K R d =
        coordinatesWithZero K R x * coordinatesRing K R a +
          coordinatesWithZero K R y * coordinatesRing K R b ∧
      (∀ x' : IdealNumber K R, x = some x' → Similar K R x' (d * a⁻¹)) ∧
      (∀ y' : IdealNumber K R, y = some y' → Similar K R y' (d * b⁻¹)) := by
  obtain ⟨u,v,hu,hv,huv⟩ := split_one K R a b d hd
  obtain ⟨x,hx,hxa,hxs⟩ := choose_coeff K R a d u hu
  obtain ⟨y,hy,hyb,hys⟩ := choose_coeff K R b d v hv
  refine ⟨x,y,hx,hy,?_,hxs,hys⟩
  rw [hxa, hyb, ← add_mul, ← map_add, huv, map_one, one_mul]

end Neukirch_ANT_VII_7_Ex2
