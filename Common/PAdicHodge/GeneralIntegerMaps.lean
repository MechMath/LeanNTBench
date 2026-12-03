import Common.PAdicHodge.GeneralCompletedClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Maps on the actual valuation integer rings, mod-p quotients and tilts
induced by the inclusion of a general base field into its completed algebraic
closure. The base valuation is the norm valuation, fixed by definition. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K]
local instance baseNormValued : Valued K ℝ≥0 := NormedField.toValued

/-- The valuation integer ring of the given norm on K. -/
abbrev baseIntegers := ValuedFontaine.Integers K

/-- Inclusion into the integers of the completed algebraic closure. -/
def integersToCompleted : baseIntegers K →+* ValuedFontaine.Integers (Completed K) where
  toFun x := ⟨algebraMap K (Completed K) x, by
    change Valued.v (algebraMap K (Completed K) x) ≤ 1
    rw [completed_valuation_algebraMap]
    exact x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)

@[simp]
theorem integersToCompleted_coe (x : baseIntegers K) :
    (integersToCompleted K x : Completed K) = algebraMap K (Completed K) x := rfl

theorem integersToCompleted_injective : Function.Injective (integersToCompleted K) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap K (Completed K)).injective (congrArg Subtype.val h)


/-- The inclusion preserves and reflects valuation units. -/
instance integersToCompleted_isLocalHom : IsLocalHom (integersToCompleted K) where
  map_nonunit x hx := by
    have hK := Valuation.integer.integers (Valued.v : Valuation K ℝ≥0)
    have hC := Valuation.integer.integers (Valued.v : Valuation (Completed K) ℝ≥0)
    apply hK.isUnit_iff_valuation_eq_one.mpr
    have h := hC.isUnit_iff_valuation_eq_one.mp hx
    change Valued.v (algebraMap K (Completed K) x) = 1 at h
    rw [completed_valuation_algebraMap] at h
    exact h

/-- The induced embedding of the actual residue fields. -/
def residueToCompleted : IsLocalRing.ResidueField (baseIntegers K) →+*
    IsLocalRing.ResidueField (ValuedFontaine.Integers (Completed K)) :=
  IsLocalRing.ResidueField.map (integersToCompleted K)

@[simp]
theorem residueToCompleted_residue (x : baseIntegers K) :
    residueToCompleted K (IsLocalRing.residue (baseIntegers K) x) =
      IsLocalRing.residue (ValuedFontaine.Integers (Completed K))
        (integersToCompleted K x) := rfl

variable (p : ℕ) [Fact p.Prime] [CharZero K] [Fact (‖(p : K)‖ < 1)]
local instance basePrimeNonzero : Fact (Valued.v (p : K) ≠ 0) :=
  ⟨by simp only [ne_eq, map_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
local instance basePrimeSmall : Fact (Valued.v (p : K) < 1) :=
  ⟨(Fact.out : ‖(p : K)‖ < 1)⟩

/-- The map on the actual mod-p integer quotients. -/
def modPToCompleted : ModP (baseIntegers K) p →+*
    ModP (ValuedFontaine.Integers (Completed K)) p :=
  Ideal.quotientMap (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
    (integersToCompleted K) (by
      rw [Ideal.span_singleton_le_iff_mem]
      change integersToCompleted K (p : baseIntegers K) ∈
        Ideal.span {(p : ValuedFontaine.Integers (Completed K))}
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _)

/-- The functorial map on the Frobenius inverse limits. -/
def tiltToCompleted : PreTilt (baseIntegers K) p →+*
    PreTilt (ValuedFontaine.Integers (Completed K)) p :=
  Perfection.map p (modPToCompleted K p)

/-- The functorial map on Witt vectors of the actual tilts. -/
def wittToCompleted : WittVector p (PreTilt (baseIntegers K) p) →+*
    WittVector p (PreTilt (ValuedFontaine.Integers (Completed K)) p) :=
  WittVector.map (tiltToCompleted K p)

end
end LeanNTBench.PAdicHodge.GeneralBase
