import Common.NumberField.HilbertClassFields

namespace NumberField.HilbertClassFields

/-- Fundamental unit of a real quadratic field: its powers are distinct and
all units are a signed power. No norm sign is part of this definition. -/
def IsRealQuadraticFundamentalUnit (K : Type*) [Field K] [NumberField K]
    (ε : (𝓞 K)ˣ) : Prop :=
  Function.Injective (fun n : ℤ => ε ^ n) ∧
    ∀ u : (𝓞 K)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -(ε ^ n)

/-- Actual field-extension degree of the big over the ordinary Hilbert field. -/
noncomputable def bigOverOrdinaryDegree (K : Type*) [Field K] [NumberField K] : ℕ := by
  letI : Algebra ↥(ordinaryHilbertField K) ↥(bigHilbertField K) :=
    instAlgebraOrdinaryBig K
  letI : Module ↥(ordinaryHilbertField K) ↥(bigHilbertField K) := Algebra.toModule
  exact Module.finrank ↥(ordinaryHilbertField K) ↥(bigHilbertField K)

end NumberField.HilbertClassFields
