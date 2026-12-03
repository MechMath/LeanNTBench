import Common.LocalField.PrincipalAdicComplete
import Mathlib.RingTheory.Perfectoid.FontaineTheta

/-! Fontaine's actual objects for a complete real-valued field in mixed
characteristic. Statements can instantiate this with the completed algebraic
closure of the book's K; no arbitrary tilt, untilt, or theta map is supplied.
Only construction conditions are used here, not openness or period comparisons. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
open scoped NNReal
noncomputable section
variable (C : Type*) [Field C] [Valued C ℝ≥0]

/-- The actual valuation integer ring. -/
abbrev Integers := (Valued.v : Valuation C ℝ≥0).valuationSubring

variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

instance prime_not_unit : Fact (¬ IsUnit (p : Integers C)) := ⟨by
  intro hu
  have hv : Valuation.Integers (Valued.v : Valuation C ℝ≥0) (Integers C) :=
    Valuation.integer.integers _
  have heq : Valued.v (p : C) = 1 := by
    simpa using hv.isUnit_iff_valuation_eq_one.mp hu
  have hlt : Valued.v (p : C) < 1 := Fact.out
  rw [heq] at hlt
  exact lt_irrefl _ hlt⟩

/-- Frobenius inverse limit of the actual quotient of the integer ring by p. -/
abbrev Tilt := PreTilt (Integers C) p

/-- The valuation on this inverse limit supplies its topology. -/
instance tiltValued : Valued (Tilt C p) ℝ≥0 :=
  Valued.mk' (PreTilt.val C (Valued.v : Valuation C ℝ≥0) (Integers C)
    (Valuation.valuationSubring.integers (v := (Valued.v : Valuation C ℝ≥0))) p)

/-- The Witt vectors of the actual tilt. -/
abbrev AInf := WittVector p (Tilt C p)

/-- The weak topology, using the valuation topology on each Witt coefficient. -/
instance aInfTopology : TopologicalSpace (AInf C p) :=
  TopologicalSpace.induced (fun w : AInf C p => w.coeff) inferInstance

section Constants
variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- Reduction of an independently specified Witt coefficient map modulo p.
The map into O_C is input data; it is not defined by composing with theta. -/
def constantsModP (h : WittVector p k →+* Integers C) : k →+* ModP (Integers C) p :=
  (Ideal.quotientMap (Ideal.span {(p : Integers C)}) h (by
    rw [Ideal.span_singleton_le_iff_mem]
    change h (p : WittVector p k) ∈ Ideal.span {(p : Integers C)}
    simpa only [map_natCast] using Ideal.mem_span_singleton_self (p : Integers C))).comp
      (WittVector.quotientPEquiv (p := p) (k := k)).symm.toRingHom

/-- The source's constants map into the tilt: inverse Frobenius powers of
coefficients, followed by reduction modulo p. -/
def constantsToTilt (h : WittVector p k →+* Integers C) : k →+* Tilt C p :=
  (Perfection.lift p k (ModP (Integers C) p)) (constantsModP C p k h)

/-- The W(k) coefficient map into W(R). Compatibility with the independent
map h under theta remains a theorem to prove, not a definition or a field. -/
def wittConstants (h : WittVector p k →+* Integers C) :
    WittVector p k →+* AInf C p := WittVector.map (constantsToTilt C p k h)
end Constants

variable [CompleteSpace C]

/-- Completeness needed to define theta follows from completeness of C. -/
instance integers_adicComplete :
    IsAdicComplete (Ideal.span {(p : Integers C)}) (Integers C) :=
  LocalField.valuationSubring_isAdicComplete (p : Integers C)
    (by simpa using (Fact.out : Valued.v (p : C) ≠ 0))
    (by simpa using (Fact.out : Valued.v (p : C) < 1))

/-- Actual multiplicative untilting map. -/
def sharp : Tilt C p →* Integers C := PreTilt.untilt

/-- Actual ring map obtained from the compatible maps modulo p^(n+1). -/
def theta : AInf C p →+* Integers C := WittVector.fontaineTheta (Integers C) p

/-- Defining compatibility with the book's Teichmuller formula. -/
theorem theta_teichmuller (x : Tilt C p) :
    theta C p (WittVector.teichmuller p x) = sharp C p x :=
  WittVector.fontaineTheta_teichmuller x
end
end LeanNTBench.PAdicHodge.ValuedFontaine
