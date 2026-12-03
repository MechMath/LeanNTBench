import Common.PAdicHodge.AdicEtaleCompletionLift
import Mathlib.RingTheory.Etale.Field
import Mathlib.NumberTheory.Padics.Complex

/-! Finite p-adic subextensions are formally etale over Q_p. -/
namespace LeanNTBench.PAdicHodge

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- A finite extension of Q_p in its algebraic closure has the unique
infinitesimal lifting property used by the de Rham construction. -/
theorem finitePadicExtension_formallyEtale [FiniteDimensional ℚ_[p] K] :
    Algebra.FormallyEtale ℚ_[p] K :=
  Algebra.FormallyEtale.of_isSeparable ℚ_[p] K

end LeanNTBench.PAdicHodge
