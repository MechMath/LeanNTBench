import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace LeanNTBench.NumberField

open Polynomial

noncomputable section


/-- The unit ball of a compatible norm on an algebraic extension is integral over
the unit ball of its complete base field. -/
theorem isIntegral_of_norm_le_one
    (F E : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField E] [NormedAlgebra F E]
    [hAlg : Algebra.IsAlgebraic F E] [CompleteSpace F]
    (O : Subring F) [Algebra O E] [IsScalarTower O F E]
    (hO : ∀ a : F, a ∈ O ↔ ‖a‖ ≤ 1) (x : E) (hx : ‖x‖ ≤ 1) :
    IsIntegral O x := by
  have hmono : (minpoly F x).Monic :=
    minpoly.monic ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hspec : spectralNorm F E x ≤ 1 := by
    have h : ‖x‖ = spectralNorm F E x :=
      @NormedAlgebra.norm_eq_spectralNorm F _ _ E _ _ hAlg _ x
    exact h ▸ hx
  have hcoeff : ∀ n : ℕ, (minpoly F x).coeff n ∈ O := by
    intro n
    apply (hO _).2
    exact (spectralValue_le_one_iff hmono).1 hspec n
  have hlifts : minpoly F x ∈ lifts (algebraMap O F) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hcoeff n⟩, rfl⟩
  obtain ⟨p, hp, _, hpm⟩ := lifts_and_natDegree_eq_and_monic hlifts hmono
  refine ⟨p, hpm, ?_⟩
  change aeval x p = 0
  have heval : aeval x (p.map (algebraMap O F)) = 0 := by
    rw [hp]
    exact minpoly.aeval F x
  simpa only [aeval_map_algebraMap] using heval

end

end LeanNTBench.NumberField
