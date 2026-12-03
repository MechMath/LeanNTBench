/- @problem
id:          NT-0211
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_3.lean
status:      in-review
targets:     ex_2_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/221
upstream:
reviewed_by:
defects:
-/
import Common.Iwasawa.FiniteCharacterCohomology

set_option autoImplicit false

namespace Greenberg_Ex_2_3
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

/-- **Greenberg Exercise 2.3.** Let K/Q_l be finite and let a continuous
finite-order character psi act on Q_p/Z_p. The first continuous Galois
cohomology is cofinitely generated, with the stated corank formula.

H0 and H1 are the actual fixed subgroup and continuous cocycle quotient.
The Tate-dual invariant module consists of equivariant additive maps from
Q_p/Z_p to the actual p-power roots of unity in Kbar; its Z_p-rank is used
directly. The trivial character is included by taking psi=1. -/
theorem ex_2_3 {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (K : Type) [Field K] [Algebra ℚ_[l] K] [FiniteDimensional ℚ_[l] K]
    (ψ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ℤ_[p]ˣ)
    (hψ : Continuous ψ) (hfinite : (Set.range ψ).Finite) :
    IsZpCofinitelyGenerated p (CharacterH1 p K ψ) ∧
    zpCorank p (CharacterH1 p K ψ) =
      (if l = p then (Module.finrank ℚ_[l] K : ℕ∞) else 0) +
        zpCorank p (CharacterH0 p K ψ) +
        Cardinal.toENat (Module.rank ℤ_[p] (tateDualInvariants p K ψ)) := by
  sorry

end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_3
