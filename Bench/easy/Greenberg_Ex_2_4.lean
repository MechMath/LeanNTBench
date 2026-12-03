/- @problem
id:          NT-0212
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_4.lean
status:      in-review
targets:     ex_2_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/222
upstream:
reviewed_by:
defects:
-/
import Common.Iwasawa.CyclotomicCohomology

set_option autoImplicit false

namespace Greenberg_Ex_2_4
namespace Greenberg.IwasawaBenchmark

open LeanNTBench.Iwasawa

/-- **Greenberg Exercise 2.4.** For a finite extension K of Q_l and the actual
cyclotomic torsion module mu_{p^infinity}, H0 is finite and H1 is cofinitely
generated of Z_p-corank [K:Q_p]+1 when l=p, and 1 otherwise. Cohomology uses
the Krull topology on Gal(Kbar/K) and discrete coefficients; corank and
cofinite generation refer to the actual dual module. -/
theorem ex_2_4 {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (K : Type) [Field K] [Algebra ℚ_[l] K] [FiniteDimensional ℚ_[l] K] :
    Finite (CyclotomicH0 p K) ∧
    IsZpCofinitelyGenerated p (CyclotomicH1 p K) ∧
    zpCorank p (CyclotomicH1 p K) =
      if l = p then (Module.finrank ℚ_[l] K : ℕ∞) + 1 else 1 := by
  sorry

end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_4
