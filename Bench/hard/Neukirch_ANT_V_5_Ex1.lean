/- @problem
id:          NT-0350
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 5.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_5_Ex1.lean
status:      in-review
targets:     exercise_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/359
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.LubinTate

namespace Neukirch_ANT_V_5_Ex1

open LeanNTBench.LocalField.LubinTate

/-- Neukirch V.5 Exercise 1. The valuation ring is the actual closed unit
ball of K, and F and [π] are genuine formal series satisfying the Lubin–Tate
defining conditions. Evaluations take place in a complete algebraically closed
normed extension and are sums of the coefficients on the open unit disc.
The translation condition is the analytic equality for every point of that
disc, equivalent to the formal translated-series identity. -/
theorem exercise_5_1
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) :
    (∀ g : PowerSeries (integers K),
      (∀ lam ∈ divisionPoints L ι, evaluate ι g lam = 0) →
        L.e ∣ g) ∧
    (∀ g : PowerSeries (integers K),
      (∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
        evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x) →
      ∃! h : PowerSeries (integers K), g = PowerSeries.subst L.e h) := by
  sorry

end Neukirch_ANT_V_5_Ex1
