/- @problem
id:          NT-0351
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 5.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_5_Ex4.lean
status:      in-review
targets:     exercise_5_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/360
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.LubinTateTower

namespace Neukirch_ANT_V_5_Ex4
namespace Neukirch.Chapter5.Exercises
open LeanNTBench.LocalField.LubinTate

/-- Neukirch V.5 Exercise 4, printed p. 352.
For lam ∈ F⟨n+1⟩ \ F⟨n⟩ set lam_i = [π^(n-i)](lam).
Write O_(i+1) for the actual valuation ring of K(F⟨i+1⟩).
Every family β_i ∈ π^(n-i) p_1 O_(i+1) can be interpolated by one
h ∈ O_K[[X]]. Here p_1 = lam_0 O_1, so the ideal condition uses lam_0
at every level, exactly as in the book's hypothesis and hint.
All points, fields, integer rings and evaluations are constructed from the
Lubin–Tate series. No surjectivity of evaluation or interpolation is assumed. -/
theorem exercise_5_4
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n+1) ∧ lam ∉ higherDivisionPoints L n)
    (β : Fin (n+1) → C)
    (hβ : ∀ i : Fin (n+1), ∃ c ∈ divisionIntegers L (i.val+1),
      β i = algebraMap K C (π : K) ^ (n-i.val) * towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n+1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  sorry

end Neukirch.Chapter5.Exercises
end Neukirch_ANT_V_5_Ex4
