/- @problem
id:          NT-0372
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P437.Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/PanPan_P437_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/381
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P437_Ex4



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- Gauss circle count `A(x) = #{(u,v) ∈ ℤ² : u²+v² ≤ x}`, `x > 2`. -/
noncomputable def Acircle (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)

/-- Gauss circle remainder `R(x) = A(x) − πx`. -/
noncomputable def Rcircle (x : ℝ) : ℝ := Acircle x - Real.pi * x


/- ═══════════════ P437, 习题4 — Gauss circle problem (Chapter 27) ═══════════════ -/

namespace P437_Ex4

/-- (P437, 习题4).  *For `x > 2` let `A(x)` be the number of lattice points
`(u,v) ∈ ℤ²` with `u²+v² ≤ x`, and `R(x) = A(x) − πx`.  Then*
`R(x) = 2√2 √x − 8 ∑_{0<u≤√(x/2)} {√(x−u²)} + O(1)`, *and hence `R(x) ≪ x^{1/2}`*
(`{·}` is the fractional part). -/
theorem statement :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 < x →
      |Rcircle x
          - (2 * Real.sqrt 2 * Real.sqrt x
              - 8 * ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
                  Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)))| ≤ C) ∧
    ((fun x : ℝ => Rcircle x) =O[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2))) := by
  sorry

end P437_Ex4

end PanPan.FoundationsAnalyticNT

end PanPan_P437_Ex4
