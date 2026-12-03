/- @problem
id:          NT-0379
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P438.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P438_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/388
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PanPan_P438_Ex9



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- Lattice points in a ball `V(x) = #{(u,v,w) ∈ ℤ³ : u²+v²+w² ≤ x}`, `x > 2`. -/
noncomputable def Vsphere (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} : ℝ)


/- ═══════════════ P438, 习题9 — lattice points in a ball (Chapter 27) ═══════════════ -/

namespace P438_Ex9

/-- (P438, 习题9).  *For `x > 2` let `V(x)` be the number of lattice points
`(u,v,w) ∈ ℤ³` with `u²+v²+w² ≤ x`.  Then `V(x) = (4/3)π x^{3/2} + O(x^{3/4} log² x)`.* -/
theorem statement :
    (fun x : ℝ => Vsphere x - (4 / 3) * Real.pi * x ^ ((3 : ℝ) / 2))
      =O[atTop] (fun x : ℝ => x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) := by
  sorry

end P438_Ex9

end PanPan.FoundationsAnalyticNT

end PanPan_P438_Ex9
