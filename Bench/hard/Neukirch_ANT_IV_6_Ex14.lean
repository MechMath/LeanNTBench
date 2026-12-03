/- @problem
id:          NT-0313
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex14
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/323
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.Modulation

namespace Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14

open CategoryTheory LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Neukirch IV.6 Exercise 14 (p. 308). The norm completion of a modulation
is again a modulation. On connected objects it is the actual inverse limit
of quotients by Galois norm images. The canonical map, pull and push must
agree with the actual maps of compatible quotient families, so arbitrary
unrelated modulation operations do not satisfy the statement.
The ambient profinite group is the one fixed in Chapter IV. -/
theorem statement (A : GModulation G) :
    ∃ (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat),
      IsUniversalNormCompletion G A Ahat cmpl := by
  sorry

end Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14
