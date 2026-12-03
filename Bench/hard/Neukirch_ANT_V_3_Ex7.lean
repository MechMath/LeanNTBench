/- @problem
id:          NT-0345
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex7.lean
status:      in-review
targets:     exercise_3_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/354
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.ScalarArtinSchreierSymbol

namespace Neukirch_ANT_V_3_Ex7


namespace Neukirch.Chapter5.Exercises

open scoped Classical

open LeanNTBench.LocalField

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- §3 Exercise 7: In the case `n = 1` the symbol `[x, a]` is given by
`[x, a] = Tr_{κ|𝔽_p}( Res(x · da/a) )`,
where `Tr_{κ|𝔽_p}` is the trace of the residue field and `Res` the residue of §3
Exercise 6. -/
theorem exercise_3_7
    (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a := by
  sorry

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex7
