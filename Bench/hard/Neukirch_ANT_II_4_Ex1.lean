/- @problem
id:          NT-0339
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 4.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_4_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/348
upstream:
reviewed_by:
defects:     corrected-source-missing-separability
-/
import Mathlib

namespace Neukirch_ANT_II_4_Ex1


/- ═══════════════ II.§4 Exercise 1 — an infinite separable algebraic extension of a complete (nontrivial nonarch.) field is never complete ═══════════════ -/

namespace II_4_ex1

open scoped Topology

/-- **II.§4, Exercise 1 (corrected).** An infinite separable algebraic extension of a complete
(nonarchimedean) valued field `K` is never complete.

Setting (Chapter II standing assumptions, §4): `K` is a field with a
*nontrivial* nonarchimedean (`IsUltrametricDist`) absolute value, complete with
respect to it.  The nontriviality (`NontriviallyNormedField`, equivalently
`∃ x, 1 < ‖x‖`) is essential and matches Neukirch's standing exponential /
discrete valuation (value group an isomorph of `ℤ`): it excludes the *trivial*
absolute value, under which a field is `CompleteSpace` for the degenerate
`1`-separated/discrete reason and the conclusion would fail (e.g. `K = 𝔽₂`,
`L = AlgebraicClosure 𝔽₂`).  It is also exactly the hypothesis required by
Mathlib's `spectralNorm_unique`, the formalized counterpart of (4.8) (unique
extension of the valuation).

By (4.8) the valuation extends uniquely to any algebraic extension `L`; since
the absolute value on a `NormedField` is multiplicative and a `NormedAlgebra K L`
makes it compatible with the one on `K`, the `NormedField L` structure encodes
that unique extension (completeness being a uniform invariant, only the
equivalence class of the norm matters). If `L / K` is separable algebraic
(`Algebra.IsSeparable K L`) and of infinite degree (`¬ FiniteDimensional K L`),
then `L` is not complete. The
separability condition corrects an omission in the printed exercise: infinite
purely inseparable complete extensions are possible (see the source audit).

Witness for non-vacuity: `K = ℚ_[p]` (complete, nontrivial nonarchimedean),
`L =` its algebraic closure — infinite-dimensional, algebraic, nonarchimedean
`NormedAlgebra` over `ℚ_[p]`, and indeed `¬ CompleteSpace L` (its completion is
`ℂ_p`). -/
theorem statement
    (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    (hsep : Algebra.IsSeparable K L)
    (hinf : ¬ FiniteDimensional K L) :
    ¬ CompleteSpace L := by
  sorry

end II_4_ex1

end Neukirch_ANT_II_4_Ex1
