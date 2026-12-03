/- @problem
id:          NT-0338
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 4.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_4_6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/347
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.NormedIntegers

namespace Neukirch_ANT_II_4_6


/- ═══════════════ II.(4.6) Hensel's Lemma — primitive f with coprime reduction factors lifts to a factorization over 𝒪 ═══════════════ -/

namespace II_4_6

open Polynomial IsLocalRing LeanNTBench.LocalField

/-- **(4.6) Hensel's Lemma** (Neukirch, *Algebraic Number Theory*, II §4,
printed p.129). The field is complete for its nonarchimedean norm. Its
valuation ring is the actual closed unit ball `normedIntegers K`, with
residue field obtained by quotienting its actual maximal ideal.

A primitive polynomial whose reduction factors into relatively prime
polynomials lifts to a factorization with the specified reductions and
with the first factor's degree preserved. No discreteness of the valuation,
maximal-ideal adic completeness, or Henselianity is assumed. -/
theorem statement
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (f : Polynomial (normedIntegers K))
    (hf_prim : f.map (IsLocalRing.residue (normedIntegers K)) ≠ 0)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (h_factor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (h_coprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      f = g * h ∧
      g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  sorry

end II_4_6

end Neukirch_ANT_II_4_6
