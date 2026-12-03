/- @problem
id:          NT-0148
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.4.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_4_4_6.lean
status:      in-review
targets:     prop_4_4_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/158
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.FontainePeriodObjects
import Mathlib

namespace BrinonConrad_Prop_4_4_6.PAdicHodge.Section04
open scoped NNReal
open LeanNTBench.PAdicHodge.ValuedFontaine

/-- Brinon--Conrad Proposition 4.4.6 (printed p. 60): the actual kernel-adic
completion of W(R)[1/p] is a complete DVR, with residue field C. The actual
projections are reduction modulo powers of its maximal ideal, and every
generator of the actual rational theta kernel gives a uniformizer.

As in NT-0114, C_K is explicitly generalized to a complete algebraically
closed real-valued field C with 0 < v(p) < 1. The DVR/local-ring structure,
principality of the kernel, and domain properties are not supplied as input.
The existential local-ring instance is solely to state the conclusions about
its actual maximal ideal and residue field. -/
theorem prop_4_4_6
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)] :
    ∃ hdom : IsDomain (deRhamPlus C p),
      letI := hdom
      ∃ hlocal : IsLocalRing (deRhamPlus C p),
      letI := hlocal
      IsDiscreteValuationRing (deRhamPlus C p) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal (deRhamPlus C p)) (deRhamPlus C p) ∧
      (∀ j : ℕ, RingHom.ker (deRhamProjection C p j) =
        (IsLocalRing.maximalIdeal (deRhamPlus C p)) ^ j) ∧
      (∀ u : AInfInvertP C p, Ideal.span {u} = RingHom.ker (thetaQ C p) →
        Ideal.span {toDeRhamPlus C p u} = IsLocalRing.maximalIdeal (deRhamPlus C p)) ∧
      (∃ e : IsLocalRing.ResidueField (deRhamPlus C p) ≃+* C,
        ∀ b : deRhamPlus C p,
          e (IsLocalRing.residue (deRhamPlus C p) b) = deRhamReduction C p b) := by
  sorry

end BrinonConrad_Prop_4_4_6.PAdicHodge.Section04
