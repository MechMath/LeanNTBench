/- @problem
id:          NT-0114
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.4.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Prop_4_4_2.lean
status:      in-review
targets:     prop_4_4_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/123
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.ValuedFontaineObjects
import Mathlib

namespace BrinonConrad_Prop_4_4_2.PAdicHodge.Section04
open scoped NNReal
open LeanNTBench.PAdicHodge.ValuedFontaine

/-- Brinon--Conrad Proposition 4.4.2 (printed p. 58).

The actual Fontaine map is open for the weak/product topology on W(R)
and the valuation topology on O_C, and respects the independent Witt
coefficient map h. Here R is the actual inverse Frobenius limit of O_C/p;
neither R nor theta nor their topology is supplied as unrelated data.

The book's completed algebraic closure C_K is an instance of the complete
algebraically closed valued field C used here. This explicitly generalizes
the ambient field, while retaining the actual constructions and full conclusions.
The residue-field identification pins k and h to the book's coefficient field.
The tilt constants map is constructed from h modulo p, not chosen independently.
No openness, surjectivity, continuity, or compatibility with theta is assumed. -/
theorem prop_4_4_2
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
    (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (ρ : IsLocalRing.ResidueField (Integers C) ≃+* k)
    (h : WittVector p k →+* Integers C)
    (hres : ∀ w : WittVector p k,
      ρ (IsLocalRing.residue (Integers C) (h w)) = w.coeff 0) :
    IsOpenMap (theta C p) ∧
      (theta C p).comp (wittConstants C p k h) = h := by
  sorry

end BrinonConrad_Prop_4_4_2.PAdicHodge.Section04
