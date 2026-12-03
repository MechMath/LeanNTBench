/- @problem
id:          NT-0119
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Cor.4.4.5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Cor_4_4_5.lean
status:      in-review
targets:     cor_4_4_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/128
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.FontainePeriodObjects
import Mathlib

namespace BrinonConrad_Cor_4_4_5.PAdicHodge.Section04
open scoped NNReal
open LeanNTBench.PAdicHodge.ValuedFontaine

/-- Brinon--Conrad Corollary 4.4.5: powers of the actual rational theta kernel
contract to the corresponding powers of the actual integral theta kernel;
both intersections of positive kernel powers vanish.

R, W(R), theta, W(R)[1/p] and thetaQ are constructed from the valuation integers
of C. No principal-kernel generator, separation, perfectness of an arbitrary R,
or arbitrary theta map is supplied as a hypothesis. The source's C_K is explicitly
generalized as in NT-0114 to a complete algebraically closed real-valued field C
with 0 < v(p) < 1. -/
theorem cor_4_4_5
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)] :
    (∀ j : ℕ, 1 ≤ j →
      ((RingHom.ker (thetaQ C p) ^ j).comap
        (algebraMap (AInf C p) (AInfInvertP C p))) = (RingHom.ker (theta C p)) ^ j) ∧
    (⨅ j : ℕ, (RingHom.ker (theta C p)) ^ (j + 1)) = ⊥ ∧
    (⨅ j : ℕ, (RingHom.ker (thetaQ C p)) ^ (j + 1)) = ⊥ := by
  sorry

end BrinonConrad_Cor_4_4_5.PAdicHodge.Section04
