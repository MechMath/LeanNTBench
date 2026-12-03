/- @problem
id:          NT-0189
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Cor.4.9
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/GTM106_Ch3_Cor_4_9.lean
status:      in-review
targets:     cor_4_9
interface:   Common.EllipticCurve.CurveMorphismDegree
issue:       https://github.com/EonMath/LeanNTBench/issues/199
upstream:
reviewed_by:
defects:
-/
import Common.EllipticCurve.CurveMorphismDegree

namespace GTM106_Ch3_Cor_4_9

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
  LeanNTBench.EllipticCurve

noncomputable local instance {Kbar : Type*} : DecidableEq Kbar := Classical.decEq Kbar

/-- Silverman III.4.9: the kernel of a nonzero isogeny is a finite group
whose order is at most its degree. The degree is the function-field degree
of the given regular map, as witnessed by a nonempty generic chart. -/
theorem cor_4_9
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂)
    (hzero : φ.toFun 0 = 0)
    (hnonzero : ∃ P : E₁⟮Kbar⟯, φ.toFun P ≠ 0) :
    ∃ d : CurveMorphismDegreeData E₁ E₂ φ,
      ∃ H : AddSubgroup E₁⟮Kbar⟯,
        (∀ P, P ∈ H ↔ φ.toFun P = 0) ∧
        (H : Set E₁⟮Kbar⟯).Finite ∧
        Nat.card H ≤ d.degree E₁ E₂ := by
  sorry

end GTM106_Ch3_Cor_4_9
