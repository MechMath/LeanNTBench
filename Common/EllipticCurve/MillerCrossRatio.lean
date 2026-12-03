import Common.EllipticCurve.AffineEvaluation

/-! A concrete two-function Miller cross-ratio at an auxiliary point. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

noncomputable local instance millerCrossRatioDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

/-- An auxiliary point at which all four evaluations in a two-function
Miller quotient are finite and nonzero. Each value is pinned to the actual
integral Miller generators of the torsion points. -/
structure MillerAuxiliary (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m) where
  R : E⟮Kbar⟯
  fS_at_T_add_R : Kbar
  fS_at_R : Kbar
  fT_at_neg_R : Kbar
  fT_at_S_sub_R : Kbar
  hS1 : evalMillerAtPoint E m S (T.1 + R) = some fS_at_T_add_R
  hS0 : evalMillerAtPoint E m S R = some fS_at_R
  hT1 : evalMillerAtPoint E m T (-R) = some fT_at_neg_R
  hT0 : evalMillerAtPoint E m T (S.1 - R) = some fT_at_S_sub_R
  hS1_ne : fS_at_T_add_R ≠ 0
  hS0_ne : fS_at_R ≠ 0
  hT1_ne : fT_at_neg_R ≠ 0
  hT0_ne : fT_at_S_sub_R ≠ 0

/-- The Miller cross-ratio for a particular admissible auxiliary point.
Its equality with Silverman's `e_m` requires a separate divisor/reciprocity
argument; no pairing law is included in this definition. -/
noncomputable def millerCrossRatio (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m)
    (A : MillerAuxiliary E m S T) : Kbar :=
  (A.fS_at_T_add_R / A.fS_at_R) *
    (A.fT_at_neg_R / A.fT_at_S_sub_R)

theorem millerCrossRatio_ne_zero (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m)
    (A : MillerAuxiliary E m S T) :
    millerCrossRatio E m S T A ≠ 0 := by
  exact mul_ne_zero
    (div_ne_zero A.hS1_ne A.hS0_ne)
    (div_ne_zero A.hT1_ne A.hT0_ne)

end LeanNTBench.EllipticCurve
