import Common.EllipticCurve.MillerAuxiliaryExistence

/-! A fixed Weil pairing value from Silverman's four-evaluation formula. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

/-- The value of the Weil pairing using the four Miller-function evaluations
in Silverman, *The Arithmetic of Elliptic Curves*, XI.8, Remark 8.2. The
auxiliary point is chosen from the nonempty set where all evaluations are
defined and nonzero. Independence of that choice and the pairing properties
are mathematical results, not fields of this definition. -/
noncomputable def weilPairingViaMiller (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m) : Kbar :=
  millerCrossRatio E m S T (Classical.choice (exists_millerAuxiliary E m S T))

theorem weilPairingViaMiller_ne_zero (m : ℕ)
    (S T : torsionBy (Kbar := Kbar) E m) :
    weilPairingViaMiller E m S T ≠ 0 :=
  millerCrossRatio_ne_zero E m S T
    (Classical.choice (exists_millerAuxiliary E m S T))

end LeanNTBench.EllipticCurve
