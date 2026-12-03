/- @problem
id:          NT-0196
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Thm.4.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Thm_4_10.lean
status:      in-review
targets:     thm_4_10_a, thm_4_10_b, thm_4_10_c
interface:   Common.EllipticCurve.CurveFiberIdeal, Common.EllipticCurve.CurveMorphismDegrees
issue:       https://github.com/EonMath/LeanNTBench/issues/206
upstream:
reviewed_by:
defects:
-/
import Common.EllipticCurve.CurveFiberIdeal
import Common.EllipticCurve.CurveMorphismDegrees

namespace GTM106_Ch3_Thm_4_10

open WeierstrassCurve WeierstrassCurve.Affine
open LeanNTBench.EllipticCurve
open scoped Classical

/-- A geometric isogeny: a regular map fixing the identity, with the induced
point-group homomorphism and the actual finite function-field extension.
The point homomorphism is tied to the regular map by `toFun_eq`. Its existence
for a map fixing the identity is Silverman's preceding theorem III.4.8. -/
structure GeometricIsogeny (K : Type*) [Field K] [IsAlgClosed K]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic] where
  toRegular : RegularCurveMap (Kbar := K) E₁ E₂
  toHom : E₁⟮K⟯ →+ E₂⟮K⟯
  toFun_eq : ∀ P, toRegular.toFun P = toHom P
  degreeData : CurveMorphismDegreeData E₁ E₂ toRegular

namespace GeometricIsogeny

variable {K : Type*} [Field K] [IsAlgClosed K]
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : GeometricIsogeny K E₁ E₂)

/-- The geometric kernel, formed from the induced group homomorphism. -/
noncomputable def ker : AddSubgroup E₁⟮K⟯ := φ.toHom.ker

/-- The image of the function-field pullback, as an actual subfield. -/
noncomputable def pullbackField : Subfield E₁.toAffine.FunctionField :=
  φ.degreeData.pullbackField E₁ E₂

end GeometricIsogeny

/-- Silverman III.4.10(a). The numerical degrees and ramification index are
derived from the function-field extension and concrete local fiber ideal. -/
theorem thm_4_10_a {K : Type*} [Field K] [IsAlgClosed K]
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : GeometricIsogeny K E₁ E₂) (hφ : ∃ P : E₁⟮K⟯, φ.toHom P ≠ 0) :
    (∀ Q : E₂⟮K⟯,
      Nat.card {P : E₁⟮K⟯ | φ.toHom P = Q} =
        φ.degreeData.separableDegree E₁ E₂) ∧
    (∀ P : E₁⟮K⟯,
      localRamificationIndex E₁ E₂ φ.toRegular P =
        φ.degreeData.inseparableDegree E₁ E₂) := by
  sorry

/-- Silverman III.4.10(b). Translation by each kernel point is a regular
map, and its actual function-field pullback gives precisely the asserted
group isomorphism. The translation maps and isomorphism are conclusions. -/
theorem thm_4_10_b {K : Type*} [Field K] [IsAlgClosed K]
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : GeometricIsogeny K E₁ E₂) (hφ : ∃ P : E₁⟮K⟯, φ.toHom P ≠ 0) :
    ∃ (τ : φ.ker → RegularCurveMap (Kbar := K) E₁ E₁)
      (dτ : ∀ T, CurveMorphismDegreeData E₁ E₁ (τ T))
      (e : Multiplicative φ.ker ≃*
        (E₁.toAffine.FunctionField ≃ₐ[φ.pullbackField]
          E₁.toAffine.FunctionField)),
      (∀ T P, (τ T).toFun P = P + T.1) ∧
      (∀ (T : Multiplicative φ.ker) (f : E₁.toAffine.FunctionField),
        e T f = (dτ (Multiplicative.toAdd T)).pullback E₁ E₁ f) := by
  sorry

/-- Silverman III.4.10(c). Separability implies unramifiedness, kernel
order equal to degree, and Galoisness of the actual function-field extension. -/
theorem thm_4_10_c {K : Type*} [Field K] [IsAlgClosed K]
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : GeometricIsogeny K E₁ E₂) (hφ : ∃ P : E₁⟮K⟯, φ.toHom P ≠ 0)
    (hsep : Algebra.IsSeparable φ.pullbackField E₁.toAffine.FunctionField) :
    (∀ P : E₁⟮K⟯, localRamificationIndex E₁ E₂ φ.toRegular P = 1) ∧
    Nat.card φ.ker = φ.degreeData.degree E₁ E₂ ∧
    IsGalois φ.pullbackField E₁.toAffine.FunctionField := by
  sorry

end GTM106_Ch3_Thm_4_10
