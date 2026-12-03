/- @problem
id:          NT-0201
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106_Ch3_Ex_3_15.lean
status:      in-review
targets:     ex_3_15, ex_3_15_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/211
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.EllipticCurve.IsogenyDegree

namespace GTM106_Ch3_Ex_3_15

set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open LeanNTBench.EllipticCurve
open scoped Classical TensorProduct

section Silverman_3_15

/-- Exercise III.3.15(a,b). A degree-`m` regular isogeny and its dual admit a
bilinear, nondegenerate pairing of their geometric kernels into `μ_m`; the
pairing respects the canonical coordinate Galois action. -/
theorem ex_3_15 (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : FiniteRegularIsogeny (Kbar := Kbar) W₁ W₂)
    (φhat : FiniteRegularIsogeny (Kbar := Kbar) W₂ W₁)
    (m : ℕ) (hm : φ.degree W₁ W₂ = m)
    (hdual : φ.toRegular.IsDualOf W₁ W₂ φhat.toRegular m)
    (hchar : (m : K) ≠ 0) :
    ∃ epair : φ.toRegular.toPointHom.ker →
        φhat.toRegular.toPointHom.ker → rootsOfUnity m Kbar,
      (∀ S₁ S₂ T, epair (S₁ + S₂) T = epair S₁ T * epair S₂ T) ∧
      (∀ S T₁ T₂, epair S (T₁ + T₂) = epair S T₁ * epair S T₂) ∧
      (∀ T, (∀ S, epair S T = 1) → T = 0) ∧
      (∀ S, (∀ T, epair S T = 1) → S = 0) ∧
      (∀ (σ : Kbar ≃ₐ[K] Kbar) S T,
        σ ((epair S T : Kbarˣ) : Kbar) =
          ((epair (φ.toRegular.galoisKernelMap W₁ W₂ σ S)
              (φhat.toRegular.galoisKernelMap W₂ W₁ σ T) : Kbarˣ) : Kbar)) := by
  sorry

/-- One choice of pairings indexed by actual isogenies and their duals. -/
structure IsogenyPairingFamily (K Kbar : Type*) [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] where
  pairing : ∀ (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : FiniteRegularIsogeny (Kbar := Kbar) E₁ E₂)
    (φhat : FiniteRegularIsogeny (Kbar := Kbar) E₂ E₁)
    (_ : φ.toRegular.IsDualOf E₁ E₂ φhat.toRegular (φ.degree E₁ E₂)),
    φ.toRegular.toPointHom.ker → φhat.toRegular.toPointHom.ker →
      rootsOfUnity (φ.degree E₁ E₂) Kbar

/-- Exercise III.3.15(c). A single bilinear Galois invariant pairing family
is compatible with composition. Only the prime-to-characteristic pairings
are asserted to be nondegenerate; the second isogeny may be inseparable. -/
theorem ex_3_15_c (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] :
    ∃ e : IsogenyPairingFamily K Kbar,
      (∀ (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
          (φ : FiniteRegularIsogeny (Kbar := Kbar) W₁ W₂)
          (φhat : FiniteRegularIsogeny (Kbar := Kbar) W₂ W₁)
          (hdual : φ.toRegular.IsDualOf W₁ W₂ φhat.toRegular (φ.degree W₁ W₂)),
        let epair := e.pairing W₁ W₂ φ φhat hdual
        (∀ S₁ S₂ T, epair (S₁ + S₂) T = epair S₁ T * epair S₂ T) ∧
        (∀ S T₁ T₂, epair S (T₁ + T₂) = epair S T₁ * epair S T₂) ∧
        (∀ (σ : Kbar ≃ₐ[K] Kbar) S T,
          σ ((epair S T : Kbarˣ) : Kbar) =
            ((epair (φ.toRegular.galoisKernelMap W₁ W₂ σ S)
                (φhat.toRegular.galoisKernelMap W₂ W₁ σ T) : Kbarˣ) : Kbar)) ∧
        ((φ.degree W₁ W₂ : K) ≠ 0 →
          (∀ T, (∀ S, epair S T = 1) → T = 0) ∧
          (∀ S, (∀ T, epair S T = 1) → S = 0))) ∧
      (∀ (W₁ W₂ W₃ : WeierstrassCurve K)
          [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
          (φ : FiniteRegularIsogeny (Kbar := Kbar) W₁ W₂)
          (ψ : FiniteRegularIsogeny (Kbar := Kbar) W₂ W₃)
          (psiPhi : FiniteRegularIsogeny (Kbar := Kbar) W₁ W₃)
          (φhat : FiniteRegularIsogeny (Kbar := Kbar) W₂ W₁)
          (ψhat : FiniteRegularIsogeny (Kbar := Kbar) W₃ W₂)
          (psiPhiHat : FiniteRegularIsogeny (Kbar := Kbar) W₃ W₁)
          (hφdual : φ.toRegular.IsDualOf W₁ W₂ φhat.toRegular (φ.degree W₁ W₂))
          (hψdual : ψ.toRegular.IsDualOf W₂ W₃ ψhat.toRegular (ψ.degree W₂ W₃))
          (hcompdual : psiPhi.toRegular.IsDualOf W₁ W₃ psiPhiHat.toRegular
            (psiPhi.degree W₁ W₃))
          (hφchar : (φ.degree W₁ W₂ : K) ≠ 0)
          (hpsiPhi : ∀ P, psiPhi.toRegular.toPointHom P =
            ψ.toRegular.toPointHom (φ.toRegular.toPointHom P))
          (hdualComp : ∀ Q, psiPhiHat.toRegular.toPointHom Q =
            φhat.toRegular.toPointHom (ψhat.toRegular.toPointHom Q))
          (P : psiPhi.toRegular.toPointHom.ker)
          (Q : ψhat.toRegular.toPointHom.ker),
        (((e.pairing W₁ W₃ psiPhi psiPhiHat hcompdual P
          (RegularIsogeny.dualKernelMap W₁ W₂ W₃ φhat.toRegular
            ψhat.toRegular psiPhiHat.toRegular hdualComp Q) : Kbarˣ)) : Kbar) =
          (((e.pairing W₂ W₃ ψ ψhat hψdual
            (RegularIsogeny.forwardKernelMap W₁ W₂ W₃ φ.toRegular
              ψ.toRegular psiPhi.toRegular hpsiPhi P) Q : Kbarˣ)) : Kbar)) := by
  sorry

end Silverman_3_15

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_15
