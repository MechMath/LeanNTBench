/- @problem
id:          NT-0187
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P201
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P201.lean
status:      in-review
targets:     thm_7_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/197
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.EllipticCurve.GaloisTorsion
import Common.LocalField.CompleteDiscrete

namespace GTM106Arith_Ch7_P201

open ValuativeRel
open LeanNTBench.EllipticCurve

namespace GTM106.NumberTheoryBenchmark.Ch7

/-- Silverman VII.7.1: the Neron-Ogg-Shafarevich criterion for an elliptic
curve over a complete discretely valued field with the perfectness
conventions of Chapter VII (printed p.185). Local compactness and finiteness
of the residue field are not required. The minimal Weierstrass equation,
geometric torsion, Tate module and inertia action are all canonically
constructed from the curve, the closure and the valuation above the base. -/
theorem thm_7_1
    (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (𝒪bar : ValuationSubring Kbar)
    (h𝒪bar : (𝒪bar.comap (algebraMap K Kbar)).toSubring =
      (algebraMap 𝒪[K] K).range) :
    List.TFAE
      [ WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]),
        (∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W 𝒪bar m),
        (∃ ℓ : ℕ, ℓ.Prime ∧ ringChar 𝓀[K] ≠ ℓ ∧
          IsInertiaTrivialOnTate (Kbar := Kbar) W 𝒪bar ℓ),
        (∀ ℓ : ℕ, ℓ.Prime → ringChar 𝓀[K] ≠ ℓ →
          IsInertiaTrivialOnTate (Kbar := Kbar) W 𝒪bar ℓ),
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W 𝒪bar m) ] := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P201
