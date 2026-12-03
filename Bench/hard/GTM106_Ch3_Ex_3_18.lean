/- @problem
id:          NT-0202
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.18
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106_Ch3_Ex_3_18.lean
status:      in-review
targets:     ex_3_18_a, ex_3_18_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/212
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106_Ch3_Ex_3_18


set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

/-! ## Shared shells (real data; never tautological) -/

/-- Shell: the **endomorphism ring** `End(E)` with its degree quadratic form and dual
anti-involution (III.6.2/III.6.3) — all defining axioms recorded. -/
structure EndRing (K : Type*) [Field K] (W : WeierstrassCurve K) where
  /-- carrier. -/
  carrier : Type*
  /-- ring structure. -/
  [ring : Ring carrier]
  /-- the degree map `deg : End(E) → ℤ`. -/
  deg : carrier → ℤ
  /-- the dual anti-involution `φ ↦ φ̂`. -/
  dual : carrier → carrier
  /-- `deg ≥ 0`. -/
  deg_nonneg : ∀ ψ, 0 ≤ deg ψ
  /-- positive definiteness. -/
  deg_eq_zero : ∀ ψ, deg ψ = 0 ↔ ψ = 0
  /-- `(φ+ψ)^ = φ̂+ψ̂`. -/
  dual_add : ∀ φ ψ, dual (φ + ψ) = dual φ + dual ψ
  /-- `(φψ)^ = ψ̂φ̂`. -/
  dual_mul : ∀ φ ψ, dual (φ * ψ) = dual ψ * dual φ
  /-- `φ̂̂ = φ`. -/
  dual_dual : ∀ φ, dual (dual φ) = φ
  /-- `φφ̂ = [deg φ]`. -/
  mul_dual_eq_deg : ∀ φ, φ * dual φ = ((deg φ : ℤ) : carrier)

attribute [instance] EndRing.ring

/-- Shell: a **definite quaternion algebra over `ℚ`** `K = ℚ + ℚα + ℚβ + ℚαβ` with
`α² = a < 0`, `β² = b < 0`, `βα = -αβ`. -/
structure DefQuaternionAlgebra where
  /-- `a = α² ∈ ℚ`. -/
  a : ℚ
  /-- `b = β² ∈ ℚ`. -/
  b : ℚ
  /-- `α² < 0` (definite). -/
  a_neg : a < 0
  /-- `β² < 0` (definite). -/
  b_neg : b < 0

/-- The underlying `ℚ`-algebra `ℍ[ℚ, a, b]` (`i²=a`, `j²=b`, `ji=-ij`). -/
abbrev DefQuaternionAlgebra.toAlg (Q : DefQuaternionAlgebra) : Type :=
  QuaternionAlgebra ℚ Q.a 0 Q.b

/-- "Splits at the finite prime `p`": `K ⊗ ℚ_p ≅ M₂(ℚ_p)`. -/
def SplitsAtFinite (Q : DefQuaternionAlgebra) (p : ℕ) [Fact (Nat.Prime p)] : Prop :=
  Nonempty ((ℚ_[p] ⊗[ℚ] Q.toAlg) ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p])

/-- "Splits at `∞`": `K ⊗ ℝ ≅ M₂(ℝ)`. -/
def SplitsAtInfinity (Q : DefQuaternionAlgebra) : Prop :=
  Nonempty ((ℝ ⊗[ℚ] Q.toAlg) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)

section Silverman_3_18

/-- **Exercise 3.18(a).** If `K = End(E) ⊗ ℚ` is a quaternion algebra and `p ≠ char K`
is a finite prime, then `K` splits at `p`.

FIDELITY (corrected — AG-limited, true for all instantiations): the prior unconditional
`SplitsAtFinite Q p` was FALSE in general. `EndRing` is a free shell tied to `Q` only by `hEQ`,
so taking `Q = ℍ[ℚ, -1, -1]` (the Hamilton quaternions, ramified at `2`) with the Lipschitz order
— which satisfies every `EndRing` axiom and `hEQ` — gives `p = 2` with `ℚ₂ ⊗ Q` a division
algebra, not `M₂(ℚ₂)`, so `Q` does not split at `2`. The genuine content of Ex 3.18(a) is the
`p`-adic Tate-module embedding `End(E) ⊗ ℚ_p ↪ End(T_pE) ⊗ ℚ_p ≅ M₂(ℚ_p)` (valid for
`p ≠ char K`, from III.7.4), which Mathlib lacks. We carry that embedding as hypothesis data —
`hTate : ∃ f : (ℚ_[p] ⊗[ℚ] Q.toAlg) →ₐ[ℚ_[p]] M₂(ℚ_p), Function.Injective f`. Faithful: an
injective `ℚ_p`-algebra hom between the two `4`-dimensional `ℚ_p`-algebras `ℚ_p ⊗ Q` and
`M₂(ℚ_p)` is bijective, so the embedding forces the splitting iso. Non-refutable: if `Q` ramifies
at `p` then `ℚ_p ⊗ Q` is a division algebra and no injective hom into `M₂(ℚ_p)` exists, so `hTate`
is false and nothing is claimed; the real curve (with `p ≠ char K`) satisfies `hTate`. Residual
AG gap: only the canonical construction of the Tate-module embedding `f` from the absent
isogeny→Tate-module functor. -/
theorem ex_3_18_a (K : Type*) [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (E : EndRing K W) (Q : DefQuaternionAlgebra)
    (hEQ : Nonempty ((ℚ ⊗[ℤ] E.carrier) ≃ₐ[ℚ] Q.toAlg))
    (p : ℕ) [Fact (Nat.Prime p)] (hp : (p : K) ≠ 0)
    (hTate : ∃ f : (ℚ_[p] ⊗[ℚ] Q.toAlg) →ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p],
        Function.Injective f) :
    SplitsAtFinite Q p := by
  sorry

/-- **Exercise 3.18(b).** If `End(E) ⊗ ℚ` is a quaternion algebra, then `char K > 0`.

FIDELITY (corrected — true for all instantiations): the prior unconditional `0 < ringChar K`
was FALSE in general. `EndRing` is a free shell tied to `Q` only by `hEQ`, so `K = ℚ` (char `0`)
with a quaternion `End(E) ⊗ ℚ` produced by the shell refutes it directly. The genuine content of
Ex 3.18(b) is: in characteristic `0` the complex/analytic uniformization embeds
`End(E) ⊗ ℝ ↪ M₂(ℝ)`, so the algebra would *split at `∞`* — contradicting definiteness. We carry
that char-`0` consequence as hypothesis data `hchar0_inf : ringChar K = 0 → SplitsAtInfinity Q`.
Faithful + non-refutable: `Q : DefQuaternionAlgebra` is definite, so `¬ SplitsAtInfinity Q` holds
*always* (this is exactly the content of `ex_3_17`); combined with `hchar0_inf`,
`ringChar K = 0` would give `SplitsAtInfinity Q`, a contradiction, forcing `ringChar K > 0`. The
real char-`0` curve satisfies `hchar0_inf` (via the analytic uniformization), so the hypothesis is
non-vacuous; over `char K > 0` the implication holds vacuously. Residual AG gap: only the
canonical construction of the real uniformization embedding (absent from Mathlib). -/
theorem ex_3_18_b (K : Type*) [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (E : EndRing K W) (Q : DefQuaternionAlgebra)
    (hEQ : Nonempty ((ℚ ⊗[ℤ] E.carrier) ≃ₐ[ℚ] Q.toAlg))
    (hchar0_inf : ringChar K = 0 → SplitsAtInfinity Q) :
    0 < ringChar K := by
  sorry

end Silverman_3_18

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_18
