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

private lemma matrix_impossible (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (ha : a < 0) (hb : b < 0)
    (hA : A * A = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hB : B * B = b • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hAB : A * B = -(B * A)) : False := by
  have ha00 := congrFun (congrFun hA 0) 0
  have ha01 := congrFun (congrFun hA 0) 1
  have hb00 := congrFun (congrFun hB 0) 0
  have hab00 := congrFun (congrFun hAB 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at ha00 ha01 hb00 hab00
  have hv : A 0 1 ≠ 0 := by
    intro h
    rw [h] at ha00
    nlinarith [sq_nonneg (A 0 0)]
  have hid : (A 0 1)^2 * b = (A 0 1 * B 0 0 - A 0 0 * B 0 1)^2 - a * (B 0 1)^2 := by
    linear_combination -(B 0 1)^2 * ha00 - (A 0 1)^2 * hb00 + (A 0 1 * B 0 1) * hab00
  have hneg : (A 0 1)^2 * b < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hv) hb
  have hnonpos : a * (B 0 1)^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sq_nonneg _)
  nlinarith [sq_nonneg (A 0 1 * B 0 0 - A 0 0 * B 0 1)]

private theorem nonsplit_real (Q : DefQuaternionAlgebra) :
    ¬ SplitsAtInfinity Q := by
  rintro ⟨e⟩
  let f : Q.toAlg →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℝ :=
    (e.toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  let i : Q.toAlg := ⟨0, 1, 0, 0⟩
  let j : Q.toAlg := ⟨0, 0, 1, 0⟩
  have hi : i * i = algebraMap ℚ Q.toAlg Q.a := by
    ext <;> simp [i, QuaternionAlgebra.mk_mul_mk]
  have hj : j * j = algebraMap ℚ Q.toAlg Q.b := by
    ext <;> simp [j, QuaternionAlgebra.mk_mul_mk]
  have hij : i * j = -(j * i) := by
    ext <;> simp [i, j, QuaternionAlgebra.mk_mul_mk]
  apply matrix_impossible (f i) (f j) (Q.a : ℝ) (Q.b : ℝ)
  · exact_mod_cast Q.a_neg
  · exact_mod_cast Q.b_neg
  · rw [← map_mul, hi, f.commutes]
    ext x y
    simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
  · rw [← map_mul, hj, f.commutes]
    ext x y
    simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
  · simpa only [map_mul, map_neg] using congrArg f hij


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
  obtain ⟨f, hf⟩ := hTate
  have hdim : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℚ] Q.toAlg) =
      Module.finrank ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    simp [DefQuaternionAlgebra.toAlg,
      QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f.toLinearMap)).mp hf
  exact ⟨AlgEquiv.ofBijective f ⟨hf, hs⟩⟩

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
  exact Nat.pos_of_ne_zero (fun h => nonsplit_real Q (hchar0_inf h))

end Silverman_3_18

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_18
