/- @problem
id:          NT-0288
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex8
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/298
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex8


set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000


namespace Sec3

namespace IV_3_ex8

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `Z¹(G,A)`: continuous (locally constant) 1-cocycles, left convention
`f(στ) = f(σ) · σ(f(τ))`.  (Duplicate of `IV_3_ex4.Z1`.) -/
def Z1 : Subgroup (G → A) where
  carrier := {f | IsLocallyConstant f ∧ ∀ σ τ : G, f (σ * τ) = f σ * σ • f τ}
  one_mem' := ⟨IsLocallyConstant.const 1, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.mul hg, fun σ τ => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf' σ τ, hg' σ τ, smul_mul']
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨hf.inv, fun σ τ => ?_⟩
    rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, hf' σ τ, mul_inv, smul_inv']

/-- `B¹(G,A)`: 1-coboundaries `f_a(σ) = σ(a)/a`, `a ∈ A`. -/
def B1 : Subgroup (G → A) where
  carrier := {f | ∃ a : A, ∀ σ : G, f σ = σ • a / a}
  one_mem' := ⟨1, fun σ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun σ => by
      rw [Pi.mul_apply, ha σ, hb σ, div_mul_div_comm, smul_mul']⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    refine ⟨a⁻¹, fun σ => ?_⟩
    simp only [Pi.inv_apply, ha σ, smul_inv', div_eq_mul_inv, mul_inv, inv_inv,
      mul_comm]

/-- `H¹(G,A) = Z¹(G,A)/B¹(G,A)`. -/
abbrev H1 : Type _ := Z1 G A ⧸ (B1 G A).subgroupOf (Z1 G A)

variable (n : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  [IsSepClosure K Kbar]

/-- The natural action of the absolute Galois group `G_K = G(K̄|K)` on the group
`μ_n ⊆ K̄*` of `n`-th roots of unity, `σ • ζ = σ(ζ)` (via
`restrictRootsOfUnity`). -/
instance galSMul : SMul (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) :=
  ⟨fun σ ζ => restrictRootsOfUnity σ n ζ⟩

omit [IsSepClosure K Kbar] in
@[simp] lemma galSMul_coe (σ : Kbar ≃ₐ[K] Kbar) (ζ : rootsOfUnity n Kbar) :
    (((σ • ζ : rootsOfUnity n Kbar) : Kbarˣ) : Kbar) = σ ((ζ : Kbarˣ) : Kbar) :=
  restrictRootsOfUnity_coe_apply σ ζ

/-- `μ_n` is a (continuous, multiplicative) `G_K`-module: the Galois action on the
roots of unity distributes over multiplication. -/
instance : MulDistribMulAction (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) where
  smul := (· • ·)
  one_smul ζ := Subtype.ext (Units.ext (by simp))
  mul_smul σ τ ζ := Subtype.ext (Units.ext (by simp [AlgEquiv.mul_apply]))
  smul_mul σ ζ ξ := Subtype.ext (Units.ext (by simp))
  smul_one σ := Subtype.ext (Units.ext (by simp))

/-- **Neukirch IV.§3, Exercise 8** (p. 284).
"If `n` is not divisible by the characteristic of the field `K` and if `μ_n` denotes
the group of `n`-th roots of unity in the separable closure `K̄`, then
`H¹(G_K, μ_n) ≅ K*/K*ⁿ`."

Encoding: `G_K = K̄ ≃ₐ[K] K̄` carries the Krull topology, `μ_n = rootsOfUnity n K̄`
carries the Galois action above, and `H¹` is the continuous cohomology of
Exercise 4.  `K*/K*ⁿ` is `Kˣ` modulo the range of the `n`-th-power map.  The
isomorphism is pinned to be the canonical (Kummer) one: the class of `a ∈ K*`
corresponds to the class of the cocycle `σ ↦ σ(α)/α`, where `α ∈ K̄*` is any `n`-th
root of `a`.  The hypothesis `char K ∤ n` is `¬ (ringChar K ∣ n)` (in characteristic
zero, `ringChar K = 0`, this says exactly `n ≠ 0`). -/
theorem statement (hn : ¬ (ringChar K ∣ n)) :
    ∃ e : H1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) ≃*
          Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range,
      ∀ (f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) (a : Kˣ) (α : Kbarˣ),
        (α : Kbar) ^ n = algebraMap K Kbar (a : K) →
        (∀ σ : Kbar ≃ₐ[K] Kbar,
          ((((f : (Kbar ≃ₐ[K] Kbar) → (rootsOfUnity n Kbar)) σ : Kbarˣ)) : Kbar)
            = σ (α : Kbar) / (α : Kbar)) →
        e (QuotientGroup.mk f) = QuotientGroup.mk a := by
  sorry

end IV_3_ex8

end Sec3

end Neukirch_ANT_IV_3_Ex8
