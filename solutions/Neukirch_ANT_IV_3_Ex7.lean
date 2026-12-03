/- @problem
id:          NT-0287
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex7
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/297
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Filter Topology

namespace Neukirch_ANT_IV_3_Ex7




namespace Sec3

namespace IV_3_ex7

/-- **Neukirch IV.§3, Exercise 7** (p. 284).
"Even for infinite Galois extensions `L|K`, one has Hilbert's theorem 90:
`H¹(G(L|K), L*) = 1`."

Here `H¹` is the continuous cohomology of Exercise 4: `G(L|K)` carries the Krull
topology (Mathlib's `krullTopology` instance on `L ≃ₐ[K] L`) and `L*` the discrete
topology, so the claim is: every *continuous* (= locally constant) 1-cocycle
`f : G(L|K) → L*` — left convention `f(στ) = f(σ) · σ(f(τ))` — is a 1-coboundary
`f(σ) = σ(b)/b` for some `b ∈ L*`.  No finiteness of `L|K` is assumed. -/
theorem statement (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → Lˣ)
    (hf_cont : IsLocallyConstant f)
    (hf_cocycle : ∀ σ τ : L ≃ₐ[K] L, (f (σ * τ) : L) = f σ * σ (f τ)) :
    ∃ b : Lˣ, ∀ σ : L ≃ₐ[K] L, (f σ : L) = σ (b : L) / (b : L) := by
  classical
  have h1 : f 1 = 1 := by
    apply Units.ext
    have h := hf_cocycle 1 1
    simp only [one_mul, AlgEquiv.one_apply] at h
    exact (mul_right_cancel₀ (Units.ne_zero (f 1)) (by simpa using h)).symm
  have hnhds : {σ | f σ = 1} ∈ nhds (1 : L ≃ₐ[K] L) := by
    simpa only [h1] using hf_cont.eventually_eq 1
  obtain ⟨E, hEfin, hEnorm, hEfix⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K L _).mp hnhds
  letI : FiniteDimensional K E := hEfin
  letI : Normal K E := hEnorm
  let r : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  have hker : ∀ σ, r σ = 1 → f σ = 1 := by
    intro σ hσ
    apply hEfix
    change σ ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := congrArg (fun g : E ≃ₐ[K] E => (g ⟨x, hx⟩ : L)) hσ
    exact (AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩).symm.trans h
  have hsame : ∀ σ τ, r σ = r τ → f σ = f τ := by
    intro σ τ heq
    have hk : f (σ⁻¹ * τ) = 1 := hker _ (by simp [map_mul, heq])
    apply Units.ext
    have h := hf_cocycle σ (σ⁻¹ * τ)
    simpa [hk] using h.symm
  have hmem : ∀ σ, (f σ : L) ∈ E := by
    intro σ
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,
      IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have ht : r τ = 1 := by
      ext x
      exact (AlgEquiv.restrictNormal_commutes τ E x).trans (hτ x)
    have heq := hsame (τ * σ) σ (by simp [map_mul, ht])
    have h := hf_cocycle τ σ
    simpa [heq, hker τ ht] using h.symm
  let lift : (E ≃ₐ[K] E) → (L ≃ₐ[K] L) := Function.surjInv hr
  have hlift : ∀ g, r (lift g) = g := Function.surjInv_eq hr
  let fE : (E ≃ₐ[K] E) → Eˣ := fun g =>
    Units.mk0 ⟨(f (lift g) : L), hmem (lift g)⟩ (by
      intro h
      exact Units.ne_zero (f (lift g)) (congrArg Subtype.val h))
  have hfE : ∀ σ, ((fE (r σ) : E) : L) = (f σ : L) := by
    intro σ
    exact congrArg Units.val (hsame (lift (r σ)) σ (hlift (r σ)))
  have hcE : groupCohomology.IsMulCocycle₁ fE := by
    intro g h
    obtain ⟨σ, rfl⟩ := hr g
    obtain ⟨τ, rfl⟩ := hr h
    apply Units.ext
    apply Subtype.val_injective
    change ((fE (r σ * r τ) : E) : L) =
      (((r σ) (fE (r τ) : E) : E) : L) * ((fE (r σ) : E) : L)
    rw [← map_mul, hfE]
    rw [show (((r σ) (fE (r τ) : E) : E) : L) =
      σ ((fE (r τ) : E) : L) from AlgEquiv.restrictNormal_commutes σ E _]
    rw [hfE, hfE, hf_cocycle, mul_comm]
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units fE hcE
  let bL : Lˣ := Units.map E.val.toMonoidHom b
  refine ⟨bL, fun σ => ?_⟩
  have h := congrArg (fun u : Eˣ => ((u : E) : L)) (hb (r σ))
  simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_coe, hfE] at h
  change (((r σ) (b : E) : E) : L) / ((b : E) : L) = (f σ : L) at h
  rw [show (((r σ) (b : E) : E) : L) = σ ((b : E) : L) from
    AlgEquiv.restrictNormal_commutes σ E (b : E)] at h
  exact h.symm

end IV_3_ex7

end Sec3

end Neukirch_ANT_IV_3_Ex7
