import solutions.ProofSupport.NT0133DimensionComparison
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Card

/-! Algebraic descent for the injectivity of period comparison. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {K B M G ι : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
  [Group G] [DecidableEq ι]

private theorem independent_fixed_vectors [Fintype ι]
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (v : ι → M) (hfixedV : ∀ g i, actM g (v i) = v i)
    (hind : LinearIndependent K v) : LinearIndependent B v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → B),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 by
    exact hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → B := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        (∑ k ∈ s, d k • v k) = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hdiff (g : G) : ∀ k ∈ s.erase i,
        actB g (d k) - d k = 0 := by
      have htrans : (∑ k ∈ s, actB g (d k) • v k) = 0 := by
        have h := congrArg (actM g) hdrel
        rw [map_zero, map_sum] at h
        simpa only [hsemi, hfixedV] using h
      have hsub : (∑ k ∈ s, (actB g (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [htrans, hdrel, sub_self]
      have hzeroi : (actB g (d i) - d i) • v i = 0 := by
        rw [hdi, map_one, sub_self, zero_smul]
      have herase :
          (∑ k ∈ s.erase i, (actB g (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actB g (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      exact ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actB g (d k) - d k) herase
    have hfixed : ∀ k ∈ s, ∀ g : G, actB g (d k) = d k := by
      intro k hk g
      by_cases hki : k = i
      · subst k
        simp [hdi]
      · exact sub_eq_zero.mp (hdiff g k (Finset.mem_erase.mpr ⟨hki, hk⟩))
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedB (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K B (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        (∑ k ∈ s, q' k • v k) =
            ∑ k ∈ s, (algebraMap K B (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul B (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hind) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exfalso
    exact (one_ne_zero (α := B)) (hdi ▸ hdizero)

end
end LeanNTBench.PAdicHodge.PeriodComparison

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [Field B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))

private theorem basis_subtype_independent {M : Type*} [AddCommGroup M] [Module K M]
    (D : Submodule K M) {ι : Type*} (β : Module.Basis ι K D) :
    LinearIndependent K (fun i => (β i : M)) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hc i hi
  have hcD : (∑ j ∈ s, c j • β j : D) = 0 := by
    apply D.injective_subtype
    simpa only [map_sum, map_smul, map_zero] using hc
  exact (linearIndependent_iff'.mp β.linearIndependent) s c hcD i hi

private theorem diagonal_smul_period (g : G) (b : B) (x : B ⊗[F] V) :
    diagonal actB ρ g (b • x) = actB g b • diagonal actB ρ g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [TensorProduct.smul_tmul', diagonal, TensorProduct.map_tmul,
      AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
      LinearEquiv.coe_coe, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem comparison_injective_of_fixed_field
    [FiniteDimensional K (invariants actB ρ)]
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b) :
    Function.Injective (comparison actB ρ) := by
  classical
  let D := invariants actB ρ
  haveI : Module.Free K D := Module.Free.of_divisionRing K D
  let β := Module.finBasis K D
  let βB := β.baseChange B
  have hK : LinearIndependent K (fun i => ((β i : D) : B ⊗[F] V)) := by
    exact basis_subtype_independent D β
  have hB : LinearIndependent B (fun i => ((β i : D) : B ⊗[F] V)) := by
    apply independent_fixed_vectors actB
      (fun g => (diagonal actB ρ g).toAddMonoidHom)
      (fun g b x => diagonal_smul_period actB ρ g b x) hfixedB
      (fun i => ((β i : D) : B ⊗[F] V))
    · intro g i
      exact (β i).property g
    · exact hK
  have himage : LinearIndependent B
      (fun i => comparison actB ρ (βB i)) := by
    convert hB using 1
    ext i
    simp [βB, comparison, LinearMap.liftBaseChange_tmul]
  intro x y hxy
  have hz : comparison actB ρ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsum : ∑ i, βB.repr (x - y) i • comparison actB ρ (βB i) = 0 := by
    calc
      _ = comparison actB ρ (∑ i, βB.repr (x - y) i • βB i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = comparison actB ρ (x - y) := by rw [βB.sum_repr]
      _ = 0 := hz
  have hcoeff := (Fintype.linearIndependent_iff.mp himage)
    (fun i => βB.repr (x - y) i) hsum
  have hrepr : βB.repr (x - y) = 0 := by
    ext i
    exact hcoeff i
  have hzero : x - y = 0 := βB.repr.injective (by simpa using hrepr)
  exact sub_eq_zero.mp hzero

theorem comparison_bijective_of_fixed_field_and_dimension
    [FiniteDimensional F V] [FiniteDimensional K (invariants actB ρ)]
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (hdim : Module.finrank K (invariants actB ρ) = Module.finrank F V) :
    Function.Bijective (comparison actB ρ) :=
  comparison_bijective_of_injective_and_dimension actB ρ hdim
    (comparison_injective_of_fixed_field actB ρ hfixedB)

end
end LeanNTBench.PAdicHodge.PeriodComparison
