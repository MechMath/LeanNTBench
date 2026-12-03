/- @problem
id:          NT-0352
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 1.Ex12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_1_Ex12.lean
status:      in-review
targets:     exercise_1_12
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/361
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_1_Ex12


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

set_option maxHeartbeats 800000

open UniqueFactorizationMonoid

private theorem coprime_representative (K : Type*) [Field K] [NumberField K]
    (m a : Ideal (𝓞 K)) (ha : a ≠ 0) (u : (𝓞 K ⧸ m)ˣ) :
    ∃ b : 𝓞 K, Ideal.Quotient.mk m b = (u : 𝓞 K ⧸ m) ∧
      IsCoprime (Ideal.span {b}) a := by
  classical
  let S := (normalizedFactors a).toFinset.filter (fun P => ¬ m ≤ P)
  have hS (P : S) : (P : Ideal (𝓞 K)).IsMaximal := by
    have hmem := (Finset.mem_filter.mp P.property).1
    have hp := (Ideal.mem_normalizedFactors_iff ha).mp (Multiset.mem_toFinset.mp hmem)
    exact hp.1.isMaximal (fun h => ha (le_bot_iff.mp (h ▸ hp.2)))
  let I : Option S → Ideal (𝓞 K) := fun i => match i with
    | none => m
    | some P => P.val
  have hpair : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    have hm (P : S) : IsCoprime m P.val := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra h
      have he := (hS P).eq_of_le h (show P.val ≤ m ⊔ P.val from le_sup_right)
      exact (Finset.mem_filter.mp P.property).2 (he ▸ le_sup_left)
    intro i j hij
    cases i with
    | none => cases j with
      | none => exact (hij rfl).elim
      | some P => exact hm P
    | some P => cases j with
      | none => exact (hm P).symm
      | some Q =>
        apply Ideal.isCoprime_iff_sup_eq.mpr
        exact (hS P).coprime_of_ne (hS Q) (fun h => hij (congrArg some (Subtype.ext h)))
  let t : ∀ i, 𝓞 K ⧸ I i := fun i => match i with
    | none => (u : 𝓞 K ⧸ m)
    | some _ => 1
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hpair t
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hb (i : Option S) : Ideal.Quotient.mk (I i) b = t i := congrFun hq i
  refine ⟨b, hb none, Ideal.coprime_of_no_prime_ge ?_⟩
  intro P hbP haP hp
  have hP0 : P ≠ ⊥ := fun h => ha (le_bot_iff.mp (h ▸ haP))
  letI : P.IsMaximal := hp.isMaximal hP0
  have hbmem : b ∈ P := hbP (Ideal.subset_span (by simp))
  have hbzero : Ideal.Quotient.mk P b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbmem
  by_cases hmP : m ≤ P
  · have hu : IsUnit (Ideal.Quotient.mk P b) := by
      rw [← Ideal.Quotient.factor_mk hmP, hb none]
      exact u.isUnit.map (Ideal.Quotient.factor hmP)
    rw [hbzero] at hu
    exact not_isUnit_zero hu
  · have hPS : P ∈ S := by
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((Ideal.mem_normalizedFactors_iff ha).mpr ⟨hp, haP⟩), hmP⟩
    have hh : Ideal.Quotient.mk P b = 1 := hb (some ⟨P, hPS⟩)
    exact zero_ne_one (hbzero.symm.trans hh)

/-- §1 Exercise 12: Let `𝓞 = 𝓞_K`.  Every class in `(𝓞/𝔪)^*` can be represented
by a totally positive number in `𝓞` which is prime to an arbitrary fixed ideal.

We state: for any nonzero ideals `𝔪, 𝔞 ⊆ 𝓞_K`, every unit class `u ∈ (𝓞_K/𝔪)^*`
is the reduction of a totally positive element `a ∈ 𝓞_K` coprime to `𝔞`.

DEVIATION: "totally positive" = positive under every real embedding
`φ : K →+* ℝ` (`InfinitePlace`, real); encoded via the real embeddings. -/
theorem exercise_1_12 (K : Type*) [Field K] [NumberField K]
    (𝔪 𝔞 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ 0) (h𝔞 : 𝔞 ≠ 0) :
    ∀ u : (𝓞 K ⧸ 𝔪)ˣ, ∃ a : 𝓞 K,
      Ideal.Quotient.mk 𝔪 a = (u : 𝓞 K ⧸ 𝔪) ∧
      IsCoprime (Ideal.span {a}) 𝔞 ∧
      (∀ φ : K →+* ℝ, 0 < φ (algebraMap (𝓞 K) K a)) := by
  classical
  intro u
  obtain ⟨b, hb, hba⟩ := coprime_representative K 𝔪 𝔞 h𝔞 u
  let d := (𝔪 * 𝔞).absNorm
  have hd : 0 < d := Nat.pos_of_ne_zero fun h =>
    mul_ne_zero h𝔪 h𝔞 (Ideal.absNorm_eq_zero_iff.mp h)
  have hdm : (d : 𝓞 K) ∈ 𝔪 := Ideal.mul_le_right (Ideal.absNorm_mem (𝔪 * 𝔞))
  have hda : (d : 𝓞 K) ∈ 𝔞 := Ideal.mul_le_left (Ideal.absNorm_mem (𝔪 * 𝔞))
  letI := Fintype.ofFinite (K →+* ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ φ : K →+* ℝ, |φ (algebraMap (𝓞 K) K b)|)
  let z : 𝓞 K := (N : 𝓞 K) * d
  have hzm : z ∈ 𝔪 := 𝔪.mul_mem_left _ hdm
  have hza : z ∈ 𝔞 := 𝔞.mul_mem_left _ hda
  refine ⟨b + z, ?_, ?_, ?_⟩
  · rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hzm, add_zero, hb]
  · apply Ideal.coprime_of_no_prime_ge
    intro P hnew h𝔞P hP
    have hbP : b ∈ P := by
      have hh := P.sub_mem (hnew (Ideal.subset_span (Set.mem_singleton (b + z)))) (h𝔞P hza)
      simpa using hh
    have hle : (⊤ : Ideal (𝓞 K)) ≤ P := by
      rw [← hba.sup_eq]
      exact sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hbP) h𝔞P
    exact hP.ne_top (top_le_iff.mp hle)
  · intro φ
    have hφ : |φ (algebraMap (𝓞 K) K b)| < (N : ℝ) := lt_of_le_of_lt
      (Finset.single_le_sum (fun (ψ : K →+* ℝ) _ => abs_nonneg (ψ (algebraMap (𝓞 K) K b)))
        (Finset.mem_univ φ)) hN
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp [z]
    simp only [map_add, map_mul, map_natCast]
    nlinarith [neg_le_abs (φ (algebraMap (𝓞 K) K b))]


end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex12
