/- @problem
id:          NT-9043
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 9.1.5
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_9_1_5.lean
status:      accepted
targets:     algNTex_9_1_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/52 https://github.com/ahhwuhu/LeanANT/pull/176
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_9_1_5

open NumberField EuclideanDomain

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- A primitive $3$-rd root of unity. -/
noncomputable def ρ : 𝓞 K := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

private noncomputable def integralBasis : Module.Basis (Fin 2) ℤ (𝓞 K) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis.basis.reindex
    (finCongr (by simp [IsPrimitiveRoot.integralPowerBasis_dim]; decide))

private theorem integralBasis_apply (i : Fin 2) : integralBasis (K := K) i = ρ ^ i.val := by
  simp [integralBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, ρ]

private theorem rho_relation : (ρ (K := K)) ^ 2 + ρ + 1 = 0 := by
  apply RingOfIntegers.ext
  have h := (IsCyclotomicExtension.zeta_spec 3 ℚ K).isRoot_cyclotomic (by norm_num : 0 < 3)
  simpa [ρ, Polynomial.IsRoot.def] using h

private theorem exists_coefficients (x : 𝓞 K) : ∃ a b : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * ρ := by
  let B := integralBasis (K := K)
  refine ⟨B.repr x 0, B.repr x 1, ?_⟩
  have h := B.sum_repr x
  simpa [B, Fin.sum_univ_two, integralBasis_apply, Algebra.smul_def] using h.symm

private theorem repr_coefficients (a b : ℤ) :
    (integralBasis (K := K)).repr ((a : 𝓞 K) + (b : 𝓞 K) * ρ) = ![a,b] := by
  have heq : (a : 𝓞 K) + (b : 𝓞 K) * ρ = a • integralBasis (K := K) 0 + b • integralBasis (K := K) 1 := by
    simp [integralBasis_apply, Algebra.smul_def]
  rw [heq, map_add, map_smul, map_smul]
  ext i
  fin_cases i <;> simp

private theorem norm_coefficients (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * ρ) = a^2-a*b+b^2 := by
  let B := integralBasis (K := K)
  have hprod : ((a : 𝓞 K) + (b : 𝓞 K) * ρ) * ρ = ((-b : ℤ) : 𝓞 K) + ((a-b : ℤ) : 𝓞 K) * ρ := by
    push_cast
    linear_combination (b : 𝓞 K) * rho_relation (K := K)
  have hm : Algebra.leftMulMatrix B ((a : 𝓞 K) + (b : 𝓞 K) * ρ) = ![![a,-b],![b,a-b]] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · simp only [B, integralBasis_apply, pow_zero, mul_one]
      rw [repr_coefficients]
      fin_cases i <;> rfl
    · simp only [B, integralBasis_apply, pow_one]
      rw [hprod, repr_coefficients]
      fin_cases i <;> rfl
  rw [Algebra.norm_eq_matrix_det B, hm, Matrix.det_fin_two]
  simp
  ring

private theorem norm_nonneg (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  obtain ⟨a,b,rfl⟩ := exists_coefficients x
  rw [norm_coefficients]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a-b)]

/-- Let $\rho = \zeta_3$, the primitive $3$-rd root of unity, and $\pi$ be a prime not
associated to $(1 - \rho)$. First show that $3 \mid N(\pi) - 1$. If $(\alpha, \pi) = 1$,
show that there is a unique integer $m = 0, 1$, or $2$ such that
    $$\alpha^{(N(\pi)-1)/3} \equiv \rho^m \pmod{\pi}.$$ -/
theorem algNTex_9_1_5 (π : 𝓞 K) (hp : Prime π) (hna : ¬ Associated π (1 - ρ)) (α : 𝓞 K) :
    3 ∣ Algebra.norm ℤ π - 1 ∧
    (IsCoprime α π → ∃! (m : ZMod 3),
    π ∣ α ^ ((Algebra.norm ℤ π - 1) / 3).toNat - ρ ^ m.val) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let I : Ideal (𝓞 K) := Ideal.span {π}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hI0 : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hp.ne_zero
  letI : I.IsMaximal := hI.isMaximal hI0
  let F := (𝓞 K) ⧸ I
  letI : Field F := Ideal.Quotient.field I
  letI : Fintype F := Fintype.ofFinite F
  let red : (𝓞 K) →+* F := Ideal.Quotient.mk I
  have hdiv (a b : 𝓞 K) : π ∣ a - b ↔ red a = red b := by
    exact (Ideal.mem_span_singleton.symm).trans (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).symm
  have hpr : Prime (1 - ρ (K := K)) := by
    have hh := (IsCyclotomicExtension.zeta_spec 3 ℚ K).zeta_sub_one_prime'
    simpa [ρ, neg_sub] using hh.neg
  have hwne : red ρ ≠ 1 := by
    intro he
    have hd : π ∣ 1 - ρ := (hdiv 1 ρ).mpr (by simpa using he.symm)
    exact hna (hp.associated_of_dvd hpr hd)
  have hwr : (red ρ) ^ 3 = 1 := by
    rw [← map_pow]
    have hr : (ρ (K := K)) ^ 3 = 1 :=
      (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one
    rw [hr, map_one]
  have hw : IsPrimitiveRoot (red ρ) 3 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    have hd : orderOf (red ρ) ∣ 3 := orderOf_dvd_of_pow_eq_one hwr
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h | h
    · exact (hwne (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hwn0 : red ρ ≠ 0 := by intro hh; simp [hh] at hwr
  have hthree : 3 ∣ Fintype.card F - 1 :=
    hw.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ hwn0)
  have hn : Algebra.norm ℤ π = (Fintype.card F : ℤ) := by
    have hh := Ideal.absNorm_span_singleton π
    have hcast : Fintype.card F = (Algebra.norm ℤ π).natAbs := by
      simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, F, I] using hh
    rw [hcast, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg π)]
  have hcard : 0 < Fintype.card F := Fintype.card_pos
  have hnsub : Algebra.norm ℤ π - 1 = ((Fintype.card F - 1 : ℕ) : ℤ) := by omega
  refine ⟨?_, ?_⟩
  · rw [hnsub]
    exact_mod_cast hthree
  · intro hcop
    have ha : red α ≠ 0 := by
      intro hh
      have hd : π ∣ α := by
        have := (hdiv α 0).mpr (by simpa using hh)
        simpa using this
      exact hp.not_unit (hcop.symm.isUnit_of_dvd hd)
    have hexp : ((Algebra.norm ℤ π - 1) / 3).toNat = (Fintype.card F - 1) / 3 := by omega
    have hcube : (red α ^ ((Fintype.card F - 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hthree]
      exact FiniteField.pow_card_sub_one_eq_one _ ha
    obtain ⟨i, hi, he⟩ := hw.eq_pow_of_pow_eq_one hcube
    refine ⟨(i : ZMod 3), ?_, ?_⟩
    · apply (hdiv _ _).mpr
      simp only [map_pow, hexp, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
      exact he.symm
    · intro m hm
      have hh := (hdiv _ _).mp hm
      simp only [map_pow, hexp] at hh
      have hval : m.val = i := hw.pow_inj (ZMod.val_lt m) hi (hh.symm.trans he.symm)
      apply ZMod.val_injective
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using hval

end AlgNTex_9_1_5
