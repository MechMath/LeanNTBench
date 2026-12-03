/- @problem
id:          NT-0008
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex13.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/17
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.13 -/
namespace Apostol_Ch11_Ex13

/-- Exercise 13. Let `f` be a multiplicative function such that `f(p) = f(p)²` for
each prime `p`. If the series `∑ μ(n) f(n) n^{-s}` converges absolutely for
`σ > σ_a` and has sum `F(s)`, then whenever `F(s) ≠ 0` we have, for `σ > σ_a`,
`∑ f(n) |μ(n)| n^{-s} = F(2s)/F(s)`.

Here `F(s) = ∑ μ(n) f(n) n^{-s}`; absolute convergence for `σ > σ_a` is
`LSeries.abscissaOfAbsConv (fun n => μ(n) * f n) < (s.re : EReal)`.

In LaTeX: for multiplicative `f` with `f(p)=f(p)^2`, with
`F(s)=\sum \mu(n)f(n)n^{-s}` absolutely convergent for `\sigma>\sigma_a`,
`F(s)\neq 0 \implies \sum_{n=1}^{\infty}\dfrac{f(n)|\mu(n)|}{n^{s}}
   =\dfrac{F(2s)}{F(s)}` for `\sigma>\sigma_a`.

(Apostol Ch.11, Ex. 13) -/
def muC : ArithmeticFunction ℂ := ArithmeticFunction.moebius

def kC (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
 toFun n := (ArithmeticFunction.moebius n : ℂ) * f n
 map_zero' := by simp

def absMuC : ArithmeticFunction ℂ where
 toFun n := ((|ArithmeticFunction.moebius n| : ℤ) : ℂ)
 map_zero' := by simp

def gC (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
 toFun n := f n * absMuC n
 map_zero' := by simp [absMuC]

lemma absMu_mult : absMuC.IsMultiplicative := by
  refine ⟨by simp [absMuC], ?_⟩
  intro m n hcop
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop)
  change ((|ArithmeticFunction.moebius (m*n)|:ℤ):ℂ) = _
  rw [h]
  simp [absMuC, abs_mul]

lemma k_mult (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) : (kC f).IsMultiplicative := by
  refine ⟨by simp [kC, hf.map_one], ?_⟩
  intro m n hcop
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop)
  have hF := hf.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop)
  simp only [kC, ArithmeticFunction.coe_mk]
  rw [hμ, hF]
  push_cast
  ring

lemma g_mult (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) : (gC f).IsMultiplicative := by
  refine ⟨by simp [gC, absMuC, hf.map_one], ?_⟩
  intro m n hcop
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop)
  have hF := hf.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop)
  change f (m*n) * ((|ArithmeticFunction.moebius (m*n)|:ℤ):ℂ) =
    (f m * ((|ArithmeticFunction.moebius m|:ℤ):ℂ)) *
    (f n * ((|ArithmeticFunction.moebius n|:ℤ):ℂ))
  rw [hF, hμ]
  simp only [abs_mul, Int.cast_mul]
  ring

lemma f_sqfree_idem (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p, p.Prime → f p = f p ^ 2) {n : ℕ} (hn : Squarefree n) : f n = f n ^ 2 := by
  have hprod : f n = ∏ p ∈ n.primeFactors, f p := by
    calc
      f n = f (∏ p ∈ n.primeFactors, p) := by rw [Nat.prod_primeFactors_of_squarefree hn]
      _ = ∏ p ∈ n.primeFactors, f p := hf.map_prod_of_subset_primeFactors n n.primeFactors (by rfl)
  calc
    f n = ∏ p ∈ n.primeFactors, f p := hprod
    _ = ∏ p ∈ n.primeFactors, f p ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hsq p (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ n.primeFactors, f p) ^ 2 := Finset.prod_pow _ _ _
    _ = f n ^ 2 := congrArg (fun z : ℂ => z ^ 2) hprod.symm

lemma k_norm_zero_or_one (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p, p.Prime → f p = f p ^ 2) (n : ℕ) :
    ‖kC f n‖ = 0 ∨ ‖kC f n‖ = 1 := by
  by_cases hμ : ArithmeticFunction.moebius n = 0
  · left
    simp [kC, hμ]
  · have hsf : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
    have hidem := f_sqfree_idem f hf hsq hsf
    have hmul : f n * (f n - 1) = 0 := by
      calc
        f n * (f n - 1) = f n ^ 2 - f n := by ring
        _ = 0 := sub_eq_zero.mpr hidem.symm
    rcases mul_eq_zero.mp hmul with hzero | hone
    · left
      simp [kC, hzero]
    · right
      have hf1 : f n = 1 := sub_eq_zero.mp hone
      rw [kC, ArithmeticFunction.coe_mk, hf1, mul_one]
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf

noncomputable def termArith (f : ArithmeticFunction ℂ) (s : ℂ) : ArithmeticFunction ℂ where
  toFun n := LSeries.term f s n
  map_zero' := by simp

lemma termArith_mult (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (s : ℂ) :
    (termArith f s).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [termArith, LSeries.term_of_ne_zero (n := 1) (by norm_num), hf.map_one]
  · intro m n hcop
    change LSeries.term f s (m * n) = LSeries.term f s m * LSeries.term f s n
    have hpow : ((m*n : ℕ) : ℂ)^(-s) = (m : ℂ)^(-s) * (n : ℂ)^(-s) := by
      simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)
    rw [LSeries.term_def₀ f.map_zero s (m*n), LSeries.term_def₀ f.map_zero s m,
        LSeries.term_def₀ f.map_zero s n]
    rw [hf.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop), hpow]
    ring

lemma k_local (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (p : ℕ) (hp : p.Prime) (s : ℂ) :
    (∑' e : ℕ, termArith (kC f) s (p^e)) = 1 - f p / (p : ℂ)^s := by
  have htail : ∀ e ∉ ({0,1} : Finset ℕ), termArith (kC f) s (p^e) = 0 := by
    intro e he
    have ⟨he0, he1⟩ : e ≠ 0 ∧ e ≠ 1 := by simpa using he
    have hpPow : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [termArith, ArithmeticFunction.coe_mk, LSeries.term_of_ne_zero hpPow]
    simp [kC, ArithmeticFunction.coe_mk, ArithmeticFunction.moebius_apply_prime_pow hp he0, he1]
  rw [tsum_eq_sum htail]
  simp [termArith, kC, ArithmeticFunction.coe_mk, LSeries.term_of_ne_zero, hp.ne_zero,
    ArithmeticFunction.moebius_apply_prime hp, hf.map_one]
  <;> ring

lemma g_local (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (p : ℕ) (hp : p.Prime) (s : ℂ) :
    (∑' e : ℕ, termArith (gC f) s (p^e)) = 1 + f p / (p : ℂ)^s := by
  have htail : ∀ e ∉ ({0,1} : Finset ℕ), termArith (gC f) s (p^e) = 0 := by
    intro e he
    have ⟨he0, he1⟩ : e ≠ 0 ∧ e ≠ 1 := by simpa using he
    have hpPow : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [termArith, ArithmeticFunction.coe_mk, LSeries.term_of_ne_zero hpPow]
    simp [gC, absMuC, ArithmeticFunction.coe_mk, ArithmeticFunction.moebius_apply_prime_pow hp he0, he1]
  rw [tsum_eq_sum htail]
  simp [termArith, gC, absMuC, ArithmeticFunction.coe_mk, LSeries.term_of_ne_zero, hp.ne_zero,
    ArithmeticFunction.moebius_apply_prime hp, hf.map_one]
  <;> ring


lemma gk_term_norm_eq (f : ArithmeticFunction ℂ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (gC f) s n‖ = ‖LSeries.term (kC f) s n‖ := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp [gC, kC, absMuC, ArithmeticFunction.coe_mk, norm_mul, Complex.norm_intCast,
      Int.cast_abs, mul_comm]

lemma summableKAtTwice (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p, p.Prime → f p = f p ^ 2) (s : ℂ)
    (hk : LSeriesSummable (kC f) s) : LSeriesSummable (kC f) (2*s) := by
  have hkterm : Summable (fun n => LSeries.term (kC f) s n) := by simpa [LSeriesSummable] using hk
  have ha : Summable (fun n => ‖LSeries.term (kC f) s n‖) := hkterm.norm
  have hsmall : ∀ᶠ n in Filter.cofinite, ‖LSeries.term (kC f) s n‖ < 1 :=
    ha.tendsto_cofinite_zero.eventually (Iio_mem_nhds (by norm_num))
  have hsqSumm : Summable (fun n => ‖LSeries.term (kC f) s n‖ ^ 2) := by
    apply Summable.of_norm_bounded_eventually ha
    filter_upwards [hsmall] with n hn
    have hn0 : 0 ≤ ‖LSeries.term (kC f) s n‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hnormEq (n : ℕ) : ‖LSeries.term (kC f) (2*s) n‖ = ‖LSeries.term (kC f) s n‖ ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.norm_term_eq, if_neg hn, LSeries.norm_term_eq, if_neg hn]
      rw [show (2*s).re = 2*s.re by simp]
      rcases k_norm_zero_or_one f hf hsq n with hzero | hone
      · rw [hzero]
        simp
      · rw [hone]
        have hpow : (n : ℝ) ^ (s.re * 2) = ((n : ℝ) ^ s.re) ^ 2 :=
          Real.rpow_mul_natCast (Nat.cast_nonneg n) s.re 2
        rw [show 2 * s.re = s.re * 2 by ring, hpow]
        have hncast : (n : ℝ) ^ s.re ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _).ne'
        field_simp
  have hnorm2 : Summable (fun n => ‖LSeries.term (kC f) (2*s) n‖) := by
    exact hsqSumm.congr fun n => (hnormEq n).symm
  change Summable (fun n => LSeries.term (kC f) (2*s) n)
  exact (summable_norm_iff).mp hnorm2

lemma mainIdentity (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p, p.Prime → f p = f p ^ 2) (s : ℂ)
    (hk : LSeriesSummable (kC f) s) :
    LSeries (gC f) s * LSeries (kC f) s = LSeries (kC f) (2*s) := by
  have hk2 := summableKAtTwice f hf hsq s hk
  have htermK : Summable (fun n => ‖LSeries.term (kC f) s n‖) := by
    change Summable (fun n => ‖LSeries.term (kC f) s n‖)
    exact (show Summable (fun n => LSeries.term (kC f) s n) from by simpa [LSeriesSummable] using hk).norm
  have htermG : Summable (fun n => ‖LSeries.term (gC f) s n‖) := by
    exact htermK.congr fun n => (gk_term_norm_eq f s n).symm
  have htermK2 : Summable (fun n => ‖LSeries.term (kC f) (2*s) n‖) := by
    change Summable (fun n => LSeries.term (kC f) (2*s) n) at hk2
    exact hk2.norm
  have hEulerK : HasProd (fun p : Nat.Primes => ∑' e : ℕ, termArith (kC f) s (p^e))
      (LSeries (kC f) s) := by
    simpa [termArith, LSeries] using (termArith_mult (kC f) (k_mult f hf) s).eulerProduct_hasProd htermK
  have hEulerG : HasProd (fun p : Nat.Primes => ∑' e : ℕ, termArith (gC f) s (p^e))
      (LSeries (gC f) s) := by
    simpa [termArith, LSeries] using (termArith_mult (gC f) (g_mult f hf) s).eulerProduct_hasProd htermG
  have hEulerK2 : HasProd (fun p : Nat.Primes => ∑' e : ℕ, termArith (kC f) (2*s) (p^e))
      (LSeries (kC f) (2*s)) := by
    simpa [termArith, LSeries] using (termArith_mult (kC f) (k_mult f hf) (2*s)).eulerProduct_hasProd htermK2
  let A : Nat.Primes → ℂ := fun p => ∑' e : ℕ, termArith (gC f) s (p^e)
  let B : Nat.Primes → ℂ := fun p => ∑' e : ℕ, termArith (kC f) s (p^e)
  let C : Nat.Primes → ℂ := fun p => ∑' e : ℕ, termArith (kC f) (2*s) (p^e)
  have hlocal (p : Nat.Primes) : A p * B p = C p := by
    change (∑' e : ℕ, termArith (gC f) s (p^e)) *
      (∑' e : ℕ, termArith (kC f) s (p^e)) =
      ∑' e : ℕ, termArith (kC f) (2*s) (p^e)
    rw [g_local f hf p p.property s, k_local f hf p p.property s,
      k_local f hf p p.property (2*s)]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hpow : (p : ℂ)^(2*s) = ((p : ℂ)^s)^2 := by
      rw [show 2*s = s+s by ring, Complex.cpow_add s s hp0]
      ring
    rw [hpow]
    have hsq' := hsq p p.property
    have hps : (p : ℂ)^s ≠ 0 := (Complex.cpow_ne_zero_iff).2 (Or.inl hp0)
    field_simp [hp0, hps]
    calc
      ((p : ℂ)^s + f p) * ((p : ℂ)^s - f p) =
          ((p : ℂ)^s)^2 - (f p)^2 := by ring
      _ = ((p : ℂ)^s)^2 - f p := by rw [hsq'.symm]
  calc
    LSeries (gC f) s * LSeries (kC f) s = (∏' p, A p) * (∏' p, B p) := by
      rw [← hEulerG.tprod_eq, ← hEulerK.tprod_eq]
    _ = ∏' p, A p * B p := (hEulerG.multipliable.tprod_mul hEulerK.multipliable).symm
    _ = ∏' p, C p := tprod_congr hlocal
    _ = LSeries (kC f) (2*s) := hEulerK2.tprod_eq


theorem statement (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p : ℕ, p.Prime → f p = f p ^ 2)
    {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv
            (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) < (s.re : EReal))
    (hF : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) s ≠ 0) :
    LSeries (fun n => f n * ((|ArithmeticFunction.moebius n| : ℤ) : ℂ)) s
      = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) (2 * s)
        / LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) s := by
  have hk : LSeriesSummable (kC f) s := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    simpa [kC] using hs
  have hcore := mainIdentity f hf hsq s hk
  have hF' : LSeries (kC f) s ≠ 0 := by
    simpa [kC] using hF
  change LSeries (gC f) s =
    LSeries (kC f) (2*s) / LSeries (kC f) s
  rw [← hcore]
  field_simp [hF']
  <;> ring

end Apostol_Ch11_Ex13
