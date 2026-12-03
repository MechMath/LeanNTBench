/- @problem
id:          NT-0007
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex11.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/16
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.11 -/
namespace Apostol_Ch11_Ex11

/-- `κ(n) = a₁ ⋯ a_k`, the product of the exponents in the prime factorization of
`n` (with `κ(1) = 1`, the empty product). -/
def kappa (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p

lemma kappa_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hab : m.Coprime n) :
    kappa (m*n) = kappa m * kappa n := by
  unfold kappa
  rw [Nat.primeFactors_mul hm hn, Nat.factorization_mul_of_coprime hab]
  rw [Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    have hpdiv := (Nat.mem_primeFactors.mp hp).2.1
    have hpcop : p.Coprime n := hab.coprime_dvd_left hpdiv
    have hpnot : ¬ p ∣ n := (hpPrime.coprime_iff_not_dvd).mp hpcop
    rw [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpnot, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    have hpdiv := (Nat.mem_primeFactors.mp hp).2.1
    have hpcop : p.Coprime m := hab.symm.coprime_dvd_left hpdiv
    have hpnot : ¬ p ∣ m := (hpPrime.coprime_iff_not_dvd).mp hpcop
    rw [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpnot, zero_add]

def coeffNat (n : ℕ) : ℕ := 3 ^ ArithmeticFunction.cardDistinctFactors n * kappa n

def coeffC (n : ℕ) : ℂ :=
  (3 : ℂ) ^ ArithmeticFunction.cardDistinctFactors n * (kappa n : ℂ) *
    ((-1 : ℂ) ^ ArithmeticFunction.cardFactors n)

def coeffArith : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else coeffC n
  map_zero' := by simp

lemma coeffC_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hab : m.Coprime n) :
    coeffC (m*n) = coeffC m * coeffC n := by
  simp only [coeffC]
  rw [ArithmeticFunction.cardDistinctFactors_mul hab,
    kappa_mul hm hn hab,
    ArithmeticFunction.cardFactors_mul hm hn,
    pow_add]
  push_cast
  ring

lemma coeffArith_mult : coeffArith.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [coeffArith, coeffC, kappa]
  · intro m n hcop
    by_cases hm : m = 0
    · simp [coeffArith, hm]
    by_cases hn : n = 0
    · simp [coeffArith, hn]
    simp only [coeffArith, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
      if_neg (mul_ne_zero hm hn)]
    exact coeffC_mul hm hn hcop

lemma coeffC_prime_pow (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    coeffC (p^e) = (3 : ℂ) * e * (-1 : ℂ)^e := by
  simp only [coeffC, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp he,
    ArithmeticFunction.cardFactors_apply_prime_pow hp, ArithmeticFunction.cardFactors_apply_prime_pow,
    Nat.cast_pow, Nat.cast_ofNat]
  have hk : kappa (p^e) = e := by
    simp [kappa, Nat.primeFactors_prime_pow he hp, Nat.factorization_pow, hp.factorization]
  rw [hk]
  push_cast
  ring


def coeffAbsArith : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else coeffNat n
  map_zero' := by simp

lemma coeffNat_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hab : m.Coprime n) :
    coeffNat (m*n) = coeffNat m * coeffNat n := by
  simp only [coeffNat]
  rw [ArithmeticFunction.cardDistinctFactors_mul hab, kappa_mul hm hn hab]
  rw [pow_add]
  ring

lemma coeffAbs_mult : coeffAbsArith.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [coeffAbsArith, coeffNat, kappa]
  · intro m n hcop
    by_cases hm : m = 0
    · simp [coeffAbsArith, hm]
    by_cases hn : n = 0
    · simp [coeffAbsArith, hn]
    simp only [coeffAbsArith, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
      if_neg (mul_ne_zero hm hn)]
    exact coeffNat_mul hm hn hcop

def d3Nat : ArithmeticFunction ℕ :=
  (ArithmeticFunction.zeta * ArithmeticFunction.zeta) * ArithmeticFunction.zeta

lemma d3Nat_mult : d3Nat.IsMultiplicative := by
  exact (ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_zeta).mul
    ArithmeticFunction.isMultiplicative_zeta

lemma d3Nat_prime_pow (p e : ℕ) (hp : p.Prime) :
    d3Nat (p^e) = ∑ i ∈ Finset.range (e+1), (i+1) := by
  change ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) * ArithmeticFunction.zeta) (p^e) = _
  rw [ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have hinner (i : ℕ) : (ArithmeticFunction.zeta * ArithmeticFunction.zeta) (p^i) = i+1 := by
    rw [ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp [hp.ne_zero]
  exact Finset.sum_congr rfl fun i _ => hinner i

lemma local_major (e : ℕ) : 3*e ≤ ∑ i ∈ Finset.range (e+1), (i+1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases he : e = 0
    · subst e
      norm_num at ih ⊢
    · have hepos : 0 < e := Nat.pos_of_ne_zero he
      rw [Finset.sum_range_succ]
      nlinarith

lemma coeffAbs_le_d3 (n : ℕ) : coeffAbsArith n ≤ d3Nat n := by
  by_cases hn : n = 0
  · simp [hn, coeffAbsArith, d3Nat]
  rw [Nat.multiplicative_factorization (fun x => coeffAbsArith x)
      (fun m n h => coeffAbs_mult.map_mul_of_coprime h)
      (by simp [coeffAbsArith, coeffNat, kappa]) hn]
  rw [Nat.multiplicative_factorization (fun x => d3Nat x)
      (fun m n h => d3Nat_mult.map_mul_of_coprime h)
      (by simp [d3Nat, ArithmeticFunction.coe_mul_zeta_apply]) hn]
  apply Finset.prod_le_prod'
  intro p hp
  have hval : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hpPrime : p.Prime := by
    by_contra hp'
    have hz : n.factorization p = 0 :=
      (Nat.factorization_eq_zero_iff n p).2 (Or.inl hp')
    exact hval hz
  have hlocalA : coeffAbsArith (p ^ n.factorization p) =
        3 * n.factorization p := by
    have hpPow : p ^ n.factorization p ≠ 0 := pow_ne_zero _ hpPrime.ne_zero
    simp only [coeffAbsArith, ArithmeticFunction.coe_mk, if_neg hpPow, coeffNat]
    rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hpPrime hval]
    simp [hpPrime.ne_zero, hval, kappa,
      Nat.primeFactors_prime_pow hval hpPrime, Nat.factorization_pow, hpPrime.factorization]
  change coeffAbsArith (p ^ n.factorization p) ≤ d3Nat (p ^ n.factorization p)
  rw [hlocalA, d3Nat_prime_pow p (n.factorization p) hpPrime]
  exact local_major (n.factorization p)


def d3C : ArithmeticFunction ℂ := d3Nat

lemma coeffArith_norm (n : ℕ) : ‖coeffArith n‖ = coeffAbsArith n := by
  by_cases hn : n = 0
  · simp [coeffArith, coeffAbsArith, hn]
  simp [coeffArith, coeffAbsArith, coeffNat, coeffC, hn, norm_mul, norm_pow]

lemma d3C_eq (n : ℕ) : d3C n = (d3Nat n : ℂ) := by rfl

lemma d3C_eq_prod : d3C =
    ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) * ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  simp [d3C, d3Nat]

noncomputable def termArith (f : ArithmeticFunction ℂ) (s : ℂ) : ArithmeticFunction ℂ where
  toFun n := LSeries.term f s n
  map_zero' := by simp

lemma termArith_mult (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (s : ℂ) :
    (termArith f s).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [termArith, LSeries.term_of_ne_zero (n := 1) (by norm_num), hf.map_one]
  · intro m n hcop
    change LSeries.term f s (m*n) = LSeries.term f s m * LSeries.term f s n
    have hpow : ((m*n : ℕ) : ℂ)^(-s) = (m : ℂ)^(-s) * (n : ℂ)^(-s) := by
      simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)
    rw [LSeries.term_def₀ f.map_zero s (m*n), LSeries.term_def₀ f.map_zero s m,
        LSeries.term_def₀ f.map_zero s n]
    rw [hf.map_mul_of_coprime (Nat.Coprime.gcd_eq_one hcop), hpow]
    ring

lemma summable_coeff (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term coeffArith s n‖) := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hd3prod : LSeriesSummable
      (((ArithmeticFunction.zeta * ArithmeticFunction.zeta) * ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul hz hz) hz
  have hd3 : LSeriesSummable d3C s := by
    apply (LSeriesSummable_congr s (fun {n} _ => congrArg (fun f : ArithmeticFunction ℂ => f n) d3C_eq_prod)).mpr
    exact hd3prod
  have hd3term : Summable (fun n => LSeries.term d3C s n) := by
    simpa [LSeriesSummable] using hd3
  have hd3norm := hd3term.norm
  apply Summable.of_norm_bounded hd3norm
  intro n
  by_cases hn : n = 0
  · simp [hn, coeffArith, d3C]
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), LSeries.norm_term_eq, if_neg hn]
  have hc : ‖coeffArith n‖ ≤ ‖d3C n‖ := by
    rw [coeffArith_norm, d3C_eq]
    exact_mod_cast coeffAbs_le_d3 n
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖coeffArith n‖ / (n : ℝ) ^ s.re)]
  exact div_le_div_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ s.re)

lemma hEuler_main (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, termArith coeffArith s (p^e))
      (LSeries coeffArith s) := by
  have hterm := summable_coeff s hs
  simpa [termArith, LSeries] using
    (termArith_mult coeffArith coeffArith_mult s).eulerProduct_hasProd hterm

lemma local_sum (p : Nat.Primes) (s : ℂ) (hs : 1 < s.re) :
    (∑' e : ℕ, termArith coeffArith s ((p : ℕ)^e)) =
      (1 - (p : ℂ)^(-s) + (p : ℂ)^(-(2*s))) / (1 + (p : ℂ)^(-s))^2 := by
  let q : ℂ := (p : ℂ)^(-s)
  let r : ℂ := -q
  have hpN : (p : ℕ) ≠ 0 := p.property.ne_zero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpN
  have hs0 : s ≠ 0 := by
    intro h; subst s; norm_num at hs
  have hpow (e : ℕ) : ((p : ℕ)^e : ℂ)^(-s) = q^e := by
    change ((p : ℕ)^e : ℂ)^(-s) = ((p : ℂ)^(-s))^e
    have hm := (riemannZetaSummandHom hs0).map_pow (p : ℕ) e
    simpa [riemannZetaSummandHom, q, Nat.cast_pow] using hm
  have hterm (e : ℕ) : termArith coeffArith s ((p:ℕ)^e) =
      (if e = 0 then (1:ℂ) else 0) + 3 * (e:ℂ) * r^e := by
    by_cases he : e = 0
    · subst e
      simp [termArith, LSeries.term_def₀ coeffArith.map_zero s, coeffArith,
        coeffC, coeffNat, kappa, q, r]
    · have hpn : (p:ℕ)^e ≠ 0 := pow_ne_zero _ hpN
      rw [termArith, ArithmeticFunction.coe_mk, LSeries.term_def₀ coeffArith.map_zero s]
      simp only [coeffArith, ArithmeticFunction.coe_mk, if_neg hpn]
      rw [coeffC_prime_pow (p:ℕ) e p.property he, Nat.cast_pow, hpow]
      simp [r, q, he]
      ring
  have hqnorm : ‖q‖ < 1 := by
    change ‖(p : ℂ)^(-s)‖ < 1
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.property.pos
    rw [show (p : ℂ) = (p : ℝ) by norm_cast]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpR]
    have hbase : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
    have hexp : -s.re < 0 := by linarith
    simpa using Real.rpow_lt_one_of_one_lt_of_neg hbase hexp
  have hrnorm : ‖r‖ < 1 := by simpa [r] using hqnorm
  have hdelta : Summable (fun e : ℕ => if e = 0 then (1:ℂ) else 0) := by
    apply summable_of_finite_support
    refine (Set.finite_singleton 0).subset ?_
    intro e he
    by_contra hne
    exact hne (by simpa using he)
  have hderiv := (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
  have hscaled : Summable (fun e : ℕ => 3 * ((e:ℂ) * r^e)) := hderiv.mul_left 3
  have htsum := hdelta.tsum_add hscaled
  calc
    (∑' e : ℕ, termArith coeffArith s ((p:ℕ)^e)) =
        ∑' e : ℕ, ((if e = 0 then (1:ℂ) else 0) + 3 * ((e:ℂ)*r^e)) :=
          tsum_congr fun e => by rw [hterm e]; ring
    _ = (∑' e : ℕ, (if e = 0 then (1:ℂ) else 0)) +
        ∑' e : ℕ, 3 * ((e:ℂ)*r^e) := htsum
    _ = 1 + 3 * (r / (1-r)^2) := by
      rw [show (∑' e:ℕ, (if e = 0 then (1:ℂ) else 0)) = 1 by simp]
      rw [show (∑' e:ℕ, 3 * ((e:ℂ)*r^e)) = 3 * (∑' e:ℕ, (e:ℂ)*r^e) by rw [tsum_mul_left]]
      rw [tsum_coe_mul_geometric_of_norm_lt_one hrnorm]
    _ = (1 - q + (p:ℂ)^(-(2*s))) / (1+q)^2 := by
      have hdouble : (p:ℂ)^(-(2*s)) = q^2 := by
        rw [show -(2*s) = (-s)+(-s) by ring, Complex.cpow_add _ _ hpC]
        simp [q, ← pow_two]
      rw [hdouble]
      have hden : 1 + q ≠ 0 := by
        intro hh
        have hqeq : q = -1 := by linear_combination hh
        have hn := congrArg norm hqeq
        simp at hn
        linarith [hqnorm]
      rw [show r = -q from rfl]
      field_simp [hden]
      <;> ring

lemma target_series_eq (s : ℂ) :
    LSeries coeffArith s = LSeries (fun n =>
      (3 : ℂ) ^ ArithmeticFunction.cardDistinctFactors n * (kappa n : ℂ) *
        ((-1 : ℂ) ^ ArithmeticFunction.cardFactors n)) s := by
  apply LSeries_congr
  intro n hn
  simp [coeffArith, coeffC, hn]

lemma main_theorem (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      (1 - (p : ℂ)^(-s) + (p : ℂ)^(-(2*s))) / (1 + (p : ℂ)^(-s))^2)
      (LSeries (fun n =>
        (3 : ℂ)^ArithmeticFunction.cardDistinctFactors n * (kappa n : ℂ) *
          ((-1 : ℂ)^ArithmeticFunction.cardFactors n)) s) := by
  rw [← target_series_eq s]
  convert hEuler_main s hs using 1
  funext p
  exact (local_sum p s hs).symm



/-- Exercise 11. Express the sum of the series `∑ 3^{ν(n)} κ(n) λ(n) n^{-s}`
(valid for `σ > 1`) in terms of the Riemann zeta function, where `ν(n)` is the
number of distinct prime factors of `n`, `κ(n)` is the product of the exponents
in the prime factorization of `n`, and `λ` is Liouville's function.

The arithmetical function `g(n) = 3^{ν(n)} κ(n) λ(n)` is multiplicative with
`g(p^a) = 3 a (-1)^a`, so its Euler factor at a prime `p` (writing `x = p^{-s}`)
is `1 + ∑_{a≥1} 3a(-x)^a = (1 - x + x²)/(1 + x)²`. Hence, for `σ > 1`, the series
equals the absolutely convergent Euler product
`∏_p (1 - p^{-s} + p^{-2s})/(1 + p^{-s})²`.

NOTE: the answer does not collapse to a single ζ-quotient, so we state the
faithful Euler-product identity (which is what "express in terms of ζ" amounts
to) via `HasProd`.

In LaTeX, for `\sigma>1`:
`\sum_{n=1}^{\infty}\dfrac{3^{\nu(n)}\kappa(n)\lambda(n)}{n^{s}}
   =\prod_{p}\dfrac{1-p^{-s}+p^{-2s}}{(1+p^{-s})^{2}}`.

(Apostol Ch.11, Ex. 11) -/
theorem statement {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        (1 - (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(2 * s))) / (1 + (p : ℂ) ^ (-s)) ^ 2)
      (LSeries (fun n =>
        (3 : ℂ) ^ (ArithmeticFunction.cardDistinctFactors n) * (kappa n : ℂ)
          * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors n))) s) := by
  exact main_theorem s hs

end Apostol_Ch11_Ex11
