/- @problem
id:          NT-0010
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex17.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/19
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.17 -/
namespace Apostol_Ch11_Ex17

/-- Exercise 17. Let `λ_a(n) = ∑_{d|n} d^a λ(d)`, where `λ` is Liouville's
function. Then for `σ > max{1, Re(a) + 1}`:
* `∑ λ_a(n) n^{-s} = ζ(s) ζ(2s - 2a) / ζ(s - a)`, and
* `∑ λ(n) λ_a(n) n^{-s} = ζ(2s) ζ(s - a) / ζ(s)`.

Here `λ(d) = (-1)^Ω(d) = (-1)^(cardFactors d)`, and `λ_a(n)` is inlined as
`∑ d ∈ n.divisors, d^a · (-1)^(cardFactors d)`.

In LaTeX, with `\lambda_a(n)=\sum_{d\mid n}d^{a}\lambda(d)` and
`\sigma>\max\{1,\operatorname{Re}(a)+1\}`:
`\sum_{n=1}^{\infty}\dfrac{\lambda_a(n)}{n^{s}}=\dfrac{\zeta(s)\zeta(2s-2a)}{\zeta(s-a)}`,
`\sum_{n=1}^{\infty}\dfrac{\lambda(n)\lambda_a(n)}{n^{s}}=\dfrac{\zeta(2s)\zeta(s-a)}{\zeta(s)}`.

(Apostol Ch.11, Ex. 17) -/
def lam : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (-1 : ℂ) ^ ArithmeticFunction.cardFactors n
  map_zero' := by simp

lemma lam_mult : lam.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [lam], ?_⟩
  intro m n hm hn hcop
  simp [lam, hm, hn, ArithmeticFunction.cardFactors_mul hm hn, pow_add]

lemma lam_map_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    lam (m*n) = lam m * lam n := by
  simp [lam, hm, hn, ArithmeticFunction.cardFactors_mul hm hn, pow_add]

lemma lam_sq (n : ℕ) (hn : n ≠ 0) : lam n * lam n = 1 := by
  simp only [lam, ArithmeticFunction.coe_mk, if_neg hn]
  calc
    (-1 : ℂ) ^ ArithmeticFunction.cardFactors n * (-1) ^ ArithmeticFunction.cardFactors n =
        (-1 : ℂ) ^ (ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors n) := by
          rw [← pow_add]
    _ = (-1 : ℂ) ^ (2 * ArithmeticFunction.cardFactors n) := by congr 1 <;> omega
    _ = ((-1 : ℂ) ^ 2) ^ ArithmeticFunction.cardFactors n := by rw [pow_mul]
    _ = 1 := by norm_num

noncomputable def lamSummand (z : ℂ) (hz : z ≠ 0) : ℕ →*₀ ℂ where
  toFun n := lam n * (n : ℂ)^(-z)
  map_zero' := by simp [lam, hz]
  map_one' := by simp [lam]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm, lam]
    by_cases hn : n = 0
    · simp [hn, lam]
    simp only [lam, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
      if_neg (mul_ne_zero hm hn)]
    rw [ArithmeticFunction.cardFactors_mul hm hn, pow_add]
    have hpow : ((m*n : ℕ) : ℂ)^(-z) = (m : ℂ)^(-z) * (n : ℂ)^(-z) := by
      simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-z)
    rw [hpow]
    ring

lemma lamSummand_norm (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    ‖lamSummand z hz n‖ = ‖riemannZetaSummandHom hz n‖ := by
  by_cases hn : n = 0
  · simp [lamSummand, hn, riemannZetaSummandHom, Complex.zero_cpow, hz]
  · simp [lamSummand, lam, hn, riemannZetaSummandHom, norm_mul, norm_pow]

lemma lamSummand_tsum (z : ℂ) (hz : z ≠ 0) :
    (∑' n : ℕ, lamSummand z hz n) = LSeries lam z := by
  rw [LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [lamSummand, hn]
  · rw [LSeries.term_of_ne_zero hn]
    simp [lamSummand, lam, hn, Complex.cpow_neg, div_eq_mul_inv, mul_comm]

lemma lamEuler (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => (1 + (p : ℂ)^(-z))⁻¹) (LSeries lam z) := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  have hsum : Summable (‖lamSummand z hz0 ·‖) := by
    rw [show (fun n => ‖lamSummand z hz0 n‖) =
      (fun n => ‖riemannZetaSummandHom hz0 n‖) by funext n; exact lamSummand_norm z hz0 n]
    exact summable_riemannZetaSummand hz
  have hEuler := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have hEuler' : HasProd (fun p : Nat.Primes => (1 + (p : ℂ)^(-z))⁻¹)
      (∑' n : ℕ, lamSummand z hz0 n) := by
    convert hEuler using 1
    ext p
    have hp0 : (p : ℕ) ≠ 0 := p.property.ne_zero
    simp [lamSummand, lam, hp0, ArithmeticFunction.cardFactors_apply_prime p.property]
  simpa only [lamSummand_tsum] using hEuler'

lemma lam_times_zeta (z : ℂ) (hz : 1 < z.re) :
    LSeries lam z * riemannZeta z = riemannZeta (2*z) := by
  have hLam := lamEuler z hz
  have hZeta := riemannZeta_eulerProduct_hasProd hz
  have h2 : 1 < (2*z).re := by simp; linarith
  have hZeta2 := riemannZeta_eulerProduct_hasProd h2
  have hlocal (p : Nat.Primes) :
      (1 + (p:ℂ)^(-z))⁻¹ * (1 - (p:ℂ)^(-z))⁻¹ =
        (1 - (p:ℂ)^(-(2*z)))⁻¹ := by
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hpow : (p:ℂ)^(-(2*z)) = ((p:ℂ)^(-z))^2 := by
      rw [show -(2*z) = (-z) + (-z) by ring, Complex.cpow_add _ _ hp0]
      ring
    rw [hpow]
    field_simp
    <;> ring
  calc
    LSeries lam z * riemannZeta z =
        (∏' p : Nat.Primes, (1 + (p:ℂ)^(-z))⁻¹) *
        (∏' p : Nat.Primes, (1 - (p:ℂ)^(-z))⁻¹) := by
      rw [← hLam.tprod_eq, ← hZeta.tprod_eq]
    _ = ∏' p : Nat.Primes,
          (1 + (p:ℂ)^(-z))⁻¹ * (1 - (p:ℂ)^(-z))⁻¹ :=
      (hLam.multipliable.tprod_mul hZeta.multipliable).symm
    _ = ∏' p : Nat.Primes, (1 - (p:ℂ)^(-(2*z)))⁻¹ := tprod_congr hlocal
    _ = riemannZeta (2*z) := hZeta2.tprod_eq


noncomputable def powSeq (a : ℂ) : ℕ → ℂ := fun n => (n : ℂ)^a
noncomputable def twistLam (a : ℂ) : ℕ → ℂ := fun n => lam n * powSeq a n
noncomputable def coeffA (a : ℂ) : ℕ → ℂ := fun n => ∑ d ∈ n.divisors,
  (d : ℂ)^a * ((-1 : ℂ)^ArithmeticFunction.cardFactors d)
noncomputable def coeffB (a : ℂ) : ℕ → ℂ := fun n =>
  ((-1 : ℂ)^ArithmeticFunction.cardFactors n) * coeffA a n
def oneSeq : ℕ → ℂ := fun _ => 1

lemma lam_norm (n : ℕ) (hn : n ≠ 0) : ‖lam n‖ = 1 := by
  simp [lam, hn, norm_pow]

lemma powSeq_norm (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖powSeq a n‖ = (n : ℝ)^a.re := by
  rw [powSeq, show (n : ℂ) = (n : ℝ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]

lemma twistLam_norm (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖twistLam a n‖ = (n : ℝ)^a.re := by
  simp [twistLam, lam_norm n hn, powSeq_norm a hn]

lemma summable_twistLam (a s : ℂ) (hs : a.re + 1 < s.re) : LSeriesSummable (twistLam a) s := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := a.re + 1) hs
  refine ⟨1, ?_⟩
  intro n hn
  rw [twistLam_norm a hn]
  rw [show a.re = (a.re + 1) - 1 by ring]
  simp

lemma summable_powSeq (a s : ℂ) (hs : a.re + 1 < s.re) : LSeriesSummable (powSeq a) s := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := a.re + 1) hs
  refine ⟨1, ?_⟩
  intro n hn
  rw [powSeq_norm a hn]
  rw [show a.re = (a.re + 1) - 1 by ring]
  simp

lemma shift_twistLam (a s : ℂ) :
    LSeries (twistLam a) s = LSeries lam (s-a) := by
  rw [LSeries, LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, twistLam, lam, powSeq]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [twistLam, powSeq, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  congr 1 <;> ring

lemma shift_powSeq (a s : ℂ) :
    LSeries (powSeq a) s = LSeries (fun _ : ℕ => (1:ℂ)) (s-a) := by
  rw [LSeries, LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, powSeq]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [powSeq, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  congr 1 <;> ring

lemma coeffA_conv (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    coeffA a n = (twistLam a ⍟ oneSeq) n := by
  change coeffA a n = (LSeries.convolution (twistLam a) oneSeq) n
  rw [LSeries.convolution_def]
  change coeffA a n = ∑ p ∈ n.divisorsAntidiagonal, twistLam a p.1 * oneSeq p.2
  rw [Nat.sum_divisorsAntidiagonal (fun d q => twistLam a d * oneSeq q)]
  simp only [coeffA]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd0 : d ≠ 0 := by
    intro h; subst d
    exact hn (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hd).1)
  simp [twistLam, powSeq, oneSeq, lam, hd0]
  ring

lemma coeffB_conv (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    coeffB a n = (powSeq a ⍟ lam) n := by
  change coeffB a n = (LSeries.convolution (powSeq a) lam) n
  rw [LSeries.convolution_def]
  change coeffB a n = ∑ p ∈ n.divisorsAntidiagonal, powSeq a p.1 * lam p.2
  rw [Nat.sum_divisorsAntidiagonal (fun d q => powSeq a d * lam q)]
  simp only [coeffB, coeffA]
  have hfac (d : ℕ) (hd : d ∈ n.divisors) :
      ((-1 : ℂ)^ArithmeticFunction.cardFactors n) *
        ((-1 : ℂ)^ArithmeticFunction.cardFactors d) = lam (n / d) := by
    have hd0 : d ≠ 0 := by
      intro h; subst d
      exact hn (Nat.eq_zero_of_zero_dvd ((Nat.mem_divisors.mp hd).1))
    have hq0 : n / d ≠ 0 := by
      exact ne_of_gt (Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1)
        (Nat.pos_of_ne_zero hd0))
    have hmul : lam n = lam d * lam (n/d) := by
      exact (congrArg lam (Nat.mul_div_cancel' ((Nat.mem_divisors.mp hd).1)).symm).trans
        (lam_map_mul hd0 hq0)
    calc
      ((-1 : ℂ)^ArithmeticFunction.cardFactors n) *
          ((-1 : ℂ)^ArithmeticFunction.cardFactors d) = lam n * lam d := by
            simp [lam, hn, hd0]
      _ = lam (n/d) := by
        rw [hmul]
        calc
          lam d * lam (n/d) * lam d = (lam d * lam d) * lam (n/d) := by ring
          _ = lam (n/d) := by rw [lam_sq d hd0]; simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  calc
    ((-1 : ℂ)^ArithmeticFunction.cardFactors n) *
        ((d : ℂ)^a * ((-1 : ℂ)^ArithmeticFunction.cardFactors d)) =
        (d : ℂ)^a * (((-1 : ℂ)^ArithmeticFunction.cardFactors n) *
          ((-1 : ℂ)^ArithmeticFunction.cardFactors d)) := by ring
    _ = (d : ℂ)^a * lam (n/d) := by rw [hfac d hd]
    _ = powSeq a d * lam (n/d) := rfl

lemma mainIdentities (a s : ℂ) (hs : max 1 (a.re + 1) < s.re) :
    (LSeries (coeffA a) s = riemannZeta s * riemannZeta (2*s-2*a) / riemannZeta (s-a)) ∧
    (LSeries (coeffB a) s = riemannZeta (2*s) * riemannZeta (s-a) / riemannZeta s) := by
  have hs1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hsa : a.re + 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hz : 1 < (s-a).re := by simp; linarith
  have hLamS : LSeriesSummable lam s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by simpa [lam_norm n hn]) hs1
  have hLamZ : LSeriesSummable lam (s-a) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by simpa [lam_norm n hn]) hz
  have hOneS : LSeriesSummable oneSeq s := by
    simpa [oneSeq] using (LSeriesSummable_one_iff.mpr hs1)
  have hTwist : LSeriesSummable (twistLam a) s := summable_twistLam a s hsa
  have hPow : LSeriesSummable (powSeq a) s := summable_powSeq a s hsa
  have hConvA := LSeries_convolution' hTwist hOneS
  have hConvB := LSeries_convolution' hPow hLamS
  have hA : LSeries (coeffA a) s = LSeries (twistLam a ⍟ oneSeq) s :=
    LSeries_congr (fun {n} hn => coeffA_conv a hn) s
  have hB : LSeries (coeffB a) s = LSeries (powSeq a ⍟ lam) s :=
    LSeries_congr (fun {n} hn => coeffB_conv a hn) s
  have hShiftTw := shift_twistLam a s
  have hShiftPow := shift_powSeq a s
  have hShiftPow' : LSeries (powSeq a) s = LSeries oneSeq (s-a) := by
    simpa [oneSeq] using hShiftPow
  have hZetaS : LSeries oneSeq s = riemannZeta s := by
    simpa [oneSeq] using LSeries_one_eq_riemannZeta hs1
  have hZetaZ : LSeries oneSeq (s-a) = riemannZeta (s-a) := by
    simpa [oneSeq] using LSeries_one_eq_riemannZeta hz
  have hLamRatioZ : LSeries lam (s-a) * riemannZeta (s-a) = riemannZeta (2*(s-a)) :=
    lam_times_zeta (s-a) hz
  have hLamRatioS : LSeries lam s * riemannZeta s = riemannZeta (2*s) :=
    lam_times_zeta s hs1
  have hZnonzero : riemannZeta (s-a) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
  have hSnonzero : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  constructor
  · rw [hA, hConvA, hShiftTw, hZetaS]
    field_simp [hZnonzero]
    simpa only [show 2*(s-a)=(s-a)*2 by ring] using hLamRatioZ
  · rw [hB, hConvB, hShiftPow', hZetaZ]
    field_simp [hSnonzero]
    simpa only [show 2*s=s*2 by ring] using hLamRatioS


theorem statement (a : ℂ) {s : ℂ} (hs : max 1 (a.re + 1) < s.re) :
    (LSeries (fun n => ∑ d ∈ n.divisors,
        (d : ℂ) ^ a * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors d))) s
      = riemannZeta s * riemannZeta (2 * s - 2 * a) / riemannZeta (s - a)) ∧
    (LSeries (fun n => ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors n))
        * ∑ d ∈ n.divisors,
            (d : ℂ) ^ a * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors d))) s
      = riemannZeta (2 * s) * riemannZeta (s - a) / riemannZeta s) := by
  simpa [coeffA, coeffB] using mainIdentities a s hs

end Apostol_Ch11_Ex17
