import Mathlib

open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.1 -/
namespace ENT_9_ex1

/-- **J&J Exercise 9.1(a).** "By a similar informal argument, outline a proof that
$\prod_{p}(1-p^{-s})=\sum_{n=1}^{\infty}\mu(n)/n^{s}$, where $\mu$ is the Möbius
function."

The product is over all primes `p`; `HasProd` records both convergence of the
(unconditional) product and the value.  The chapter works with real `s > 1`
(equation (9.1) defines `ζ(s) = ∑ 1/nˢ` there), so we state the identity for
real `s` with `1 < s`. -/
theorem statement_a (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-(s : ℂ)))
      (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-(s : ℂ))
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n h
    have hμ : (ArithmeticFunction.moebius (m * n) : ℂ) =
        (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ) := by
      exact_mod_cast (ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius h)
    have hp : ((m * n : ℕ) : ℂ) ^ (-(s : ℂ)) =
        (m : ℂ) ^ (-(s : ℂ)) * (n : ℂ) ^ (-(s : ℂ)) := by
      simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-(s : ℂ))
    simp only [f, hμ, hp]
    ring
  have hsum : Summable (fun n => ‖f n‖) := by
    apply (summable_riemannZetaSummand hs').of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    dsimp [f]
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    calc
      ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖(n : ℂ) ^ (-(s : ℂ))‖ ≤
          1 * ‖(n : ℂ) ^ (-(s : ℂ))‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ = ‖riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs') n‖ := by simp [riemannZetaSummandHom]
  have hf0 : f 0 = 0 := by simp [f]
  have he := EulerProduct.eulerProduct_hasProd (f := f) hf1 hmul hsum hf0
  have hsumEq : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s : ℂ) =
      ∑' n, f n := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    simpa [f] using LSeries.term_def₀ (f := fun n => (ArithmeticFunction.moebius n : ℂ))
      (by simp) (s : ℂ) n
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.val ^ e)) =
      1 - (p : ℂ) ^ (-(s : ℂ)) := by
    have hpow (e : ℕ) (he0 : e ≠ 0) :
        (ArithmeticFunction.moebius (p.val ^ e) : ℂ) = if e = 1 then -1 else 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow p.property he0]
      split_ifs <;> norm_num
    have hterms (e : ℕ) : f (p.val ^ e) =
        if e = 0 then 1 else if e = 1 then -(p : ℂ) ^ (-(s : ℂ)) else 0 := by
      cases e with
      | zero => simp [f]
      | succ e =>
        dsimp [f]
        rw [hpow (e + 1) (by omega)]
        by_cases he : e = 0
        · subst e
          simp
        · simp [he]
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [hterms]
      ring
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      have he0 : e ≠ 0 := by intro h; subst e; exact he (by simp)
      have he1 : e ≠ 1 := by intro h; subst e; exact he (by simp)
      simp [hterms, he0, he1]
  convert he using 1
  · ext p
    exact (hfactor p).symm

/-- **J&J Exercise 9.1(b).** "… and hence show that
$\sum_{n=1}^{\infty}\mu(n)/n^{s}=1/\zeta(s)$."  Stated for real `s > 1`, the
range in which Chapter 9 works with `ζ`. -/
theorem statement_b (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s
      = (riemannZeta s)⁻¹ := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := (s : ℂ)) hs'
  have hζ := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs'
  have hne := ArithmeticFunction.LSeries_zeta_ne_zero_of_one_lt_re hs'
  have hmul' : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s : ℂ) *
      LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) (s : ℂ) = 1 := by
    simpa [mul_comm] using hmul
  simpa only [hζ] using (mul_eq_one_iff_eq_inv₀ hne).mp hmul'

end ENT_9_ex1
