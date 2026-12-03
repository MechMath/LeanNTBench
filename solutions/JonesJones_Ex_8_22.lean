import Mathlib
open scoped BigOperators
open Polynomial
namespace ENT_8_ex22
private theorem nextCoeff_cyclotomic_int {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    (hn : 0 < n) :
    (Polynomial.cyclotomic n R).nextCoeff = -(ArithmeticFunction.moebius n : R) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      rw [Polynomial.cyclotomic_one]
      change Polynomial.nextCoeff (Polynomial.X - Polynomial.C (1 : R)) = -(ArithmeticFunction.moebius 1 : R)
      rw [Polynomial.nextCoeff_X_sub_C]
      simp
    · have hn2 : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.ne_of_gt hn, hn1⟩
      have hmobAll : (∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : R)) = 0 := by
        have hm := congrArg (fun f : ArithmeticFunction R => f n)
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := R))
        change ((↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta : ArithmeticFunction R) n) =
          (1 : ArithmeticFunction R) n at hm
        rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
        simpa [ArithmeticFunction.one_apply, hn1] using hm
      have hcoeffAll : (∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff) = 0 := by
        calc
          (∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff) =
              (∏ i ∈ n.divisors, Polynomial.cyclotomic i R).nextCoeff := by
                symm
                exact Polynomial.Monic.nextCoeff_prod n.divisors (fun i => Polynomial.cyclotomic i R)
                  (by intro i hi; exact Polynomial.cyclotomic.monic i R)
          _ = Polynomial.nextCoeff (Polynomial.X ^ n - 1 : Polynomial R) := by
                rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R]
          _ = 0 := by
                change Polynomial.nextCoeff (Polynomial.X ^ n - Polynomial.C (1 : R)) = 0
                rw [Polynomial.nextCoeff, Polynomial.natDegree_X_pow_sub_C]
                simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
                have hne : n - 1 ≠ n := by omega
                have hidx : n - 1 ≠ 0 := by omega
                simp [hne, hidx]
      let s := n.divisors.erase n
      have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n (Nat.ne_of_gt hn)
      have hmobErase : (∑ i ∈ s, (ArithmeticFunction.moebius i : R)) +
          (ArithmeticFunction.moebius n : R) = 0 := by
        calc
          _ = ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : R) :=
            Finset.sum_erase_add n.divisors (fun i => (ArithmeticFunction.moebius i : R)) hnmem
          _ = 0 := hmobAll
      have hcoeffErase : (∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) +
          (Polynomial.cyclotomic n R).nextCoeff = 0 := by
        calc
          _ = ∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff :=
            Finset.sum_erase_add n.divisors (fun i => (Polynomial.cyclotomic i R).nextCoeff) hnmem
          _ = 0 := hcoeffAll
      have hsum : (∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) =
          -(∑ i ∈ s, (ArithmeticFunction.moebius i : R)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hiD : i ∈ n.divisors := hi'.2
        have hiLt : i < n := by
          have hle : i ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hiD)
          omega
        simpa using ih i hiLt (Nat.pos_of_mem_divisors hiD)
      calc
        (Polynomial.cyclotomic n R).nextCoeff =
            -(∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) :=
          eq_neg_of_add_eq_zero_right hcoeffErase
        _ = ∑ i ∈ s, (ArithmeticFunction.moebius i : R) := by rw [hsum]; simp
        _ = -(ArithmeticFunction.moebius n : R) := eq_neg_of_add_eq_zero_left hmobErase

/-! ### Exercise 8.22 -/

/-- (J&J Ex 8.22)
"Show that $\mu(n)$ is the sum of the primitive complex $n$-th roots of $1$."
(`primitiveRoots n ℂ` is the finset of `z ∈ ℂ` with `z^n = 1` and `z^m ≠ 1`
for `1 ≤ m < n`.) -/
theorem statement (n : ℕ) (hn : 1 ≤ n) :
    ∑ z ∈ primitiveRoots n ℂ, z = (ArithmeticFunction.moebius n : ℂ) := by
  have hroot := Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hc := nextCoeff_cyclotomic_int (R := ℂ) n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hroot,
    Polynomial.prod_X_sub_C_nextCoeff] at hc
  exact neg_injective hc
end ENT_8_ex22
