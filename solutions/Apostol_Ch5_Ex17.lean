/- @problem
id:          NT-0031
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex17.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/40
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 17 -/

namespace Apostol_Ch5_Ex17

open scoped BigOperators

/-- **Exercise 17** (Apostol Ch.5, Ex. 17).
Let `f` be an integer-valued arithmetical function such that
`f(m + n) ≡ f(n) (mod m)` for all `m ≥ 1`, `n ≥ 1`.  Let `g(n)` be the number of
values (including repetitions) of `f(1), f(2), …, f(n)` divisible by `n`, and let
`h(n)` be the number of these values relatively prime to `n`.  Prove that
`h(n) = n ∑_{d ∣ n} μ(d) g(d)/d`.

Formalization: `g n` and `h n` are recorded as `ℤ`-valued counting functions
(`g n = #{k ∈ [1,n] : n ∣ f k}`, `h n = #{k ∈ [1,n] : gcd(f k, n) = 1}`); the
quotient `g(d)/d` is RATIONAL division and the identity is stated over `ℚ` (the
individual terms `g(d)/d` need not be integers, even though the whole sum is). -/
theorem statement (f : ℕ → ℤ)
    (hf : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m + n) ≡ f n [ZMOD (m : ℤ)])
    (g h : ℕ → ℤ)
    (hg : ∀ n, g n = ({k ∈ Finset.Icc 1 n | (n : ℤ) ∣ f k}.card : ℤ))
    (hh : ∀ n, h n = ({k ∈ Finset.Icc 1 n | Int.gcd (f k) (n : ℤ) = 1}.card : ℤ)) :
    ∀ n, 1 ≤ n →
      (h n : ℚ) = (n : ℚ) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℚ) * ((g d : ℚ) / (d : ℚ)) := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn

  -- Divisibility of the values of `f` is periodic with the same modulus.
  have hperiodic (d : ℕ) (hd : 0 < d) :
      Function.Periodic (fun k : ℕ => (d : ℤ) ∣ f (k + 1)) d := by
    intro k
    have hm := hf d (k + 1) hd (Nat.succ_le_succ (Nat.zero_le k))
    simpa [add_assoc, add_comm, add_left_comm] using hm.dvd_iff

  have count_mul_periodic (p : ℕ → Prop) [DecidablePred p] (d q : ℕ)
      (hp : Function.Periodic p d) :
      Nat.count p (q * d) = q * Nat.count p d := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.count_add, ih]
      have heq : (fun k => p (q * d + k)) = p := by
        funext k
        simpa [nsmul_eq_mul, add_comm] using hp.nsmul q k
      have hc : Nat.count (fun k => p (q * d + k)) d = Nat.count p d := by
        congr 1
      rw [hc, Nat.succ_mul]

  have card_Icc_as_count (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
      ({k ∈ Finset.Icc 1 m | P k}.card) = Nat.count (fun k => P (k + 1)) m := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_bij (fun k _ => k - 1)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range]
      have hki := (Finset.mem_filter.mp hk).1
      have hkI := Finset.mem_Icc.mp hki
      refine ⟨by omega, ?_⟩
      simpa [Nat.sub_add_cancel hkI.1] using (Finset.mem_filter.mp hk).2
    · intro a ha b hb hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k + 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hk.2⟩
      · omega

  have hcount (d : ℕ) (hdn : d ∣ n) (hd : 0 < d) :
      ({k ∈ Finset.Icc 1 n | (d : ℤ) ∣ f k}.card : ℚ) =
        (n : ℚ) / d * (g d : ℚ) := by
    obtain ⟨q, rfl⟩ := hdn
    rw [card_Icc_as_count]
    rw [mul_comm d q, count_mul_periodic _ d q (hperiodic d hd), hg]
    rw [card_Icc_as_count]
    push_cast
    field_simp

  have mobius_indicator (a : ℕ) :
      (if Nat.gcd a n = 1 then (1 : ℚ) else 0) =
        ∑ d ∈ n.divisors,
          if d ∣ a then (ArithmeticFunction.moebius d : ℚ) else 0 := by
    rw [← Finset.sum_filter]
    have heq : {d ∈ n.divisors | d ∣ a} = (Nat.gcd a n).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdn, _⟩, hda⟩
        exact ⟨Nat.dvd_gcd hda hdn, Nat.gcd_ne_zero_right hn0⟩
      · rintro ⟨hdg, _⟩
        exact ⟨⟨(Nat.dvd_gcd_iff.mp hdg).2, hn0⟩,
          (Nat.dvd_gcd_iff.mp hdg).1⟩
    rw [heq]
    have hmu :
        (∑ d ∈ (Nat.gcd a n).divisors,
          (ArithmeticFunction.moebius d : ℚ)) =
            if Nat.gcd a n = 1 then 1 else 0 := by
      exact_mod_cast (show
        (∑ d ∈ (Nat.gcd a n).divisors, ArithmeticFunction.moebius d) =
          if Nat.gcd a n = 1 then 1 else 0 by
        have hm := DFunLike.congr_fun
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ))
          (Nat.gcd a n)
        rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
        simpa using hm)
    exact hmu.symm

  rw [hh]
  push_cast
  rw [← Finset.sum_boole]
  calc
    (∑ k ∈ Finset.Icc 1 n,
        if Int.gcd (f k) (n : ℤ) = 1 then (1 : ℚ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
        if (d : ℤ) ∣ f k then (ArithmeticFunction.moebius d : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Int.gcd_eq_natAbs, Int.natAbs_natCast,
            mobius_indicator (f k).natAbs]
          apply Finset.sum_congr rfl
          intro d _
          exact if_congr Int.natCast_dvd.symm rfl rfl
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) *
        ({k ∈ Finset.Icc 1 n | (d : ℤ) ∣ f k}.card : ℚ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_filter]
          simp [mul_comm]
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) *
        ((n : ℚ) / d * (g d : ℚ)) := by
          apply Finset.sum_congr rfl
          intro d hdmem
          rw [hcount d (Nat.dvd_of_mem_divisors hdmem)
            (Nat.pos_of_mem_divisors hdmem)]
    _ = (n : ℚ) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℚ) * ((g d : ℚ) / (d : ℚ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hdmem
          have hd0 : (d : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_mem_divisors hdmem))
          field_simp

end Apostol_Ch5_Ex17

#print axioms Apostol_Ch5_Ex17.statement
