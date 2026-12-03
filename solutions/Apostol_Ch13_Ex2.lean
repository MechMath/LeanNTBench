/- @problem
id:          NT-0014
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex2.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/23
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.2 -/
namespace Apostol_Ch13_Ex2

/-- The arithmetical function `a(n)` of Exercise 2: `a(n) = 0` unless `n = p^k`
is a prime power, in which case `a(p^k) = 1/k` (with `k` the exponent of the
unique prime `p = minFac n` dividing the prime power `n`). -/
noncomputable def a (n : ℕ) : ℝ :=
  if IsPrimePow n then (1 : ℝ) / (Nat.factorization n (n.minFac)) else 0

/-- The summatory function `A(x) = ∑_{n ≤ x} a(n)`. -/
noncomputable def A (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

private theorem a_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    a (p ^ k) = (1 : ℝ) / k := by
  have hpp : IsPrimePow (p ^ k) := (isPrimePow_pow_iff hk).2 hp.isPrimePow
  simp [a, hpp, hp.pow_minFac hk, hp.factorization_pow]

private theorem A_eq_primePow_sum {x : ℝ} (hx : 0 ≤ x) :
    A x = ∑ k ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊,
      ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k := by
  classical
  let N := ⌊x⌋₊
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp [N, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hA : A x = ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n, a n := by
    rw [A, hIcc]
    symm
    apply Finset.sum_filter_of_ne
    intro n hn han
    by_contra hpp
    simp [a, hpp] at han
  rw [hA, Chebyshev.sum_PrimePow_eq_sum_sum a hx]
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  apply Finset.sum_congr rfl
  intro p hp
  exact a_prime_pow (Finset.mem_filter.mp hp |>.2) hk0

private theorem prime_sum_one (N : ℕ) :
    (∑ p ∈ Finset.Ioc 0 N with p.Prime, (1 : ℝ)) = Nat.primeCounting N := by
  have hcard : ((Finset.Ioc 0 N).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨hp, hpN⟩
      exact ⟨Nat.lt_succ_of_le hp.2, hpN⟩
    · rintro ⟨hpN, hp⟩
      exact ⟨⟨hp.pos, Nat.le_of_lt_succ hpN⟩, hp⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

private theorem A_sub_pi_eq_tail {x : ℝ} (hx : 0 ≤ x)
    (hK : 2 ≤ ⌊Real.log x / Real.log 2⌋₊) :
    A x - (Nat.primeCounting ⌊x⌋₊ : ℝ) =
      ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k := by
  let K := ⌊Real.log x / Real.log 2⌋₊
  let F : ℕ → ℝ := fun k =>
    ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k
  have hA := A_eq_primePow_sum hx
  have hsplit : (∑ k ∈ Finset.Icc 1 K, F k) =
      F 1 + ∑ k ∈ Finset.Icc 2 K, F k := by
    have hmem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hset : (Finset.Icc 1 K).erase 1 = Finset.Icc 2 K := by
      ext k
      simp [Finset.mem_Icc]
      omega
    rw [← Finset.sum_erase_add (Finset.Icc 1 K) F hmem, hset]
    ring
  have hF1 : F 1 = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    dsimp [F]
    simpa [Real.rpow_one, div_one] using prime_sum_one ⌊x⌋₊
  rw [hA]
  change (∑ k ∈ Finset.Icc 1 K, F k) - _ = _
  rw [hsplit, hF1]
  ring

private theorem prime_power_tail_bound {x : ℝ} (hx : Real.exp (Real.exp 2) ≤ x) :
    (∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
      ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k) ≤
      2 * Real.sqrt x * Real.log (Real.log x) := by
  classical
  let y := Real.log x / Real.log 2
  let K := ⌊y⌋₊
  let M := ⌊Real.sqrt x⌋₊
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ Real.exp (Real.exp 2) := by
      exact Real.one_le_exp (by positivity)
    linarith
  have hlogx : Real.exp 2 ≤ Real.log x := by
    calc
      Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := by rw [Real.log_exp]
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have hloglog : 2 ≤ Real.log (Real.log x) := by
    calc
      2 = Real.log (Real.exp 2) := by rw [Real.log_exp]
      _ ≤ Real.log (Real.log x) := Real.log_le_log (by positivity) hlogx
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : 0 < Real.log 2 := by positivity
  have hyge2 : 2 ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hlog2pos]
    nlinarith [Real.add_one_le_exp 2, hlog2hi]
  have hK : 2 ≤ K := Nat.le_floor (by exact_mod_cast hyge2)
  have hMpos : 1 ≤ M := by
    apply Nat.le_floor
    simpa using Real.sqrt_le_sqrt hx1
  have hMle : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hpow (k : ℕ) (hk : 2 ≤ k) : x ^ ((1 : ℝ) / k) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hf : (1 : ℝ) / k ≤ 1 / 2 := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < k)
        (by norm_num : (0 : ℝ) < 2)).2
      nlinarith
    exact hf
  let F : ℕ → ℝ := fun k =>
    ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k
  have hFk (k : ℕ) (hk : 2 ≤ k) : F k ≤ Real.sqrt x / k := by
    let S := (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime
    have hsub : S ⊆ Finset.Ioc 0 M := by
      intro p hp
      have hpm := Finset.mem_filter.mp hp
      rcases Finset.mem_Ioc.mp hpm.1 with ⟨hp0, hpr⟩
      have hpc : (p : ℝ) ≤ ⌊x ^ ((1 : ℝ) / k)⌋₊ := by exact_mod_cast hpr
      have hprpow : 0 ≤ x ^ ((1 : ℝ) / k) := Real.rpow_nonneg (by linarith) _
      have hpbound : (p : ℝ) ≤ Real.sqrt x := by
        calc
          (p : ℝ) ≤ ⌊x ^ ((1 : ℝ) / k)⌋₊ := hpc
          _ ≤ x ^ ((1 : ℝ) / k) := Nat.floor_le hprpow
          _ ≤ Real.sqrt x := hpow k hk
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · exact hpm.2.pos
      · exact Nat.le_floor hpbound
    have hcard : S.card ≤ M := by
      calc
        S.card ≤ (Finset.Ioc 0 M).card := Finset.card_le_card hsub
        _ = M := by simp
    have hcardR : (S.card : ℝ) ≤ Real.sqrt x := by
      exact (Nat.cast_le.mpr hcard).trans hMle
    have hsumconst : F k = (S.card : ℝ) * ((1 : ℝ) / k) := by
      simp [F, S, Finset.sum_const, nsmul_eq_mul]
    calc
      F k = (S.card : ℝ) * ((1 : ℝ) / k) := hsumconst
      _ ≤ Real.sqrt x * ((1 : ℝ) / k) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = Real.sqrt x / k := by ring
  have hsum :
      (∑ k ∈ Finset.Icc 2 K, F k) ≤
        Real.sqrt x * (harmonic K : ℝ) := by
    have hharmonic_sum :
        (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k) = (harmonic K : ℝ) := by
      norm_cast
      simp [harmonic_eq_sum_Icc, div_eq_mul_inv]
    calc
      (∑ k ∈ Finset.Icc 2 K, F k) ≤
          ∑ k ∈ Finset.Icc 2 K, Real.sqrt x / k :=
        Finset.sum_le_sum fun k hk => hFk k (Finset.mem_Icc.mp hk).1
      _ ≤ ∑ k ∈ Finset.Icc 1 K, Real.sqrt x / k :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩) (by
          intro k hk hnot
          positivity)
      _ = Real.sqrt x * (harmonic K : ℝ) := by
        rw [← hharmonic_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
  have hhy : 1 ≤ y := le_trans (by norm_num) hyge2
  have hharm := harmonic_floor_le_one_add_log y hhy
  have hy_le : y ≤ 2 * Real.log x := by
    dsimp [y]
    rw [div_le_iff₀ hlog2pos]
    have hLnonneg : 0 ≤ Real.log x := le_trans (by positivity) hlogx
    have hlogdelta : 0 ≤ Real.log 2 - 1 / 2 := by linarith [hlog2lo]
    nlinarith [mul_nonneg hLnonneg hlogdelta]
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hyge2
  have hlogxpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 2) hlogx
  have hlogy : Real.log y ≤ Real.log (2 * Real.log x) :=
    Real.log_le_log hypos hy_le
  have hlogmul : Real.log (2 * Real.log x) = Real.log 2 + Real.log (Real.log x) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogxpos)]
  have hharmle : (harmonic K : ℝ) ≤ 2 * Real.log (Real.log x) := by
    dsimp [K]
    have hlogy' : Real.log y ≤ Real.log 2 + Real.log (Real.log x) := by
      simpa [hlogmul] using hlogy
    linarith [hharm, hlog2hi, hloglog, hlogy']
  calc
    (∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, (1 : ℝ) / k) =
        ∑ k ∈ Finset.Icc 2 K, F k := by rfl
    _ ≤ Real.sqrt x * (harmonic K : ℝ) := hsum
    _ ≤ 2 * Real.sqrt x * Real.log (Real.log x) := by
      have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith

/-- Exercise 2.  Let `A(x) = ∑_{n ≤ x} a(n)`, where `a(n) = 0` if `n` is not a
prime power and `a(p^k) = 1/k` if `n = p^k`.  Then
`A(x) = π(x) + O(√x · log log x)`.

In LaTeX: with `a(n)=\tfrac1k` for `n=p^k` and `a(n)=0` otherwise,
`A(x)=\sum_{n\le x}a(n)=\pi(x)+O(\sqrt{x}\,\log\log x)` as `x\to\infty`.

(Apostol Ch.13, Ex. 2) -/
theorem statement :
    (fun x : ℝ => A x - (Nat.primeCounting ⌊x⌋₊ : ℝ))
      =O[atTop] fun x : ℝ => Real.sqrt x * Real.log (Real.log x) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2))] with x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hK : 2 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    have hlogx : Real.exp 2 ≤ Real.log x := by
      calc
        Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := by rw [Real.log_exp]
        _ ≤ Real.log x := Real.log_le_log (by positivity) hx
    have hdiv : 2 ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.add_one_le_exp 2]
    exact Nat.le_floor (by exact_mod_cast hdiv)
  have htail := A_sub_pi_eq_tail hx0 hK
  have hbound := prime_power_tail_bound hx
  have hnonneg : 0 ≤ A x - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [htail]
    positivity
  have htarget : 0 ≤ Real.sqrt x * Real.log (Real.log x) := by
    have hlogx : Real.exp 2 ≤ Real.log x := by
      calc
        Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := by rw [Real.log_exp]
        _ ≤ Real.log x := Real.log_le_log (by positivity) hx
    have hloglog : 2 ≤ Real.log (Real.log x) := by
      calc
        2 = Real.log (Real.exp 2) := by rw [Real.log_exp]
        _ ≤ Real.log (Real.log x) := Real.log_le_log (by positivity) hlogx
    positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg htarget]
  rw [htail]
  simpa [mul_assoc] using hbound

end Apostol_Ch13_Ex2
