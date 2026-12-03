/- @problem
id:          NT-0377
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P437.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P437_Ex2.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_c_three, statement_c_four
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/386
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.AnalyticNumberTheory.Stieltjes


/- Proof development for NT-0376. The definitions below reproduce the benchmark interface. -/
namespace NT0376Work

open Finset

noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

noncomputable def Dk (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

theorem Dk_eq_floor (k : ℕ) (x : ℝ) :
    Dk k x = Dk k (⌊x⌋₊ : ℝ) := by
  simp [Dk]

private def coeff : ℕ → ArithmeticFunction ℕ
  | 0 => ArithmeticFunction.zeta
  | k + 1 => ArithmeticFunction.zeta * coeff k

private theorem dk_eq_coeff (k n : ℕ) (hn : n ≠ 0) : dk (k + 1) n = coeff k n := by
  induction k generalizing n with
  | zero => simp [dk, coeff, ArithmeticFunction.zeta, hn]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega, dk, coeff,
      ArithmeticFunction.zeta_mul_apply]
    exact Finset.sum_congr rfl (fun l hl =>
      ih l (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl)
        (Nat.pos_of_ne_zero hn))))

private theorem coeff_zero (k : ℕ) : coeff k 0 = 0 := by
  induction k with
  | zero => simp [coeff]
  | succ k ih => simp [coeff]

private theorem dk_zero (k : ℕ) : dk (k + 2) 0 = 0 := by
  simp [dk]

private theorem sum_dk_succ (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, dk (k + 2) n) =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), dk (k + 1) m := by
  calc
    (∑ n ∈ Ioc 0 N, dk (k + 2) n) =
        ∑ n ∈ Ioc 0 N, (ArithmeticFunction.zeta * coeff k) n := by
      apply sum_congr rfl
      intro n hn
      rw [show k + 2 = (k + 1) + 1 by omega,
        dk_eq_coeff (k + 1) n (Nat.ne_of_gt (mem_Ioc.mp hn).1), coeff]
    _ = ∑ d ∈ Ioc 0 N, ArithmeticFunction.zeta d *
          (∑ m ∈ Ioc 0 (N / d), coeff k m) := by
      exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum _ _ N
    _ = ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), dk (k + 1) m := by
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (mem_Ioc.mp hd).1), one_mul]
      exact sum_congr rfl (fun m hm =>
        (dk_eq_coeff k m (Nat.ne_of_gt (mem_Ioc.mp hm).1)).symm)

/- An asymmetric hyperbola split, used with cutoffs of sizes N^(1/k)
   and N^(1-1/k). -/
private theorem hyperbola_pairs (N a b : ℕ) (f g : ℕ → ℝ)
    (hcover : ∀ d n : ℕ, d * n ≤ N → d ≤ a ∨ n ≤ b)
    (hab : a * b ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N, f p.1 * g p.2) =
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ a,
        f p.1 * g p.2) +
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ b,
        f p.1 * g p.2) -
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ a ∧ p.2 ≤ b,
        f p.1 * g p.2) := by
  classical
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hprod : p.1 * p.2 ≤ N
  · rcases hcover p.1 p.2 hprod with hleft | hright
    · by_cases hright : p.2 ≤ b <;> simp [hprod, hleft, hright]
    · by_cases hleft : p.1 ≤ a <;> simp [hprod, hleft, hright]
  · by_cases hleft : p.1 ≤ a
    · by_cases hright : p.2 ≤ b
      · exact (hprod ((Nat.mul_le_mul hleft hright).trans hab)).elim
      · simp [hprod, hleft, hright]
    · by_cases hright : p.2 ≤ b <;> simp [hprod, hleft, hright]

private theorem quotient_cover (N a : ℕ) (ha : 0 < a) :
    ∀ d n : ℕ, d * n ≤ N → d ≤ a ∨ n ≤ N / a := by
  intro d n hprod
  by_contra! h
  have hdiv : a * n ≤ N := (Nat.mul_le_mul_right n h.1.le).trans hprod
  have hn : n ≤ N / a := (Nat.le_div_iff_mul_le ha).2 (by
    simpa [mul_comm] using hdiv)
  omega

private theorem pair_sum_left (N a : ℕ) (f g : ℕ → ℝ) (ha : a ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ a,
      f p.1 * g p.2) =
      ∑ d ∈ Ioc 0 a, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
  rw [sum_filter, sum_product]
  have hfactor (d n : ℕ) :
      (if d * n ≤ N ∧ d ≤ a then f d * g n else 0) =
        if d ≤ a then (if d * n ≤ N then f d * g n else 0) else 0 := by
    by_cases hd : d ≤ a <;> by_cases hp : d * n ≤ N <;> simp [hd, hp]
  simp_rw [hfactor]
  calc
    (∑ d ∈ Ioc 0 N,
        ∑ n ∈ Ioc 0 N,
          if d ≤ a then (if d * n ≤ N then f d * g n else 0) else 0) =
      ∑ d ∈ Ioc 0 N,
        if d ≤ a then f d * ∑ n ∈ Ioc 0 (N / d), g n else 0 := by
      apply sum_congr rfl
      intro d hd
      by_cases hda : d ≤ a
      · simp only [if_pos hda, ← sum_filter, ← mul_sum]
        congr 1
        apply sum_congr
        · ext n
          simp only [mem_filter, mem_Ioc]
          constructor
          · intro ⟨hn, hprod⟩
            exact ⟨hn.1, (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).2
              (by simpa [mul_comm] using hprod)⟩
          · intro ⟨hn, hdiv⟩
            exact ⟨⟨hn, (le_trans hdiv (Nat.div_le_self N d))⟩,
              by simpa [mul_comm] using
                (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).1 hdiv⟩
        · intro n hn
          rfl
      · simp [hda]
    _ = ∑ d ∈ Ioc 0 a, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc]
      omega

private theorem pair_sum_right (N b : ℕ) (f g : ℕ → ℝ) (hb : b ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ b,
      f p.1 * g p.2) =
      ∑ n ∈ Ioc 0 b, g n * ∑ d ∈ Ioc 0 (N / n), f d := by
  have hswap :
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ b,
        f p.1 * g p.2) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ b,
        g p.1 * f p.2 := by
    simp only [sum_filter, sum_product]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro d hd
    simp only [mul_comm d n]
    ring
  rw [hswap]
  exact pair_sum_left N b g f hb

private theorem pair_sum_overlap (N a b : ℕ) (f g : ℕ → ℝ)
    (ha : a ≤ N) (hb : b ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ a ∧ p.2 ≤ b,
      f p.1 * g p.2) =
      (∑ d ∈ Ioc 0 a, f d) * (∑ n ∈ Ioc 0 b, g n) := by
  have hsets : ((Ioc 0 N ×ˢ Ioc 0 N).filter
      (fun p => p.1 ≤ a ∧ p.2 ≤ b)) = Ioc 0 a ×ˢ Ioc 0 b := by
    ext p
    simp only [mem_filter, mem_product, mem_Ioc]
    omega
  rw [hsets, sum_product, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]

private theorem pair_sum_all (N : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, f d * ∑ n ∈ Ioc 0 (N / d), g n) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N,
        f p.1 * g p.2 := by
  have hsets : ((Ioc 0 N ×ˢ Ioc 0 N).filter
      (fun p => p.1 * p.2 ≤ N)) =
      (Ioc 0 N ×ˢ Ioc 0 N).filter
        (fun p => p.1 * p.2 ≤ N ∧ p.1 ≤ N) := by
    ext p
    simp only [mem_filter, mem_product, mem_Ioc]
    tauto
  rw [hsets]
  exact (pair_sum_left N N f g le_rfl).symm

private theorem hyperbola_identity (N a b : ℕ) (f g : ℕ → ℝ)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a * b ≤ N)
    (hcover : ∀ d n : ℕ, d * n ≤ N → d ≤ a ∨ n ≤ b) :
    (∑ d ∈ Ioc 0 N, f d * ∑ n ∈ Ioc 0 (N / d), g n) =
      (∑ d ∈ Ioc 0 a, f d * ∑ n ∈ Ioc 0 (N / d), g n) +
      (∑ n ∈ Ioc 0 b, g n * ∑ d ∈ Ioc 0 (N / n), f d) -
      (∑ d ∈ Ioc 0 a, f d) * (∑ n ∈ Ioc 0 b, g n) := by
  rw [pair_sum_all, hyperbola_pairs N a b f g hcover hab,
    pair_sum_left N a f g ha, pair_sum_right N b f g hb,
    pair_sum_overlap N a b f g ha hb]

private theorem generalized_divisor_hyperbola (k N a b : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a * b ≤ N)
    (hcover : ∀ d n : ℕ, d * n ≤ N → d ≤ a ∨ n ≤ b) :
    (∑ n ∈ Ioc 0 N, (dk (k + 2) n : ℝ)) =
      (∑ d ∈ Ioc 0 a, ∑ m ∈ Ioc 0 (N / d), (dk (k + 1) m : ℝ)) +
      (∑ n ∈ Ioc 0 b, (dk (k + 1) n : ℝ) * ((N / n : ℕ) : ℝ)) -
      (a : ℝ) * (∑ n ∈ Ioc 0 b, (dk (k + 1) n : ℝ)) := by
  have hrec := congrArg (Nat.cast : ℕ → ℝ) (sum_dk_succ k N)
  simp only [Nat.cast_sum] at hrec
  rw [hrec]
  have h := hyperbola_identity N a b
    (fun _ : ℕ => (1 : ℝ)) (fun n => (dk (k + 1) n : ℝ))
    ha hb hab hcover
  simp only [one_mul] at h
  have hone (M : ℕ) : (∑ d ∈ Ioc 0 M, (1 : ℝ)) = M := by simp
  simp only [hone] at h
  exact h

theorem generalized_divisor_quotient_hyperbola (k N a : ℕ)
    (ha0 : 0 < a) (haN : a ≤ N) :
    (∑ n ∈ Ioc 0 N, (dk (k + 2) n : ℝ)) =
      (∑ d ∈ Ioc 0 a, ∑ m ∈ Ioc 0 (N / d), (dk (k + 1) m : ℝ)) +
      (∑ n ∈ Ioc 0 (N / a),
        (dk (k + 1) n : ℝ) * ((N / n : ℕ) : ℝ)) -
      (a : ℝ) * (∑ n ∈ Ioc 0 (N / a), (dk (k + 1) n : ℝ)) := by
  apply generalized_divisor_hyperbola k N a (N / a) haN (Nat.div_le_self N a)
  · exact Nat.mul_div_le N a
  · exact quotient_cover N a ha0

theorem Dk_at_nat (k N : ℕ) :
    Dk k N = ∑ n ∈ Ioc 0 N, (dk k n : ℝ) := by
  simp only [Dk, Nat.floor_natCast]
  have hs : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hs]

private theorem Dk_floor (k : ℕ) (x : ℝ) :
    Dk k x = Dk k ⌊x⌋₊ := by
  simp [Dk]

/- The elementary induction also needs a uniform majorant for the summatory
   functions.  Keeping the harmonic number in the intermediate statement makes
   the convolution induction exact enough to be painless. -/
private theorem sum_dk_le_harmonic_pow (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (dk (k + 1) n : ℝ)) ≤
      (N : ℝ) * ((((harmonic N : ℚ) : ℝ)) ^ k) := by
  induction k generalizing N with
  | zero =>
      simp only [dk, pow_zero, mul_one]
      simp
  | succ k ih =>
      have hrec := congrArg (Nat.cast : ℕ → ℝ) (sum_dk_succ k N)
      simp only [Nat.cast_sum] at hrec
      rw [hrec]
      calc
        (∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), (dk (k + 1) m : ℝ))
            ≤ ∑ d ∈ Ioc 0 N,
                ((N / d : ℕ) : ℝ) * ((((harmonic (N / d) : ℚ) : ℝ)) ^ k) := by
              exact sum_le_sum fun d _ => ih (N / d)
        _ ≤ ∑ d ∈ Ioc 0 N,
                ((N : ℝ) * ((((harmonic N : ℚ) : ℝ)) ^ k)) * (d : ℝ)⁻¹ := by
              apply sum_le_sum
              intro d hd
              have hd0 : 0 < d := (mem_Ioc.mp hd).1
              have hdN : d ≤ N := (mem_Ioc.mp hd).2
              have hdiv : (((N / d : ℕ) : ℝ)) ≤ (N : ℝ) * (d : ℝ)⁻¹ := by
                rw [← div_eq_mul_inv]
                exact Nat.cast_div_le
              have hharm : (((harmonic (N / d) : ℚ) : ℝ)) ≤
                  (((harmonic N : ℚ) : ℝ)) := by
                simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
                  Rat.cast_natCast]
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · exact Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
                · intro n _ _
                  positivity
              have hharm0 : 0 ≤ (((harmonic (N / d) : ℚ) : ℝ)) := by
                simpa [harmonic_eq_sum_Icc] using
                  (Finset.sum_nonneg (s := Icc 1 (N / d))
                    (f := fun n : ℕ => ((n : ℝ))⁻¹) (fun n hn => by positivity))
              have hharmN0 : 0 ≤ (((harmonic N : ℚ) : ℝ)) := by
                simpa [harmonic_eq_sum_Icc] using
                  (Finset.sum_nonneg (s := Icc 1 N)
                    (f := fun n : ℕ => ((n : ℝ))⁻¹) (fun n hn => by positivity))
              calc
                ((N / d : ℕ) : ℝ) * (((harmonic (N / d) : ℚ) : ℝ) ^ k)
                    ≤ ((N : ℝ) * (d : ℝ)⁻¹) *
                        (((harmonic (N / d) : ℚ) : ℝ) ^ k) :=
                      mul_le_mul_of_nonneg_right hdiv (pow_nonneg hharm0 k)
                _ ≤ ((N : ℝ) * (d : ℝ)⁻¹) *
                        (((harmonic N : ℚ) : ℝ) ^ k) := by
                      gcongr
                _ = ((N : ℝ) * (((harmonic N : ℚ) : ℝ) ^ k) * (d : ℝ)⁻¹) := by
                      ring
        _ = (N : ℝ) * ((((harmonic N : ℚ) : ℝ)) ^ (k + 1)) := by
              rw [← Finset.mul_sum]
              simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
                Rat.cast_natCast]
              have hs : Ioc 0 N = Icc 1 N := by
                ext n
                simp only [mem_Ioc, mem_Icc]
                omega
              rw [hs]
              ring

theorem sum_dk_le_log_pow (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (dk (k + 1) n : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  refine (sum_dk_le_harmonic_pow k N).trans ?_
  have hH : (((harmonic N : ℚ) : ℝ)) ≤ 1 + Real.log N := by
    exact harmonic_le_one_add_log N
  have hH0 : 0 ≤ (((harmonic N : ℚ) : ℝ)) := by
    simpa [harmonic_eq_sum_Icc] using
      (Finset.sum_nonneg (s := Icc 1 N)
        (f := fun n : ℕ => ((n : ℝ))⁻¹) (fun n hn => by positivity))
  have hlog0 : 0 ≤ 1 + Real.log N := by
    by_cases hN : N = 0
    · simp [hN]
    · have : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
      positivity
  gcongr

/-- The exact square-root hyperbola formula for the base case `d₂`. -/
theorem divisor_two_square_hyperbola (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (dk 2 n : ℝ)) =
      2 * (∑ d ∈ Ioc 0 (Nat.sqrt N), ((N / d : ℕ) : ℝ)) -
        ((Nat.sqrt N : ℕ) : ℝ) ^ 2 := by
  let a := Nat.sqrt N
  have haN : a ≤ N := Nat.sqrt_le_self N
  have haa : a * a ≤ N := Nat.sqrt_le N
  have hcover : ∀ d n : ℕ, d * n ≤ N → d ≤ a ∨ n ≤ a := by
    intro d n hdn
    by_contra h
    push Not at h
    have hmul : (a + 1) * (a + 1) ≤ d * n :=
      Nat.mul_le_mul (Nat.succ_le_of_lt h.1) (Nat.succ_le_of_lt h.2)
    exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt N)) (hmul.trans hdn)
  have h := generalized_divisor_hyperbola 0 N a a haN haN haa hcover
  have h' :
      (∑ n ∈ Ioc 0 N, (dk 2 n : ℝ)) =
        (∑ d ∈ Ioc 0 a, ((N / d : ℕ) : ℝ)) +
        (∑ d ∈ Ioc 0 a, ((N / d : ℕ) : ℝ)) -
        (a : ℝ) * a := by
    simpa [dk, Nat.card_Ioc, Finset.sum_const, nsmul_eq_mul] using h
  simpa [a, pow_two, two_mul] using h'

theorem quotient_real_error (N d : ℕ) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have hlow : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hnat : N < (N / d) * d + d := Nat.lt_div_mul_add hd
  have hhigh : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hd)).2
    exact_mod_cast (by simpa [add_mul, mul_comm] using hnat : N < (N / d + 1) * d)
  rw [abs_le]
  constructor <;> linarith

theorem quotient_sum_harmonic_error (N a : ℕ) :
    |(∑ d ∈ Ioc 0 a, ((N / d : ℕ) : ℝ)) -
        (N : ℝ) * (((harmonic a : ℚ) : ℝ))| ≤ a := by
  have hH : (((harmonic a : ℚ) : ℝ)) = ∑ d ∈ Ioc 0 a, (d : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    congr 1
  rw [hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Ioc 0 a,
      |((N / d : ℕ) : ℝ) - (N : ℝ) * (d : ℝ)⁻¹| ≤ 1 := by
    intro d hd
    simpa [div_eq_mul_inv] using quotient_real_error N d (mem_Ioc.mp hd).1
  calc
    |∑ d ∈ Ioc 0 a, (((N / d : ℕ) : ℝ) - (N : ℝ) * (d : ℝ)⁻¹)| ≤
        ∑ d ∈ Ioc 0 a, |((N / d : ℕ) : ℝ) - (N : ℝ) * (d : ℝ)⁻¹| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 a, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = a := by simp

end NT0376Work

/- Euler summation infrastructure adapted from MetaMathlib Atlas,
   MathlibExt/Analysis/Ramanujan/Part1Ch7Entry13Bernoullipolyadd.lean
   (Meta Platforms, Apache 2.0).  It is kept local to the NT-0376 proof. -/
namespace NT0376Euler

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory

noncomputable section

def chapter7StieltjesApprox (k m : ℕ) : ℝ :=
  (∑ j ∈ Icc 1 m, Real.log (j : ℝ) ^ k / j) -
    Real.log (m : ℝ) ^ (k + 1) / (k + 1)

private noncomputable def chapter7StieltjesFun (k : ℕ) (x : ℝ) : ℝ :=
  Real.log x ^ k / x

private noncomputable def chapter7StieltjesInt (k : ℕ) (x : ℝ) : ℝ :=
  Real.log x ^ (k + 1) / ((k : ℝ) + 1)

private lemma stieltjesFun_nonneg (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ chapter7StieltjesFun k x := by
  refine div_nonneg (pow_nonneg (Real.log_nonneg hx) k) ?_
  linarith

private lemma tendsto_stieltjesFun (k : ℕ) :
    Tendsto (fun n : ℕ => chapter7StieltjesFun k (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine Filter.Tendsto.congr (fun n => ?_) h
  simp [chapter7StieltjesFun]

private lemma sum_Icc_stieltjesFun (k m : ℕ) :
    (∑ j ∈ Icc 1 m, Real.log (j : ℝ) ^ k / (j : ℝ)) =
      ∑ i ∈ range m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty_iff.mpr (by omega : ¬ 1 ≤ (0 : ℕ))]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ,
      show Real.log ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ) =
        chapter7StieltjesFun k ((n + 1 : ℕ) : ℝ) from rfl]

private lemma hasDerivAt_stieltjesInt (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (chapter7StieltjesInt k) (chapter7StieltjesFun k x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hpow : HasDerivAt (Real.log ^ (k + 1))
      (((k : ℝ) + 1) * Real.log x ^ ((k + 1) - 1) * x⁻¹) x := by
    have h := hlog.pow (k + 1)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hdiv := hpow.div_const ((k : ℝ) + 1)
  rw [Nat.add_sub_cancel] at hdiv
  have hkk : ((k : ℝ) + 1) ≠ 0 := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hfun : chapter7StieltjesInt k =
      (fun y => (Real.log ^ (k + 1)) y / ((k : ℝ) + 1)) := by
    ext y
    simp [chapter7StieltjesInt, Pi.pow_apply]
  have hval : chapter7StieltjesFun k x =
      ((((k : ℝ) + 1) * Real.log x ^ k * x⁻¹) / ((k : ℝ) + 1)) := by
    unfold chapter7StieltjesFun
    field_simp
  rw [hfun, hval]
  exact hdiv

private lemma integral_stieltjesFun (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, chapter7StieltjesFun k x =
      chapter7StieltjesInt k b - chapter7StieltjesInt k a := by
  have hpos : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    have hx1 : a ≤ x := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · linarith
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by linarith) hx1
    exact ne_of_gt hx0
  have hderiv : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (chapter7StieltjesInt k) x :=
    fun x hx => (hasDerivAt_stieltjesInt k (hpos x hx)).differentiableAt
  have hdeq : ∀ x ∈ Set.uIcc a b,
      deriv (chapter7StieltjesInt k) x = chapter7StieltjesFun k x :=
    fun x hx => (hasDerivAt_stieltjesInt k (hpos x hx)).deriv
  have hcont : ContinuousOn (chapter7StieltjesFun k) (Set.uIcc a b) := by
    unfold chapter7StieltjesFun
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hpos x hx)
    exact (Real.continuousOn_log.mono (fun x hx => by simpa using hpos x hx)).pow k
  have hint : IntervalIntegrable (chapter7StieltjesFun k) volume a b :=
    hcont.intervalIntegrable
  have hderiv_int : IntervalIntegrable (deriv (chapter7StieltjesInt k)) volume a b :=
    hint.congr (fun x hx => (hdeq x (Set.uIoc_subset_uIcc hx)).symm)
  have hftc := intervalIntegral.integral_deriv_eq_sub hderiv hderiv_int
  rw [← hftc]
  exact intervalIntegral.integral_congr (fun x hx => (hdeq x hx).symm)

private lemma continuousOn_stieltjesFun (k : ℕ) {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn (chapter7StieltjesFun k) s := by
  unfold chapter7StieltjesFun
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hs x hx)
  exact (Real.continuousOn_log.mono (fun x hx => by simpa using hs x hx)).pow k

private lemma antitoneOn_stieltjesFun (k : ℕ) :
    AntitoneOn (chapter7StieltjesFun k) (Set.Ici (Real.exp (k : ℝ))) := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have heq : chapter7StieltjesFun 0 = fun x : ℝ => x⁻¹ := by
      ext x
      unfold chapter7StieltjesFun
      simp
    rw [heq]
    have h : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Ioi 0) := by
      intro a ha b hb hab
      simp only [Set.mem_Ioi] at ha hb
      exact (inv_le_inv₀ hb ha).mpr hab
    apply h.mono
    intro x hx
    simp only [Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hexp1, hx]
  · refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · apply continuousOn_stieltjesFun k
      intro x hx
      simp only [Set.mem_Ici] at hx
      exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hx)
    · rw [interior_Ici]
      intro x hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_trans (Real.exp_pos _) hx)
      unfold chapter7StieltjesFun
      have hhad := ((Real.hasDerivAt_log hx0).fun_pow k).div (hasDerivAt_id x) hx0
      exact hhad.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_trans (Real.exp_pos _) hx)
      have hLk : (k : ℝ) < Real.log x := by
        have h := Real.log_lt_log (Real.exp_pos _) hx
        rwa [Real.log_exp] at h
      have hLpos : (0 : ℝ) < Real.log x := lt_trans (Nat.cast_pos.mpr hkpos) hLk
      have hhad := ((Real.hasDerivAt_log hx0).fun_pow k).div (hasDerivAt_id x) hx0
      have hde : deriv (chapter7StieltjesFun k) x =
          (((k : ℝ) * Real.log x ^ (k - 1) * x⁻¹ * x - Real.log x ^ k * 1) / x ^ 2) :=
        hhad.deriv
      rw [hde]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one] at hLk ⊢
      rw [pow_succ]
      have hxinv : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
      have hE : ((j : ℝ) + 1) * Real.log x ^ j * x⁻¹ * x - Real.log x ^ j * Real.log x * 1 ≤ 0 := by
        have h1 : ((j : ℝ) + 1) * Real.log x ^ j * x⁻¹ * x - Real.log x ^ j * Real.log x * 1
            = Real.log x ^ j * ((((j : ℝ) + 1) * (x⁻¹ * x)) - Real.log x) := by ring
        rw [h1]
        apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hLpos.le _)
        rw [hxinv, mul_one]
        linarith [hLk]
      exact div_nonpos_of_nonpos_of_nonneg hE (by positivity)

private lemma approx_eq_sum_sub_int (k m : ℕ) :
    chapter7StieltjesApprox k m =
      (∑ i ∈ range m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
        chapter7StieltjesInt k (m : ℝ) := by
  unfold chapter7StieltjesApprox chapter7StieltjesInt
  rw [sum_Icc_stieltjesFun k m]

private lemma cauchySeq_stieltjesApprox (k : ℕ) : CauchySeq (chapter7StieltjesApprox k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_ge (Real.exp (k : ℝ))
  have hlim := tendsto_stieltjesFun k
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N1, hN1⟩ := hlim ε hε
  refine ⟨max (max N0 N1) 1, fun m1 hm1 m2 hm2 => ?_⟩
  have main : ∀ a b : ℕ, a ≥ max (max N0 N1) 1 → b ≥ max (max N0 N1) 1 → a ≤ b →
      dist (chapter7StieltjesApprox k a) (chapter7StieltjesApprox k b) < ε := by
    intro m1 m2 hm1 hm2 hle
    have hm1N0 : N0 ≤ m1 :=
      le_trans (le_trans (le_max_left N0 N1) (le_max_left _ 1)) hm1
    have hm1N1 : N1 ≤ m1 :=
      le_trans (le_trans (le_max_right N0 N1) (le_max_left _ 1)) hm1
    have hm11 : 1 ≤ m1 := le_trans (le_max_right _ 1) hm1
    have hm12 : 1 ≤ m2 := le_trans (le_max_right _ 1) hm2
    have hFsums : (∑ i ∈ range m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
        (∑ i ∈ range m1, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) :=
      (Finset.sum_Ico_eq_sub _ hle).symm
    have hInt : ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x =
        chapter7StieltjesInt k (m2 : ℝ) - chapter7StieltjesInt k (m1 : ℝ) :=
      integral_stieltjesFun k (by exact_mod_cast hm11) (by exact_mod_cast hle)
    have hdiff : chapter7StieltjesApprox k m2 - chapter7StieltjesApprox k m1 =
        (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
          ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x := by
      rw [approx_eq_sum_sub_int, approx_eq_sum_sub_int]
      linear_combination hFsums + hInt
    have hanti : AntitoneOn (chapter7StieltjesFun k) (Set.Icc (m1 : ℝ) (m2 : ℝ)) := by
      apply (antitoneOn_stieltjesFun k).mono
      intro x hx
      simp only [Set.mem_Icc] at hx
      simp only [Set.mem_Ici]
      calc Real.exp (k : ℝ) ≤ (N0 : ℝ) := hN0
        _ ≤ (m1 : ℝ) := by exact_mod_cast hm1N0
        _ ≤ x := hx.1
    have hlow : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) ≤
        ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x :=
      AntitoneOn.sum_le_integral_Ico (by exact_mod_cast hle) hanti
    have hhigh : ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x ≤
        ∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ) :=
      AntitoneOn.integral_le_sum_Ico (by exact_mod_cast hle) hanti
    have htele : (∑ i ∈ Ico m1 m2, (chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) -
        chapter7StieltjesFun k (i : ℝ))) =
        chapter7StieltjesFun k (m2 : ℝ) - chapter7StieltjesFun k (m1 : ℝ) := by
      have h2 : ∀ n : ℕ, (∑ i ∈ range n, (chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) -
          chapter7StieltjesFun k (i : ℝ))) =
          chapter7StieltjesFun k (n : ℝ) - chapter7StieltjesFun k ((0 : ℕ) : ℝ) :=
        fun n => Finset.sum_range_sub (fun i => chapter7StieltjesFun k (i : ℝ)) n
      rw [Finset.sum_Ico_eq_sub _ hle, h2, h2]
      ring
    have hnn1 : 0 ≤ chapter7StieltjesFun k (m1 : ℝ) :=
      stieltjesFun_nonneg k (by exact_mod_cast hm11)
    have hnn2 : 0 ≤ chapter7StieltjesFun k (m2 : ℝ) :=
      stieltjesFun_nonneg k (by exact_mod_cast hm12)
    have hsmall : chapter7StieltjesFun k (m1 : ℝ) < ε := by
      have hdist : dist (chapter7StieltjesFun k (m1 : ℝ)) 0 < ε := hN1 m1 hm1N1
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn1] at hdist
      exact hdist
    have hbound : |((∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
        ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x)| ≤
        chapter7StieltjesFun k (m1 : ℝ) := by
      have hSS' : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ)) -
          (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) =
          chapter7StieltjesFun k (m1 : ℝ) - chapter7StieltjesFun k (m2 : ℝ) := by
        have h3 : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ)) -
            (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) =
            -((∑ i ∈ Ico m1 m2, (chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) -
              chapter7StieltjesFun k (i : ℝ)))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h3, htele]
        ring
      rw [abs_le]
      constructor
      · have hle1 : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
            ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x ≥
            (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
            (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ)) := by
          linarith [hhigh]
        have heq2 : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
            (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ)) =
            -((∑ i ∈ Ico m1 m2, chapter7StieltjesFun k (i : ℝ)) -
            (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ))) := by ring
        rw [heq2, hSS'] at hle1
        linarith [hnn2]
      · have hle2 : (∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
            ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x ≤ 0 := by
          linarith [hlow]
        linarith [hnn1]
    calc dist (chapter7StieltjesApprox k m1) (chapter7StieltjesApprox k m2)
        = |chapter7StieltjesApprox k m1 - chapter7StieltjesApprox k m2| :=
          Real.dist_eq _ _
      _ = |chapter7StieltjesApprox k m2 - chapter7StieltjesApprox k m1| :=
          abs_sub_comm _ _
      _ = |(∑ i ∈ Ico m1 m2, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
            ∫ x in (m1 : ℝ)..(m2 : ℝ), chapter7StieltjesFun k x| := by rw [hdiff]
      _ ≤ chapter7StieltjesFun k (m1 : ℝ) := hbound
      _ < ε := hsmall
  rcases le_total m1 m2 with hle | hle
  · exact main m1 m2 hm1 hm2 hle
  · rw [dist_comm]
    exact main m2 m1 hm2 hm1 hle

/-- Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 7, Entry 13.
Proves `Wanted` entry `ramanujan_part1_ch7_entry13_bernoullipolyadd`.
-/
theorem ramanujan_part1_ch7_entry13_bernoullipolyadd :
    ∃! c : ℕ → ℝ,
      (∀ k : ℕ, Tendsto (chapter7StieltjesApprox k) atTop (𝓝 (c k))) ∧
        c 0 = Real.eulerMascheroniConstant := by
  refine ⟨fun k => Filter.atTop.limUnder (chapter7StieltjesApprox k), ⟨?_, ?_⟩, ?_⟩
  · intro k
    exact (cauchySeq_stieltjesApprox k).tendsto_limUnder
  · have h0 : chapter7StieltjesApprox 0 =
        fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log (n : ℝ) := by
      ext m
      show chapter7StieltjesApprox 0 m = ((harmonic m : ℚ) : ℝ) - Real.log (m : ℝ)
      have hA : chapter7StieltjesApprox 0 m =
          (∑ j ∈ Icc 1 m, Real.log (j : ℝ) ^ 0 / (j : ℝ)) -
            Real.log (m : ℝ) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) := rfl
      have e2 : ((harmonic m : ℚ) : ℝ) =
          ∑ i ∈ range m, chapter7StieltjesFun 0 ((i + 1 : ℕ) : ℝ) := by
        unfold harmonic
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        unfold chapter7StieltjesFun
        simp
      rw [hA, sum_Icc_stieltjesFun 0 m, e2,
        show Real.log (m : ℝ) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) =
          Real.log (m : ℝ) from by simp]
    have hlim0 : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log (n : ℝ)) atTop
        (𝓝 (Filter.atTop.limUnder (chapter7StieltjesApprox 0))) :=
      Filter.Tendsto.congr (fun n => congrFun h0 n)
        (cauchySeq_stieltjesApprox 0).tendsto_limUnder
    have huniq := tendsto_nhds_unique hlim0 Real.tendsto_harmonic_sub_log
    have hbeta : (fun k => Filter.atTop.limUnder (chapter7StieltjesApprox k)) 0 =
        Filter.atTop.limUnder (chapter7StieltjesApprox 0) := rfl
    rw [hbeta]
    exact huniq
  · intro c' hc'
    obtain ⟨hlim', h0'⟩ := hc'
    funext k
    exact (tendsto_nhds_unique (cauchySeq_stieltjesApprox k).tendsto_limUnder
      (hlim' k)).symm

/-- The Euler summation constants for the powers of the logarithm. -/
noncomputable def eulerLogConstant (k : ℕ) : ℝ :=
  Filter.atTop.limUnder (chapter7StieltjesApprox k)

private theorem tendsto_eulerLogConstant (k : ℕ) :
    Tendsto (chapter7StieltjesApprox k) atTop (𝓝 (eulerLogConstant k)) :=
  (cauchySeq_stieltjesApprox k).tendsto_limUnder

private theorem eulerLogApprox_pair_bound (k n m : ℕ)
    (hn : Real.exp (k : ℝ) ≤ n) (hnm : n ≤ m) :
    |chapter7StieltjesApprox k n - chapter7StieltjesApprox k m| ≤
      chapter7StieltjesFun k (n : ℝ) := by
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
    exact_mod_cast h1.trans hn
  have hFsums : (∑ i ∈ range m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
      (∑ i ∈ range n, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Ico n m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) :=
    (Finset.sum_Ico_eq_sub _ hnm).symm
  have hInt : ∫ x in (n : ℝ)..(m : ℝ), chapter7StieltjesFun k x =
      chapter7StieltjesInt k (m : ℝ) - chapter7StieltjesInt k (n : ℝ) :=
    integral_stieltjesFun k (by exact_mod_cast hn1) (by exact_mod_cast hnm)
  have hdiff : chapter7StieltjesApprox k m - chapter7StieltjesApprox k n =
      (∑ i ∈ Ico n m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) -
        ∫ x in (n : ℝ)..(m : ℝ), chapter7StieltjesFun k x := by
    rw [approx_eq_sum_sub_int, approx_eq_sum_sub_int]
    linear_combination hFsums + hInt
  have hanti : AntitoneOn (chapter7StieltjesFun k) (Set.Icc (n : ℝ) (m : ℝ)) := by
    apply (antitoneOn_stieltjesFun k).mono
    intro x hx
    exact hn.trans hx.1
  have hlow : (∑ i ∈ Ico n m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) ≤
      ∫ x in (n : ℝ)..(m : ℝ), chapter7StieltjesFun k x :=
    AntitoneOn.sum_le_integral_Ico (by exact_mod_cast hnm) hanti
  have hhigh : ∫ x in (n : ℝ)..(m : ℝ), chapter7StieltjesFun k x ≤
      ∑ i ∈ Ico n m, chapter7StieltjesFun k (i : ℝ) :=
    AntitoneOn.integral_le_sum_Ico (by exact_mod_cast hnm) hanti
  have htele : (∑ i ∈ Ico n m, (chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) -
      chapter7StieltjesFun k (i : ℝ))) =
      chapter7StieltjesFun k (m : ℝ) - chapter7StieltjesFun k (n : ℝ) := by
    have ht : ∀ t : ℕ, (∑ i ∈ range t,
        (chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ) -
          chapter7StieltjesFun k (i : ℝ))) =
        chapter7StieltjesFun k (t : ℝ) - chapter7StieltjesFun k ((0 : ℕ) : ℝ) :=
      fun t => Finset.sum_range_sub (fun i => chapter7StieltjesFun k (i : ℝ)) t
    rw [Finset.sum_Ico_eq_sub _ hnm, ht, ht]
    ring
  have hmn : 0 ≤ chapter7StieltjesFun k (m : ℝ) :=
    stieltjesFun_nonneg k (by exact_mod_cast hn1.trans hnm)
  have hdelta : (∑ i ∈ Ico n m, chapter7StieltjesFun k (i : ℝ)) -
      (∑ i ∈ Ico n m, chapter7StieltjesFun k ((i + 1 : ℕ) : ℝ)) =
      chapter7StieltjesFun k (n : ℝ) - chapter7StieltjesFun k (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hneg := congrArg Neg.neg htele
    rw [← Finset.sum_neg_distrib] at hneg
    convert hneg using 1
    · apply Finset.sum_congr rfl
      intro i hi
      ring
    · ring
  rw [abs_sub_comm, hdiff, abs_le]
  constructor
  · have h := sub_nonneg.mpr hlow
    linarith
  · linarith

/-- A quantitative generalized Euler summation formula.  The constant is
the limit of the honest partial sums, and its truncation error is bounded by
the first omitted decreasing summand. -/
theorem eulerLogApprox_error (k n : ℕ)
    (hn : Real.exp (k : ℝ) ≤ n) :
    |(∑ j ∈ Icc 1 n, Real.log (j : ℝ) ^ k / j) -
        Real.log (n : ℝ) ^ (k + 1) / (k + 1) - eulerLogConstant k| ≤
      Real.log (n : ℝ) ^ k / n := by
  have hb : ∀ᶠ m : ℕ in atTop,
      |chapter7StieltjesApprox k n - chapter7StieltjesApprox k m| ≤
        chapter7StieltjesFun k (n : ℝ) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact eulerLogApprox_pair_bound k n m hn hm
  have ht : Tendsto (fun m : ℕ =>
      |chapter7StieltjesApprox k n - chapter7StieltjesApprox k m|) atTop
      (𝓝 |chapter7StieltjesApprox k n - eulerLogConstant k|) :=
    (tendsto_const_nhds.sub (tendsto_eulerLogConstant k)).abs
  have h := le_of_tendsto ht hb
  simpa [chapter7StieltjesApprox, chapter7StieltjesFun] using h

/-- The finite weighted form used for the induction on generalized divisor
functions.  No convergence interchange is needed because the coefficient set
is finite. -/
theorem eulerLogPolynomial_identity (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Icc 1 n, (∑ j ∈ s, a j * Real.log (m : ℝ) ^ j) / (m : ℝ)) =
      ∑ j ∈ s, a j *
        (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j +
          (chapter7StieltjesApprox j n - eulerLogConstant j)) := by
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ j ∈ s,
          a j * (Real.log (m : ℝ) ^ j / (m : ℝ)) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ s, ∑ m ∈ Icc 1 n,
          a j * (Real.log (m : ℝ) ^ j / (m : ℝ)) :=
      Finset.sum_comm
    _ = ∑ j ∈ s, a j *
          (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j +
            (chapter7StieltjesApprox j n - eulerLogConstant j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum]
      unfold chapter7StieltjesApprox
      ring

/-- A uniform coefficientwise error bound for the finite weighted Euler
sum. The threshold depends only on the finite coefficient set. -/
theorem eulerLogPolynomial_error (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ)
    (hn : ∀ j ∈ s, Real.exp (j : ℝ) ≤ n) :
    |(∑ m ∈ Icc 1 n, (∑ j ∈ s, a j * Real.log (m : ℝ) ^ j) / (m : ℝ)) -
        ∑ j ∈ s, a j *
          (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j)| ≤
      ∑ j ∈ s, |a j| * (Real.log (n : ℝ) ^ j / n) := by
  rw [eulerLogPolynomial_identity, ← Finset.sum_sub_distrib]
  have heq : ∀ j ∈ s,
      a j * (Real.log (n : ℝ) ^ (j + 1) / (j + 1) +
          eulerLogConstant j + (chapter7StieltjesApprox j n - eulerLogConstant j)) -
        a j * (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j) =
      a j * (chapter7StieltjesApprox j n - eulerLogConstant j) := by
    intro j hj
    ring
  have hrewrite :
      ∑ j ∈ s,
        (a j * (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j +
              (chapter7StieltjesApprox j n - eulerLogConstant j)) -
          a j * (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j)) =
      ∑ j ∈ s, a j * (chapter7StieltjesApprox j n - eulerLogConstant j) :=
    Finset.sum_congr rfl heq
  rw [hrewrite]
  calc
    |∑ j ∈ s, a j * (chapter7StieltjesApprox j n - eulerLogConstant j)| ≤
        ∑ j ∈ s, |a j * (chapter7StieltjesApprox j n - eulerLogConstant j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, |a j| * (Real.log (n : ℝ) ^ j / n) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [chapter7StieltjesApprox] using eulerLogApprox_error j n (hn j hj))
        (abs_nonneg _)

/-- Polynomial evaluation can be put in the exact finite-sum form above. -/
theorem eval_as_log_coeff_sum (Q : Polynomial ℝ) (x : ℝ) :
    Q.eval (Real.log x) =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * Real.log x ^ j := by
  exact Polynomial.eval_eq_sum_range _

/-- Apply the Euler estimate directly to an arbitrary polynomial. -/
theorem eulerLogPolynomial_error_of_degree (Q : Polynomial ℝ) (n : ℕ)
    (hn : Real.exp (Q.natDegree : ℝ) ≤ n) :
    |(∑ m ∈ Icc 1 n, Q.eval (Real.log (m : ℝ)) / (m : ℝ)) -
        ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j *
          (Real.log (n : ℝ) ^ (j + 1) / (j + 1) + eulerLogConstant j)| ≤
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        |Q.coeff j| * (Real.log (n : ℝ) ^ j / n) := by
  have hbound : ∀ j ∈ Finset.range (Q.natDegree + 1),
      Real.exp (j : ℝ) ≤ n := by
    intro j hj
    have hjle : j ≤ Q.natDegree := by
      simp only [Finset.mem_range] at hj
      omega
    exact (Real.exp_le_exp.mpr (by exact_mod_cast hjle)).trans hn
  simpa only [← eval_as_log_coeff_sum] using
    eulerLogPolynomial_error (Finset.range (Q.natDegree + 1)) Q.coeff n hbound


end
end NT0376Euler

namespace NT0376EulerBridge

open Finset
open Filter Asymptotics

/-- The Euler remainder for a fixed polynomial is uniformly bounded by
its largest logarithmic power. -/
theorem polynomial_euler_remainder_bound (s : Finset ℕ) (a : ℕ → ℝ)
    (k n : ℕ) (hk : 1 ≤ k) (hs : ∀ j ∈ s, j ≤ k)
    (hn : Real.exp (k : ℝ) ≤ n) :
    |(∑ m ∈ Icc 1 n, (∑ j ∈ s, a j * Real.log (m : ℝ) ^ j) / (m : ℝ)) -
        ∑ j ∈ s, a j *
          (Real.log (n : ℝ) ^ (j + 1) / (j + 1) +
            NT0376Euler.eulerLogConstant j)| ≤
      (∑ j ∈ s, |a j|) * (Real.log (n : ℝ) ^ k / n) := by
  have hnlog : 1 ≤ Real.log (n : ℝ) := by
    have hke : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog := Real.log_le_log (Real.exp_pos _) hn
    have hlog' : (k : ℝ) ≤ Real.log (n : ℝ) := by
      simpa [Real.log_exp] using hlog
    exact hke.trans hlog'
  have hcoeff : ∀ j ∈ s, Real.exp (j : ℝ) ≤ n := by
    intro j hj
    exact (Real.exp_le_exp.mpr (by exact_mod_cast hs j hj)).trans hn
  calc
    _ ≤ ∑ j ∈ s, |a j| * (Real.log (n : ℝ) ^ j / n) :=
      NT0376Euler.eulerLogPolynomial_error s a n hcoeff
    _ ≤ ∑ j ∈ s, |a j| * (Real.log (n : ℝ) ^ k / n) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ hnlog (hs j hj)
    _ = (∑ j ∈ s, |a j|) * (Real.log (n : ℝ) ^ k / n) :=
      (Finset.sum_mul ..).symm

noncomputable def summatory (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, a n

/-- Discrete Abel summation at the reciprocal weight. The denominator form
avoids a special case at the lower endpoint. -/
theorem weighted_summatory_identity (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a n / (n : ℝ)) =
      summatory a N / ((N + 1 : ℕ) : ℝ) +
        ∑ n ∈ Ioc 0 N, summatory a n /
          ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp [summatory]
  | succ N ih =>
    have hsum : summatory a (N + 1) = summatory a N + a (N + 1) := by
      simp [summatory, Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hpos' : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    simp only [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, hsum]
    push_cast
    field_simp
    ring

/-- The harmonic main term differs from `log n + γ` by a bounded function.
This deliberately records only the strength needed by the divisor base case. -/
theorem harmonic_sub_log_gamma_isBigO_one :
    (fun n : ℕ => (((harmonic n : ℚ) : ℝ)) - Real.log n -
      Real.eulerMascheroniConstant) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) := by
  exact (Real.tendsto_harmonic_sub_log.sub tendsto_const_nhds).isBigO_one ℝ

/-- Main polynomial produced by Euler summation of `p(log n)/n`. -/
noncomputable def eulerTransform (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C (p.coeff j * NT0376Euler.eulerLogConstant j) +
      Polynomial.monomial (j + 1) (p.coeff j / (j + 1)))

theorem eulerTransform_eval (p : Polynomial ℝ) (t : ℝ) :
    (eulerTransform p).eval t =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j *
          (t ^ (j + 1) / (j + 1) + NT0376Euler.eulerLogConstant j) := by
  simp only [eulerTransform, Polynomial.eval_finset_sum,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem eulerTransform_error (p : Polynomial ℝ) (n : ℕ)
    (hn : Real.exp ((p.natDegree + 1 : ℕ) : ℝ) ≤ n) :
    |(∑ m ∈ Icc 1 n, p.eval (Real.log (m : ℝ)) / (m : ℝ)) -
      (eulerTransform p).eval (Real.log (n : ℝ))| ≤
    (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) *
      (Real.log (n : ℝ) ^ (p.natDegree + 1) / n) := by
  rw [eulerTransform_eval]
  have heval (t : ℝ) :
      p.eval t = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * t ^ j := by
    simpa using Polynomial.eval_eq_sum_range t (p := p)
  simp_rw [heval]
  exact polynomial_euler_remainder_bound
    (Finset.range (p.natDegree + 1)) p.coeff (p.natDegree + 1) n
    (by omega) (by
      intro j hj
      exact (Finset.mem_range.mp hj).le) hn

theorem eulerTransform_top_coeff (p : Polynomial ℝ) :
    (eulerTransform p).coeff (p.natDegree + 1) =
      p.leadingCoeff / (p.natDegree + 1) := by
  simp only [eulerTransform, Polynomial.finset_sum_coeff,
    Polynomial.coeff_add]
  have hc (j : ℕ) :
      (Polynomial.C (p.coeff j * NT0376Euler.eulerLogConstant j)).coeff
        (p.natDegree + 1) = 0 := by
    simp
  simp_rw [hc, zero_add, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single p.natDegree]
  · simp only [↓reduceIte]
    rfl
  · intro j hj hne
    simp [hne]
  · simp

theorem eulerTransform_natDegree (p : Polynomial ℝ) (hp : p ≠ 0) :
    (eulerTransform p).natDegree = p.natDegree + 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold eulerTransform
    apply (Polynomial.natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro j hj
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp only [Polynomial.natDegree_C]
      omega
    · exact (Polynomial.natDegree_monomial_le ..).trans (by
        have := Finset.mem_range.mp hj
        omega)
  · rw [eulerTransform_top_coeff]
    exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (by exact_mod_cast Nat.succ_ne_zero p.natDegree)

theorem eulerTransform_derivative (p : Polynomial ℝ) :
    (eulerTransform p).derivative = p := by
  simp only [eulerTransform, Polynomial.derivative_sum, Polynomial.derivative_add,
    Polynomial.derivative_C, zero_add, Polynomial.derivative_monomial_succ]
  conv_rhs => rw [p.as_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def summatoryResidual (a : ℕ → ℝ) (p : Polynomial ℝ) (n : ℕ) : ℝ :=
  summatory a n - (n : ℝ) * p.eval (Real.log (n : ℝ))

noncomputable def correctionTerm (a : ℕ → ℝ) (p : Polynomial ℝ) (n : ℕ) : ℝ :=
  (summatoryResidual a p n - p.eval (Real.log (n : ℝ))) /
    ((n : ℝ) * ((n + 1 : ℕ) : ℝ))

/-- Exact weighted-summatory decomposition. Convergence and tail estimates for
the correction series can be proved separately from this algebraic identity. -/
theorem weighted_main_exact (a : ℕ → ℝ) (p : Polynomial ℝ) (N : ℕ)
    (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, a n / (n : ℝ)) =
      p.eval (Real.log (N : ℝ)) +
      (∑ n ∈ Ioc 0 N, p.eval (Real.log (n : ℝ)) / n) +
      (summatoryResidual a p N - p.eval (Real.log (N : ℝ))) / (N + 1) +
      ∑ n ∈ Ioc 0 N, correctionTerm a p n := by
  rw [weighted_summatory_identity]
  have hA (n : ℕ) :
      summatory a n = (n : ℝ) * p.eval (Real.log (n : ℝ)) +
        summatoryResidual a p n := by
    simp [summatoryResidual]
  rw [hA N]
  have hs :
      (∑ n ∈ Ioc 0 N,
          summatory a n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) =
        ∑ n ∈ Ioc 0 N,
          (p.eval (Real.log (n : ℝ)) / n + correctionTerm a p n) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hA n]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1)
    have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [correctionTerm]
    push_cast
    field_simp
    ring
  rw [hs, Finset.sum_add_distrib]
  have hN10 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

noncomputable def eulerResidual (p : Polynomial ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, p.eval (Real.log (n : ℝ)) / n) -
    (eulerTransform p).eval (Real.log (N : ℝ))

theorem eulerResidual_bound (p : Polynomial ℝ) (N : ℕ)
    (hN : Real.exp ((p.natDegree + 1 : ℕ) : ℝ) ≤ N) :
    |eulerResidual p N| ≤
      (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) *
        (Real.log (N : ℝ) ^ (p.natDegree + 1) / N) := by
  have hsets : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [eulerResidual, hsets]
  exact eulerTransform_error p N hN

theorem eulerResidual_bound_refined (p : Polynomial ℝ) (N : ℕ)
    (hN : ∀ j ∈ Finset.range (p.natDegree + 1), Real.exp (j : ℝ) ≤ N) :
    |eulerResidual p N| ≤
      ∑ j ∈ Finset.range (p.natDegree + 1),
        |p.coeff j| * (Real.log (N : ℝ) ^ j / N) := by
  have hsets : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [eulerResidual, hsets, eulerTransform_eval]
  have heval (t : ℝ) :
      p.eval t = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * t ^ j := by
    simpa using Polynomial.eval_eq_sum_range t (p := p)
  simp_rw [heval]
  exact NT0376Euler.eulerLogPolynomial_error
    (Finset.range (p.natDegree + 1)) p.coeff N hN

theorem eulerResidual_bound_degree (p : Polynomial ℝ) (N : ℕ)
    (hNlog : 1 ≤ Real.log (N : ℝ))
    (hN : ∀ j ∈ Finset.range (p.natDegree + 1), Real.exp (j : ℝ) ≤ N) :
    |eulerResidual p N| ≤
      (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) *
        (Real.log (N : ℝ) ^ p.natDegree / N) := by
  have href := eulerResidual_bound_refined p N hN
  calc
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        |p.coeff j| * (Real.log (N : ℝ) ^ j / N) := href
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        |p.coeff j| * (Real.log (N : ℝ) ^ p.natDegree / N) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ hNlog
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by rw [← Finset.sum_mul]

/-- The exact main-term recurrence and its two independent errors. -/
theorem weighted_main_euler (a : ℕ → ℝ) (p : Polynomial ℝ) (N : ℕ)
    (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, a n / (n : ℝ)) =
      (p + eulerTransform p).eval (Real.log (N : ℝ)) +
      eulerResidual p N +
      (summatoryResidual a p N - p.eval (Real.log (N : ℝ))) / (N + 1) +
      ∑ n ∈ Ioc 0 N, correctionTerm a p n := by
  rw [weighted_main_exact a p N hN]
  simp only [Polynomial.eval_add, eulerResidual]
  ring

end NT0376EulerBridge

namespace NT0376Polynomial

open Polynomial NT0376EulerBridge

noncomputable def shift (p : Polynomial ℝ) (t : ℝ) : Polynomial ℝ :=
  p.comp (C t - X)

theorem shift_eval (p : Polynomial ℝ) (t u : ℝ) :
    (shift p t).eval u = p.eval (t - u) := by
  simp [shift]

theorem shift_derivative (p : Polynomial ℝ) (t : ℝ) :
    (shift p t).derivative = -(shift p.derivative t) := by
  simp [shift, derivative_comp]

/-- The two antiderivatives appearing on opposite sides of the hyperbola
have exactly cancelling derivatives. -/
theorem antiderivative_shift_constant (p : Polynomial ℝ) (t : ℝ) :
    (eulerTransform (shift p t) + shift (eulerTransform p) t).derivative = 0 := by
  rw [derivative_add, eulerTransform_derivative, shift_derivative,
    eulerTransform_derivative]
  ring

theorem antiderivative_shift_identity (p : Polynomial ℝ) (t u : ℝ) :
    (eulerTransform (shift p t)).eval u +
        (eulerTransform p).eval (t - u) =
      (eulerTransform (shift p t)).eval 0 +
        (eulerTransform p).eval t := by
  have h := eq_C_of_derivative_eq_zero
    (antiderivative_shift_constant p t)
  have hu := congrArg (fun q : Polynomial ℝ => q.eval u) h
  have hz := congrArg (fun q : Polynomial ℝ => q.eval 0) h
  simp only [eval_add, shift_eval, eval_C] at hu hz
  rw [sub_zero] at hz
  linarith

theorem shift_eq_taylor_comp (p : Polynomial ℝ) (t : ℝ) :
    shift p t = (Polynomial.taylor t p).comp (-X) := by
  rw [Polynomial.taylor_apply]
  simp only [shift, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  congr 1
  ring

theorem shift_natDegree (p : Polynomial ℝ) (t : ℝ) :
    (shift p t).natDegree = p.natDegree := by
  rw [shift_eq_taylor_comp]
  have hq : ((-X : Polynomial ℝ)).natDegree = 1 := by simp
  rw [Polynomial.natDegree_comp, hq, mul_one,
    Polynomial.natDegree_taylor]

theorem shift_coeff (p : Polynomial ℝ) (t : ℝ) (j : ℕ) :
    (shift p t).coeff j =
      (p.hasseDeriv j).eval t * (-1 : ℝ) ^ j := by
  rw [shift_eq_taylor_comp]
  have hneg : (-X : Polynomial ℝ) = C (-1 : ℝ) * X := by simp
  rw [hneg, Polynomial.comp_C_mul_X_coeff, Polynomial.taylor_coeff]

noncomputable def eulerCorrection (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    C (NT0376Euler.eulerLogConstant j * (-1 : ℝ) ^ j) * p.hasseDeriv j

theorem eulerCorrection_eval (p : Polynomial ℝ) (t : ℝ) :
    (eulerCorrection p).eval t =
      (eulerTransform (shift p t)).eval 0 := by
  rw [eulerTransform_eval, shift_natDegree]
  simp only [eulerCorrection, eval_finset_sum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro j hj
  rw [shift_coeff]
  simp only [zero_pow (Nat.succ_ne_zero j), zero_div, zero_add]
  ring

theorem eulerCorrection_natDegree_le (p : Polynomial ℝ) :
    (eulerCorrection p).natDegree ≤ p.natDegree := by
  unfold eulerCorrection
  apply (Polynomial.natDegree_sum_le _ _).trans
  apply Finset.sup_le
  intro j hj
  calc
    _ ≤ (p.hasseDeriv j).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ ≤ p.natDegree - j := Polynomial.natDegree_hasseDeriv_le p j
    _ ≤ p.natDegree := Nat.sub_le _ _

theorem antiderivative_cutoff_polynomial (p : Polynomial ℝ) (t u : ℝ) :
    (eulerTransform (shift p t)).eval u +
        (eulerTransform p).eval (t - u) =
      (eulerTransform p + eulerCorrection p).eval t := by
  rw [antiderivative_shift_identity, ← eulerCorrection_eval]
  simp only [eval_add]
  ring

noncomputable def nextPolynomial (p : Polynomial ℝ) (c : ℝ) : Polynomial ℝ :=
  eulerTransform p + eulerCorrection p + C c

theorem nextPolynomial_natDegree (p : Polynomial ℝ) (c : ℝ) (hp : p ≠ 0) :
    (nextPolynomial p c).natDegree = p.natDegree + 1 := by
  simp only [nextPolynomial, Polynomial.natDegree_add_C]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact eulerTransform_natDegree p hp
  · rw [eulerTransform_natDegree p hp]
    exact lt_of_le_of_lt (eulerCorrection_natDegree_le p) (Nat.lt_succ_self _)

theorem eval_sub_bound (p : Polynomial ℝ) (x y T : ℝ)
    (hT : 1 ≤ T) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |p.eval x - p.eval y| ≤
      |x - y| * T ^ (p.natDegree - 1) *
        (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * j) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (p.natDegree + 1)) :
      |p.coeff j * (x ^ j - y ^ j)| ≤
        |x - y| * T ^ (p.natDegree - 1) * (|p.coeff j| * j) := by
    have hjdeg : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm : max |x| |y| ≤ T := max_le hx hy
    have hpow : max |x| |y| ^ (j - 1) ≤ T ^ p.natDegree := by
      calc
        _ ≤ T ^ (j - 1) := pow_le_pow_left₀ (by positivity) hm _
        _ ≤ T ^ p.natDegree := pow_le_pow_right₀ hT (by omega)
    by_cases hj0 : j = 0
    · subst j
      simp
    have hpow' : max |x| |y| ^ (j - 1) ≤ T ^ (p.natDegree - 1) := by
      calc
        _ ≤ T ^ (j - 1) := pow_le_pow_left₀ (by positivity) hm _
        _ ≤ T ^ (p.natDegree - 1) := pow_le_pow_right₀ hT (by omega)
    calc
      _ = |p.coeff j| * |x ^ j - y ^ j| := abs_mul _ _
      _ ≤ |p.coeff j| * (|x - y| * j * max |x| |y| ^ (j - 1)) := by
        exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le x y j) (abs_nonneg _)
      _ ≤ _ := by
        have hcoef : 0 ≤ |p.coeff j| * (|x - y| * j) := by positivity
        have h := mul_le_mul_of_nonneg_left hpow' hcoef
        nlinarith
  have heval (t : ℝ) :
      p.eval t = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * t ^ j := by
    simpa using Polynomial.eval_eq_sum_range t (p := p)
  rw [heval x, heval y, ← Finset.sum_sub_distrib]
  calc
    _ = |∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (x ^ j - y ^ j)| := by congr 1; apply Finset.sum_congr rfl; intro j hj; ring
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        |p.coeff j * (x ^ j - y ^ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        |x - y| * T ^ (p.natDegree - 1) * (|p.coeff j| * j) :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.mul_sum]

theorem eval_bound (p : Polynomial ℝ) (x T : ℝ)
    (hT : 1 ≤ T) (hx : |x| ≤ T) :
    |p.eval x| ≤ T ^ p.natDegree *
      (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) := by
  have heval := Polynomial.eval_eq_sum_range x (p := p)
  rw [heval]
  calc
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        |p.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
        T ^ p.natDegree * |p.coeff j| := by
      apply Finset.sum_le_sum
      intro j hj
      have hjdeg : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : |x| ^ j ≤ T ^ p.natDegree :=
        (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
          (pow_le_pow_right₀ hT hjdeg)
      rw [abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by rw [← Finset.mul_sum]

noncomputable def shiftCoeffConstant (p : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    ∑ i ∈ Finset.range ((p.hasseDeriv j).natDegree + 1),
      |(p.hasseDeriv j).coeff i|

theorem shiftCoeffConstant_nonneg (p : Polynomial ℝ) :
    0 ≤ shiftCoeffConstant p := by
  unfold shiftCoeffConstant
  positivity

theorem shift_coeff_sum_bound (p : Polynomial ℝ) (t : ℝ) (ht : 1 ≤ t) :
    (∑ j ∈ Finset.range (p.natDegree + 1),
      |(shift p t).coeff j|) ≤
      t ^ p.natDegree * shiftCoeffConstant p := by
  rw [shiftCoeffConstant, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [shift_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hb := eval_bound (p.hasseDeriv j) t t ht (by
    rw [abs_of_nonneg (by linarith : 0 ≤ t)])
  have hd : (p.hasseDeriv j).natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_hasseDeriv_le p j).trans (Nat.sub_le _ _)
  calc
    _ ≤ t ^ (p.hasseDeriv j).natDegree *
      (∑ i ∈ Finset.range ((p.hasseDeriv j).natDegree + 1),
        |(p.hasseDeriv j).coeff i|) := hb
    _ ≤ t ^ p.natDegree *
      (∑ i ∈ Finset.range ((p.hasseDeriv j).natDegree + 1),
        |(p.hasseDeriv j).coeff i|) := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hd)
      positivity

end NT0376Polynomial

namespace NT0376Tail

open Filter Asymptotics

theorem summable_div_nat_mul_succ_of_isBigO_rpow
    (e : ℕ → ℝ) (θ : ℝ) (hθ : θ < 1)
    (he : e =O[atTop] (fun n : ℕ => (n : ℝ) ^ θ)) :
    Summable (fun n : ℕ => e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  apply summable_of_isBigO_nat
    (Real.summable_nat_rpow.mpr (by linarith : θ - 2 < -1))
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp he
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hnle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by nlinarith
  have hbound : |e n| ≤ C * ((n : ℝ) ^ θ) := by
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hn
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hnpos.le _
  have hC0 : 0 ≤ C := by
    by_contra hc
    have he0 : |e n| ≤ C * ((n : ℝ) ^ θ) := hbound
    have hpp : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hnpos _
    nlinarith [abs_nonneg (e n)]
  have hdiv : |e n| / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      C * ((n : ℝ) ^ θ) / (n : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right hbound (mul_nonneg hnpos.le hn1pos.le) |>.trans
      (div_le_div_of_nonneg_left (mul_nonneg hC0 hp) (pow_pos hnpos _) hden)
  have hrpow : (n : ℝ) ^ θ / (n : ℝ) ^ 2 = (n : ℝ) ^ (θ - 2) := by
    simp only [Real.rpow_sub hnpos]
    norm_num
  rw [mul_div_assoc, hrpow] at hdiv
  simpa only [Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hnpos, abs_of_pos hn1pos,
    abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hdiv

theorem log_pow_isBigO_nat_rpow (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => Real.log (n : ℝ) ^ m) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_natCast] using h

theorem summable_div_nat_mul_succ_of_log_growth
    (e : ℕ → ℝ) (θ : ℝ) (m : ℕ) (hθ : θ < 1)
    (he : e =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m)) :
    Summable (fun n : ℕ => e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  let ε := (1 - θ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hθ' : θ + ε < 1 := by dsimp [ε]; linarith
  have hpower :
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (θ + ε)) := by
    have h := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ) ^ θ) atTop).mul
      (log_pow_isBigO_nat_rpow m ε hε)
    apply h.congr' Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.rpow_add (by exact_mod_cast Nat.zero_lt_of_lt hn) θ ε).symm
  exact summable_div_nat_mul_succ_of_isBigO_rpow e (θ + ε) hθ' (he.trans hpower)

theorem correctionTerm_summable
    (a : ℕ → ℝ) (p : Polynomial ℝ) (θ : ℝ) (m : ℕ) (hθ : θ < 1)
    (hE : (fun n => NT0376EulerBridge.summatoryResidual a p n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m))
    (hP : (fun n : ℕ => p.eval (Real.log (n : ℝ))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m)) :
    Summable (NT0376EulerBridge.correctionTerm a p) := by
  have hs := summable_div_nat_mul_succ_of_log_growth
    (fun n => NT0376EulerBridge.summatoryResidual a p n -
      p.eval (Real.log (n : ℝ))) θ m hθ (hE.sub hP)
  simpa only [NT0376EulerBridge.correctionTerm] using hs

end NT0376Tail

namespace NT0376SharpTail

open Finset
open Filter Asymptotics
set_option maxHeartbeats 0


theorem power_tail_finite (p : ℝ) (hp : p < -1) (N M : ℕ)
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ n ∈ Icc N M, (n : ℝ) ^ p) ≤
      (1 + 1 / (-p - 1)) * (N : ℝ) ^ (p + 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc (N : ℝ) (M : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by
      exact lt_of_lt_of_le (by exact_mod_cast hN) hx.1) hxy (by linarith)
  have hint : (∑ n ∈ Ioc N M, (n : ℝ) ^ p) ≤
      ∫ x in (N : ℝ)..(M : ℝ), x ^ p := by
    convert hanti.sum_le_integral_Ico hNM using 1
    rw [show Ioc N M = Ico (N + 1) (M + 1) from by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega]
    rw [← Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ p) N M 1]
  have hzero : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (M : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hNM)]
    intro h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact (not_le_of_gt hNpos) h.1
  have hMnonneg : 0 ≤ (M : ℝ) ^ (p + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hden : 0 < -p - 1 := by linarith
  calc
    _ = (N : ℝ) ^ p + ∑ n ∈ Ioc N M, (n : ℝ) ^ p := by
      rw [Finset.Icc_eq_cons_Ioc hNM, Finset.sum_cons]
    _ ≤ (N : ℝ) ^ p + ∫ x in (N : ℝ)..(M : ℝ), x ^ p := add_le_add_right hint _
    _ = (N : ℝ) ^ p + ((M : ℝ) ^ (p + 1) - (N : ℝ) ^ (p + 1)) / (p + 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
    _ ≤ (N : ℝ) ^ p + (N : ℝ) ^ (p + 1) / (-p - 1) := by
      have : ((M : ℝ) ^ (p + 1) - (N : ℝ) ^ (p + 1)) / (p + 1) ≤
          (N : ℝ) ^ (p + 1) / (-p - 1) := by
        rw [show -p - 1 = -(p + 1) by ring, div_neg, sub_div]
        have hq : (M : ℝ) ^ (p + 1) / (p + 1) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hMnonneg (by linarith)
        linarith
      linarith
    _ ≤ (1 + 1 / (-p - 1)) * (N : ℝ) ^ (p + 1) := by
      have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hrpow : (N : ℝ) ^ p ≤ (N : ℝ) ^ (p + 1) :=
        Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
      calc
        _ ≤ (N : ℝ) ^ (p + 1) + (N : ℝ) ^ (p + 1) / (-p - 1) := by
          exact add_le_add_left hrpow _
        _ = _ := by ring

theorem log_le_log_mul_rpow_ratio (δ x y : ℝ) (hδ : 0 < δ)
    (hy : Real.exp (1 / δ) ≤ y) (hxy : y ≤ x) :
    Real.log x ≤ Real.log y * (x / y) ^ δ := by
  have hypos : 0 < y := (Real.exp_pos _).trans_le hy
  have hxpos : 0 < x := hypos.trans_le hxy
  have hrpos : 0 < x / y := div_pos hxpos hypos
  have hrone : 1 ≤ x / y := (one_le_div hypos).mpr hxy
  have hylog : 1 / δ ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have hlogr : Real.log (x / y) ≤ ((x / y) ^ δ - 1) / δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hrpos δ)
    rw [Real.log_rpow hrpos] at h
    exact (le_div_iff₀ hδ).mpr (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h)
  have hrpow : 1 ≤ (x / y) ^ δ := Real.one_le_rpow hrone hδ.le
  rw [Real.log_div hxpos.ne' hypos.ne'] at hlogr
  have hmul : ((x / y) ^ δ - 1) / δ ≤
      Real.log y * ((x / y) ^ δ - 1) := by
    convert mul_le_mul_of_nonneg_right hylog (by linarith : 0 ≤ (x / y) ^ δ - 1) using 1
    ring
  nlinarith

theorem log_power_weight_le (θ δ : ℝ) (m N n : ℕ) (hδ : 0 < δ)
    (hN : Real.exp (1 / δ) ≤ N) (hn : N ≤ n) :
    (n : ℝ) ^ (θ - 2) * Real.log n ^ m ≤
      Real.log N ^ m * (N : ℝ) ^ (-(δ * m)) *
        (n : ℝ) ^ (θ - 2 + δ * m) := by
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  have hnpos : (0 : ℝ) < n := hNpos.trans_le (by exact_mod_cast hn)
  have hNone : (1 : ℝ) ≤ N :=
    (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / δ)).trans hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNone
  have hlog := log_le_log_mul_rpow_ratio δ n N hδ hN (by exact_mod_cast hn)
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (hNone.trans (by exact_mod_cast hn))) hlog m
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hnpos.le (θ - 2))
  calc
    _ ≤ (n : ℝ) ^ (θ - 2) * (Real.log N * ((n : ℝ) / N) ^ δ) ^ m := hmul
    _ = Real.log N ^ m * (N : ℝ) ^ (-(δ * m)) *
          (n : ℝ) ^ (θ - 2 + δ * m) := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / N) ^ δ) m,
        ← Real.rpow_mul (by positivity),
        Real.div_rpow (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_add (by positivity)]
      ring
      positivity

theorem log_power_tail_finite (θ δ : ℝ) (m N M : ℕ)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ)
    (hN : Real.exp (1 / δ) ≤ N) (hNM : N ≤ M) :
    (∑ n ∈ Icc N M, (n : ℝ) ^ (θ - 2) * Real.log n ^ m) ≤
      (1 + 1 / (1 - θ - δ * m)) *
        (N : ℝ) ^ (θ - 1) * Real.log N ^ m := by
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  have hNone : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / δ)).trans hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  have hp : θ - 2 + δ * m < -1 := by linarith
  have hbase := power_tail_finite (θ - 2 + δ * m) hp N M hNone hNM
  have hterms :
      (∑ n ∈ Icc N M, (n : ℝ) ^ (θ - 2) * Real.log n ^ m) ≤
        ∑ n ∈ Icc N M, Real.log N ^ m * (N : ℝ) ^ (-(δ * m)) *
          (n : ℝ) ^ (θ - 2 + δ * m) := by
    apply Finset.sum_le_sum
    intro n hn
    exact log_power_weight_le θ δ m N n hδ hN (Finset.mem_Icc.mp hn).1
  calc
    _ ≤ Real.log N ^ m * (N : ℝ) ^ (-(δ * m)) *
          (∑ n ∈ Icc N M, (n : ℝ) ^ (θ - 2 + δ * m)) := by
      simpa only [← Finset.mul_sum] using hterms
    _ ≤ Real.log N ^ m * (N : ℝ) ^ (-(δ * m)) *
          ((1 + 1 / (- (θ - 2 + δ * m) - 1)) *
            (N : ℝ) ^ (θ - 2 + δ * m + 1)) := by
      apply mul_le_mul_of_nonneg_left hbase
      positivity
    _ = _ := by
      rw [show -(θ - 2 + δ * m) - 1 = 1 - θ - δ * m by ring,
        show θ - 2 + δ * m + 1 = θ - 1 + δ * m by ring,
        show θ - 1 + δ * m = (θ - 1) + δ * m by ring,
        Real.rpow_add hNpos]
      have hcancel : (N : ℝ) ^ (-(δ * m)) * (N : ℝ) ^ (δ * m) = 1 := by
        rw [← Real.rpow_add hNpos]
        simp
      calc
        _ = (1 + 1 / (1 - θ - δ * m)) *
              (N : ℝ) ^ (θ - 1) * Real.log N ^ m *
              ((N : ℝ) ^ (-(δ * m)) * (N : ℝ) ^ (δ * m)) := by ring
        _ = _ := by rw [hcancel, mul_one]

theorem weighted_tail_abs_finite (e : ℕ → ℝ) (θ δ C : ℝ) (m N M : ℕ)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ) (hC : 0 ≤ C)
    (hN : Real.exp (1 / δ) ≤ N) (hNM : N ≤ M)
    (he : ∀ n ≥ N, |e n| ≤ C * (n : ℝ) ^ θ * Real.log n ^ m) :
    (∑ n ∈ Icc N M, |e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|) ≤
      C * (1 + 1 / (1 - θ - δ * m)) *
        (N : ℝ) ^ (θ - 1) * Real.log N ^ m := by
  have hsum :
      (∑ n ∈ Icc N M, |e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|) ≤
        C * ∑ n ∈ Icc N M, (n : ℝ) ^ (θ - 2) * Real.log n ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hnN : N ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n :=
      (Real.exp_pos _).trans_le (hN.trans (by exact_mod_cast hnN))
    have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith [sq_nonneg (n : ℝ)]
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
      have hN1 : (1 : ℝ) ≤ N :=
        (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / δ)).trans hN
      exact hN1.trans (by exact_mod_cast hnN))
    have hnum : 0 ≤ C * (n : ℝ) ^ θ * Real.log n ^ m := by positivity
    calc
      _ = |e n| / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [abs_div, abs_mul, abs_of_pos hnpos, abs_of_pos hn1pos]
      _ ≤ (C * (n : ℝ) ^ θ * Real.log n ^ m) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (he n hnN) (mul_nonneg hnpos.le hn1pos.le)
      _ ≤ (C * (n : ℝ) ^ θ * Real.log n ^ m) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hnum (pow_pos hnpos _) hden
      _ = C * ((n : ℝ) ^ (θ - 2) * Real.log n ^ m) := by
        rw [Real.rpow_sub hnpos]
        norm_num
        ring
  calc
    _ ≤ C * ∑ n ∈ Icc N M, (n : ℝ) ^ (θ - 2) * Real.log n ^ m := hsum
    _ ≤ C * ((1 + 1 / (1 - θ - δ * m)) *
          (N : ℝ) ^ (θ - 1) * Real.log N ^ m) := by
      exact mul_le_mul_of_nonneg_left
        (log_power_tail_finite θ δ m N M hδ hδm hN hNM) hC
    _ = _ := by ring

theorem weighted_tail_finite (e : ℕ → ℝ) (θ δ C : ℝ) (m N M : ℕ)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ) (hC : 0 ≤ C)
    (hN : Real.exp (1 / δ) ≤ N) (hNM : N ≤ M)
    (he : ∀ n ≥ N, |e n| ≤ C * (n : ℝ) ^ θ * Real.log n ^ m) :
    |∑ n ∈ Icc N M, e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤
      C * (1 + 1 / (1 - θ - δ * m)) *
        (N : ℝ) ^ (θ - 1) * Real.log N ^ m := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (weighted_tail_abs_finite e θ δ C m N M hδ hδm hC hN hNM he)

theorem weighted_tail_tsum (e : ℕ → ℝ) (θ δ C : ℝ) (m N : ℕ)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ) (hC : 0 ≤ C)
    (hN : Real.exp (1 / δ) ≤ N)
    (he : ∀ n ≥ N, |e n| ≤ C * (n : ℝ) ^ θ * Real.log n ^ m) :
    |∑' j : ℕ, e (N + j) /
        (((N + j : ℕ) : ℝ) * ((N + j + 1 : ℕ) : ℝ))| ≤
      C * (1 + 1 / (1 - θ - δ * m)) *
        (N : ℝ) ^ (θ - 1) * Real.log N ^ m := by
  let f : ℕ → ℝ := fun n => e n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
  let B : ℝ := C * (1 + 1 / (1 - θ - δ * m)) *
    (N : ℝ) ^ (θ - 1) * Real.log N ^ m
  have hbound (K : ℕ) :
      (∑ j ∈ range K, |f (N + j)|) ≤ B := by
    have hshift : (∑ j ∈ range K, |f (N + j)|) =
        ∑ n ∈ Ico N (N + K), |f n| := by
      simpa only [Nat.Ico_zero_eq_range, zero_add, add_comm] using
        (Finset.sum_Ico_add' (fun n : ℕ => |f n|) 0 K N)
    rw [hshift]
    calc
      _ ≤ ∑ n ∈ Icc N (N + K), |f n| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          have h := Finset.mem_Ico.mp hn
          exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩
        · intro n hn _
          positivity
      _ ≤ B := by
        exact weighted_tail_abs_finite e θ δ C m N (N + K) hδ hδm hC hN
          (Nat.le_add_right N K) he
  have hsabs : Summable (fun j : ℕ => |f (N + j)|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) hbound
  have hs : Summable (fun j : ℕ => f (N + j)) := hsabs.of_abs
  have htsum : (∑' j : ℕ, |f (N + j)|) ≤ B :=
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hbound
  have hnorm := norm_tsum_le_tsum_norm
    (show Summable (fun j : ℕ => ‖f (N + j)‖) from by
      simpa only [Real.norm_eq_abs] using hsabs)
  simpa only [f, Real.norm_eq_abs] using hnorm.trans htsum

theorem weighted_tail_isBigO (e : ℕ → ℝ) (θ δ : ℝ) (m : ℕ)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ)
    (he : e =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log n ^ m)) :
    (fun N : ℕ => ∑' j : ℕ, e (N + j) /
        (((N + j : ℕ) : ℝ) * ((N + j + 1 : ℕ) : ℝ))) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (θ - 1) * Real.log N ^ m) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp he
  have hC' : ∀ᶠ n : ℕ in atTop,
      |e n| ≤ |C| * (n : ℝ) ^ θ * Real.log n ^ m := by
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hg : 0 ≤ (n : ℝ) ^ θ * Real.log n ^ m := by positivity
    have hn' : |e n| ≤ C * ((n : ℝ) ^ θ * Real.log n ^ m) := by
      simpa only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_nonneg (pow_nonneg hlog _)] using hn
    simpa only [mul_assoc] using
      hn'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hg)
  obtain ⟨N₀, hEventually⟩ := Filter.eventually_atTop.mp hC'
  let K : ℝ := |C| * (1 + 1 / (1 - θ - δ * m))
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [eventually_ge_atTop N₀,
    eventually_ge_atTop (Nat.ceil (Real.exp (1 / δ)))] with N hN₀ hNexp
  have hExp : Real.exp (1 / δ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hbase : 0 ≤ (N : ℝ) ^ (θ - 1) * Real.log N ^ m := by
    have hN1 : (1 : ℝ) ≤ N :=
      (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / δ)).trans hExp
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Real.log_nonneg hN1) _)
  have htail := weighted_tail_tsum e θ δ |C| m N hδ hδm (abs_nonneg C)
    hExp (fun n hn => hEventually n (hN₀.trans hn))
  simpa only [Real.norm_eq_abs, K, Real.norm_of_nonneg hbase, mul_assoc] using htail

end NT0376SharpTail

namespace NT0376Base

open Finset

private theorem sqrt_pos_of_pos (N : ℕ) (hN : 0 < N) : 0 < Nat.sqrt N := by
  exact Nat.sqrt_pos.2 hN

theorem sqrt_square_gap (N : ℕ) :
    (N : ℝ) - (Nat.sqrt N : ℝ) ^ 2 ≤
      2 * (Nat.sqrt N : ℝ) + 1 := by
  have h := Nat.lt_succ_sqrt' N
  have h' : (N : ℝ) < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  push_cast at h'
  nlinarith

theorem sqrt_square_lower (N : ℕ) :
    (Nat.sqrt N : ℝ) ^ 2 ≤ N := by
  exact_mod_cast Nat.sqrt_le' N

theorem sqrt_ratio_bound (N : ℕ) (hN : 0 < N) :
    (N : ℝ) / (Nat.sqrt N : ℝ) ≤ (Nat.sqrt N : ℝ) + 2 := by
  let a := Nat.sqrt N
  have ha0 : 0 < a := sqrt_pos_of_pos N hN
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have hgap' := Nat.lt_succ_sqrt' N
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have hsqNat : (a + 1) ^ 2 = a * a + 2 * a + 1 := by ring
  have hNat : N ≤ a * a + 2 * a := by
    rw [hsqNat] at hgap'
    omega
  have hR : (N : ℝ) ≤ (a : ℝ) * a + 2 * a := by exact_mod_cast hNat
  apply (div_le_iff₀ haR).2
  nlinarith [hR]

theorem sqrt_log_gap_bound (N : ℕ) (hN : 0 < N) :
    0 ≤ Real.log (N : ℝ) - 2 * Real.log (Nat.sqrt N : ℝ) ∧
      Real.log (N : ℝ) - 2 * Real.log (Nat.sqrt N : ℝ) ≤
        2 / (Nat.sqrt N : ℝ) := by
  let a := Nat.sqrt N
  have ha0 : (0 : ℝ) < a := by
    exact_mod_cast sqrt_pos_of_pos N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have haSq : (a : ℝ) ^ 2 ≤ N := sqrt_square_lower N
  have hratio : (N : ℝ) / (a : ℝ) ^ 2 ≤ 1 + 2 / a := by
    have hNat : N ≤ a * a + 2 * a := by
      have h' := Nat.lt_succ_sqrt' N
      have hsq : (a + 1) ^ 2 = a * a + 2 * a + 1 := by ring
      rw [hsq] at h'
      omega
    apply (div_le_iff₀ (pow_pos ha0 _)).2
    have hR : (N : ℝ) ≤ a * a + 2 * a := by exact_mod_cast hNat
    field_simp
    nlinarith
  have hlog : Real.log (N : ℝ) - 2 * Real.log (a : ℝ) =
      Real.log ((N : ℝ) / (a : ℝ) ^ 2) := by
    rw [Real.log_div (ne_of_gt hN0) (pow_ne_zero _ (ne_of_gt ha0)), Real.log_pow]
    ring
  have hratio1 : (1 : ℝ) ≤ (N : ℝ) / (a : ℝ) ^ 2 :=
    (le_div_iff₀ (pow_pos ha0 _)).2 (by simpa using haSq)
  rw [hlog]
  constructor
  · exact Real.log_nonneg hratio1
  · exact (Real.log_le_sub_one_of_pos (div_pos hN0 (pow_pos ha0 _))).trans
      (by linarith)

theorem harmonic_euler_error (a : ℕ) (ha : Real.exp (0 : ℝ) ≤ a) :
    |(((harmonic a : ℚ) : ℝ)) - Real.log a -
      Real.eulerMascheroniConstant| ≤ 1 / a := by
  have h := NT0376Euler.eulerLogApprox_error 0 a (by simpa using ha)
  have hγ : NT0376Euler.eulerLogConstant 0 = Real.eulerMascheroniConstant := by
    have h1 := NT0376Euler.ramanujan_part1_ch7_entry13_bernoullipolyadd
    obtain ⟨c, hc, huniq⟩ := h1
    have hc0 := hc.2
    have hconst : NT0376Euler.eulerLogConstant 0 = c 0 := by
      exact (hc.1 0).limUnder_eq
    exact hconst.trans hc0
  simpa [harmonic_eq_sum_Icc, hγ] using h

theorem divisor_two_nat_error (N : ℕ) (hN : 0 < N) :
    |(∑ n ∈ Ioc 0 N, (NT0376Work.dk 2 n : ℝ)) -
        (N : ℝ) * (Real.log (N : ℝ) +
          2 * Real.eulerMascheroniConstant - 1)| ≤
      8 * ((Nat.sqrt N : ℝ) + 1) := by
  let a := Nat.sqrt N
  let S : ℝ := ∑ d ∈ Ioc 0 a, ((N / d : ℕ) : ℝ)
  let H : ℝ := ((harmonic a : ℚ) : ℝ)
  let γ : ℝ := Real.eulerMascheroniConstant
  have ha0 : (0 : ℝ) < a := by
    exact_mod_cast sqrt_pos_of_pos N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha1 : Real.exp (0 : ℝ) ≤ (a : ℝ) := by
    simpa using (show (1 : ℝ) ≤ a from by exact_mod_cast sqrt_pos_of_pos N hN)
  have hS : |S - (N : ℝ) * H| ≤ a := NT0376Work.quotient_sum_harmonic_error N a
  have hH : |H - Real.log (a : ℝ) - γ| ≤ 1 / a :=
    harmonic_euler_error a ha1
  have hL := sqrt_log_gap_bound N hN
  have hgap0 : (0 : ℝ) ≤ (N : ℝ) - a ^ 2 := by
    have := sqrt_square_lower N
    dsimp [a]
    linarith
  have hgap : (N : ℝ) - a ^ 2 ≤ 2 * a + 1 := sqrt_square_gap N
  have hratio := sqrt_ratio_bound N hN
  have hHscale : |(N : ℝ) * (H - Real.log (a : ℝ) - γ)| ≤ a + 2 := by
    rw [abs_mul, abs_of_pos hN0]
    calc
      (N : ℝ) * |H - Real.log (a : ℝ) - γ| ≤ (N : ℝ) * (1 / a) :=
        mul_le_mul_of_nonneg_left hH hN0.le
      _ = (N : ℝ) / a := by ring
      _ ≤ a + 2 := hratio
  have hLscale : (N : ℝ) * (Real.log (N : ℝ) - 2 * Real.log (a : ℝ)) ≤
      2 * (a + 2) := by
    calc
      _ ≤ (N : ℝ) * (2 / a) := mul_le_mul_of_nonneg_left hL.2 hN0.le
      _ = 2 * ((N : ℝ) / a) := by ring
      _ ≤ 2 * (a + 2) := by linarith
  have hform :
      (∑ n ∈ Ioc 0 N, (NT0376Work.dk 2 n : ℝ)) -
          (N : ℝ) * (Real.log (N : ℝ) + 2 * γ - 1) =
        2 * (S - (N : ℝ) * H) +
        2 * ((N : ℝ) * (H - Real.log (a : ℝ) - γ)) -
        (N : ℝ) * (Real.log (N : ℝ) - 2 * Real.log (a : ℝ)) +
        ((N : ℝ) - a ^ 2) := by
    rw [NT0376Work.divisor_two_square_hyperbola]
    dsimp [S, γ, a]
    ring
  rw [hform, abs_le]
  have hS' := abs_le.mp hS
  have hH' := abs_le.mp hHscale
  constructor <;> nlinarith [hL.1, hgap0, hgap, hLscale]

end NT0376Base

namespace NT0376Induction

open Finset
open Filter Asymptotics

noncomputable def shortMain (N a : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 a,
    ((N : ℝ) / d) * P.eval (Real.log ((N : ℝ) / d))

noncomputable def shortError (k N a : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 a,
    (NT0376Work.Dk (k + 1) ((N : ℝ) / d) -
      ((N : ℝ) / d) * P.eval (Real.log ((N : ℝ) / d)))

noncomputable def quotientError (k N b : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 b,
    (NT0376Work.dk (k + 1) n : ℝ) *
      (((N / n : ℕ) : ℝ) - (N : ℝ) / n)

/-- Exact induction decomposition after an asymmetric Dirichlet hyperbola
split. The two errors are finite sums, so they can be estimated directly from
the previous summatory asymptotic and the rounding error. -/
theorem hyperbola_main_error_identity (k N a : ℕ) (P : Polynomial ℝ)
    (ha0 : 0 < a) (haN : a ≤ N) :
    NT0376Work.Dk (k + 2) N =
      shortMain N a P + shortError k N a P +
      (N : ℝ) * (∑ n ∈ Ioc 0 (N / a),
        (NT0376Work.dk (k + 1) n : ℝ) / n) +
      quotientError k N (N / a) -
      (a : ℝ) * NT0376Work.Dk (k + 1) ((N / a : ℕ) : ℝ) := by
  rw [NT0376Work.Dk_at_nat,
    NT0376Work.generalized_divisor_quotient_hyperbola k N a ha0 haN]
  have hshort :
      (∑ d ∈ Ioc 0 a,
        ∑ m ∈ Ioc 0 (N / d), (NT0376Work.dk (k + 1) m : ℝ)) =
        shortMain N a P + shortError k N a P := by
    simp only [shortMain, shortError, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hD : NT0376Work.Dk (k + 1) ((N : ℝ) / d) =
        NT0376Work.Dk (k + 1) ((N / d : ℕ) : ℝ) := by
      simp [NT0376Work.Dk, Nat.floor_div_eq_div]
    rw [hD]
    rw [← NT0376Work.Dk_at_nat]
    ring
  rw [hshort, ← NT0376Work.Dk_at_nat]
  have hquot :
      (∑ n ∈ Ioc 0 (N / a),
        (NT0376Work.dk (k + 1) n : ℝ) * ((N / n : ℕ) : ℝ)) =
      (N : ℝ) * (∑ n ∈ Ioc 0 (N / a),
        (NT0376Work.dk (k + 1) n : ℝ) / n) +
        quotientError k N (N / a) := by
    simp only [quotientError, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hquot]
  ring

theorem quotientError_bound (k N b : ℕ) :
    |quotientError k N b| ≤ NT0376Work.Dk (k + 1) b := by
  unfold quotientError
  rw [NT0376Work.Dk_at_nat]
  calc
    |∑ n ∈ Ioc 0 b,
        (NT0376Work.dk (k + 1) n : ℝ) *
          (((N / n : ℕ) : ℝ) - (N : ℝ) / n)| ≤
      ∑ n ∈ Ioc 0 b,
        |(NT0376Work.dk (k + 1) n : ℝ) *
          (((N / n : ℕ) : ℝ) - (N : ℝ) / n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc 0 b, (NT0376Work.dk (k + 1) n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left
        (NT0376Work.quotient_real_error N n (Finset.mem_Ioc.mp hn).1)
        (Nat.cast_nonneg _)

theorem quotientError_growth (k N b : ℕ) :
    |quotientError k N b| ≤
      (b : ℝ) * (1 + Real.log (b : ℝ)) ^ k := by
  have hb := quotientError_bound k N b
  rw [NT0376Work.Dk_at_nat] at hb
  exact hb.trans (NT0376Work.sum_dk_le_log_pow k b)

theorem quotient_rpow_le_harmonic_term (N a d : ℕ)
    (hd0 : 0 < d) (hda : d ≤ a) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (((N / d : ℕ) : ℝ)) ^ θ ≤
      (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hd0 hda)
  have hquot : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hpow : (((N / d : ℕ) : ℝ)) ^ θ ≤
      ((N : ℝ) / d) ^ θ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hquot hθ0
  have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
  have hdpow : (d : ℝ) ^ (1 - θ) ≤ (a : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow hdR.le hdaR (by linarith)
  have hdθ : (0 : ℝ) < (d : ℝ) ^ θ := Real.rpow_pos_of_pos hdR _
  have hd1 : (d : ℝ) ^ (1 - θ) = (d : ℝ) / (d : ℝ) ^ θ := by
    rw [Real.rpow_sub hdR, Real.rpow_one]
  calc
    _ ≤ ((N : ℝ) / d) ^ θ := hpow
    _ = (N : ℝ) ^ θ / (d : ℝ) ^ θ :=
      Real.div_rpow (Nat.cast_nonneg _) hdR.le θ
    _ ≤ (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ := by
      have hNθ : (0 : ℝ) ≤ (N : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [hd1] at hdpow
      have hrec : ((d : ℝ) ^ θ)⁻¹ ≤ (a : ℝ) ^ (1 - θ) / d := by
        rw [inv_eq_one_div]
        have hmul : (d : ℝ) ≤ (a : ℝ) ^ (1 - θ) * (d : ℝ) ^ θ :=
          (div_le_iff₀ hdθ).mp hdpow
        exact (div_le_div_iff₀ hdθ hdR).2 (by simpa [mul_comm] using hmul)
      have hstep : (N : ℝ) ^ θ / (d : ℝ) ^ θ ≤
          (N : ℝ) ^ θ * ((a : ℝ) ^ (1 - θ) / d) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrec hNθ
      convert hstep using 1; ring

theorem quotient_rpow_sum_bound (N a : ℕ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ d ∈ Ioc 0 a, (((N / d : ℕ) : ℝ)) ^ θ) ≤
      (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
        (((harmonic a : ℚ) : ℝ)) := by
  have hterm : ∀ d ∈ Ioc 0 a,
      (((N / d : ℕ) : ℝ)) ^ θ ≤
        (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ := by
    intro d hd
    exact quotient_rpow_le_harmonic_term N a d
      (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hd).2 θ hθ0 hθ1
  calc
    _ ≤ ∑ d ∈ Ioc 0 a,
        (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ :=
      Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
        (((harmonic a : ℚ) : ℝ)) := by
      rw [← Finset.mul_sum]
      have hh : (((harmonic a : ℚ) : ℝ)) =
          ∑ d ∈ Ioc 0 a, (d : ℝ)⁻¹ := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        congr 1
      rw [hh]

theorem real_quotient_rpow_sum_bound (N a : ℕ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ d ∈ Ioc 0 a, ((N : ℝ) / d) ^ θ) ≤
      (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
        (((harmonic a : ℚ) : ℝ)) := by
  have hterm : ∀ d ∈ Ioc 0 a,
      ((N : ℝ) / d) ^ θ ≤
        (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ := by
    intro d hd
    have hd0 := (Finset.mem_Ioc.mp hd).1
    have hda := (Finset.mem_Ioc.mp hd).2
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
    have hdpow : (d : ℝ) ^ (1 - θ) ≤ (a : ℝ) ^ (1 - θ) :=
      Real.rpow_le_rpow hdR.le hdaR (by linarith)
    have hdθ : (0 : ℝ) < (d : ℝ) ^ θ := Real.rpow_pos_of_pos hdR _
    have hd1 : (d : ℝ) ^ (1 - θ) = (d : ℝ) / (d : ℝ) ^ θ := by
      rw [Real.rpow_sub hdR, Real.rpow_one]
    rw [hd1] at hdpow
    have hrec : ((d : ℝ) ^ θ)⁻¹ ≤ (a : ℝ) ^ (1 - θ) / d := by
      rw [inv_eq_one_div]
      have hmul : (d : ℝ) ≤ (a : ℝ) ^ (1 - θ) * (d : ℝ) ^ θ :=
        (div_le_iff₀ hdθ).mp hdpow
      exact (div_le_div_iff₀ hdθ hdR).2 (by simpa [mul_comm] using hmul)
    have hNθ : (0 : ℝ) ≤ (N : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      ((N : ℝ) / d) ^ θ = (N : ℝ) ^ θ / (d : ℝ) ^ θ :=
        Real.div_rpow (Nat.cast_nonneg _) hdR.le θ
      _ ≤ (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ := by
        have hstep : (N : ℝ) ^ θ / (d : ℝ) ^ θ ≤
            (N : ℝ) ^ θ * ((a : ℝ) ^ (1 - θ) / d) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrec hNθ
        convert hstep using 1; ring
  calc
    _ ≤ ∑ d ∈ Ioc 0 a,
        (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) * (d : ℝ)⁻¹ :=
      Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
        (((harmonic a : ℚ) : ℝ)) := by
      rw [← Finset.mul_sum]
      have hh : (((harmonic a : ℚ) : ℝ)) =
          ∑ d ∈ Ioc 0 a, (d : ℝ)⁻¹ := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        congr 1
      rw [hh]

theorem shortError_bound (k N a m : ℕ) (P : Polynomial ℝ)
    (θ C : ℝ) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hN : 1 ≤ N)
    (hbound : ∀ d ∈ Ioc 0 a,
      |NT0376Work.Dk (k + 1) ((N : ℝ) / d) -
          ((N : ℝ) / d) *
            P.eval (Real.log ((N : ℝ) / d))| ≤
        C * ((N : ℝ) / d) ^ θ * Real.log (N : ℝ) ^ m) :
    |shortError k N a P| ≤
      C * Real.log (N : ℝ) ^ m *
        ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
          (((harmonic a : ℚ) : ℝ))) := by
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  have hcm : 0 ≤ C * Real.log (N : ℝ) ^ m :=
    mul_nonneg hC (pow_nonneg hlog _)
  calc
    |shortError k N a P| ≤
      ∑ d ∈ Ioc 0 a,
        |NT0376Work.Dk (k + 1) ((N : ℝ) / d) -
          ((N : ℝ) / d) *
            P.eval (Real.log ((N : ℝ) / d))| := by
      unfold shortError
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 a,
        C * Real.log (N : ℝ) ^ m * ((N : ℝ) / d) ^ θ := by
      apply Finset.sum_le_sum
      intro d hd
      simpa [mul_assoc, mul_comm, mul_left_comm] using hbound d hd
    _ = C * Real.log (N : ℝ) ^ m *
        ∑ d ∈ Ioc 0 a, ((N : ℝ) / d) ^ θ := by
      rw [Finset.mul_sum]
    _ ≤ C * Real.log (N : ℝ) ^ m *
        ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
          (((harmonic a : ℚ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (real_quotient_rpow_sum_bound N a θ hθ0 hθ1) hcm

theorem shortError_bound_from_tail (k N a m : ℕ) (P : Polynomial ℝ)
    (θ C x₀ : ℝ) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : 0 < a) (haN : a ≤ N)
    (hcut : x₀ ≤ (N : ℝ) / a)
    (hbound : ∀ x : ℝ, x₀ ≤ x →
      |NT0376Work.Dk (k + 1) x -
        x * P.eval (Real.log x)| ≤ C * x ^ θ * Real.log x ^ m) :
    |shortError k N a P| ≤
      C * Real.log (N : ℝ) ^ m *
        ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
          (((harmonic a : ℚ) : ℝ))) := by
  have hN : 1 ≤ N := haN.trans' ha
  apply shortError_bound k N a m P θ C hC hθ0 hθ1 hN
  intro d hd
  have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hda : d ≤ a := (Finset.mem_Ioc.mp hd).2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le ha haN)
  have hquot : (N : ℝ) / a ≤ (N : ℝ) / d :=
    div_le_div_of_nonneg_left hNreal.le hdR hdaR
  have hleN : (N : ℝ) / d ≤ N := by
    apply (div_le_iff₀ hdR).2
    nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd0]
  have hlog : Real.log ((N : ℝ) / d) ≤ Real.log (N : ℝ) := by
    exact Real.log_le_log (div_pos hNreal hdR) hleN
  have hlog0 : 0 ≤ Real.log ((N : ℝ) / d) := by
    apply Real.log_nonneg
    have hNge : (a : ℝ) ≤ N := by exact_mod_cast haN
    exact (one_le_div hdR).2 (hdaR.trans hNge)
  have hpow : Real.log ((N : ℝ) / d) ^ m ≤ Real.log (N : ℝ) ^ m :=
    pow_le_pow_left₀ hlog0 hlog _
  have hmain := hbound _ (hcut.trans hquot)
  calc
    _ ≤ C * ((N : ℝ) / d) ^ θ * Real.log ((N : ℝ) / d) ^ m := hmain
    _ ≤ C * ((N : ℝ) / d) ^ θ * Real.log (N : ℝ) ^ m := by
      gcongr

theorem shortError_bound_log (k N a m : ℕ) (P : Polynomial ℝ)
    (θ C x₀ : ℝ) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : 0 < a) (haN : a ≤ N)
    (hcut : x₀ ≤ (N : ℝ) / a)
    (hbound : ∀ x : ℝ, x₀ ≤ x →
      |NT0376Work.Dk (k + 1) x -
        x * P.eval (Real.log x)| ≤ C * x ^ θ * Real.log x ^ m) :
    |shortError k N a P| ≤
      C * (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
        Real.log (N : ℝ) ^ m * (1 + Real.log (N : ℝ)) := by
  have hbase := shortError_bound_from_tail k N a m P θ C x₀
    hC hθ0 hθ1 ha haN hcut hbound
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast haN.trans' ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hlog : Real.log (a : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log haR (by exact_mod_cast haN)
  have hha : (((harmonic a : ℚ) : ℝ)) ≤ 1 + Real.log (a : ℝ) := by
    exact_mod_cast harmonic_le_one_add_log a
  have hh : (((harmonic a : ℚ) : ℝ)) ≤ 1 + Real.log (N : ℝ) :=
    hha.trans (by linarith)
  have hfac : 0 ≤ C * Real.log (N : ℝ) ^ m *
      ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ)) := by positivity
  calc
    _ ≤ C * Real.log (N : ℝ) ^ m *
        ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
          (((harmonic a : ℚ) : ℝ))) := hbase
    _ ≤ C * Real.log (N : ℝ) ^ m *
        ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) *
          (1 + Real.log (N : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left hh hfac]
    _ = _ := by ring

theorem shortMain_euler (N a : ℕ) (P : Polynomial ℝ)
    (hN : 0 < N) (ha : 0 < a) :
    shortMain N a P =
      (N : ℝ) *
        ((NT0376EulerBridge.eulerTransform
          (NT0376Polynomial.shift P (Real.log (N : ℝ)))).eval
            (Real.log (a : ℝ)) +
          NT0376EulerBridge.eulerResidual
            (NT0376Polynomial.shift P (Real.log (N : ℝ))) a) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 a) :
      ((N : ℝ) / d) * P.eval (Real.log ((N : ℝ) / d)) =
        (N : ℝ) *
          (NT0376Polynomial.shift P (Real.log (N : ℝ))).eval
            (Real.log (d : ℝ)) / d := by
    have hdreal : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    rw [NT0376Polynomial.shift_eval, Real.log_div hNreal.ne' hdreal.ne']
    ring
  unfold shortMain
  calc
    (∑ d ∈ Ioc 0 a,
      ((N : ℝ) / d) * P.eval (Real.log ((N : ℝ) / d))) =
        (N : ℝ) * ∑ d ∈ Ioc 0 a,
          (NT0376Polynomial.shift P (Real.log (N : ℝ))).eval
            (Real.log (d : ℝ)) / d := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          convert hterm d hd using 1 <;> ring
    _ = _ := by
      simp only [NT0376EulerBridge.eulerResidual]
      ring

theorem shifted_eulerResidual_bound (P : Polynomial ℝ) (t : ℝ) (a : ℕ)
    (ht : 1 ≤ t) (ha : 0 < a)
    (hloga : 0 ≤ Real.log (a : ℝ)) (hlogat : Real.log (a : ℝ) ≤ t)
    (hexp : ∀ j ∈ Finset.range (P.natDegree + 1),
      Real.exp (j : ℝ) ≤ a) :
    |NT0376EulerBridge.eulerResidual (NT0376Polynomial.shift P t) a| ≤
      NT0376Polynomial.shiftCoeffConstant P * t ^ P.natDegree / a := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have href := NT0376EulerBridge.eulerResidual_bound_refined
    (NT0376Polynomial.shift P t) a (by
      rw [NT0376Polynomial.shift_natDegree]
      exact hexp)
  rw [NT0376Polynomial.shift_natDegree] at href
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      |(NT0376Polynomial.shift P t).coeff j| *
          (Real.log (a : ℝ) ^ j / a) ≤
        t ^ P.natDegree / a *
          (∑ i ∈ Finset.range ((P.hasseDeriv j).natDegree + 1),
            |(P.hasseDeriv j).coeff i|) := by
    intro j hj
    let Cj := ∑ i ∈ Finset.range ((P.hasseDeriv j).natDegree + 1),
      |(P.hasseDeriv j).coeff i|
    have hCj : 0 ≤ Cj := Finset.sum_nonneg (by intro i hi; positivity)
    have hjdeg : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hhasse := Polynomial.natDegree_hasseDeriv_le P j
    have heval := NT0376Polynomial.eval_bound (P.hasseDeriv j) t t ht
      (by rw [abs_of_nonneg (by linarith : 0 ≤ t)])
    have hcoeff : |(NT0376Polynomial.shift P t).coeff j| ≤
        t ^ (P.natDegree - j) * Cj := by
      rw [NT0376Polynomial.shift_coeff, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, mul_one]
      exact heval.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht hhasse) hCj)
    have hlogpow : Real.log (a : ℝ) ^ j ≤ t ^ j :=
      pow_le_pow_left₀ hloga hlogat _
    have hpoweq : t ^ (P.natDegree - j) * t ^ j = t ^ P.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hjdeg]
    calc
      _ ≤ (t ^ (P.natDegree - j) * Cj) *
            (Real.log (a : ℝ) ^ j / a) := by
              gcongr
      _ ≤ (t ^ (P.natDegree - j) * Cj) * (t ^ j / a) := by
        gcongr
      _ = t ^ P.natDegree / a * Cj := by
        rw [← hpoweq]
        ring
  calc
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
        |(NT0376Polynomial.shift P t).coeff j| *
          (Real.log (a : ℝ) ^ j / a) := href
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
        t ^ P.natDegree / a *
          (∑ i ∈ Finset.range ((P.hasseDeriv j).natDegree + 1),
            |(P.hasseDeriv j).coeff i|) := Finset.sum_le_sum hterm
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [NT0376Polynomial.shiftCoeffConstant]
      ring

theorem full_recurrence_identity (k N a : ℕ) (P : Polynomial ℝ)
    (ha0 : 0 < a) (haN : a ≤ N) :
    NT0376Work.Dk (k + 2) N =
      (N : ℝ) *
        ((NT0376EulerBridge.eulerTransform
          (NT0376Polynomial.shift P (Real.log (N : ℝ)))).eval
            (Real.log (a : ℝ)) +
          NT0376EulerBridge.eulerResidual
            (NT0376Polynomial.shift P (Real.log (N : ℝ))) a) +
      shortError k N a P +
      (N : ℝ) *
        ((P + NT0376EulerBridge.eulerTransform P).eval
            (Real.log ((N / a : ℕ) : ℝ)) +
          NT0376EulerBridge.eulerResidual P (N / a) +
          (NT0376EulerBridge.summatoryResidual
              (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / a) -
              P.eval (Real.log ((N / a : ℕ) : ℝ))) /
            (((N / a : ℕ) : ℝ) + 1) +
          ∑ n ∈ Ioc 0 (N / a),
            NT0376EulerBridge.correctionTerm
              (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) +
      quotientError k N (N / a) -
      (a : ℝ) * NT0376Work.Dk (k + 1) ((N / a : ℕ) : ℝ) := by
  have hN : 0 < N := lt_of_lt_of_le ha0 haN
  have hb : 0 < N / a := Nat.div_pos haN ha0
  rw [hyperbola_main_error_identity k N a P ha0 haN,
    shortMain_euler N a P hN ha0]
  have hw := NT0376EulerBridge.weighted_main_euler
    (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / a) hb
  rw [hw]

noncomputable def roundingError (k N a : ℕ) (P : Polynomial ℝ) : ℝ :=
  (N : ℝ) *
    ((NT0376EulerBridge.eulerTransform P).eval
      (Real.log ((N / a : ℕ) : ℝ)) -
     (NT0376EulerBridge.eulerTransform P).eval
      (Real.log ((N : ℝ) / a))) +
  ((N : ℝ) - (a : ℝ) * (N / a : ℕ)) *
    P.eval (Real.log ((N / a : ℕ) : ℝ)) +
  quotientError k N (N / a)

theorem cutoff_remainder_bound (N a : ℕ) (ha : 0 < a) :
    0 ≤ (N : ℝ) - (a : ℝ) * (N / a : ℕ) ∧
      (N : ℝ) - (a : ℝ) * (N / a : ℕ) < (a : ℝ) := by
  have h := Nat.mod_lt N ha
  have hdiv := Nat.mod_add_div N a
  have hrem : (N : ℝ) - (a : ℝ) * (N / a : ℕ) = ((N % a : ℕ) : ℝ) := by
    have hc : (N : ℝ) = ((N % a : ℕ) : ℝ) + (a : ℝ) * (N / a : ℕ) := by
      exact_mod_cast hdiv.symm
    linarith
  rw [hrem]
  constructor
  · positivity
  · exact_mod_cast h

theorem cutoff_log_gap (N a : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    0 ≤ Real.log ((N : ℝ) / a) - Real.log ((N / a : ℕ) : ℝ) ∧
      Real.log ((N : ℝ) / a) - Real.log ((N / a : ℕ) : ℝ) ≤
        (((N / a : ℕ) : ℝ))⁻¹ := by
  let b := N / a
  have hb : 0 < b := Nat.div_pos haN ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hble : (b : ℝ) ≤ (N : ℝ) / a := by
    apply (le_div_iff₀ haR).2
    exact_mod_cast (Nat.div_mul_le_self N a)
  have hblt : (N : ℝ) / a < (b : ℝ) + 1 := by
    have hrem := (cutoff_remainder_bound N a ha).2
    dsimp [b]
    apply (div_lt_iff₀ haR).2
    push_cast
    nlinarith
  have hlogle : Real.log (b : ℝ) ≤ Real.log ((N : ℝ) / a) :=
    Real.log_le_log hbR hble
  have hgap : Real.log ((N : ℝ) / a) - Real.log (b : ℝ) ≤
      ((N : ℝ) / a - b) / b := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (lt_of_lt_of_le hbR hble) hbR)
    rw [Real.log_div (ne_of_gt (lt_of_lt_of_le hbR hble)) hbR.ne'] at h
    convert h using 1 <;> field_simp <;> ring
  have hsmall : ((N : ℝ) / a - b) / b ≤ (b : ℝ)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ hbR hbR).2 (by nlinarith)
  exact ⟨sub_nonneg.mpr hlogle, hgap.trans hsmall⟩

theorem roundingError_bound (k N a : ℕ) (P : Polynomial ℝ)
    (T : ℝ) (ha : 0 < a) (haN : a ≤ N) (hT : 1 ≤ T)
    (hlogb : |Real.log ((N / a : ℕ) : ℝ)| ≤ T)
    (hlogreal : |Real.log ((N : ℝ) / a)| ≤ T) :
    |roundingError k N a P| ≤
      ((N : ℝ) / (N / a : ℕ)) *
        T ^ ((NT0376EulerBridge.eulerTransform P).natDegree - 1) *
        (∑ j ∈ Finset.range
            ((NT0376EulerBridge.eulerTransform P).natDegree + 1),
          |(NT0376EulerBridge.eulerTransform P).coeff j| * j) +
      (a : ℝ) * T ^ P.natDegree *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) +
      ((N / a : ℕ) : ℝ) *
        (1 + Real.log ((N / a : ℕ) : ℝ)) ^ k := by
  let b := N / a
  let Q := NT0376EulerBridge.eulerTransform P
  let L := ∑ j ∈ Finset.range (Q.natDegree + 1), |Q.coeff j| * j
  let A := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  have hb : 0 < b := Nat.div_pos haN ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hNreal : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hareal : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg (by intro j hj; positivity)
  have hA : 0 ≤ A := Finset.sum_nonneg (by intro j hj; positivity)
  have hgap := cutoff_log_gap N a ha haN
  have hq : |Q.eval (Real.log (b : ℝ)) -
      Q.eval (Real.log ((N : ℝ) / a))| ≤
        ((b : ℝ))⁻¹ * T ^ (Q.natDegree - 1) * L := by
    have hp := NT0376Polynomial.eval_sub_bound Q
      (Real.log (b : ℝ)) (Real.log ((N : ℝ) / a)) T hT hlogb hlogreal
    have habs : |Real.log (b : ℝ) - Real.log ((N : ℝ) / a)| ≤
        ((b : ℝ))⁻¹ := by
      rw [abs_sub_comm, abs_of_nonneg hgap.1]
      exact hgap.2
    exact hp.trans (by gcongr)
  have hp : |P.eval (Real.log (b : ℝ))| ≤ T ^ P.natDegree * A :=
    NT0376Polynomial.eval_bound P _ T hT hlogb
  have hrem := cutoff_remainder_bound N a ha
  have hqerr := quotientError_growth k N b
  dsimp [roundingError]
  calc
    _ ≤ |(N : ℝ) * (Q.eval (Real.log (b : ℝ)) -
          Q.eval (Real.log ((N : ℝ) / a)))| +
        |((N : ℝ) - (a : ℝ) * b) * P.eval (Real.log (b : ℝ))| +
        |quotientError k N b| := by
          dsimp [b, Q]
          have h₁ := abs_add_le
            ((N : ℝ) * ((NT0376EulerBridge.eulerTransform P).eval
                (Real.log ((N / a : ℕ) : ℝ)) -
              (NT0376EulerBridge.eulerTransform P).eval
                (Real.log ((N : ℝ) / a))))
            (((N : ℝ) - (a : ℝ) * (N / a : ℕ)) *
              P.eval (Real.log ((N / a : ℕ) : ℝ)))
          have h₂ := abs_add_le
            ((N : ℝ) * ((NT0376EulerBridge.eulerTransform P).eval
                (Real.log ((N / a : ℕ) : ℝ)) -
              (NT0376EulerBridge.eulerTransform P).eval
                (Real.log ((N : ℝ) / a))) +
              ((N : ℝ) - (a : ℝ) * (N / a : ℕ)) *
                P.eval (Real.log ((N / a : ℕ) : ℝ)))
            (quotientError k N (N / a))
          linarith
    _ ≤ ((N : ℝ) / b) * T ^ (Q.natDegree - 1) * L +
        (a : ℝ) * T ^ P.natDegree * A +
        (b : ℝ) * (1 + Real.log (b : ℝ)) ^ k := by
      apply add_le_add
      · apply add_le_add
        · rw [abs_mul, abs_of_nonneg hNreal]
          calc
            _ ≤ (N : ℝ) * (((b : ℝ))⁻¹ * T ^ (Q.natDegree - 1) * L) :=
              mul_le_mul_of_nonneg_left hq hNreal
            _ = _ := by ring
        · rw [abs_mul, abs_of_nonneg hrem.1]
          calc
            _ ≤ ((N : ℝ) - (a : ℝ) * b) * (T ^ P.natDegree * A) :=
              mul_le_mul_of_nonneg_left hp hrem.1
            _ ≤ (a : ℝ) * (T ^ P.natDegree * A) := by
              gcongr
              exact hrem.2.le
            _ = _ := by ring
      · exact hqerr
    _ = _ := rfl

noncomputable def cutoff (N : ℕ) (r : ℝ) : ℕ :=
  ⌈(N : ℝ) ^ r⌉₊

theorem cutoff_ceiling_bounds (N : ℕ) (r : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ cutoff N r ∧ cutoff N r ≤ N ∧
      (N : ℝ) ^ r ≤ (cutoff N r : ℝ) ∧
      (cutoff N r : ℝ) < 2 * (N : ℝ) ^ r := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) ^ r :=
    Real.one_le_rpow hNR hr0
  have hNrN : (N : ℝ) ^ r ≤ (N : ℝ) := by
    convert Real.rpow_le_rpow_of_exponent_le hNR hr1 using 1
    exact (Real.rpow_one _).symm
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
  constructor
  · unfold cutoff
    exact Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hNr1)
  constructor
  · unfold cutoff
    exact Nat.ceil_le.mpr hNrN
  constructor
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one hpos).trans_le (by linarith)

theorem quotient_cutoff_bounds (N a : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    (N : ℝ) / (2 * a) < ((N / a : ℕ) : ℝ) ∧
      ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a ∧
      (N : ℝ) / ((N / a : ℕ) : ℝ) < 2 * a := by
  let b := N / a
  have hb : 0 < b := Nat.div_pos haN ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hrem := (cutoff_remainder_bound N a ha).2
  have hNlt : (N : ℝ) < 2 * (a : ℝ) * b := by
    have hab : (a : ℝ) ≤ (a : ℝ) * b := by nlinarith
    nlinarith
  constructor
  · apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * a)).2
    nlinarith
  constructor
  · apply (le_div_iff₀ haR).2
    exact_mod_cast Nat.div_mul_le_self N a
  · apply (div_lt_iff₀ (by positivity : (0 : ℝ) < b)).2
    nlinarith

theorem summatoryResidual_dk (k n : ℕ) (P : Polynomial ℝ) :
    NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P n =
      NT0376Work.Dk (k + 1) n -
        (n : ℝ) * P.eval (Real.log (n : ℝ)) := by
  simp only [NT0376EulerBridge.summatoryResidual,
    NT0376EulerBridge.summatory, NT0376Work.Dk_at_nat]

theorem correctionTerm_zero (a : ℕ → ℝ) (P : Polynomial ℝ) :
    NT0376EulerBridge.correctionTerm a P 0 = 0 := by
  simp [NT0376EulerBridge.correctionTerm]

theorem correctionTerm_finite_sub_tsum (a : ℕ → ℝ) (P : Polynomial ℝ)
    (b : ℕ) (hs : Summable (NT0376EulerBridge.correctionTerm a P)) :
    (∑ n ∈ Ioc 0 b, NT0376EulerBridge.correctionTerm a P n) -
      (∑' n, NT0376EulerBridge.correctionTerm a P n) =
    -(∑' j, NT0376EulerBridge.correctionTerm a P (b + 1 + j)) := by
  have hfin : (∑ n ∈ Ioc 0 b, NT0376EulerBridge.correctionTerm a P n) =
      ∑ n ∈ Finset.range (b + 1), NT0376EulerBridge.correctionTerm a P n := by
    rw [Nat.range_succ_eq_Icc_zero,
      Finset.Icc_eq_cons_Ioc (Nat.zero_le b), Finset.sum_cons,
      correctionTerm_zero]
    ring
  rw [hfin]
  have hsum := hs.sum_add_tsum_nat_add (b + 1)
  have htail : (∑' i, NT0376EulerBridge.correctionTerm a P (i + (b + 1))) =
      ∑' j, NT0376EulerBridge.correctionTerm a P (b + 1 + j) := by
    congr 1
    funext j
    rw [Nat.add_comm]
  rw [← htail]
  linarith

theorem polynomial_log_bound (P : Polynomial ℝ) (m : ℕ)
    (hdeg : P.natDegree ≤ m) (n : ℕ) (hn : Real.exp 1 ≤ n) :
    |P.eval (Real.log (n : ℝ))| ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) *
        Real.log (n : ℝ) ^ m := by
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) hn
  have h := NT0376Polynomial.eval_bound P (Real.log (n : ℝ))
    (Real.log (n : ℝ)) hlog (by rw [abs_of_nonneg (zero_le_one.trans hlog)])
  calc
    _ ≤ Real.log (n : ℝ) ^ P.natDegree *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) := h
    _ ≤ Real.log (n : ℝ) ^ m *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlog hdeg)
        (Finset.sum_nonneg (by intro j hj; positivity))
    _ = _ := by ring

theorem polynomial_log_isBigO (P : Polynomial ℝ) (θ : ℝ) (m : ℕ)
    (hθ : 0 ≤ θ) (hdeg : P.natDegree ≤ m) :
    (fun n : ℕ => P.eval (Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) := by
  let C := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with n hn
  have hnexp : Real.exp 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hpoly := polynomial_log_bound P m hdeg n hnexp
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_exp (by norm_num)).trans hnexp
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1 hθ
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have htarget : C * Real.log (n : ℝ) ^ m ≤
      C * ((n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) := by
    have hpow := mul_le_mul_of_nonneg_right hrpow (pow_nonneg hlog0 m)
    have hC : 0 ≤ C := Finset.sum_nonneg (by intro j hj; positivity)
    nlinarith [mul_le_mul_of_nonneg_left hpow hC]
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity :
    0 ≤ (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m)] using hpoly.trans htarget

theorem polynomial_log_isBigO_succ (P : Polynomial ℝ) (θ : ℝ) (m : ℕ)
    (hθ : 0 < θ) (hdeg : P.natDegree ≤ m + 1) :
    (fun n : ℕ => P.eval (Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) := by
  have hP := polynomial_log_isBigO P 0 (m + 1) le_rfl hdeg
  have hP' : (fun n : ℕ => P.eval (Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => Real.log (n : ℝ) ^ (m + 1)) := by
    convert hP using 1
    · funext n
      simp
  have hlog := NT0376Tail.log_pow_isBigO_nat_rpow 1 θ hθ
  have hmul := hlog.mul
    (Asymptotics.isBigO_refl
      (fun n : ℕ => Real.log (n : ℝ) ^ m) Filter.atTop)
  have hmore : (fun n : ℕ => Real.log (n : ℝ) ^ (m + 1)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) := by
    convert hmul using 1
    funext n
    simp only [pow_succ]
    ring
  exact hP'.trans hmore

theorem correction_tail_isBigO (a : ℕ → ℝ) (P : Polynomial ℝ)
    (θ δ : ℝ) (m : ℕ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hδm : δ * m < 1 - θ)
    (hdeg : P.natDegree ≤ m + 1)
    (hE : (fun n => NT0376EulerBridge.summatoryResidual a P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m)) :
    (fun N : ℕ => ∑' j : ℕ,
      NT0376EulerBridge.correctionTerm a P (N + j)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (θ - 1) * Real.log (N : ℝ) ^ m) := by
  have hP := polynomial_log_isBigO_succ P θ m hθ0 hdeg
  have he := hE.sub hP
  have htail := NT0376SharpTail.weighted_tail_isBigO
    (fun n => NT0376EulerBridge.summatoryResidual a P n -
      P.eval (Real.log (n : ℝ))) θ δ m hδ hδm he
  simpa only [NT0376EulerBridge.correctionTerm] using htail

theorem divisor_exponent_identities (k : ℕ) (hk : 1 ≤ k) :
    let θ : ℝ := 1 - (k : ℝ)⁻¹
    let r : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    θ + r * (1 - θ) = 1 - (((k + 1 : ℕ) : ℝ))⁻¹ ∧
    1 + (1 - r) * (θ - 1) = 1 - (((k + 1 : ℕ) : ℝ))⁻¹ ∧
    r + (1 - r) * θ = 1 - (((k + 1 : ℕ) : ℝ))⁻¹ := by
  dsimp
  norm_cast
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by norm_num
  rw [hcast]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem cutoff_quotient_upper (N : ℕ) (r : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let a := cutoff N r
    let b := N / a
    (b : ℝ) ≤ (N : ℝ) ^ (1 - r) ∧
      (N : ℝ) / a ≤ (N : ℝ) ^ (1 - r) ∧
      (N : ℝ) / b < 4 * (N : ℝ) ^ r := by
  dsimp
  have hbound := cutoff_ceiling_bounds N r hN hr0 hr1
  let a := cutoff N r
  let b := N / a
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one hbound.1
  have haN : a ≤ N := hbound.2.1
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hAr : (0 : ℝ) < (N : ℝ) ^ r := Real.rpow_pos_of_pos hNreal _
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hquot := quotient_cutoff_bounds N a ha haN
  have hreal : (N : ℝ) / a ≤ (N : ℝ) ^ (1 - r) := by
    have hdiv : (N : ℝ) / a ≤ (N : ℝ) / ((N : ℝ) ^ r) :=
      div_le_div_of_nonneg_left hNreal.le hAr hbound.2.2.1
    calc
      _ ≤ (N : ℝ) / (N : ℝ) ^ r := hdiv
      _ = (N : ℝ) ^ (1 - r) := by
        rw [Real.rpow_sub hNreal, Real.rpow_one]
  refine ⟨hquot.2.1.trans hreal, hreal, ?_⟩
  exact hquot.2.2.trans (by linarith [hbound.2.2.2])

theorem cutoff_old_error_power (N : ℕ) (r θ : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ1 : θ ≤ 1) :
    (N : ℝ) ^ θ * (cutoff N r : ℝ) ^ (1 - θ) ≤
      2 ^ (1 - θ) * (N : ℝ) ^ (θ + r * (1 - θ)) := by
  have hbound := cutoff_ceiling_bounds N r hN hr0 hr1
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hrpow : (0 : ℝ) < (N : ℝ) ^ r := Real.rpow_pos_of_pos hNreal _
  have hA : (cutoff N r : ℝ) ^ (1 - θ) ≤
      (2 * (N : ℝ) ^ r) ^ (1 - θ) :=
    Real.rpow_le_rpow (by positivity) hbound.2.2.2.le (by linarith)
  calc
    _ ≤ (N : ℝ) ^ θ * (2 * (N : ℝ) ^ r) ^ (1 - θ) :=
      mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hNreal.le _)
    _ = 2 ^ (1 - θ) * (N : ℝ) ^ (θ + r * (1 - θ)) := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hrpow.le,
        ← Real.rpow_mul hNreal.le]
      rw [show (N : ℝ) ^ θ *
          (2 ^ (1 - θ) * (N : ℝ) ^ (r * (1 - θ))) =
          2 ^ (1 - θ) * ((N : ℝ) ^ θ *
            (N : ℝ) ^ (r * (1 - θ))) by ring,
        ← Real.rpow_add hNreal]

theorem cutoff_log_bounds (N : ℕ) (r : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let a := cutoff N r
    let b := N / a
    0 ≤ Real.log (a : ℝ) ∧
    0 ≤ Real.log (b : ℝ) ∧
    0 ≤ Real.log ((N : ℝ) / a) ∧
    Real.log (a : ℝ) ≤ Real.log (N : ℝ) ∧
    Real.log (b : ℝ) ≤ Real.log (N : ℝ) ∧
    Real.log ((N : ℝ) / a) ≤ Real.log (N : ℝ) := by
  dsimp
  have hcut := cutoff_ceiling_bounds N r hN hr0 hr1
  let a := cutoff N r
  let b := N / a
  have ha : 1 ≤ a := hcut.1
  have haN : a ≤ N := hcut.2.1
  have hb : 1 ≤ b := Nat.div_pos haN (lt_of_lt_of_le Nat.zero_lt_one ha)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hquot1 : (1 : ℝ) ≤ (N : ℝ) / a :=
    (one_le_div haR).mpr (by exact_mod_cast haN)
  have hquotN : (N : ℝ) / a ≤ N := by
    apply (div_le_iff₀ haR).2
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  refine ⟨Real.log_nonneg (by exact_mod_cast ha),
    Real.log_nonneg (by exact_mod_cast hb), Real.log_nonneg hquot1,
    Real.log_le_log haR (by exact_mod_cast haN),
    Real.log_le_log hbR (by exact_mod_cast (Nat.div_le_self N a)),
    Real.log_le_log (by positivity) hquotN⟩

theorem cutoff_quotient_lower (N : ℕ) (r : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (N : ℝ) ^ (1 - r) / 4 <
      ((N / cutoff N r : ℕ) : ℝ) := by
  have hcut := cutoff_ceiling_bounds N r hN hr0 hr1
  let a := cutoff N r
  let b := N / a
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one hcut.1
  have haN : a ≤ N := hcut.2.1
  have hqb := (quotient_cutoff_bounds N a ha haN).1
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hrpow : (0 : ℝ) < (N : ℝ) ^ r := Real.rpow_pos_of_pos hNreal _
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hdiv : (N : ℝ) / (4 * (N : ℝ) ^ r) <
      (N : ℝ) / (2 * a) := by
    apply div_lt_div_of_pos_left hNreal (by positivity)
    nlinarith [hcut.2.2.2]
  have hpower : (N : ℝ) / (4 * (N : ℝ) ^ r) =
      (N : ℝ) ^ (1 - r) / 4 := by
    rw [Real.rpow_sub hNreal, Real.rpow_one]
    ring
  rw [← hpower]
  exact hdiv.trans hqb

theorem cutoff_tail_power (N : ℕ) (r θ : ℝ)
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : θ < 1) :
    (N : ℝ) * ((N / cutoff N r : ℕ) : ℝ) ^ (θ - 1) ≤
      4 ^ (1 - θ) * (N : ℝ) ^ (1 + (1 - r) * (θ - 1)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) ^ (1 - r) :=
    Real.rpow_pos_of_pos hNreal _
  have hb := cutoff_quotient_lower N r hN hr0 hr1
  have hpow : ((N / cutoff N r : ℕ) : ℝ) ^ (θ - 1) ≤
      ((N : ℝ) ^ (1 - r) / 4) ^ (θ - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hb.le (by linarith)
  calc
    _ ≤ (N : ℝ) * (((N : ℝ) ^ (1 - r) / 4) ^ (θ - 1)) :=
      mul_le_mul_of_nonneg_left hpow hNreal.le
    _ = 4 ^ (1 - θ) * (N : ℝ) ^ (1 + (1 - r) * (θ - 1)) := by
      rw [Real.div_rpow hNr.le (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_mul hNreal.le]
      have hfour : (4 : ℝ) ^ (θ - 1) =
          ((4 : ℝ) ^ (1 - θ))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
      rw [hfour]
      have hfourpos : (0 : ℝ) < (4 : ℝ) ^ (1 - θ) := by positivity
      calc
        (N : ℝ) * ((N : ℝ) ^ ((1 - r) * (θ - 1)) /
            ((4 : ℝ) ^ (1 - θ))⁻¹) =
          (4 : ℝ) ^ (1 - θ) *
            ((N : ℝ) * (N : ℝ) ^ ((1 - r) * (θ - 1))) := by
              field_simp
        _ = _ := by
          have hadd : (N : ℝ) * (N : ℝ) ^ ((1 - r) * (θ - 1)) =
              (N : ℝ) ^ (1 + (1 - r) * (θ - 1)) := by
            simpa only [Real.rpow_one] using
              (Real.rpow_add hNreal 1 ((1 - r) * (θ - 1))).symm
          rw [hadd]

theorem recurrence_cutoff_identity (k N a : ℕ) (P : Polynomial ℝ)
    (c : ℝ) (ha0 : 0 < a) (haN : a ≤ N) :
    NT0376Work.Dk (k + 2) N -
      (N : ℝ) * (NT0376Polynomial.nextPolynomial P c).eval
        (Real.log (N : ℝ)) =
      (N : ℝ) *
        NT0376EulerBridge.eulerResidual
          (NT0376Polynomial.shift P (Real.log (N : ℝ))) a +
      shortError k N a P +
      (N : ℝ) * NT0376EulerBridge.eulerResidual P (N / a) +
      (N : ℝ) *
        ((NT0376EulerBridge.summatoryResidual
            (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / a) -
            P.eval (Real.log ((N / a : ℕ) : ℝ))) /
          (((N / a : ℕ) : ℝ) + 1)) +
      (N : ℝ) *
        ((∑ n ∈ Ioc 0 (N / a),
            NT0376EulerBridge.correctionTerm
              (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) - c) +
      -(a : ℝ) *
        NT0376EulerBridge.summatoryResidual
          (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / a) +
      roundingError k N a P := by
  have hN : 0 < N := lt_of_lt_of_le ha0 haN
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hareal : (0 : ℝ) < a := by exact_mod_cast ha0
  have hlog : Real.log ((N : ℝ) / a) =
      Real.log (N : ℝ) - Real.log (a : ℝ) :=
    Real.log_div hNreal.ne' hareal.ne'
  have hpoly := NT0376Polynomial.antiderivative_cutoff_polynomial P
    (Real.log (N : ℝ)) (Real.log (a : ℝ))
  rw [← hlog] at hpoly
  rw [Polynomial.eval_add] at hpoly
  rw [full_recurrence_identity k N a P ha0 haN]
  simp only [roundingError, NT0376Polynomial.nextPolynomial,
    Polynomial.eval_add, Polynomial.eval_C]
  rw [NT0376Work.Dk_at_nat]
  simp only [NT0376EulerBridge.summatoryResidual,
    NT0376EulerBridge.summatory]
  linear_combination (N : ℝ) * hpoly

end NT0376Induction

namespace NT0376Final

open Filter Asymptotics

noncomputable def basePolynomial : Polynomial ℝ :=
  Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)

theorem basePolynomial_degree : basePolynomial.natDegree = 1 := by
  exact Polynomial.natDegree_X_add_C _

theorem base_natural_asymptotic :
    (fun N : ℕ => NT0376Work.Dk 2 N -
      (N : ℝ) * basePolynomial.eval (Real.log (N : ℝ))) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 16
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hbound := NT0376Base.divisor_two_nat_error N (Nat.zero_lt_of_lt hN)
  have hsqrt : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hmain : |NT0376Work.Dk 2 N -
      (N : ℝ) * basePolynomial.eval (Real.log (N : ℝ))| ≤
      8 * ((Nat.sqrt N : ℝ) + 1) := by
    rw [NT0376Work.Dk_at_nat]
    convert hbound using 1 <;> simp [basePolynomial] <;> ring
  have hnonneg : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg] using
    hmain.trans (by nlinarith)

noncomputable def residual (k : ℕ) (P : Polynomial ℝ) (N : ℕ) : ℝ :=
  NT0376Work.Dk k N - (N : ℝ) * P.eval (Real.log (N : ℝ))

noncomputable def correctionConstant (k : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑' n, NT0376EulerBridge.correctionTerm
    (fun j => (NT0376Work.dk k j : ℝ)) P n

noncomputable def successorPolynomial (k : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  NT0376Polynomial.nextPolynomial P (correctionConstant (k + 1) P)

theorem successorPolynomial_degree (k : ℕ) (P : Polynomial ℝ) (hP : P ≠ 0) :
    (successorPolynomial k P).natDegree = P.natDegree + 1 := by
  exact NT0376Polynomial.nextPolynomial_natDegree P _ hP

theorem correctionConstant_summable (k : ℕ) (P : Polynomial ℝ)
    (θ : ℝ) (m : ℕ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hdeg : P.natDegree ≤ m + 1)
    (hE : (fun n : ℕ => residual k P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m)) :
    Summable (NT0376EulerBridge.correctionTerm
      (fun j => (NT0376Work.dk k j : ℝ)) P) := by
  have hres : (fun n => NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk k j : ℝ)) P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ θ * Real.log (n : ℝ) ^ m) := by
    apply hE.congr'
    filter_upwards with n
    rw [residual, NT0376EulerBridge.summatoryResidual,
      NT0376EulerBridge.summatory, NT0376Work.Dk_at_nat]
    exact Filter.EventuallyEq.rfl
  exact NT0376Tail.correctionTerm_summable _ P θ m hθ1 hres
    (NT0376Induction.polynomial_log_isBigO_succ P θ m hθ0 hdeg)

private noncomputable def cutoffAt (k N : ℕ) : ℕ :=
  NT0376Induction.cutoff N (((k + 2 : ℕ) : ℝ)⁻¹)

private noncomputable def targetAt (k N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 - (((k + 2 : ℕ) : ℝ))⁻¹) *
    Real.log (N : ℝ) ^ k

theorem successor_natural_from_errors (k : ℕ) (P : Polynomial ℝ)
    (h₁ : (fun N : ℕ => (N : ℝ) *
      NT0376EulerBridge.eulerResidual
        (NT0376Polynomial.shift P (Real.log (N : ℝ))) (cutoffAt k N))
      =O[atTop] (targetAt k))
    (h₂ : (fun N : ℕ =>
      NT0376Induction.shortError k N (cutoffAt k N) P)
      =O[atTop] (targetAt k))
    (h₃ : (fun N : ℕ => (N : ℝ) *
      NT0376EulerBridge.eulerResidual P (N / cutoffAt k N))
      =O[atTop] (targetAt k))
    (h₄ : (fun N : ℕ => (N : ℝ) *
      ((NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / cutoffAt k N) -
        P.eval (Real.log ((N / cutoffAt k N : ℕ) : ℝ))) /
        (((N / cutoffAt k N : ℕ) : ℝ) + 1)))
      =O[atTop] (targetAt k))
    (h₅ : (fun N : ℕ => (N : ℝ) *
      ((∑ n ∈ Finset.Ioc 0 (N / cutoffAt k N),
          NT0376EulerBridge.correctionTerm
            (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) -
        correctionConstant (k + 1) P))
      =O[atTop] (targetAt k))
    (h₆ : (fun N : ℕ => -(cutoffAt k N : ℝ) *
      NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P
        (N / cutoffAt k N))
      =O[atTop] (targetAt k))
    (h₇ : (fun N : ℕ =>
      NT0376Induction.roundingError k N (cutoffAt k N) P)
      =O[atTop] (targetAt k)) :
    (fun N : ℕ => residual (k + 2) (successorPolynomial k P) N)
      =O[atTop] (targetAt k) := by
  have hsum := (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇
  apply hsum.congr'
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hr0 : (0 : ℝ) ≤ (((k + 2 : ℕ) : ℝ))⁻¹ := by positivity
    have hr1 : (((k + 2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ k + 2 by omega)
    have ha := (NT0376Induction.cutoff_ceiling_bounds N _ hN hr0 hr1).1
    have haN := (NT0376Induction.cutoff_ceiling_bounds N _ hN hr0 hr1).2.1
    have hid := NT0376Induction.recurrence_cutoff_identity k N (cutoffAt k N)
      P (correctionConstant (k + 1) P) (by simpa only [cutoffAt] using ha)
      (by simpa only [cutoffAt] using haN)
    dsimp only [residual, successorPolynomial] at *
    exact hid.symm
  · exact Filter.EventuallyEq.rfl

theorem floor_log_gap (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ)⁻¹ := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxlt : x < (n : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x)
  have hlogle : Real.log (n : ℝ) ≤ Real.log x :=
    Real.log_le_log hnpos hnle
  have hgap : Real.log x - Real.log (n : ℝ) ≤ (x - n) / n := by
    have hxpos : 0 < x := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hxpos hnpos)
    rw [Real.log_div hxpos.ne' hnpos.ne'] at h
    convert h using 1 <;> field_simp <;> ring
  refine ⟨sub_nonneg.mpr hlogle, hgap.trans ?_⟩
  rw [← one_div]
  exact (div_le_div_iff₀ hnpos hnpos).2 (by nlinarith)

theorem floor_polynomial_main_bound (P : Polynomial ℝ) (x : ℝ)
    (hx : Real.exp 1 ≤ x) :
    |x * P.eval (Real.log x) -
      (⌊x⌋₊ : ℝ) * P.eval (Real.log (⌊x⌋₊ : ℝ))| ≤
      Real.log x ^ P.natDegree *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) +
      Real.log x ^ (P.natDegree - 1) *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j) := by
  let n := ⌊x⌋₊
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx1)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxlt : x < (n : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x)
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogle : Real.log (n : ℝ) ≤ Real.log x :=
    Real.log_le_log hnpos hnle
  have hgap := floor_log_gap x hx1
  have hpoly := NT0376Polynomial.eval_bound P (Real.log x) (Real.log x)
    hlog (by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x)])
  have hdiff := NT0376Polynomial.eval_sub_bound P
    (Real.log x) (Real.log (n : ℝ)) (Real.log x) hlog
    (by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x)])
    (by rw [abs_of_nonneg hlogn]; exact hlogle)
  have hdiff' : |P.eval (Real.log x) - P.eval (Real.log (n : ℝ))| ≤
      ((n : ℝ))⁻¹ * Real.log x ^ (P.natDegree - 1) *
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j) := by
    have hgapabs : |Real.log x - Real.log (n : ℝ)| ≤ (n : ℝ)⁻¹ := by
      rw [abs_of_nonneg hgap.1]
      exact hgap.2
    exact hdiff.trans (by gcongr)
  have hrem : 0 ≤ x - (n : ℝ) ∧ x - (n : ℝ) ≤ 1 :=
    ⟨by linarith, by linarith⟩
  calc
    _ = |(x - n) * P.eval (Real.log x) +
          (n : ℝ) * (P.eval (Real.log x) - P.eval (Real.log (n : ℝ)))| := by
            congr 1
            ring
    _ ≤ |(x - n) * P.eval (Real.log x)| +
          |(n : ℝ) * (P.eval (Real.log x) - P.eval (Real.log (n : ℝ)))| :=
      abs_add_le _ _
    _ ≤ Real.log x ^ P.natDegree *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) +
        Real.log x ^ (P.natDegree - 1) *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrem.1, abs_of_pos hnpos]
      have hA : 0 ≤ Real.log x ^ P.natDegree *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) := by positivity
      have hB : 0 ≤ Real.log x ^ (P.natDegree - 1) *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j) := by positivity
      have hfirst := mul_le_mul_of_nonneg_left hpoly hrem.1
      have hfirst' : (x - n) * |P.eval (Real.log x)| ≤
          Real.log x ^ P.natDegree *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) :=
        hfirst.trans (by nlinarith)
      have hsecond := mul_le_mul_of_nonneg_left hdiff' hnpos.le
      have hsecond' : (n : ℝ) * |P.eval (Real.log x) - P.eval (Real.log (n : ℝ))| ≤
          Real.log x ^ (P.natDegree - 1) *
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j) := by
        convert hsecond using 1 <;> field_simp <;> ring
      linarith

theorem floor_polynomial_main_isBigO (P : Polynomial ℝ) (θ : ℝ) (m : ℕ)
    (hθ : 0 < θ) (hdeg : P.natDegree ≤ m + 1) :
    (fun x : ℝ => x * P.eval (Real.log x) -
      (⌊x⌋₊ : ℝ) * P.eval (Real.log (⌊x⌋₊ : ℝ))) =O[atTop]
      (fun x : ℝ => x ^ θ * Real.log x ^ m) := by
  let A := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  let B := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * j
  have hA : 0 ≤ A := Finset.sum_nonneg (by intro j hj; positivity)
  have hB : 0 ≤ B := Finset.sum_nonneg (by intro j hj; positivity)
  apply Asymptotics.IsBigO.of_bound (A / θ + B)
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hrpow1 : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθ.le
  have htarget : 0 ≤ x ^ θ * Real.log x ^ m := by positivity
  have hlogpower := Real.log_le_rpow_div (by linarith : 0 ≤ x) hθ
  have hdegsub : P.natDegree - 1 ≤ m := by omega
  have hfirst : Real.log x ^ P.natDegree * A ≤
      A / θ * (x ^ θ * Real.log x ^ m) := by
    have hpow : Real.log x ^ P.natDegree ≤ Real.log x ^ (m + 1) :=
      pow_le_pow_right₀ hlog1 hdeg
    have hpow' := mul_le_mul_of_nonneg_right hpow hA
    have hlogmul := mul_le_mul_of_nonneg_right hlogpower
      (mul_nonneg hA (pow_nonneg hlog0 m))
    have hrewrite : Real.log x ^ (m + 1) * A =
      Real.log x * (A * Real.log x ^ m) := by rw [pow_succ]; ring
    rw [hrewrite] at hpow'
    calc
      _ ≤ Real.log x * (A * Real.log x ^ m) := hpow'
      _ ≤ x ^ θ / θ * (A * Real.log x ^ m) := hlogmul
      _ = _ := by ring
  have hsecond : Real.log x ^ (P.natDegree - 1) * B ≤
      B * (x ^ θ * Real.log x ^ m) := by
    have hpow : Real.log x ^ (P.natDegree - 1) ≤ Real.log x ^ m :=
      pow_le_pow_right₀ hlog1 hdegsub
    have hpow' := mul_le_mul_of_nonneg_right hpow hB
    have hmul := mul_le_mul_of_nonneg_right hrpow1
      (mul_nonneg hB (pow_nonneg hlog0 m))
    calc
      _ ≤ Real.log x ^ m * B := hpow'
      _ ≤ x ^ θ * (B * Real.log x ^ m) := by
        nlinarith [hmul]
      _ = _ := by ring
  have hbound := floor_polynomial_main_bound P x hx
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg htarget] using
    hbound.trans (by nlinarith [hfirst, hsecond])

theorem natural_to_real_asymptotic (k : ℕ) (P : Polynomial ℝ)
    (θ : ℝ) (m : ℕ) (hθ : 0 < θ) (hdeg : P.natDegree ≤ m + 1)
    (hN : (fun N : ℕ => residual k P N) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ θ * Real.log (N : ℝ) ^ m)) :
    (fun x : ℝ => NT0376Work.Dk k x - x * P.eval (Real.log x)) =O[atTop]
      (fun x : ℝ => x ^ θ * Real.log x ^ m) := by
  have hcomp := hN.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))
  have hfloorTarget :
      (fun x : ℝ => (⌊x⌋₊ : ℝ) ^ θ * Real.log (⌊x⌋₊ : ℝ) ^ m) =O[atTop]
        (fun x : ℝ => x ^ θ * Real.log x ^ m) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hn : 1 ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast hx))
    have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hpow : (⌊x⌋₊ : ℝ) ^ θ ≤ x ^ θ :=
      Real.rpow_le_rpow (by linarith) hnx hθ.le
    have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by linarith) hnx
    have hlog0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg hn
    have hle : (⌊x⌋₊ : ℝ) ^ θ * Real.log (⌊x⌋₊ : ℝ) ^ m ≤
        x ^ θ * Real.log x ^ m := by gcongr
    have hxlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊ : ℝ) ^ θ *
        Real.log (⌊x⌋₊ : ℝ) ^ m),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by exact le_trans (by norm_num) hx) _)
        (pow_nonneg hxlog0 _)),
      one_mul] using hle
  have hfloorResidual :
      (fun x : ℝ => residual k P ⌊x⌋₊) =O[atTop]
        (fun x : ℝ => x ^ θ * Real.log x ^ m) :=
    hcomp.trans hfloorTarget
  have hmain := floor_polynomial_main_isBigO P θ m hθ hdeg
  have hsum := hfloorResidual.sub hmain
  apply hsum.congr'
  · filter_upwards with x
    dsimp only [residual]
    rw [← NT0376Work.Dk_eq_floor k x]
    ring
  · exact Filter.EventuallyEq.rfl

theorem base_real_asymptotic :
    (fun x : ℝ => NT0376Work.Dk 2 x -
      x * basePolynomial.eval (Real.log x)) =O[atTop]
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
  have hN : (fun N : ℕ => residual 2 basePolynomial N) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ 0) := by
    simpa only [residual, pow_zero, mul_one] using base_natural_asymptotic
  have h := natural_to_real_asymptotic 2 basePolynomial (1 / 2 : ℝ) 0
    (by norm_num) (by rw [basePolynomial_degree]) hN
  simpa only [pow_zero, mul_one] using h

theorem quotient_cutoff_tendsto (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (N / cutoffAt k N : ℕ)) atTop atTop := by
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hrlt : r < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < k + 2 by omega)
  have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - r)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - r) / 4)
      atTop atTop := Filter.Tendsto.atTop_div_const (by norm_num) hpow
  have hreal : Filter.Tendsto (fun N : ℕ => ((N / cutoffAt k N : ℕ) : ℝ))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [cutoffAt, r] using
      (NT0376Induction.cutoff_quotient_lower N r hN hr0 hr1).le
  exact tendsto_natCast_atTop_iff.mp hreal

theorem unshifted_euler_error_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ k) :
    (fun N : ℕ => (N : ℝ) *
      NT0376EulerBridge.eulerResidual P (N / cutoffAt k N))
      =O[atTop] (targetAt k) := by
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  let A : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  have hA : 0 ≤ A := Finset.sum_nonneg (by intro j hj; positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hrhalf : r ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (Nat.le_add_left 2 k)
    have hmul : r * (k + 2 : ℕ) = 1 := by
      dsimp [r]
      field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hden) hr0]
  have hbtop : Filter.Tendsto
      (fun N : ℕ => ((N / cutoffAt k N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (quotient_cutoff_tendsto k)
  have hexp : ∀ᶠ N : ℕ in atTop,
      Real.exp (P.natDegree : ℝ) ≤ ((N / cutoffAt k N : ℕ) : ℝ) :=
    hbtop.eventually (eventually_ge_atTop _)
  have hexp1 : ∀ᶠ N : ℕ in atTop,
      Real.exp 1 ≤ ((N / cutoffAt k N : ℕ) : ℝ) :=
    hbtop.eventually (eventually_ge_atTop _)
  apply Asymptotics.IsBigO.of_bound (4 * A)
  filter_upwards [eventually_ge_atTop 1, hexp, hexp1] with N hN hExp hExp1
  let b := N / cutoffAt k N
  have hb0 : 0 < b := by
    have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
    exact Nat.div_pos hcut.2.1 (lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
  have hlogb1 : 1 ≤ Real.log (b : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp1
  have hjexp : ∀ j ∈ Finset.range (P.natDegree + 1), Real.exp (j : ℝ) ≤ b := by
    intro j hj
    exact (Real.exp_le_exp.mpr (by exact_mod_cast
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans hExp
  have hres := NT0376EulerBridge.eulerResidual_bound_degree P b hlogb1 hjexp
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have hbN : (b : ℝ) ≤ N := by exact_mod_cast (Nat.div_le_self N (cutoffAt k N))
    exact hlogb1.trans (Real.log_le_log hbpos hbN)
  have hlogpow : Real.log (b : ℝ) ^ P.natDegree ≤
      Real.log (N : ℝ) ^ k :=
    (pow_le_pow_left₀ hlogs.2.1 hlogs.2.2.2.2.1 _).trans
      (pow_le_pow_right₀ hlogN1 hdeg)
  have hquot := (NT0376Induction.cutoff_quotient_upper N r hN hr0 hr1).2.2
  have hpower : (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 - r) := by
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (by linarith)
  have htarget0 : 0 ≤ targetAt k N := by
    dsimp [targetAt]
    positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hval : |(N : ℝ) * NT0376EulerBridge.eulerResidual P b| ≤
      4 * A * targetAt k N := by
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      _ ≤ (N : ℝ) * (A * (Real.log (b : ℝ) ^ P.natDegree / b)) :=
        mul_le_mul_of_nonneg_left hres hN0
      _ = ((N : ℝ) / b) * A * Real.log (b : ℝ) ^ P.natDegree := by ring
      _ ≤ (4 * (N : ℝ) ^ r) * A * Real.log (N : ℝ) ^ k := by
        gcongr
        exact hquot.le
      _ ≤ (4 * (N : ℝ) ^ (1 - r)) * A * Real.log (N : ℝ) ^ k := by
        gcongr
      _ = 4 * A * targetAt k N := by dsimp [targetAt, r]; ring
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem cutoff_tendsto (k : ℕ) :
    Filter.Tendsto (cutoffAt k) atTop atTop := by
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hrpos : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hrpos).comp tendsto_natCast_atTop_atTop
  have hreal : Filter.Tendsto (fun N : ℕ => (cutoffAt k N : ℝ))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [cutoffAt, r] using
      (NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1).2.2.1
  exact tendsto_natCast_atTop_iff.mp hreal

theorem shifted_euler_error_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ k) :
    (fun N : ℕ => (N : ℝ) *
      NT0376EulerBridge.eulerResidual
        (NT0376Polynomial.shift P (Real.log (N : ℝ))) (cutoffAt k N))
      =O[atTop] (targetAt k) := by
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  let A := NT0376Polynomial.shiftCoeffConstant P
  have hA : 0 ≤ A := NT0376Polynomial.shiftCoeffConstant_nonneg P
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hatop : Filter.Tendsto
      (fun N : ℕ => (cutoffAt k N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (cutoff_tendsto k)
  have hexp : ∀ᶠ N : ℕ in atTop,
      Real.exp (P.natDegree : ℝ) ≤ (cutoffAt k N : ℝ) :=
    hatop.eventually (eventually_ge_atTop _)
  apply Asymptotics.IsBigO.of_bound A
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1)), hexp] with
    N hNexp hExp
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) hNexp'
  let a := cutoffAt k N
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  have ha0 : 0 < a := lt_of_lt_of_le Nat.zero_lt_one hcut.1
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hjexp : ∀ j ∈ Finset.range (P.natDegree + 1), Real.exp (j : ℝ) ≤ a := by
    intro j hj
    exact (Real.exp_le_exp.mpr (by exact_mod_cast
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans hExp
  have hres := NT0376Induction.shifted_eulerResidual_bound P
    (Real.log (N : ℝ)) a hlog1 ha0 hlogs.1 hlogs.2.2.2.1 hjexp
  have hquot := (NT0376Induction.cutoff_quotient_upper N r hN hr0 hr1).2.1
  have hpow : Real.log (N : ℝ) ^ P.natDegree ≤ Real.log (N : ℝ) ^ k :=
    pow_le_pow_right₀ hlog1 hdeg
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hval : |(N : ℝ) *
      NT0376EulerBridge.eulerResidual
        (NT0376Polynomial.shift P (Real.log (N : ℝ))) a| ≤
      A * targetAt k N := by
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      _ ≤ (N : ℝ) * (A * Real.log (N : ℝ) ^ P.natDegree / a) :=
        mul_le_mul_of_nonneg_left hres hN0
      _ = ((N : ℝ) / a) * A * Real.log (N : ℝ) ^ P.natDegree := by ring
      _ ≤ (N : ℝ) ^ (1 - r) * A * Real.log (N : ℝ) ^ k := by
        gcongr
        simpa only [a, cutoffAt, r] using hquot
      _ = A * targetAt k N := by dsimp [targetAt, r]; ring
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem endpoint_residual_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hk : 0 < k)
    (hE : (fun n : ℕ => NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log (n : ℝ) ^ (k - 1))) :
    (fun N : ℕ => -(cutoffAt k N : ℝ) *
      NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P
        (N / cutoffAt k N))
      =O[atTop] (targetAt k) := by
  let θ : ℝ := 1 - ((k + 1 : ℕ) : ℝ)⁻¹
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
  have hθ1 : θ ≤ 1 := sub_le_self _ (by positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hE
  have hCb : ∀ᶠ N : ℕ in atTop,
      ‖NT0376EulerBridge.summatoryResidual
        (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P (N / cutoffAt k N)‖ ≤
      C * ‖((N / cutoffAt k N : ℕ) : ℝ) ^ θ *
        Real.log ((N / cutoffAt k N : ℕ) : ℝ) ^ (k - 1)‖ :=
    (quotient_cutoff_tendsto k).eventually hC
  have hexp := NT0376Induction.divisor_exponent_identities (k + 1)
    (show 1 ≤ k + 1 by omega)
  apply Asymptotics.IsBigO.of_bound (2 ^ (1 - θ) * |C|)
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1)), hCb] with N hNexp hbound
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  let a := cutoffAt k N
  let b := N / a
  have hb0 : 0 < b := Nat.div_pos (by simpa [a, cutoffAt, r] using hcut.2.1)
    (by simpa [a] using lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hlogpow : Real.log (b : ℝ) ^ (k - 1) ≤ Real.log (N : ℝ) ^ k := by
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
      simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) hNexp'
    have h₁ := pow_le_pow_left₀ hlogs.2.1 hlogs.2.2.2.2.1 (k - 1)
    exact h₁.trans (pow_le_pow_right₀ hlogN1 (by omega))
  have hbpow : (b : ℝ) ^ θ ≤ ((N : ℝ) / a) ^ θ := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _)
    · simpa only [a, b] using (Nat.cast_div_le :
        ((N / cutoffAt k N : ℕ) : ℝ) ≤ (N : ℝ) / cutoffAt k N)
    · exact hθ0
  have hmain : (a : ℝ) * (b : ℝ) ^ θ ≤
      2 ^ (1 - θ) * (N : ℝ) ^ (r + (1 - r) * θ) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have ha0 : (0 : ℝ) < a := by exact_mod_cast
      (show 0 < a from by simpa [a] using lt_of_lt_of_le Nat.zero_lt_one hcut.1)
    calc
      _ ≤ (a : ℝ) * ((N : ℝ) / a) ^ θ :=
        mul_le_mul_of_nonneg_left hbpow (Nat.cast_nonneg _)
      _ = (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) := by
        rw [Real.div_rpow hNpos.le ha0.le, Real.rpow_sub ha0, Real.rpow_one]
        field_simp
        congr 1
        dsimp [θ]
        ring
      _ ≤ 2 ^ (1 - θ) * (N : ℝ) ^ (θ + r * (1 - θ)) := by
        simpa only [a, cutoffAt, r] using
          NT0376Induction.cutoff_old_error_power N r θ hN hr0 hr1 hθ1
      _ = 2 ^ (1 - θ) * (N : ℝ) ^ (r + (1 - r) * θ) := by
        congr 2
        ring
  have hexpEq : r + (1 - r) * θ = 1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
    simpa only [θ, r] using hexp.2.2
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hval : |-(a : ℝ) *
      NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P b| ≤
      (2 ^ (1 - θ) * |C|) * targetAt k N := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb0)
    have hbase : 0 ≤ (b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1) := by positivity
    have hbound' : |NT0376EulerBridge.summatoryResidual
        (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P b| ≤
        |C| * ((b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1)) := by
      have hbound0 : |NT0376EulerBridge.summatoryResidual
          (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P b| ≤
          C * ((b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1)) := by
        change |NT0376EulerBridge.summatoryResidual
          (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P (N / cutoffAt k N)| ≤
          C * (((N / cutoffAt k N : ℕ) : ℝ) ^ θ *
            Real.log ((N / cutoffAt k N : ℕ) : ℝ) ^ (k - 1))
        simpa only [Real.norm_eq_abs, abs_of_nonneg hbase, b, a] using hbound
      exact hbound0.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hbase)
    calc
      _ ≤ (a : ℝ) * (|C| * ((b : ℝ) ^ θ *
          Real.log (b : ℝ) ^ (k - 1))) :=
        mul_le_mul_of_nonneg_left hbound' (Nat.cast_nonneg _)
      _ = ((a : ℝ) * (b : ℝ) ^ θ) * |C| *
          Real.log (b : ℝ) ^ (k - 1) := by ring
      _ ≤ (2 ^ (1 - θ) * (N : ℝ) ^ (r + (1 - r) * θ)) *
          |C| * Real.log (b : ℝ) ^ (k - 1) := by gcongr
      _ ≤ (2 ^ (1 - θ) * (N : ℝ) ^ (r + (1 - r) * θ)) *
          |C| * Real.log (N : ℝ) ^ k := by gcongr
      _ = (2 ^ (1 - θ) * |C|) * targetAt k N := by
        rw [hexpEq]
        dsimp [targetAt]
        ring
  simpa only [a, b, Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem divided_residual_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hk : 0 < k) (hdeg : P.natDegree ≤ k)
    (hE : (fun n : ℕ => NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log (n : ℝ) ^ (k - 1))) :
    (fun N : ℕ => (N : ℝ) *
      ((NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (N / cutoffAt k N) -
        P.eval (Real.log ((N / cutoffAt k N : ℕ) : ℝ))) /
        (((N / cutoffAt k N : ℕ) : ℝ) + 1)))
      =O[atTop] (targetAt k) := by
  let θ : ℝ := 1 - ((k + 1 : ℕ) : ℝ)⁻¹
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have hkR : (1 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast (show 1 < k + 1 by omega)
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith : (0 : ℝ) < (k + 1 : ℕ))).2 hkR)
  have hθ1 : θ < 1 := sub_lt_self _ (by positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hP := NT0376Induction.polynomial_log_isBigO_succ P θ (k - 1) hθ0
    (by simpa only [Nat.sub_add_cancel hk] using hdeg)
  have hEP := hE.sub hP
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hEP
  have hCb : ∀ᶠ N : ℕ in atTop,
      ‖NT0376EulerBridge.summatoryResidual
        (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P (N / cutoffAt k N) -
        P.eval (Real.log ((N / cutoffAt k N : ℕ) : ℝ))‖ ≤
      C * ‖((N / cutoffAt k N : ℕ) : ℝ) ^ θ *
        Real.log ((N / cutoffAt k N : ℕ) : ℝ) ^ (k - 1)‖ :=
    (quotient_cutoff_tendsto k).eventually hC
  have hexp := NT0376Induction.divisor_exponent_identities (k + 1)
    (show 1 ≤ k + 1 by omega)
  apply Asymptotics.IsBigO.of_bound (4 ^ (1 - θ) * |C|)
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1)), hCb] with
    N hNexp hbound
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  let b := N / cutoffAt k N
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  have hb0 : 0 < b := Nat.div_pos (by simpa [cutoffAt, r] using hcut.2.1)
    (lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNexp'
  have hlogpow : Real.log (b : ℝ) ^ (k - 1) ≤ Real.log (N : ℝ) ^ k :=
    (pow_le_pow_left₀ hlogs.2.1 hlogs.2.2.2.2.1 _).trans
      (pow_le_pow_right₀ hlogN1 (by omega))
  have htail := NT0376Induction.cutoff_tail_power N r θ hN hr0 hr1 hθ1
  have hexpEq : 1 + (1 - r) * (θ - 1) =
      1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
    simpa only [θ, r] using hexp.2.1
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hbase : 0 ≤ (b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1) := by
    have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb0)
    positivity
  have hbound' : |NT0376EulerBridge.summatoryResidual
        (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P b -
        P.eval (Real.log (b : ℝ))| ≤
      |C| * ((b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1)) := by
    have h0 : |NT0376EulerBridge.summatoryResidual
        (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P b -
        P.eval (Real.log (b : ℝ))| ≤
        C * ((b : ℝ) ^ θ * Real.log (b : ℝ) ^ (k - 1)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hbase, b] using hbound
    exact h0.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hbase)
  have hden : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hdivpow : (N : ℝ) / ((b : ℝ) + 1) * (b : ℝ) ^ θ ≤
      (N : ℝ) * (b : ℝ) ^ (θ - 1) := by
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
    have hdenle : ((b : ℝ) + 1)⁻¹ ≤ (b : ℝ)⁻¹ :=
      inv_anti₀ hbpos (by linarith)
    have hpowe : (b : ℝ) ^ θ = (b : ℝ) * (b : ℝ) ^ (θ - 1) := by
      calc
        (b : ℝ) ^ θ = (b : ℝ) ^ (1 + (θ - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hbpos, Real.rpow_one]
    calc
      _ = (N : ℝ) * (((b : ℝ) + 1)⁻¹ * (b : ℝ) ^ θ) := by ring
      _ ≤ (N : ℝ) * ((b : ℝ)⁻¹ * (b : ℝ) ^ θ) := by gcongr
      _ = _ := by rw [hpowe]; field_simp
  have hval : |(N : ℝ) *
      ((NT0376EulerBridge.summatoryResidual
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P b -
        P.eval (Real.log (b : ℝ))) / ((b : ℝ) + 1))| ≤
      (4 ^ (1 - θ) * |C|) * targetAt k N := by
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden]
    calc
      _ ≤ (N : ℝ) * (|C| * ((b : ℝ) ^ θ *
          Real.log (b : ℝ) ^ (k - 1))) / ((b : ℝ) + 1) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hbound' hden.le) (Nat.cast_nonneg _)
      _ = ((N : ℝ) / ((b : ℝ) + 1) * (b : ℝ) ^ θ) * |C| *
          Real.log (b : ℝ) ^ (k - 1) := by ring
      _ ≤ ((N : ℝ) * (b : ℝ) ^ (θ - 1)) * |C| *
          Real.log (b : ℝ) ^ (k - 1) := by gcongr
      _ ≤ (4 ^ (1 - θ) * (N : ℝ) ^
          (1 + (1 - r) * (θ - 1))) * |C| *
          Real.log (N : ℝ) ^ k := by
        have ht : (N : ℝ) * (b : ℝ) ^ (θ - 1) ≤
            4 ^ (1 - θ) * (N : ℝ) ^ (1 + (1 - r) * (θ - 1)) := by
          simpa only [b, cutoffAt, r] using htail
        gcongr
      _ = (4 ^ (1 - θ) * |C|) * targetAt k N := by
        rw [hexpEq]
        dsimp [targetAt]
        ring
  simpa only [b, Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem short_error_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hk : 0 < k)
    (hOld : (fun x : ℝ => NT0376Work.Dk (k + 1) x -
      x * P.eval (Real.log x)) =O[atTop]
      (fun x : ℝ => x ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log x ^ (k - 1))) :
    (fun N : ℕ => NT0376Induction.shortError k N (cutoffAt k N) P)
      =O[atTop] (targetAt k) := by
  let θ : ℝ := 1 - ((k + 1 : ℕ) : ℝ)⁻¹
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
  have hθ1 : θ ≤ 1 := sub_le_self _ (by positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hOld
  have hC' : ∀ᶠ x : ℝ in atTop,
      |NT0376Work.Dk (k + 1) x - x * P.eval (Real.log x)| ≤
        |C| * x ^ θ * Real.log x ^ (k - 1) := by
    filter_upwards [hC, eventually_ge_atTop (Real.exp 1)] with x hx hExp
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hExp
    have hbase : 0 ≤ x ^ θ * Real.log x ^ (k - 1) := by
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      positivity
    have h0 : |NT0376Work.Dk (k + 1) x - x * P.eval (Real.log x)| ≤
        C * (x ^ θ * Real.log x ^ (k - 1)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hbase, θ] using hx
    convert h0.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hbase) using 1 <;> ring
  obtain ⟨x₀, hBound⟩ := Filter.eventually_atTop.mp hC'
  have hbtop : Filter.Tendsto
      (fun N : ℕ => ((N / cutoffAt k N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (quotient_cutoff_tendsto k)
  have hcutEvent : ∀ᶠ N : ℕ in atTop,
      x₀ ≤ ((N / cutoffAt k N : ℕ) : ℝ) :=
    hbtop.eventually (eventually_ge_atTop _)
  have hexp := NT0376Induction.divisor_exponent_identities (k + 1)
    (show 1 ≤ k + 1 by omega)
  apply Asymptotics.IsBigO.of_bound (2 * 2 ^ (1 - θ) * |C|)
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1)), hcutEvent] with
    N hNexp hcutB
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNexp'
  let a := cutoffAt k N
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  have ha0 : 0 < a := by
    simpa only [a, cutoffAt, r] using
      (lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have haN : a ≤ N := by simpa only [a, cutoffAt, r] using hcut.2.1
  have hcutR : x₀ ≤ (N : ℝ) / a := by
    exact hcutB.trans (Nat.cast_div_le)
  have hshort := NT0376Induction.shortError_bound_log k N a (k - 1) P
    θ |C| x₀ (abs_nonneg C) hθ0 hθ1 ha0 haN hcutR
    (fun x hx => hBound x hx)
  have hpow := NT0376Induction.cutoff_old_error_power N r θ hN hr0 hr1 hθ1
  have hexpEq : θ + r * (1 - θ) =
      1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
    simpa only [θ, r] using hexp.1
  have hlogpow : Real.log (N : ℝ) ^ (k - 1) *
      (1 + Real.log (N : ℝ)) ≤ 2 * Real.log (N : ℝ) ^ k := by
    have hle : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hnonneg : 0 ≤ Real.log (N : ℝ) ^ (k - 1) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hle hnonneg
    have hkpow : Real.log (N : ℝ) ^ (k - 1) *
        Real.log (N : ℝ) = Real.log (N : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    nlinarith [hstep]
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hval : |NT0376Induction.shortError k N a P| ≤
      (2 * 2 ^ (1 - θ) * |C|) * targetAt k N := by
    calc
      _ ≤ |C| * ((N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ)) *
          (Real.log (N : ℝ) ^ (k - 1) * (1 + Real.log (N : ℝ))) := by
        convert hshort using 1 <;> ring
      _ ≤ |C| * (2 ^ (1 - θ) * (N : ℝ) ^ (θ + r * (1 - θ))) *
          (2 * Real.log (N : ℝ) ^ k) := by
        have hp : (N : ℝ) ^ θ * (a : ℝ) ^ (1 - θ) ≤
            2 ^ (1 - θ) * (N : ℝ) ^ (θ + r * (1 - θ)) := by
          simpa only [a, cutoffAt, r] using hpow
        gcongr
      _ = (2 * 2 ^ (1 - θ) * |C|) * targetAt k N := by
        rw [hexpEq]
        dsimp [targetAt]
        ring
  simpa only [a, Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem correction_tail_error_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hk : 0 < k) (hdeg : P.natDegree ≤ k)
    (hE : (fun n : ℕ => NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log (n : ℝ) ^ (k - 1))) :
    (fun N : ℕ => (N : ℝ) *
      ((∑ n ∈ Finset.Ioc 0 (N / cutoffAt k N),
          NT0376EulerBridge.correctionTerm
            (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) -
        correctionConstant (k + 1) P))
      =O[atTop] (targetAt k) := by
  let θ : ℝ := 1 - ((k + 1 : ℕ) : ℝ)⁻¹
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have hkR : (1 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast (show 1 < k + 1 by omega)
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith : (0 : ℝ) < (k + 1 : ℕ))).2 hkR)
  have hθ1 : θ < 1 := sub_lt_self _ (by positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  let δ : ℝ := (1 - θ) / (2 * k)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hθgap : 0 < 1 - θ := by linarith
  have hδ : 0 < δ := div_pos hθgap (by positivity)
  have hδm : δ * ((k - 1 : ℕ) : ℝ) < 1 - θ := by
    have hk' : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hmul : δ * ((k - 1 : ℕ) : ℝ) ≤ δ * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk' hδ.le
    have hhalf : δ * (k : ℝ) = (1 - θ) / 2 := by
      dsimp [δ]
      field_simp
    linarith
  have htail := NT0376Induction.correction_tail_isBigO
    (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P θ δ (k - 1)
    hθ0 hθ1 hδ hδm (by simpa only [Nat.sub_add_cancel hk] using hdeg) hE
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp htail
  have hCb : ∀ᶠ N : ℕ in atTop,
      ‖∑' j : ℕ, NT0376EulerBridge.correctionTerm
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P
        (N / cutoffAt k N + 1 + j)‖ ≤
      C * ‖(((N / cutoffAt k N + 1 : ℕ) : ℝ)) ^ (θ - 1) *
        Real.log ((N / cutoffAt k N + 1 : ℕ) : ℝ) ^ (k - 1)‖ := by
    have htend : Filter.Tendsto (fun N : ℕ => N / cutoffAt k N + 1) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_add_right _ _) (quotient_cutoff_tendsto k)
    exact htend.eventually hC
  have hs := correctionConstant_summable (k + 1) P θ (k - 1)
    hθ0 hθ1 (by simpa only [Nat.sub_add_cancel hk] using hdeg) (by
      apply hE.congr'
      · filter_upwards with n
        simp only [residual, NT0376Induction.summatoryResidual_dk]
      · exact Filter.EventuallyEq.rfl)
  have hexp := NT0376Induction.divisor_exponent_identities (k + 1)
    (show 1 ≤ k + 1 by omega)
  apply Asymptotics.IsBigO.of_bound (4 ^ (1 - θ) * |C| * 2 ^ (k - 1))
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1)), hCb] with
    N hNexp hbound
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  let b := N / cutoffAt k N
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  have hb0 : 0 < b := Nat.div_pos (by simpa [cutoffAt, r] using hcut.2.1)
    (lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNexp'
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hblog : Real.log ((b + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hbn : b ≤ N := Nat.div_le_self _ _
    have hcast : (((b + 1 : ℕ) : ℝ)) ≤ 2 * N := by
      have hbnR : (b : ℝ) ≤ N := by exact_mod_cast hbn
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      linarith
    have hlogle := Real.log_le_log (by positivity : (0 : ℝ) < (b + 1 : ℕ)) hcast
    have hNne : (N : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNne] at hlogle
    have hlog2 : Real.log (2 : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by norm_num)
      have hN2 : (2 : ℝ) ≤ N := by
        exact le_trans (by
          have := Real.add_one_le_exp (1 : ℝ)
          norm_num at this ⊢
          exact this) hNexp'
      exact hN2
    linarith
  have hlogpow : Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1) ≤
      2 ^ (k - 1) * Real.log (N : ℝ) ^ k := by
    have h₁ := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ b + 1 by omega))) hblog (k - 1)
    rw [mul_pow] at h₁
    have h₂ := pow_le_pow_right₀ hlogN1 (show k - 1 ≤ k by omega)
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have htailpow := NT0376Induction.cutoff_tail_power N r θ hN hr0 hr1 hθ1
  have hnegpow : (((b + 1 : ℕ) : ℝ)) ^ (θ - 1) ≤ (b : ℝ) ^ (θ - 1) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hb0) (by push_cast; linarith)
      (by linarith)
  have hpow : (N : ℝ) * (((b + 1 : ℕ) : ℝ)) ^ (θ - 1) ≤
      4 ^ (1 - θ) * (N : ℝ) ^ (1 + (1 - r) * (θ - 1)) :=
    (mul_le_mul_of_nonneg_left hnegpow (Nat.cast_nonneg _)).trans
      (by simpa only [b, cutoffAt, r] using htailpow)
  have hexpEq : 1 + (1 - r) * (θ - 1) =
      1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
    simpa only [θ, r] using hexp.2.1
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hbasenonneg : 0 ≤ (((b + 1 : ℕ) : ℝ)) ^ (θ - 1) *
      Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1) := by positivity
  have htailbound : |∑' j : ℕ, NT0376EulerBridge.correctionTerm
        (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (b + 1 + j)| ≤
      |C| * ((((b + 1 : ℕ) : ℝ)) ^ (θ - 1) *
        Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1)) := by
    have h0 : |∑' j : ℕ, NT0376EulerBridge.correctionTerm
          (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (b + 1 + j)| ≤
        C * ((((b + 1 : ℕ) : ℝ)) ^ (θ - 1) *
          Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hbasenonneg, b] using hbound
    exact h0.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hbasenonneg)
  have hid := NT0376Induction.correctionTerm_finite_sub_tsum
    (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P b hs
  have hval : |(N : ℝ) *
      ((∑ n ∈ Finset.Ioc 0 b,
          NT0376EulerBridge.correctionTerm
            (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) -
        correctionConstant (k + 1) P)| ≤
      (4 ^ (1 - θ) * |C| * 2 ^ (k - 1)) * targetAt k N := by
    rw [show (∑ n ∈ Finset.Ioc 0 b,
          NT0376EulerBridge.correctionTerm
            (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P n) -
        correctionConstant (k + 1) P =
        -(∑' j, NT0376EulerBridge.correctionTerm
          (fun n => (NT0376Work.dk (k + 1) n : ℝ)) P (b + 1 + j)) from by
            simpa only [correctionConstant] using hid]
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (N : ℝ) * (|C| * ((((b + 1 : ℕ) : ℝ)) ^ (θ - 1) *
          Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1))) :=
        mul_le_mul_of_nonneg_left htailbound (Nat.cast_nonneg _)
      _ = ((N : ℝ) * (((b + 1 : ℕ) : ℝ)) ^ (θ - 1)) * |C| *
          Real.log ((b + 1 : ℕ) : ℝ) ^ (k - 1) := by ring
      _ ≤ (4 ^ (1 - θ) * (N : ℝ) ^ (1 + (1 - r) * (θ - 1))) *
          |C| * (2 ^ (k - 1) * Real.log (N : ℝ) ^ k) := by gcongr
      _ = (4 ^ (1 - θ) * |C| * 2 ^ (k - 1)) * targetAt k N := by
        rw [hexpEq]
        dsimp [targetAt]
        ring
  simpa only [b, Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem rounding_error_isBigO (k : ℕ) (P : Polynomial ℝ)
    (hk : 0 < k) (hdeg : P.natDegree ≤ k) :
    (fun N : ℕ => NT0376Induction.roundingError k N (cutoffAt k N) P)
      =O[atTop] (targetAt k) := by
  let r : ℝ := (((k + 2 : ℕ) : ℝ))⁻¹
  let Q := NT0376EulerBridge.eulerTransform P
  let L : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1), |Q.coeff j| * j
  let A : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  have hL : 0 ≤ L := Finset.sum_nonneg (by intro j hj; positivity)
  have hA : 0 ≤ A := Finset.sum_nonneg (by intro j hj; positivity)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hrhalf : r ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (Nat.le_add_left 2 k)
    have hmul : r * (k + 2 : ℕ) = 1 := by dsimp [r]; field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hden) hr0]
  have hQdeg : Q.natDegree ≤ k + 1 := by
    by_cases hP : P = 0
    · subst P
      simp [Q, NT0376EulerBridge.eulerTransform]
    · rw [NT0376EulerBridge.eulerTransform_natDegree P hP]
      omega
  have hQdegm : Q.natDegree - 1 ≤ k := by omega
  apply Asymptotics.IsBigO.of_bound (4 * L + 2 * A + 2 ^ k)
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with N hNexp
  have hNexp' : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
  have hN : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (by norm_num)).trans hNexp'
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNexp'
  let a := cutoffAt k N
  let b := N / a
  have hcut := NT0376Induction.cutoff_ceiling_bounds N r hN hr0 hr1
  have ha0 : 0 < a := by simpa only [a, cutoffAt, r] using
    (lt_of_lt_of_le Nat.zero_lt_one hcut.1)
  have haN : a ≤ N := by simpa only [a, cutoffAt, r] using hcut.2.1
  have hb0 : 0 < b := Nat.div_pos haN ha0
  have hlogs := NT0376Induction.cutoff_log_bounds N r hN hr0 hr1
  have hlogb : |Real.log (b : ℝ)| ≤ Real.log (N : ℝ) := by
    have hbnonneg : 0 ≤ Real.log (b : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hb0)
    rw [abs_of_nonneg hbnonneg]
    simpa only [a, b, cutoffAt, r] using hlogs.2.2.2.2.1
  have hlogreal : |Real.log ((N : ℝ) / a)| ≤ Real.log (N : ℝ) := by
    have hrealnonneg : 0 ≤ Real.log ((N : ℝ) / a) := by
      apply Real.log_nonneg
      exact (one_le_div (by exact_mod_cast ha0)).2 (by exact_mod_cast haN)
    rw [abs_of_nonneg hrealnonneg]
    simpa only [a, cutoffAt, r] using hlogs.2.2.2.2.2
  have hround := NT0376Induction.roundingError_bound k N a P
    (Real.log (N : ℝ)) ha0 haN hlogN1 hlogb hlogreal
  have hquot := (NT0376Induction.cutoff_quotient_upper N r hN hr0 hr1).2.2
  have hcutup : (a : ℝ) ≤ 2 * (N : ℝ) ^ r := by
    simpa only [a, cutoffAt, r] using hcut.2.2.2.le
  have hbup : (b : ℝ) ≤ (N : ℝ) ^ (1 - r) := by
    simpa only [b, a, cutoffAt, r] using
      (NT0376Induction.cutoff_quotient_upper N r hN hr0 hr1).1
  have hrpow : (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 - r) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  have hlogpowQ : Real.log (N : ℝ) ^ (Q.natDegree - 1) ≤
      Real.log (N : ℝ) ^ k := pow_le_pow_right₀ hlogN1 hQdegm
  have hlogpowP : Real.log (N : ℝ) ^ P.natDegree ≤
      Real.log (N : ℝ) ^ k := pow_le_pow_right₀ hlogN1 hdeg
  have hlogpowK : (1 + Real.log (b : ℝ)) ^ k ≤
      (2 * Real.log (N : ℝ)) ^ k := by
    have hle : 1 + Real.log (b : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have := hlogb
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hb0))] at this
      linarith
    exact pow_le_pow_left₀ (by
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
      linarith [Real.log_nonneg hb1] : 0 ≤ 1 + Real.log (b : ℝ)) hle _
  have htarget0 : 0 ≤ targetAt k N := by dsimp [targetAt]; positivity
  have hval : |NT0376Induction.roundingError k N a P| ≤
      (4 * L + 2 * A + 2 ^ k) * targetAt k N := by
    calc
      _ ≤ ((N : ℝ) / b) * Real.log (N : ℝ) ^ (Q.natDegree - 1) * L +
          (a : ℝ) * Real.log (N : ℝ) ^ P.natDegree * A +
          (b : ℝ) * (1 + Real.log (b : ℝ)) ^ k := by
        simpa only [a, b, Q, L, A] using hround
      _ ≤ (4 * (N : ℝ) ^ r) * Real.log (N : ℝ) ^ k * L +
          (2 * (N : ℝ) ^ r) * Real.log (N : ℝ) ^ k * A +
          ((N : ℝ) ^ (1 - r)) * (2 * Real.log (N : ℝ)) ^ k := by
        gcongr
        simpa only [b, a, cutoffAt, r] using hquot.le
      _ ≤ (4 * (N : ℝ) ^ (1 - r)) * Real.log (N : ℝ) ^ k * L +
          (2 * (N : ℝ) ^ (1 - r)) * Real.log (N : ℝ) ^ k * A +
          ((N : ℝ) ^ (1 - r)) * (2 * Real.log (N : ℝ)) ^ k := by gcongr
      _ = (4 * L + 2 * A + 2 ^ k) * targetAt k N := by
        dsimp [targetAt, r]
        rw [mul_pow]
        ring
  simpa only [a, Real.norm_eq_abs, Real.norm_of_nonneg htarget0] using hval

theorem successor_step (k : ℕ) (hk : 0 < k) (P : Polynomial ℝ)
    (hdeg : P.natDegree = k)
    (hNat : (fun N : ℕ => residual (k + 1) P N) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log (N : ℝ) ^ (k - 1)))
    (hReal : (fun x : ℝ => NT0376Work.Dk (k + 1) x -
      x * P.eval (Real.log x)) =O[atTop]
      (fun x : ℝ => x ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log x ^ (k - 1))) :
    (successorPolynomial k P).natDegree = k + 1 ∧
      (fun N : ℕ => residual (k + 2) (successorPolynomial k P) N)
        =O[atTop] (targetAt k) ∧
      (fun x : ℝ => NT0376Work.Dk (k + 2) x -
        x * (successorPolynomial k P).eval (Real.log x)) =O[atTop]
        (fun x : ℝ => x ^ (1 - (((k + 2 : ℕ) : ℝ))⁻¹) *
          Real.log x ^ k) := by
  have hP : P ≠ 0 := by
    intro hzero
    subst P
    simp at hdeg
    omega
  have hnewdeg := successorPolynomial_degree k P hP
  rw [hdeg] at hnewdeg
  have hE : (fun n : ℕ => NT0376EulerBridge.summatoryResidual
      (fun j => (NT0376Work.dk (k + 1) j : ℝ)) P n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) *
        Real.log (n : ℝ) ^ (k - 1)) := by
    apply hNat.congr'
    · filter_upwards with n
      simp only [residual, NT0376Induction.summatoryResidual_dk]
    · exact Filter.EventuallyEq.rfl
  have hNatNew := successor_natural_from_errors k P
    (shifted_euler_error_isBigO k P hdeg.le)
    (short_error_isBigO k P hk hReal)
    (unshifted_euler_error_isBigO k P hdeg.le)
    (divided_residual_isBigO k P hk hdeg.le hE)
    (correction_tail_error_isBigO k P hk hdeg.le hE)
    (endpoint_residual_isBigO k P hk hE)
    (rounding_error_isBigO k P hk hdeg.le)
  have hθnew : 0 < 1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
    have hK : (1 : ℝ) < (k + 2 : ℕ) := by exact_mod_cast (show 1 < k + 2 by omega)
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith : (0 : ℝ) < (k + 2 : ℕ))).2 hK)
  have hRealNew := natural_to_real_asymptotic (k + 2) (successorPolynomial k P)
    (1 - (((k + 2 : ℕ) : ℝ))⁻¹) k hθnew (by omega) hNatNew
  exact ⟨hnewdeg, hNatNew, hRealNew⟩

theorem general_natural_and_real (j : ℕ) :
    ∃ P : Polynomial ℝ,
      P.natDegree = j + 1 ∧
      (fun N : ℕ => residual (j + 2) P N) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ (1 - (((j + 2 : ℕ) : ℝ))⁻¹) *
          Real.log (N : ℝ) ^ j) ∧
      (fun x : ℝ => NT0376Work.Dk (j + 2) x -
        x * P.eval (Real.log x)) =O[atTop]
        (fun x : ℝ => x ^ (1 - (((j + 2 : ℕ) : ℝ))⁻¹) *
          Real.log x ^ j) := by
  induction j with
  | zero =>
      refine ⟨basePolynomial, by simpa using basePolynomial_degree, ?_, ?_⟩
      · simpa only [Nat.zero_add, pow_zero, mul_one, show
          (1 - (((0 + 2 : ℕ) : ℝ))⁻¹ : ℝ) = (1 / 2 : ℝ) by norm_num] using
          (show (fun N : ℕ => residual 2 basePolynomial N) =O[atTop]
            (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) from by
              simpa only [residual] using base_natural_asymptotic)
      · simpa only [Nat.zero_add, pow_zero, mul_one, show
          (1 - (((0 + 2 : ℕ) : ℝ))⁻¹ : ℝ) = (1 / 2 : ℝ) by norm_num] using
          base_real_asymptotic
  | succ j ih =>
      obtain ⟨P, hdeg, hNat, hReal⟩ := ih
      have hstep := successor_step (j + 1) (by omega) P
        (by simpa [Nat.add_assoc] using hdeg)
        (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc,
            Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] using hNat)
        (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc,
            Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] using hReal)
      refine ⟨successorPolynomial (j + 1) P, ?_, ?_, ?_⟩
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hstep.1
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc, targetAt] using hstep.2.1
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hstep.2.2

theorem general_real_asymptotic (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
      (fun x : ℝ => NT0376Work.Dk k x - x * P.eval (Real.log x))
        =O[atTop] (fun x : ℝ =>
          x ^ (1 - (k : ℝ)⁻¹) * Real.log x ^ (k - 2)) := by
  obtain ⟨P, hdeg, _, hReal⟩ := general_natural_and_real (k - 2)
  refine ⟨P, by omega, ?_⟩
  simpa only [Nat.sub_add_cancel hk] using hReal

end NT0376Final

/-
Adapted from facebookresearch/atlas-lean commit
02e016d68f8d743262f4017f1fc27b8e62618810, Apache-2.0.
Original Meta Platforms copyright headers follow in each section.
-/


/- Source: Analysis/Complex/RectilinearCycle.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Finite rectilinear cycles

The explicit rectangle-residue calculation below was adapted from
`MathlibExt.Analysis.PerronKernel`; that module records its Apache-2.0 upstream
source and detailed provenance.

This file develops the finite integer combinations of oriented rectangle
boundaries needed for contour integration.  For the contour-existence and
Riesz-integral arguments, a rectilinear cycle is represented by a finite
integer combination of
oriented rectangle boundaries.  These boundaries are rectifiable, and
integer coefficients make reversal and cancellation of shared boundary
pieces algebraic.  A smooth-contour refinement is not claimed by this
abstraction.

The integral below is the Banach-valued boundary integral appearing in
Mathlib's rectangular Cauchy--Goursat theorem.  In particular, it is an
actual Bochner contour integral, not an unconstrained functional bundled with
the conclusion that it should satisfy.

This module supplies the finite-cycle and Cauchy--Goursat leaves.  The
geometric existence of a cycle separating a compact set from the complement
of an open neighborhood, and the resulting Riesz-integral independence, are
kept in later modules.
-/



open scoped Interval
open Set
namespace Complex

open Filter MeasureTheory Set intervalIntegral

attribute [-simp] Complex.ofReal_arctan

open Real in
/-- Scaled arctan integral, via FTC on `arctan (x / d)`. -/
theorem integral_div_add_sq {d a b : ℝ} (hc : d ≠ 0) :
    ∫ x : ℝ in a..b, d / (x ^ 2 + d ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) := by
  have hsq : (0 : ℝ) < d ^ 2 := sq_pos_iff.mpr hc
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => Real.arctan (x / d)) (d / (x ^ 2 + d ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x / d) (1 / d) x := by
      have h := (hasDerivAt_id (x : ℝ)).mul_const (d⁻¹ : ℝ)
      simpa [div_eq_mul_inv, one_mul] using h
    have h2 := h1.arctan
    have hval : 1 / (1 + (x / d) ^ 2) * (1 / d) = d / (x ^ 2 + d ^ 2) := by
      field_simp
      ring
    rw [hval] at h2
    exact h2
  have hderivfun : deriv (fun x => Real.arctan (x / d)) = fun x => d / (x ^ 2 + d ^ 2) :=
    funext fun x => (hderiv x).deriv
  have hdiff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun x => Real.arctan (x / d)) x :=
    fun x _ => (hderiv x).differentiableAt
  have hcont : ContinuousOn (fun x => d / (x ^ 2 + d ^ 2)) (uIcc a b) := by
    apply Continuous.continuousOn
    apply Continuous.div continuous_const (continuous_id.pow 2 |>.add continuous_const)
    intro x
    exact ne_of_gt (lt_of_lt_of_le hsq (le_add_of_nonneg_left (sq_nonneg x)))
  exact integral_deriv_eq_sub' _ hderivfun hdiff hcont

/-- Integral of an odd real function over a symmetric interval vanishes. -/
theorem odd_integral_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (T : ℝ) :
    ∫ x : ℝ in (-T)..T, f x = 0 := by
  have hcomp : ∫ x : ℝ in (-T)..T, f (-x) = ∫ x : ℝ in (-T)..T, f x := by
    have h := integral_comp_neg (a := -T) (b := T) (f := f)
    simp only [neg_neg] at h
    exact h
  have hodd' : ∫ x : ℝ in (-T)..T, f (-x) = -∫ x : ℝ in (-T)..T, f x := by
    simp only [hodd, intervalIntegral.integral_neg]
  linarith [hcomp, hodd']

open Real in
/-- Vertical side integral of `1/s`: `2 * arctan (T / c)`. -/
theorem vertical_side_one_div {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I) =
      (2 : ℂ) * Complex.ofReal (Real.arctan (T / c)) := by
  have hab : -T ≤ T := by linarith
  have hcont : Continuous (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) := by
    apply Continuous.div continuous_const
      (continuous_const.add (continuous_ofReal.mul continuous_const))
    intro y h
    apply hc
    have := congrArg Complex.re h
    simpa using this
  have hf : IntegrableOn (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) (Ioc (-T) T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcont.intervalIntegrable _ _)
  have hfi : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf
  have hre_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I)).re =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hfi).symm
  have him_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I)).im =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hfi).symm
  have hre : ∀ y : ℝ, ((1 : ℂ) / (c + y * Complex.I)).re = c / (y ^ 2 + c ^ 2) := by
    intro y
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_add_mul_I]
    field_simp
    ring
  have him : ∀ y : ℝ, ((1 : ℂ) / (c + y * Complex.I)).im = -y / (y ^ 2 + c ^ 2) := by
    intro y
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.normSq_add_mul_I]
    field_simp
    ring
  apply Complex.ext
  · rw [hre_integral]
    simp only [hre, integral_div_add_sq hc]
    rw [show (-T) / c = -(T / c) by ring, arctan_neg]
    rw [Complex.mul_re]
    norm_num
    ring
  · rw [him_integral]
    simp_rw [him]
    have hodd : ∀ y : ℝ, -(-y) / ((-y) ^ 2 + c ^ 2) = -(-y / (y ^ 2 + c ^ 2)) := by
      intro y
      rw [show (-y) ^ 2 = y ^ 2 by ring]
      ring
    have h0 := odd_integral_eq_zero (f := fun y => -y / (y ^ 2 + c ^ 2)) hodd T
    rw [h0]
    rw [Complex.mul_im]
    norm_num

open Real in
/-- Bottom-minus-top of `1/s`: `2i·Δarctan` (log parts cancel). -/
theorem horiz_diff_one_div {a b T : ℝ} (hT : T ≠ 0) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      = 2 * Complex.I * (Real.arctan (b / T) - Real.arctan (a / T)) := by
  have hcb : ∀ x : ℝ, ((x : ℂ) + -T * Complex.I) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg Complex.im h
    simpa using this
  have hct : ∀ x : ℝ, ((x : ℂ) + T * Complex.I) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg Complex.im h
    simpa using this
  have hcontb : Continuous (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hcb
  have hcontt : Continuous (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hct
  have hfb : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontb.intervalIntegrable _ _)
  have hft : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontt.intervalIntegrable _ _)
  have hreb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * Complex.I)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.normSq_apply, Complex.add_im,
      Complex.mul_im, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, neg_zero]
    field_simp
    ring
  have hret : ∀ x : ℝ, ((1 : ℂ) / (x + T * Complex.I)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, Complex.add_im, Complex.mul_im, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have himb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * Complex.I)).im = T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.normSq_apply, one_mul, mul_one, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
    ring
  have himt : ∀ x : ℝ, ((1 : ℂ) / (x + T * Complex.I)).im = -T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.normSq_apply, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  have hifb : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hfb
  have hift : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hft
  have hreb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hifb).symm
  have hret_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hift).symm
  have himb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hifb).symm
  have himt_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hift).symm
  apply Complex.ext
  · simp only [Complex.sub_re]
    rw [hreb_integral, hret_integral]
    simp_rw [hreb, hret, sub_self]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      h2re, h2im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, mul_zero, zero_mul, sub_self]
  · simp only [Complex.sub_im]
    rw [himb_integral, himt_integral]
    simp_rw [himb, himt]
    have hneg : ∀ x : ℝ, -T / (x ^ 2 + T ^ 2) = -(T / (x ^ 2 + T ^ 2)) := by
      intro x
      ring
    simp_rw [hneg, intervalIntegral.integral_neg, integral_div_add_sq hT]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      h2re, h2im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, mul_zero, sub_self, mul_one]
    ring

open Real in
/-- Boundary integral of `1/s` over a rectangle containing `0`: `2πi`. -/
theorem boundary_rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I)))
      = 2 * Real.pi * Complex.I := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hbt : 0 < b / T := div_pos hb hT
  have hat : a / T < 0 := div_neg_of_neg_of_pos ha hT
  rw [horiz_diff_one_div (ne_of_gt hT) hab,
    vertical_side_one_div (ne_of_gt hb) hT.le,
    vertical_side_one_div (ne_of_lt ha) hT.le,
    show T / b = (b / T)⁻¹ by rw [inv_div],
    show T / a = (a / T)⁻¹ by rw [inv_div],
    arctan_inv_of_pos hbt, arctan_inv_of_neg hat]
  push_cast
  ring

open Real in
/-- Rectangle boundary of `1/s` with the pole outside (`0 < a`): vanishes. -/
theorem boundary_rect_one_div_outside {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I)))
      = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbt : 0 < b / T := div_pos hb hT
  have hat : 0 < a / T := div_pos ha hT
  rw [horiz_diff_one_div (ne_of_gt hT) hab,
    vertical_side_one_div (ne_of_gt hb) hT.le,
    vertical_side_one_div (ne_of_gt ha) hT.le,
    show T / b = (b / T)⁻¹ by rw [inv_div],
    show T / a = (a / T)⁻¹ by rw [inv_div],
    arctan_inv_of_pos hbt, arctan_inv_of_pos hat]
  push_cast
  ring

end Complex


/-- An axis-parallel rectangle, recorded by a pair of opposite corners.

The order of the corners determines the orientation of the displayed
boundary integral.  Degenerate rectangles are retained: their boundary
integral is zero and allowing them makes finite-chain operations cleaner. -/
structure RectilinearRectangle where
  first : ℂ
  second : ℂ

@[ext]
theorem RectilinearRectangle.ext {r s : RectilinearRectangle} (hfirst : r.first = s.first)
    (hsecond : r.second = s.second) : r = s := by
  cases r
  cases s
  simp_all

namespace RectilinearRectangle

/-- Axis-parallel rectangle specified by its real-coordinate bounds. -/
noncomputable def ofBounds (x₀ x₁ y₀ y₁ : ℝ) : RectilinearRectangle where
  first := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  second := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I

@[simp] theorem ofBounds_first_re (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).first.re = x₀ := by simp [ofBounds]

@[simp] theorem ofBounds_first_im (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).first.im = y₀ := by simp [ofBounds]

@[simp] theorem ofBounds_second_re (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).second.re = x₁ := by simp [ofBounds]

@[simp] theorem ofBounds_second_im (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).second.im = y₁ := by simp [ofBounds]

/-- The closed rectangle determined by the two opposite corners. -/
def carrier (r : RectilinearRectangle) : Set ℂ :=
  Complex.Rectangle r.first r.second

theorem convex_carrier (r : RectilinearRectangle) : Convex ℝ r.carrier := by
  have h := convex_convexHull ℝ
    ([[r.first.re, r.second.re]] ×ℂ [[r.first.im, r.second.im]])
  rw [Complex.convexHull_reProdIm,
    (convex_uIcc r.first.re r.second.re).convexHull_eq,
    (convex_uIcc r.first.im r.second.im).convexHull_eq] at h
  exact h

/-- The Banach-valued integral over the displayed oriented boundary of a
rectangle. The corner order determines the sign; for increasing real and
imaginary coordinates this is the positive orientation. This is written in
exactly the form used by Mathlib's rectangular Cauchy--Goursat theorem. -/
noncomputable def boundaryIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) (f : ℂ → E) : E :=
  (∫ x : ℝ in r.first.re..r.second.re, f (x + r.first.im * Complex.I)) -
    (∫ x : ℝ in r.first.re..r.second.re, f (x + r.second.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in r.first.im..r.second.im, f (r.second.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in r.first.im..r.second.im, f (r.first.re + y * Complex.I))

/-- Banach-valued Cauchy--Goursat on a rectangle boundary. -/
theorem boundaryIntegral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f r.carrier) : r.boundaryIntegral f = 0 := by
  simpa only [boundaryIntegral, carrier, Complex.Rectangle] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f r.first r.second hf

/-- Horizontal gluing of two rectangle boundary integrals.  The common
horizontal side cancels and the two vertical integrals concatenate. -/
theorem boundaryIntegral_ofBounds_horizontal_concat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (x₀ x₁ y₀ y₁ y₂ : ℝ)
    (h₀ : Continuous fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
    (h₁ : Continuous fun y : ℝ ↦ f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) :
    (ofBounds x₀ x₁ y₀ y₂).boundaryIntegral f =
      (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f +
        (ofBounds x₀ x₁ y₁ y₂).boundaryIntegral f := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  have hright : (∫ y : ℝ in y₀..y₂, f ((x₁ : ℂ) + y * Complex.I)) =
      (∫ y : ℝ in y₀..y₁, f ((x₁ : ℂ) + y * Complex.I)) +
        ∫ y : ℝ in y₁..y₂, f ((x₁ : ℂ) + y * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.intervalIntegrable y₀ y₁) (h₁.intervalIntegrable y₁ y₂)).symm
  have hleft : (∫ y : ℝ in y₀..y₂, f ((x₀ : ℂ) + y * Complex.I)) =
      (∫ y : ℝ in y₀..y₁, f ((x₀ : ℂ) + y * Complex.I)) +
        ∫ y : ℝ in y₁..y₂, f ((x₀ : ℂ) + y * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₀.intervalIntegrable y₀ y₁) (h₀.intervalIntegrable y₁ y₂)).symm
  rw [hright, hleft]
  have hhorizontal (y : ℝ) :
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x : ℝ in x₀..x₁, f ((y : ℂ) * Complex.I + (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change f ((x : ℂ) + (y : ℂ) * Complex.I) =
      f ((y : ℂ) * Complex.I + (x : ℂ))
    rw [add_comm]
  simp_rw [hhorizontal]
  simp only [smul_add]
  abel_nf

/-- Vertical gluing of two rectangle boundary integrals.  The common vertical
side cancels and the two horizontal integrals concatenate. -/
theorem boundaryIntegral_ofBounds_vertical_concat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (x₀ x₁ x₂ y₀ y₁ : ℝ)
    (h₀ : Continuous fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * Complex.I))
    (h₁ : Continuous fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) :
    (ofBounds x₀ x₂ y₀ y₁).boundaryIntegral f =
      (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f +
        (ofBounds x₁ x₂ y₀ y₁).boundaryIntegral f := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  have hbottom : (∫ x : ℝ in x₀..x₂,
      f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
        ∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₀ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₀.intervalIntegrable x₀ x₁) (h₀.intervalIntegrable x₁ x₂)).symm
  have htop : (∫ x : ℝ in x₀..x₂,
      f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) =
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) +
        ∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.intervalIntegrable x₀ x₁) (h₁.intervalIntegrable x₁ x₂)).symm
  rw [hbottom, htop]
  have hhorizontal (a b y : ℝ) :
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x : ℝ in a..b, f ((y : ℂ) * Complex.I + (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change f ((x : ℂ) + (y : ℂ) * Complex.I) =
      f ((y : ℂ) * Complex.I + (x : ℂ))
    rw [add_comm]
  simp_rw [hhorizontal]
  abel_nf

/-- The Cauchy kernel has zero boundary integral when its pole is outside
the closed rectangle. -/
theorem boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier
    (r : RectilinearRectangle) {w : ℂ} (hw : w ∉ r.carrier) :
    r.boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 := by
  apply r.boundaryIntegral_eq_zero
  intro z hz
  exact ((differentiableAt_id.sub_const w).inv
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))).differentiableWithinAt

theorem boundaryIntegral_congr_of_eqOn_carrier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (r : RectilinearRectangle) {f g : ℂ → E} (hfg : Set.EqOn f g r.carrier) :
    r.boundaryIntegral f = r.boundaryIntegral g := by
  have hbottom : (∫ x : ℝ in r.first.re..r.second.re,
      f (x + r.first.im * Complex.I)) =
      ∫ x : ℝ in r.first.re..r.second.re,
        g (x + r.first.im * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      x ∈ [[r.first.re, r.second.re]] ∧
        r.first.im ∈ [[r.first.im, r.second.im]] from ⟨hx, left_mem_uIcc⟩)
  have htop : (∫ x : ℝ in r.first.re..r.second.re,
      f (x + r.second.im * Complex.I)) =
      ∫ x : ℝ in r.first.re..r.second.re,
        g (x + r.second.im * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      x ∈ [[r.first.re, r.second.re]] ∧
        r.second.im ∈ [[r.first.im, r.second.im]] from ⟨hx, right_mem_uIcc⟩)
  have hright : (∫ y : ℝ in r.first.im..r.second.im,
      f (r.second.re + y * Complex.I)) =
      ∫ y : ℝ in r.first.im..r.second.im,
        g (r.second.re + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      r.second.re ∈ [[r.first.re, r.second.re]] ∧
        y ∈ [[r.first.im, r.second.im]] from ⟨right_mem_uIcc, hy⟩)
  have hleft : (∫ y : ℝ in r.first.im..r.second.im,
      f (r.first.re + y * Complex.I)) =
      ∫ y : ℝ in r.first.im..r.second.im,
        g (r.first.re + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      r.first.re ∈ [[r.first.re, r.second.re]] ∧
        y ∈ [[r.first.im, r.second.im]] from ⟨left_mem_uIcc, hy⟩)
  simp only [boundaryIntegral]
  rw [hbottom, htop, hright, hleft]

/-- The boundary integral of the Cauchy kernel on a rectangle centered
vertically at the origin is its residue, provided the origin is strictly
between the two vertical sides. -/
theorem boundaryIntegral_ofBounds_inv_eq_two_pi_mul_I {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (ofBounds a b (-T) T).boundaryIntegral (fun z : ℂ ↦ z⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im, Complex.ofReal_neg, smul_eq_mul]
  have hp := Complex.boundary_rect_one_div ha hb hT
  simp only [one_div] at hp
  linear_combination hp

/-- Translating the rectangle and pole by the same amount reduces the
Cauchy-kernel boundary integral to a pole at the origin. -/
theorem boundaryIntegral_ofBounds_inv_sub_eq_translate
    (x₀ x₁ y₀ y₁ : ℝ) (w : ℂ) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
      (ofBounds (x₀ - w.re) (x₁ - w.re) (y₀ - w.im) (y₁ - w.im)).boundaryIntegral
        (fun z : ℂ ↦ z⁻¹) := by
  have hpoint (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ =
        (((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
    congr 1
    apply Complex.ext <;> simp
  have hx (y : ℝ) :
      (∫ x : ℝ in x₀..x₁,
          (((x - w.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        ∫ x : ℝ in (x₀ - w.re)..(x₁ - w.re),
          ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
    simpa using intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) w.re
  have hy (x : ℝ) :
      (∫ y : ℝ in y₀..y₁,
          ((x : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)⁻¹) =
        ∫ y : ℝ in (y₀ - w.im)..(y₁ - w.im),
          ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
    simpa using intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) w.im
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  simp_rw [hpoint]
  rw [hx, hx, hy, hy]

/-- A positively oriented rectangle has Cauchy-kernel boundary integral
`2πi` at every point of its open interior. -/
theorem boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I
    {x₀ x₁ y₀ y₁ : ℝ} {w : ℂ}
    (hx₀ : x₀ < w.re) (hx₁ : w.re < x₁)
    (hy₀ : y₀ < w.im) (hy₁ : w.im < y₁) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I := by
  let T : ℝ := min (w.im - y₀) (y₁ - w.im)
  have hT : 0 < T := lt_min (sub_pos.2 hy₀) (sub_pos.2 hy₁)
  let y₀' : ℝ := w.im - T
  let y₁' : ℝ := w.im + T
  have hy₀le : y₀ ≤ y₀' := by
    dsimp [y₀', T]
    linarith [min_le_left (w.im - y₀) (y₁ - w.im)]
  have hy₀' : y₀' < w.im := by simp [y₀', hT]
  have hy₁le : y₁' ≤ y₁ := by
    dsimp [y₁', T]
    linarith [min_le_right (w.im - y₀) (y₁ - w.im)]
  have hy₁' : w.im < y₁' := by simp [y₁', hT]
  have hvertical (x : ℝ) (hx : x ≠ w.re) :
      Continuous fun y : ℝ ↦
        (((x : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ := by
    apply Continuous.inv₀ (by fun_prop)
    intro y h
    apply hx
    have hre := congrArg Complex.re h
    exact sub_eq_zero.mp (by simpa using hre)
  have hwlow : w ∉ (ofBounds x₀ x₁ y₀ y₀').carrier := by
    intro hw
    have hxorder : x₀ ≤ x₁ := hx₀.le.trans hx₁.le
    have hw' : w.re ∈ Icc x₀ x₁ ∧ w.im ∈ Icc y₀ y₀' := by
      simpa only [carrier, Complex.Rectangle, ofBounds_first_re, ofBounds_first_im,
        ofBounds_second_re, ofBounds_second_im, Complex.mem_reProdIm,
        uIcc_of_le hxorder, uIcc_of_le hy₀le] using hw
    exact (not_le_of_gt hy₀') hw'.2.2
  have hwup : w ∉ (ofBounds x₀ x₁ y₁' y₁).carrier := by
    intro hw
    have hxorder : x₀ ≤ x₁ := hx₀.le.trans hx₁.le
    have hw' : w.re ∈ Icc x₀ x₁ ∧ w.im ∈ Icc y₁' y₁ := by
      simpa only [carrier, Complex.Rectangle, ofBounds_first_re, ofBounds_first_im,
        ofBounds_second_re, ofBounds_second_im, Complex.mem_reProdIm,
        uIcc_of_le hxorder, uIcc_of_le hy₁le] using hw
    exact (not_le_of_gt hy₁') hw'.2.1
  have hlow :
      (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 :=
    boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier _ hwlow
  have hup :
      (ofBounds x₀ x₁ y₁' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 :=
    boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier _ hwup
  have hmid :
      (ofBounds x₀ x₁ y₀' y₁').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
        (2 * Real.pi : ℂ) * Complex.I := by
    rw [boundaryIntegral_ofBounds_inv_sub_eq_translate]
    simpa [y₀', y₁'] using
      boundaryIntegral_ofBounds_inv_eq_two_pi_mul_I
        (sub_neg.mpr hx₀) (sub_pos.mpr hx₁) hT
  calc
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
        (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
          (ofBounds x₀ x₁ y₀' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) :=
      boundaryIntegral_ofBounds_horizontal_concat _ x₀ x₁ y₀ y₀' y₁
        (hvertical x₀ hx₀.ne) (hvertical x₁ hx₁.ne')
    _ = (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
          ((ofBounds x₀ x₁ y₀' y₁').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
            (ofBounds x₀ x₁ y₁' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹)) := by
      rw [boundaryIntegral_ofBounds_horizontal_concat _ x₀ x₁ y₀' y₁' y₁
        (hvertical x₀ hx₀.ne) (hvertical x₁ hx₁.ne')]
    _ = (2 * Real.pi : ℂ) * Complex.I := by rw [hlow, hmid, hup, zero_add, add_zero]

end RectilinearRectangle

/-- A finite oriented rectilinear cycle, represented as an integer formal sum
of displayed oriented rectangle boundaries. Negative coefficients reverse
orientation. -/
abbrev RectilinearCycle := RectilinearRectangle →₀ ℤ

namespace RectilinearCycle

/-- The cycle consisting of one rectangle boundary with its displayed
corner-order orientation. -/
noncomputable def ofRectangle (r : RectilinearRectangle) : RectilinearCycle :=
  Finsupp.single r 1

/-- The Banach-valued contour integral of a finite rectilinear cycle. -/
noncomputable def integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ : RectilinearCycle) (f : ℂ → E) : E :=
  Γ.sum fun r n ↦ n • r.boundaryIntegral f

@[simp]
theorem integral_ofRectangle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) (f : ℂ → E) :
    integral (ofRectangle r) f = r.boundaryIntegral f := by
  simp [integral, ofRectangle]

@[simp]
theorem integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) :
    integral (0 : RectilinearCycle) f = 0 := by
  simp [integral]

/-- Contour integration is additive in the rectilinear cycle. -/
theorem integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ Λ : RectilinearCycle) (f : ℂ → E) :
    integral (Γ + Λ) f = integral Γ f + integral Λ f := by
  unfold integral
  apply Finsupp.sum_add_index'
  · intro r
    simp
  · intro r m n
    simp [add_zsmul]

/-- Reversing a rectilinear cycle negates its contour integral. -/
theorem integral_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ : RectilinearCycle) (f : ℂ → E) :
    integral (-Γ) f = -integral Γ f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add, neg_add_cancel, integral_zero]

/-- Contour integration turns subtraction of cycles into subtraction in the
Banach-space codomain. -/
theorem integral_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ Λ : RectilinearCycle) (f : ℂ → E) :
    integral (Γ - Λ) f = integral Γ f - integral Λ f := by
  rw [sub_eq_add_neg, integral_add, integral_neg, sub_eq_add_neg]

/-- Contour integration against a fixed function, bundled as an additive
homomorphism in the rectilinear cycle. -/
noncomputable def integralAddHom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) : RectilinearCycle →+ E where
  toFun Γ := Γ.integral f
  map_zero' := integral_zero f
  map_add' Γ Λ := integral_add Γ Λ f

@[simp]
theorem integralAddHom_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) (Γ : RectilinearCycle) :
    integralAddHom f Γ = Γ.integral f := rfl

/-- A rectangle filling is supported in `G` when every rectangle occurring
with nonzero coefficient is contained in `G`. -/
def FillingSupportedIn (Γ : RectilinearCycle) (G : Set ℂ) : Prop :=
  ∀ r ∈ Γ.support, r.carrier ⊆ G

theorem integral_congr_of_fillingSupportedIn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Γ : RectilinearCycle} {G : Set ℂ} {f g : ℂ → E}
    (hΓ : Γ.FillingSupportedIn G) (hfg : Set.EqOn f g G) :
    Γ.integral f = Γ.integral g := by
  unfold integral
  apply Finsupp.sum_congr
  intro r hr
  rw [r.boundaryIntegral_congr_of_eqOn_carrier (hfg.mono (hΓ r hr))]

/-- Cauchy--Goursat for a finite rectilinear cycle whose rectangle filling is
contained in the domain of differentiability. -/
theorem integral_eq_zero_of_fillingSupportedIn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Γ : RectilinearCycle} {G : Set ℂ} {f : ℂ → E}
    (hΓ : Γ.FillingSupportedIn G) (hf : DifferentiableOn ℂ f G) :
    Γ.integral f = 0 := by
  classical
  unfold integral
  calc
    Γ.sum (fun r n ↦ n • r.boundaryIntegral f) = Γ.sum (fun _ _ ↦ (0 : E)) := by
      apply Finsupp.sum_congr
      intro r hr
      rw [r.boundaryIntegral_eq_zero (hf.mono (hΓ r hr)), smul_zero]
    _ = 0 := by simp

/-- A present rectangular homology relation: the difference of two
cycles has a rectangle filling contained in `G`. -/
def HomologousIn (Γ Λ : RectilinearCycle) (G : Set ℂ) : Prop :=
  (Γ - Λ).FillingSupportedIn G

/-- Homologous rectilinear cycles have the same integral for a function
differentiable on the filling domain. -/
theorem integral_eq_of_homologousIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Γ Λ : RectilinearCycle}
    {G : Set ℂ} {f : ℂ → E} (hΓΛ : Γ.HomologousIn Λ G)
    (hf : DifferentiableOn ℂ f G) : Γ.integral f = Λ.integral f := by
  rw [← sub_eq_zero, ← integral_sub]
  exact integral_eq_zero_of_fillingSupportedIn hΓΛ hf

/-- The analytic index expression of a rectilinear cycle about `w`.

Lean's inverse is total, so the definition also has a value when `w` lies
on a presented rectangle boundary; no geometric winding-number claim is made
there. -/
noncomputable def index (Γ : RectilinearCycle) (w : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) * Complex.I)⁻¹ *
    Γ.integral (fun z : ℂ ↦ (z - w)⁻¹)

theorem index_add (Γ Λ : RectilinearCycle) (w : ℂ) :
    index (Γ + Λ) w = index Γ w + index Λ w := by
  simp [index, integral_add, mul_add]

theorem index_neg (Γ : RectilinearCycle) (w : ℂ) :
    index (-Γ) w = -index Γ w := by
  simp [index, integral_neg]

theorem index_sub (Γ Λ : RectilinearCycle) (w : ℂ) :
    index (Γ - Λ) w = index Γ w - index Λ w := by
  simp [index, integral_sub, mul_sub]

/-- Winding index at a fixed point, bundled as an additive homomorphism in
the rectilinear cycle. -/
noncomputable def indexAddHom (w : ℂ) : RectilinearCycle →+ ℂ where
  toFun Γ := Γ.index w
  map_zero' := by simp [index]
  map_add' Γ Λ := index_add Γ Λ w

@[simp]
theorem indexAddHom_apply (w : ℂ) (Γ : RectilinearCycle) :
    indexAddHom w Γ = Γ.index w := rfl

@[simp]
theorem index_ofRectangle (r : RectilinearRectangle) (w : ℂ) :
    index (ofRectangle r) w = ((2 * Real.pi : ℂ) * Complex.I)⁻¹ *
      r.boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) := by
  simp [index]

/-- A rectangle has winding index zero about every point outside its closed
carrier. -/
theorem index_ofRectangle_eq_zero_of_not_mem_carrier
    (r : RectilinearRectangle) {w : ℂ} (hw : w ∉ r.carrier) :
    index (ofRectangle r) w = 0 := by
  rw [index_ofRectangle, r.boundaryIntegral_eq_zero]
  · simp
  · intro z hz
    exact ((differentiableAt_id.sub_const w).inv
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))).differentiableWithinAt

@[simp]
theorem index_zero (w : ℂ) : index (0 : RectilinearCycle) w = 0 := by
  simp [index]

end RectilinearCycle

/- Source: Analysis/PerronKernel.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Truncated Perron kernel

The truncated Perron kernel
`perronKernel y c T = (1/2π) ∫_{-T}^{T} y^{c+it}/(c+it) dt`, i.e.
`(1/2πi) ∫_{c-iT}^{c+iT} y^s/s ds` with `ds = i dt`, with the explicit
error bound toward the step function:
`‖K - ind‖ ≤ y^c/(π T |log y|)`. Proved by closing the contour left
(`y > 1`) or right (`y < 1`): the entire averaging operator `E1`
splits off the pole, Cauchy kills the entire part, and the `1/s`
rectangle gives the residue; side estimates plus the `U → ∞` limit
give the bound.

Mathematical and proof source: the Apache-2.0 file
`proofs/Cathedral/White/Infrastructure/PerronKernel.lean` in `jrgochan/prime`,
commit `dd04f61337fb020855c12a97558f66608ab2f969`. The exact source results are
`perron_kernel_gt_one` (lines 703–740), `perron_kernel_lt_one` (lines 845–884),
and the unified `perron_kernel_bound` (lines 894–905); the pinned source file's
SHA-256 is
`a6191587cf9ef800679d06dd7016af6173b30ff19cce866fe707e3b195b64391`.
The contour architecture was adapted from that source. This module is a
substantial original rewrite for MathlibExt; no external Lean source was copied
verbatim. “Schoenfeld shape” in the PR title describes the bound's later
analytic-number-theory use, not a claim that Schoenfeld's paper contains this
exact theorem.
-/

namespace PerronKernel

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-- Truncated Perron kernel as a real integral over the segment. -/
noncomputable def perronKernel (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T,
    (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)

/-- The kernel integrand is continuous when `0 < y` and `c ≠ 0`. -/
theorem continuous_perronKernel_integrand {y c : ℝ} (hy : 0 < y) (hc : c ≠ 0) :
    Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)) := by
  have hbase : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  have hexp : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I)) :=
    hexp.const_cpow (Or.inl hbase)
  have hden : ∀ t : ℝ, (c : ℂ) + t * Complex.I ≠ 0 := by
    intro t h
    apply hc
    have := congrArg Complex.re h
    simpa using this
  exact hnum.div hexp hden

/-! The following compatibility lemmas retain the established Perron-kernel
API while delegating the general interval and rectangle calculations to the
neutral complex-analysis layer. -/

open Real in
theorem integral_div_add_sq {d a b : ℝ} (hc : d ≠ 0) :
    ∫ x : ℝ in a..b, d / (x ^ 2 + d ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) :=
  Complex.integral_div_add_sq hc

theorem odd_integral_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (T : ℝ) :
    ∫ x : ℝ in (-T)..T, f x = 0 :=
  Complex.odd_integral_eq_zero hodd T

open Real in
theorem vertical_side_one_div {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I) =
      ((2 * Real.arctan (T / c) : ℝ) : ℂ) :=
  by simpa only [Complex.ofReal_mul] using Complex.vertical_side_one_div hc hT

open Real in
theorem horiz_diff_one_div {a b T : ℝ} (hT : T ≠ 0) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)) =
        2 * Complex.I * (Real.arctan (b / T) - Real.arctan (a / T)) :=
  Complex.horiz_diff_one_div hT hab

open Real in
theorem boundary_rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I))) =
        2 * Real.pi * Complex.I :=
  Complex.boundary_rect_one_div ha hb hT

open Real in
theorem boundary_rect_one_div_outside {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I))) = 0 :=
  Complex.boundary_rect_one_div_outside ha hab hT

/-- `exp w - 1 = w * ∫_0^1 exp (t * w)`, by FTC. -/
theorem exp_sub_one_eq (w : ℂ) :
    Complex.exp w - 1 = w * ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * w) := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * w))
      (w * Complex.exp (t * w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
      have h := (hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const w
      simpa using h
    have h2 := h1.cexp
    simpa [mul_comm] using h2
  have hderivfun : deriv (fun t : ℝ => Complex.exp (t * w))
      = fun t : ℝ => w * Complex.exp (t * w) :=
    funext fun t => (hF t).deriv
  have hdiff : ∀ t ∈ uIcc (0:ℝ) 1,
      DifferentiableAt ℝ (fun t : ℝ => Complex.exp (t * w)) t :=
    fun t _ => (hF t).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => w * Complex.exp (t * w)) (uIcc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    apply Continuous.mul continuous_const
    apply Complex.continuous_exp.comp
    exact continuous_ofReal.mul_const w
  have hftc := integral_deriv_eq_sub' (fun t : ℝ => Complex.exp (t * w))
    hderivfun hdiff hcont
  calc
    _ = (fun t : ℝ => Complex.exp (t * w)) 1 -
        (fun t : ℝ => Complex.exp (t * w)) 0 := by simp
    _ = ∫ t : ℝ in (0:ℝ)..1, w * Complex.exp (t * w) := hftc.symm
    _ = w * ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * w) := by
      exact intervalIntegral.integral_const_mul w _

/-- Averaging operator: `E1 u = ∫_0^1 exp (t * u)`. -/
noncomputable def E1 (u : ℂ) : ℂ := ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * u)

/-- `E1 0 = 1`. -/
theorem E1_zero : E1 0 = 1 := by
  simp only [E1]
  simp

/-- `E1` agrees with the difference quotient off `0`. -/
theorem E1_eq_div (u : ℂ) (hu : u ≠ 0) : E1 u = (Complex.exp u - 1) / u := by
  have h := exp_sub_one_eq u
  simp only [E1]
  rw [eq_div_iff hu, mul_comm]
  exact h.symm

/-- `‖E1 v - 1‖ ≤ ‖v‖` for `‖v‖ ≤ 1`. -/
theorem E1_sub_one_le (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖E1 v - 1‖ ≤ ‖v‖ := by
  by_cases h0 : v = 0
  · simp [h0, E1_zero]
  · have h1 : E1 v - 1 = (Complex.exp v - 1 - v) / v := by
      rw [E1_eq_div v h0, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, one_mul]
    rw [h1, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
    calc ‖Complex.exp v - 1 - v‖ ≤ ‖v‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hv
      _ = ‖v‖ * ‖v‖ := by ring

/-- `E1` is continuous at `0`. -/
theorem E1_continuousAt_zero : ContinuousAt E1 0 := by
  rw [ContinuousAt, E1_zero]
  have hbound : ∀ᶠ v : ℂ in 𝓝 0, ‖E1 v - 1‖ ≤ ‖v‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with v hv
    apply E1_sub_one_le
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact le_of_lt hv
  have hnorm : Tendsto (fun v : ℂ => ‖v‖) (𝓝 0) (𝓝 0) := by
    have h := continuous_norm.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt] at h
    simpa using h
  have h := squeeze_zero_norm' hbound hnorm
  simpa using h.add_const (1 : ℂ)

/-- `E1` is continuous everywhere. -/
theorem E1_continuous : Continuous E1 := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · rw [hu]
    exact E1_continuousAt_zero
  · have heq : E1 =ᶠ[𝓝 u] fun v => (Complex.exp v - 1) / v := by
      filter_upwards [eventually_ne_nhds hu] with v hv using E1_eq_div v hv
    exact ContinuousAt.congr
      ((Complex.continuous_exp.sub continuous_const).continuousAt.div continuousAt_id hu)
      heq.symm

/-- Derivative of `E1` under the integral sign. -/
theorem E1_hasDerivAt (x₀ : ℂ) :
    HasDerivAt E1 (∫ t in (0:ℝ)..1, (t : ℂ) * Complex.exp ((t : ℂ) * x₀)) x₀ := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun x t => Complex.exp ((t : ℂ) * x))
    (F' := fun x t => (t : ℂ) * Complex.exp ((t : ℂ) * x))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (a := (0:ℝ)) (b := (1:ℝ))
    (bound := fun _ => Real.exp (‖x₀‖ + 1))
    (Metric.ball_mem_nhds x₀ (by norm_num))
    (Filter.Eventually.of_forall fun x =>
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable)
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 1)
    ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx => by
      have ht01 : 0 ≤ t ∧ t ≤ 1 := by
        rw [Set.mem_uIoc] at ht
        rcases ht with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> constructor <;> linarith
      have hx0 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hdist : dist x x₀ < 1 := Metric.mem_ball.mp hx
        have hle : ‖x‖ ≤ ‖x₀‖ + dist x x₀ := by
          rw [dist_eq_norm]
          calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
            _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        linarith
      have htn : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
        have h : ‖((t : ℝ) : ℂ)‖ = |t| := RCLike.norm_ofReal t
        rw [h, abs_of_nonneg ht01.1]
        exact ht01.2
      have hxt : ‖(t : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul]
        calc ‖(t : ℂ)‖ * ‖x‖ ≤ 1 * ‖x‖ :=
              mul_le_mul_of_nonneg_right htn (norm_nonneg _)
          _ = ‖x‖ := one_mul _
      calc ‖(t : ℂ) * Complex.exp ((t : ℂ) * x)‖
          = ‖(t : ℂ)‖ * ‖Complex.exp ((t : ℂ) * x)‖ := norm_mul _ _
        _ ≤ 1 * Real.exp (‖x₀‖ + 1) := by
            apply mul_le_mul htn _ (norm_nonneg _) zero_le_one
            calc ‖Complex.exp ((t : ℂ) * x)‖ ≤ Real.exp ‖(t : ℂ) * x‖ :=
                  Complex.norm_exp_le_exp_norm _
              _ ≤ Real.exp (‖x₀‖ + 1) := by
                  apply Real.exp_le_exp.mpr
                  calc ‖(t : ℂ) * x‖ ≤ ‖x‖ := hxt
                    _ ≤ ‖x₀‖ + 1 := hx0
        _ = Real.exp (‖x₀‖ + 1) := one_mul _)
    _root_.intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => by
      have h1 : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) x := by
        simpa using (hasDerivAt_id x).const_mul (t : ℂ)
      have h2 := h1.cexp
      simpa only [mul_comm (t : ℂ) (Complex.exp ((t : ℂ) * x))] using h2)
  have hE1 : E1 = fun x => ∫ t in (0:ℝ)..1, Complex.exp ((t : ℂ) * x) := rfl
  rw [hE1]
  exact key.2

/-- `E1` is differentiable everywhere. -/
theorem E1_differentiable : Differentiable ℂ E1 :=
  fun x₀ => (E1_hasDerivAt x₀).differentiableAt

/-- Entire extension of `(y^s - 1)/s` via the averaging operator. -/
noncomputable def perronRemainder (y : ℝ) (s : ℂ) : ℂ :=
  Real.log y * E1 (s * Real.log y)

/-- The remainder is entire in `s`: constant times `E1` of a linear map. -/
theorem perronRemainder_differentiable (y : ℝ) :
    Differentiable ℂ (perronRemainder y) := by
  have hEq : perronRemainder y
      = fun s => (Real.log y : ℂ) * E1 (s * (Real.log y : ℂ)) := rfl
  rw [hEq]
  intro s
  have hlin : DifferentiableAt ℂ (fun s : ℂ => s * (Real.log y : ℂ)) s :=
    differentiableAt_id.mul_const _
  exact (differentiableAt_const _).mul ((E1_differentiable _).comp s hlin)

/-- Agreement with the quotient off `0`. -/
theorem perronRemainder_eq_div {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    perronRemainder y s = ((y : ℂ) ^ s - 1) / s := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  have hcpow : (y : ℂ) ^ s = Complex.exp (s * Real.log y) := by
    rw [Complex.cpow_def_of_ne_zero hy' s, Complex.ofReal_log hy.le]
    congr 1
    ring
  by_cases hL : Real.log y = 0
  · have hy1 : y = 1 := by
      have h := Real.exp_log hy
      rw [hL, Real.exp_zero] at h
      exact h.symm
    simp only [perronRemainder, hL, Complex.ofReal_zero, zero_mul]
    rw [hy1]
    simp [Complex.one_cpow]
  · have hLc : (Real.log y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
    have hsL : s * Real.log y ≠ 0 := mul_ne_zero hs hLc
    simp only [perronRemainder, E1_eq_div _ hsL]
    rw [hcpow]
    field_simp

/-- Slope of the remainder at `0`, in integral form. -/
theorem perronRemainder_slope {y : ℝ} {h : ℂ} (hh : h ≠ 0) :
    (perronRemainder y h - perronRemainder y 0) / h
      = (Real.log y : ℂ) ^ 2 * ∫ t : ℝ in (0:ℝ)..1, t * E1 (t * h * Real.log y) := by
  have hg0 : perronRemainder y 0 = Real.log y := by
    simp [perronRemainder, E1_zero]
  have hexp1 : ∀ t : ℝ, Complex.exp (t * h * Real.log y) - 1
      = (t * h * Real.log y) * E1 (t * h * Real.log y) := by
    intro t
    by_cases hv : (t : ℂ) * h * Real.log y = 0
    · simp [hv]
    · rw [E1_eq_div _ hv, mul_div_cancel₀ _ hv]
  have h1 : (1 : ℂ) = ∫ t : ℝ in (0:ℝ)..1, 1 := by simp
  have hcont : Continuous (fun t : ℝ => Complex.exp (t * h * Real.log y)) :=
    Complex.continuous_exp.comp ((continuous_ofReal.mul_const h).mul_const _)
  have hdiff : perronRemainder y h - perronRemainder y 0
      = (Real.log y : ℂ) * ∫ t : ℝ in (0:ℝ)..1,
        (Complex.exp (t * h * Real.log y) - 1) := by
    have e0 : perronRemainder y 0 = (Real.log y : ℂ) * ∫ t : ℝ in (0:ℝ)..1, 1 := by
      rw [hg0, ← h1]
      ring
    rw [e0]
    simp only [perronRemainder, E1, ← mul_assoc]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
  rw [hdiff]
  simp_rw [hexp1]
  have hfac : ∀ t : ℝ, ((t : ℂ) * h * Real.log y) * E1 (t * h * Real.log y)
      = (h * Real.log y) * ((t : ℂ) * E1 (t * h * Real.log y)) := fun t => by ring
  simp_rw [hfac]
  have hInt :
      (∫ t : ℝ in (0:ℝ)..1,
        (h * Real.log y) * ((t : ℂ) * E1 (t * h * Real.log y))) =
        (h * Real.log y) *
          ∫ t : ℝ in (0:ℝ)..1, (t : ℂ) * E1 (t * h * Real.log y) := by
    exact intervalIntegral.integral_const_mul _ _
  rw [hInt]
  field_simp


/-- Norm of a positive real base to a complex power. -/
theorem norm_cpow_ofReal {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = Real.exp (s.re * Real.log y) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  rw [Complex.cpow_def_of_ne_zero hy' s, ← Complex.ofReal_log hy.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

/-- The kernel quotient as remainder plus pole part. -/
theorem cpow_div_eq_remainder_add {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    (y : ℂ) ^ s / s = perronRemainder y s + 1 / s := by
  rw [perronRemainder_eq_div hy hs, ← add_div, sub_add_cancel]

/-- Integral of `exp (L * x)` over `[a, b]`. -/
theorem integral_exp_mul {L a b : ℝ} (hL : L ≠ 0) :
    ∫ x : ℝ in a..b, Real.exp (L * x)
      = (Real.exp (L * b) - Real.exp (L * a)) / L := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (L * x) / L)
      (Real.exp (L * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => L * x) L x := by
      simpa using (hasDerivAt_id (x : ℝ)).const_mul L
    have h3 := h1.exp.div_const L
    have hval : Real.exp (L * x) * L / L = Real.exp (L * x) :=
      mul_div_cancel_right₀ _ hL
    rwa [hval] at h3
  have hderivfun : deriv (fun x => Real.exp (L * x) / L)
      = fun x => Real.exp (L * x) :=
    funext fun x => (hderiv x).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun x => Real.exp (L * x) / L) x :=
    fun x _ => (hderiv x).differentiableAt
  have hcont : ContinuousOn (fun x => Real.exp (L * x)) (Set.uIcc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have h := integral_deriv_eq_sub' (fun x => Real.exp (L * x) / L)
    hderivfun hdiff hcont
  rw [h]
  exact (sub_div _ _ _).symm

/-- Horizontal side bound for `y > 1`, uniform in the left endpoint. -/
theorem horiz_side_bound_gt_one {y U c T e : ℝ} (hy : 0 < y) (hy1 : 1 < y)
    (hU : 0 < U) (hc : 0 < c) (hT : 0 < T) (he : e = T ∨ e = -T) :
    ‖∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * c) / Real.log y / T := by
  have hL : 0 < Real.log y := Real.log_pos hy1
  have hab : -U ≤ c := le_of_lt ((neg_lt_zero.mpr hU).trans hc)
  have hpt : ∀ x : ℝ, ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * x) / T := by
    intro x
    have hre : ((x : ℂ) + (e : ℂ) * Complex.I).re = x := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have him : |(((x : ℂ) + (e : ℂ) * Complex.I).im)| = T := by
      have him' : ((x : ℂ) + (e : ℂ) * Complex.I).im = e := by
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      rw [him']
      rcases he with rfl | rfl
      · exact abs_of_pos hT
      · rw [abs_neg]; exact abs_of_pos hT
    have hTs : T ≤ ‖(x : ℂ) + (e : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [him] at h
    have hnorm : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) := by
      have h := norm_cpow_ofReal hy ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [hre, mul_comm x _] at h
    have e1 : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
        / ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) * (1 / ‖(x : ℂ) + (e : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * x) / T
        = Real.exp (Real.log y * x) * (1 / T) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le hT hTs
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun x => Real.exp (Real.log y * x) / T)
    hab (Filter.Eventually.of_forall fun x _ => hpt x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
      |>.intervalIntegrable _ _)
  have hval : ∫ x : ℝ in (-U)..c, Real.exp (Real.log y * x) / T
      = (Real.exp (Real.log y * c) - Real.exp (Real.log y * (-U)))
        / Real.log y / T := by
    have hfun : (fun x => Real.exp (Real.log y * x) / T)
        = fun x => (1 / T) * Real.exp (Real.log y * x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_exp_mul (ne_of_gt hL)]
    ring
  rw [hval] at hInt
  apply hInt.trans
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ hL.le
  exact sub_le_self _ (Real.exp_nonneg _)

/-- Vertical side bound at real part `d ≠ 0`. -/
theorem vert_side_bound {y d T : ℝ} (hy : 0 < y) (hd : d ≠ 0) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
      / ((d : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * d) / |d|) := by
  have hab : -T ≤ T := le_of_lt (neg_lt_self hT)
  have hpt : ∀ t : ℝ, ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
      / ((d : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * d) / |d| := by
    intro t
    have hre : ((d : ℂ) + (t : ℂ) * Complex.I).re = d := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have hds : |d| ≤ ‖(d : ℂ) + (t : ℂ) * Complex.I‖ := by
      have h := Complex.abs_re_le_norm ((d : ℂ) + (t : ℂ) * Complex.I)
      rwa [hre] at h
    have hnorm : ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * d) := by
      have h := norm_cpow_ofReal hy ((d : ℂ) + (t : ℂ) * Complex.I)
      rwa [hre, mul_comm d _] at h
    have e1 : ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
        / ((d : ℂ) + (t : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * d) * (1 / ‖(d : ℂ) + (t : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * d) / |d|
        = Real.exp (Real.log y * d) * (1 / |d|) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le (abs_pos.mpr hd) hds
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun _ => Real.exp (Real.log y * d) / |d|)
    hab (Filter.Eventually.of_forall fun t _ => hpt t)
    (continuous_const.intervalIntegrable _ _)
  have hval : ∫ t : ℝ in (-T)..T, Real.exp (Real.log y * d) / |d|
      = 2 * T * (Real.exp (Real.log y * d) / |d|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hval] at hInt
  exact hInt

/-- Left-side corollary: `d = -U`. -/
theorem vert_side_bound_left {y U T : ℝ} (hy : 0 < y) (hU : 0 < U) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * (-U)) / U) := by
  have h := vert_side_bound (d := -U) hy (ne_of_lt (neg_lt_zero.mpr hU)) hT
  rwa [abs_neg, abs_of_pos hU] at h

/-- Right-side corollary: `d = U`. -/
theorem vert_side_bound_right {y U T : ℝ} (hy : 0 < y) (hU : 0 < U) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * U) / U) := by
  have h := vert_side_bound (d := U) hy (ne_of_gt hU) hT
  rwa [abs_of_pos hU] at h

/-- Rectangle identity for `y^s/s` with the pole inside (`y > 1` case). -/
theorem rect_identity_gt_one {y U c T : ℝ} (hy : 0 < y) (hU : 0 < U) (hc : 0 < c)
    (hT : 0 < T) :
    (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      + Complex.I * ((∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        - (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      = 2 * Real.pi * Complex.I := by
  have hbot : ∀ x : ℝ, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have htop : ∀ x : ℝ, ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have hright : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hc]
  have hleft : ∀ t : ℝ, (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hU]
  have hRcont : Continuous (perronRemainder y) :=
    (perronRemainder_differentiable y).continuous
  have hsplit_b : (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in (-U)..c, perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in (-U)..c, (1 : ℂ) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (hbot x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => hbot x)).intervalIntegrable _ _
  have hsplit_t : (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in (-U)..c, perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in (-U)..c, (1 : ℂ) / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (htop x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => htop x)).intervalIntegrable _ _
  have hsplit_r : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I)
          + 1 / ((c : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hright t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hright t)).intervalIntegrable _ _
  have hsplit_l : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          + 1 / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hleft t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hleft t)).intervalIntegrable _ _
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronRemainder y) (Complex.mk (-U) (-T)) (Complex.mk c T)
    ((perronRemainder_differentiable y).differentiableOn)
  have hR' : (∫ x : ℝ in (-U)..c,
          perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in (-U)..c,
          perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        - Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = 0 := hR
  have h1 := boundary_rect_one_div (a := -U) (b := c)
    (neg_lt_zero.mpr hU) hc hT
  rw [← Complex.ofReal_neg] at h1
  rw [hsplit_b, hsplit_t, hsplit_r, hsplit_l]
  simp only [smul_eq_mul] at hR'
  linear_combination hR' + h1

/-- Horizontal side bound over `[c, U]`, exact value (no sign hypothesis on `L`). -/
theorem horiz_side_bound_exact {y U c T e : ℝ} (hy : 0 < y)
    (hcU : c ≤ U) (hT : 0 < T) (he : e = T ∨ e = -T) (hL : Real.log y ≠ 0) :
    ‖∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T := by
  have hpt : ∀ x : ℝ, ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * x) / T := by
    intro x
    have hre : ((x : ℂ) + (e : ℂ) * Complex.I).re = x := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have him : |(((x : ℂ) + (e : ℂ) * Complex.I).im)| = T := by
      have him' : ((x : ℂ) + (e : ℂ) * Complex.I).im = e := by
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      rw [him']
      rcases he with rfl | rfl
      · exact abs_of_pos hT
      · rw [abs_neg]; exact abs_of_pos hT
    have hTs : T ≤ ‖(x : ℂ) + (e : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [him] at h
    have hnorm : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) := by
      have h := norm_cpow_ofReal hy ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [hre, mul_comm x _] at h
    have e1 : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
        / ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) * (1 / ‖(x : ℂ) + (e : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * x) / T
        = Real.exp (Real.log y * x) * (1 / T) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le hT hTs
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun x => Real.exp (Real.log y * x) / T)
    hcU (Filter.Eventually.of_forall fun x _ => hpt x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
      |>.intervalIntegrable _ _)
  have hval : ∫ x : ℝ in c..U, Real.exp (Real.log y * x) / T
      = (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T := by
    have hfun : (fun x => Real.exp (Real.log y * x) / T)
        = fun x => (1 / T) * Real.exp (Real.log y * x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul hL]
    ring
  rw [hval] at hInt
  exact hInt

/-- Rectangle identity for `y^s/s` with the pole outside (`y < 1` case). -/
theorem rect_identity_lt_one {y U c T : ℝ} (hy : 0 < y) (hcU : c < U) (hc : 0 < c)
    (hT : 0 < T) :
    (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      + Complex.I * ((∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        - (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)))
      = 0 := by
  have hU : 0 < U := lt_trans hc hcU
  have hbot : ∀ x : ℝ, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have htop : ∀ x : ℝ, ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have hright : ∀ t : ℝ, (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hU]
  have hleft : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hc]
  have hRcont : Continuous (perronRemainder y) :=
    (perronRemainder_differentiable y).continuous
  have hsplit_b : (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in c..U, perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in c..U, (1 : ℂ) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (hbot x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => hbot x)).intervalIntegrable _ _
  have hsplit_t : (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in c..U, perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in c..U, (1 : ℂ) / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (htop x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => htop x)).intervalIntegrable _ _
  have hsplit_r : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          + 1 / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hright t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hright t)).intervalIntegrable _ _
  have hsplit_l : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I)
          + 1 / ((c : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hleft t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hleft t)).intervalIntegrable _ _
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronRemainder y) (Complex.mk c (-T)) (Complex.mk U T)
    ((perronRemainder_differentiable y).differentiableOn)
  have hR' : (∫ x : ℝ in c..U,
          perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in c..U,
          perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        - Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        = 0 := hR
  have h1 := boundary_rect_one_div_outside (a := c) (b := U) hc hcU.le hT
  rw [← Complex.ofReal_neg] at h1
  rw [hsplit_b, hsplit_t, hsplit_r, hsplit_l]
  simp only [smul_eq_mul] at hR'
  linear_combination hR' + h1

/-- Truncated Perron bound for `y > 1`. -/
theorem perron_bound_gt_one {y c T : ℝ} (hy : 0 < y) (hy1 : 1 < y)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - 1‖ ≤ Real.exp (Real.log y * c) / Real.log y / T / Real.pi := by
  have hL : 0 < Real.log y := Real.log_pos hy1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2 : ‖(2:ℂ)‖ = 2 := by
    have hcast : (2:ℂ) = ((2:ℝ):ℂ) := by exact_mod_cast rfl
    rw [hcast]
    calc ‖((2:ℝ):ℂ)‖ = |(2:ℝ)| := RCLike.norm_ofReal 2
      _ = 2 := by norm_num
  have hpiN : ‖((Real.pi:ℝ):ℂ)‖ = Real.pi := by
    calc ‖((Real.pi:ℝ):ℂ)‖ = |Real.pi| := RCLike.norm_ofReal Real.pi
      _ = Real.pi := abs_of_pos Real.pi_pos
  have h2piN : ‖((2:ℂ) * Real.pi)‖ = 2 * Real.pi := by
    rw [norm_mul, h2, hpiN]
  have h2piI : ‖((2:ℂ) * Real.pi) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, h2piN, Complex.norm_I, mul_one]
  have hR : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = 2 * Real.pi * perronKernel y c T := by
    have hKdef : perronKernel y c T = (1 / (2 * Real.pi))
        * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)) := rfl
    have hpi : ((2:ℂ) * Real.pi) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hKdef, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have heqU : ∀ U : ℝ,
      (Real.exp (Real.log y * c) / Real.log y / T
        + Real.exp (Real.log y * c) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * (-U)) / U)) / (2 * Real.pi)
      = Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
    intro U; ring
  have hperU : ∀ U : ℝ, 1 ≤ U → ‖perronKernel y c T - 1‖
      ≤ Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
    intro U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hrect := rect_identity_gt_one hy hU hc hT
    have hRsmul : Complex.I
          * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / ((c : ℂ) + (t : ℂ) * Complex.I))
        = Complex.I * (2 * Real.pi * perronKernel y c T) := by rw [hR]
    have hKey : ((2:ℂ) * Real.pi * Complex.I) * (perronKernel y c T - 1)
        = ((∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
          + Complex.I * (∫ t : ℝ in (-T)..T,
            (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination hrect - hRsmul
    have hnorm : 2 * Real.pi * ‖perronKernel y c T - 1‖
        ≤ ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
      have h := congrArg (fun z : ℂ => ‖z‖) hKey
      change ‖2 * ↑Real.pi * Complex.I * (perronKernel y c T - 1)‖ = _ at h
      rw [norm_mul, h2piI] at h
      rw [h]
      have a : ‖((∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
            - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖
          ≤ ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
            + ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ :=
        norm_sub_le _ _
      have b : ‖Complex.I * (∫ t : ℝ in (-T)..T,
              (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (add_le_add a b)
    have hTle : ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
        ≤ Real.exp (Real.log y * c) / Real.log y / T :=
      horiz_side_bound_gt_one hy hy1 hU hc hT (Or.inl rfl)
    have hBle : ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
        ≤ Real.exp (Real.log y * c) / Real.log y / T :=
      horiz_side_bound_gt_one hy hy1 hU hc hT (Or.inr rfl)
    have hVle : ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 2 * T * (Real.exp (Real.log y * (-U)) / U) :=
      vert_side_bound_left hy hU hT
    have hdiv : ‖perronKernel y c T - 1‖
        ≤ (Real.exp (Real.log y * c) / Real.log y / T
          + Real.exp (Real.log y * c) / Real.log y / T
          + 2 * T * (Real.exp (Real.log y * (-U)) / U)) / (2 * Real.pi) := by
      rw [le_div_iff₀ h2pi, mul_comm]
      refine hnorm.trans ?_
      exact add_le_add (add_le_add hTle hBle) hVle
    rw [heqU U] at hdiv
    exact hdiv
  have hUL : Filter.Tendsto (fun U : ℝ => U * Real.log y) Filter.atTop
      Filter.atTop := by
    have h := Filter.Tendsto.const_mul_atTop hL (tendsto_id (x := Filter.atTop))
    have hform2 : (fun U : ℝ => U * Real.log y)
        = fun U => Real.log y * id U := by
      funext U; simp [mul_comm]
    rw [hform2]; exact h
  have hexp2 : Filter.Tendsto (fun U : ℝ => Real.exp (Real.log y * (-U)))
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun U : ℝ => Real.exp (-(U * Real.log y)))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hUL
    have hcongr : (fun U : ℝ => Real.exp (Real.log y * (-U)))
        = fun U => Real.exp (-(U * Real.log y)) := by
      funext U; congr 1; ring
    rw [hcongr]; exact hexp
  have hB2 : Filter.Tendsto (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / Real.pi)
      Filter.atTop (𝓝 0) := by
    have hform : (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / Real.pi)
        = fun U => (T / Real.pi) * Real.exp (Real.log y * (-U)) := by
      funext U; ring
    rw [hform]
    have hmul := Filter.Tendsto.const_mul (T / Real.pi) hexp2
    simpa using hmul
  have he0 : Filter.Tendsto
      (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / (U * Real.pi))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB2
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hnn : 0 ≤ T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hform3 : T * Real.exp (Real.log y * (-U)) / (U * Real.pi)
        = (T * Real.exp (Real.log y * (-U)) / Real.pi) / U := by ring
    rw [hform3]
    apply div_le_self _ hU1
    positivity
  have hCg : Filter.Tendsto
      (fun U : ℝ => Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi))
      Filter.atTop
      (𝓝 (Real.exp (Real.log y * c) / Real.log y / T / Real.pi)) := by
    have h := (tendsto_const_nhds (x := Real.exp (Real.log y * c) / Real.log y / T
      / Real.pi)).add he0
    simpa using h
  have hCf : Filter.Tendsto (fun _ : ℝ => ‖perronKernel y c T - 1‖) Filter.atTop
      (𝓝 ‖perronKernel y c T - 1‖) := tendsto_const_nhds
  have hle : (fun _ : ℝ => ‖perronKernel y c T - 1‖) ≤ᶠ[Filter.atTop]
      (fun U : ℝ => Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi)) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    exact hperU U hU1
  exact le_of_tendsto_of_tendsto hCf hCg hle

/-- Truncated Perron bound for `y < 1`. -/
theorem perron_bound_lt_one {y c T : ℝ} (hy : 0 < y) (hylt : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T‖ ≤ Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
  have hL : Real.log y < 0 := Real.log_neg hy hylt
  have hLne : Real.log y ≠ 0 := ne_of_lt hL
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2 : ‖(2:ℂ)‖ = 2 := by
    have hcast : (2:ℂ) = ((2:ℝ):ℂ) := by exact_mod_cast rfl
    rw [hcast]
    calc ‖((2:ℝ):ℂ)‖ = |(2:ℝ)| := RCLike.norm_ofReal 2
      _ = 2 := by norm_num
  have hpiN : ‖((Real.pi:ℝ):ℂ)‖ = Real.pi := by
    calc ‖((Real.pi:ℝ):ℂ)‖ = |Real.pi| := RCLike.norm_ofReal Real.pi
      _ = Real.pi := abs_of_pos Real.pi_pos
  have h2piN : ‖((2:ℂ) * Real.pi)‖ = 2 * Real.pi := by
    rw [norm_mul, h2, hpiN]
  have h2piI : ‖((2:ℂ) * Real.pi) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, h2piN, Complex.norm_I, mul_one]
  have hR : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = 2 * Real.pi * perronKernel y c T := by
    have hKdef : perronKernel y c T = (1 / (2 * Real.pi))
        * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)) := rfl
    have hpi : ((2:ℂ) * Real.pi) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hKdef, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hperU : ∀ U : ℝ, max c 1 < U → ‖perronKernel y c T‖
      ≤ ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi) := by
    intro U hmaxU
    have hcU : c < U := lt_of_le_of_lt (le_max_left _ _) hmaxU
    have hU : 0 < U := lt_trans hc hcU
    have hrect := rect_identity_lt_one hy hcU hc hT
    have hRsmul : Complex.I
          * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / ((c : ℂ) + (t : ℂ) * Complex.I))
        = Complex.I * (2 * Real.pi * perronKernel y c T) := by rw [hR]
    have hKey : ((2:ℂ) * Real.pi * Complex.I) * perronKernel y c T
        = ((∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
          - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)))
          + Complex.I * (∫ t : ℝ in (-T)..T,
            (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination -hrect - hRsmul
    have hnorm : 2 * Real.pi * ‖perronKernel y c T‖
        ≤ ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
      have h := congrArg (fun z : ℂ => ‖z‖) hKey
      change ‖2 * ↑Real.pi * Complex.I * perronKernel y c T‖ = _ at h
      rw [norm_mul, h2piI] at h
      rw [h]
      have a : ‖((∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
            - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)))‖
          ≤ ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
            + ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖ :=
        norm_sub_le _ _
      have b : ‖Complex.I * (∫ t : ℝ in (-T)..T,
              (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (add_le_add a b)
    have hBle : ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
        ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
          / Real.log y / T :=
      horiz_side_bound_exact hy hcU.le hT (Or.inr rfl) hLne
    have hTle : ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
        ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
          / Real.log y / T :=
      horiz_side_bound_exact hy hcU.le hT (Or.inl rfl) hLne
    have hVle : ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 2 * T * (Real.exp (Real.log y * U) / U) :=
      vert_side_bound_right hy hU hT
    have hdiv : ‖perronKernel y c T‖
        ≤ ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
          + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
          + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi) := by
      rw [le_div_iff₀ h2pi, mul_comm]
      refine hnorm.trans ?_
      exact add_le_add (add_le_add hBle hTle) hVle
    exact hdiv
  have hUL' : Filter.Tendsto (fun U : ℝ => (-Real.log y) * U) Filter.atTop
      Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hL) (tendsto_id (x := Filter.atTop))
  have hexpU : Filter.Tendsto (fun U : ℝ => Real.exp (Real.log y * U))
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto
        (fun U : ℝ => Real.exp (-((-Real.log y) * U))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hUL'
    have hcongr : (fun U : ℝ => Real.exp (Real.log y * U))
        = fun U => Real.exp (-((-Real.log y) * U)) := by
      funext U; congr 1; ring
    rw [hcongr]; exact hexp
  have hB : Filter.Tendsto
      (fun U : ℝ => (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T) Filter.atTop
      (𝓝 ((0 - Real.exp (Real.log y * c)) / Real.log y / T)) :=
    ((hexpU.sub_const _).div_const _).div_const _
  have hbU : Filter.Tendsto (fun U : ℝ => 2 * T * Real.exp (Real.log y * U))
      Filter.atTop (𝓝 0) := by
    have hmul := Filter.Tendsto.const_mul (2 * T) hexpU
    simpa using hmul
  have hV : Filter.Tendsto (fun U : ℝ => 2 * T * (Real.exp (Real.log y * U) / U))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbU
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hnn : 0 ≤ 2 * T * (Real.exp (Real.log y * U) / U) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : Real.exp (Real.log y * U) / U ≤ Real.exp (Real.log y * U) :=
      div_le_self (Real.exp_nonneg _) hU1
    apply mul_le_mul_of_nonneg_left hle
    positivity
  have hg : Filter.Tendsto
      (fun U : ℝ => ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi)) Filter.atTop
      (𝓝 (((0 - Real.exp (Real.log y * c)) / Real.log y / T
        + (0 - Real.exp (Real.log y * c)) / Real.log y / T + 0) / (2 * Real.pi))) :=
    (((hB.add hB).add hV).div_const _)
  have hC0 : (((0 - Real.exp (Real.log y * c)) / Real.log y / T
        + (0 - Real.exp (Real.log y * c)) / Real.log y / T + 0) / (2 * Real.pi))
      = Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
    rw [abs_of_neg hL]
    ring
  rw [hC0] at hg
  have hCf : Filter.Tendsto (fun _ : ℝ => ‖perronKernel y c T‖) Filter.atTop
      (𝓝 ‖perronKernel y c T‖) := tendsto_const_nhds
  have hle : (fun _ : ℝ => ‖perronKernel y c T‖) ≤ᶠ[Filter.atTop]
      (fun U : ℝ => ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi)) := by
    filter_upwards [Filter.eventually_ge_atTop (max c 1 + 1)] with U hU
    have hmax : max c 1 < U := lt_of_lt_of_le (lt_add_one _) hU
    exact hperU U hmax
  exact le_of_tendsto_of_tendsto hCf hg hle

/-- Truncated Perron formula with explicit Schoenfeld-shape error bound. -/
theorem perron_bound {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - (if 1 < y then (1:ℂ) else 0)‖
      ≤ Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
  rcases lt_or_gt_of_ne hy1 with h | h
  · rw [if_neg (not_lt.mpr h.le), sub_zero]
    exact perron_bound_lt_one hy h hc hT
  · rw [if_pos h, abs_of_pos (Real.log_pos h)]
    exact perron_bound_gt_one hy h hc hT

end PerronKernel

/- Proof-only development for NT-0377.  Everything here is intended to be
inlined into `solutions/PanPan_P437_Ex2.lean`. -/
namespace NT0377PerronBridge

open Complex Filter Topology Asymptotics MeasureTheory Set
open scoped BigOperators Classical Interval

set_option maxHeartbeats 1000000

noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

private def coeff : ℕ → ArithmeticFunction ℕ
  | 0 => ArithmeticFunction.zeta
  | k + 1 => ArithmeticFunction.zeta * coeff k

private def coeffC : ℕ → ArithmeticFunction ℂ
  | 0 => (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  | k + 1 => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * coeffC k

private theorem coeffC_apply (k n : ℕ) : coeffC k n = (coeff k n : ℂ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [coeffC, coeff, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    push_cast
    exact Finset.sum_congr rfl (fun d hd => by simp [ih])

private theorem dk_eq_coeff (k n : ℕ) (hn : n ≠ 0) :
    dk (k + 1) n = coeff k n := by
  induction k generalizing n with
  | zero => simp [dk, coeff, ArithmeticFunction.zeta, hn]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega, dk, coeff,
      ArithmeticFunction.zeta_mul_apply]
    exact Finset.sum_congr rfl (fun l hl =>
      ih l (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors hl) (Nat.pos_of_ne_zero hn))))

private theorem coeffC_lseries_summable (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coeffC k) s := by
  induction k with
  | zero =>
      change LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s
      exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  | succ k ih =>
      rw [coeffC]
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs) ih

private theorem coeffC_lseries (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeffC k) s = riemannZeta s ^ (k + 1) := by
  induction k with
  | zero =>
      change LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s =
        riemannZeta s ^ (0 + 1)
      rw [zero_add, pow_one]
      have hz := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
      calc
        LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s =
          LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℂ)) s := by
            apply LSeries_congr
            intro n hn
            simp [ArithmeticFunction.zeta_apply_ne hn]
        _ = riemannZeta s := hz
  | succ k ih =>
      calc
        LSeries (coeffC (k + 1)) s =
            LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s *
              LSeries (fun n => coeffC k n) s :=
          ArithmeticFunction.LSeries_mul'
            (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
            (coeffC_lseries_summable k hs)
        _ = riemannZeta s * riemannZeta s ^ (k + 1) := by
          rw [show LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s =
            riemannZeta s from ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ih]
        _ = riemannZeta s ^ (k + 2) := by rw [pow_succ']; ring

theorem dk_lseries_summable (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((dk k n : ℕ) : ℂ)) s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  exact (LSeriesSummable_congr s (fun hn => by
    rw [dk_eq_coeff j _ hn, coeffC_apply])).mpr (coeffC_lseries_summable j hs)

theorem dk_lseries (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((dk k n : ℕ) : ℂ)) s = riemannZeta s ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  calc
    LSeries (fun n => ((dk (j + 1) n : ℕ) : ℂ)) s =
        LSeries (coeffC j) s := by
      apply LSeries_congr
      intro n hn
      rw [dk_eq_coeff j n hn, coeffC_apply]
    _ = riemannZeta s ^ (j + 1) := coeffC_lseries j hs

private theorem card_divisors_mono_of_dvd {l n : ℕ} (hn : n ≠ 0) (hln : l ∣ n) :
    l.divisors.card ≤ n.divisors.card := by
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd hn hln)

theorem dk_le_card_divisors_pow (k n : ℕ) (hk : 1 ≤ k) :
    dk k n ≤ n.divisors.card ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j generalizing n with
  | zero => simp [dk]
  | succ j ih =>
      have hrec : dk (j + 2) n = ∑ l ∈ n.divisors, dk (j + 1) l := rfl
      by_cases hn : n = 0
      · subst n
        simp [show 1 + (j + 1) = j + 2 by omega, dk]
      rw [show 1 + (j + 1) = j + 2 by omega, hrec]
      calc
        (∑ l ∈ n.divisors, dk (j + 1) l) ≤
            ∑ _l ∈ n.divisors, n.divisors.card ^ j := by
              apply Finset.sum_le_sum
              intro l hl
              have h1 : dk (j + 1) l ≤ l.divisors.card ^ j := by
                simpa [add_comm] using ih l (by omega)
              exact h1.trans (Nat.pow_le_pow_left
                (card_divisors_mono_of_dvd hn (Nat.dvd_of_mem_divisors hl)) j)
        _ = n.divisors.card ^ ((j + 2) - 1) := by
          simp [pow_succ, mul_comm]

/- Adapted from the divisor bound in the complete NT-0013 solution,
   `solutions/Apostol_Ch13_Ex13.lean`, with attribution retained for final inlining. -/
private lemma exponent_bound (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * q ^ e := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ q⁻¹ := le_of_lt (inv_pos.mpr hq0)
  have hr1 : q⁻¹ < 1 := (inv_lt_one₀ hq0).mpr hq
  have ht := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  have hb (e : ℕ) : ((e : ℝ) + 1) / q ^ e ≤ C := by
    simpa [add_mul, div_eq_mul_inv, inv_pow] using hC (Set.mem_range_self e)
  refine ⟨max C 1, le_max_right _ _, fun e => ?_⟩
  exact (div_le_iff₀ (pow_pos hq0 e)).mp ((hb e).trans (le_max_left _ _))

private lemma two_bound (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  exact_mod_cast Nat.lt_two_pow_self (n := e)

private lemma divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  have hb : ∀ p : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      (p.Prime → ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((p : ℝ) ^ ε) ^ e) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨C,hC,h⟩ := exponent_bound ((p : ℝ) ^ ε)
        (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hε)
      exact ⟨C,hC,fun _ => h⟩
    · exact ⟨1,le_rfl,fun h => (hp h).elim⟩
  choose c hc hc' using hb
  let S := Finset.range N
  let C := ∏ p ∈ S, c p
  have hC : 0 < C := Finset.prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (hc p))
  refine ⟨C,hC,fun n hn => ?_⟩
  have hpow : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finset_prod_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg _) _) ε]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  have heach (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p ∈ S then c p else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    by_cases hpS : p ∈ S
    · simpa [hpS] using hc' p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
    · simp only [hpS, ↓reduceIte, one_mul]
      exact (two_bound _).trans (pow_le_pow_left₀ (by norm_num)
        (hN p (by simpa [S] using hpS)) _)
  have hcprod : (∏ p ∈ n.primeFactors, if p ∈ S then c p else 1) ≤ C := by
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (by intro p hp; exact (Finset.mem_filter.mp hp).2)
      (fun p _ => le_trans zero_le_one (hc p)) (fun p _ _ => hc p)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]; push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        ((if p ∈ S then c p else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) :=
      Finset.prod_le_prod (fun p _ => by positivity) heach
    _ = (∏ p ∈ n.primeFactors, if p ∈ S then c p else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpow]
    _ ≤ C * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hcprod (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem dk_rpow_bound (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let j := k - 1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ' : 0 < δ / k := div_pos hδ hkpos
  obtain ⟨C, hC, hbound⟩ := divisor_bound (δ / k) hδ'
  refine ⟨C ^ j, pow_pos hC _, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hτ : (n.divisors.card : ℝ) ^ j ≤ (C * (n : ℝ) ^ (δ / k)) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound n hn) j
  have hjle : (j : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k 1)
  have hexp : (δ / k) * (j : ℝ) ≤ δ := by
    apply (mul_le_mul_of_nonneg_left hjle (le_of_lt hδ')).trans_eq
    field_simp
  calc
    (dk k n : ℝ) ≤ (n.divisors.card : ℝ) ^ j := by
      exact_mod_cast dk_le_card_divisors_pow k n hk
    _ ≤ (C * (n : ℝ) ^ (δ / k)) ^ j := hτ
    _ = C ^ j * (n : ℝ) ^ ((δ / k) * (j : ℝ)) := by
      rw [mul_pow, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
    _ ≤ C ^ j * (n : ℝ) ^ δ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp)
        (pow_nonneg hC.le j)

private theorem log_ratio_lower_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) / x ≤ Real.log (x / y) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  have hident : 1 - (x / y)⁻¹ = (x - y) / x := by
    rw [inv_div]
    field_simp
  rw [hident] at h
  exact h

private theorem log_ratio_lower_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ -Real.log (x / y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hident : 1 - x / y = (y - x) / y := by
    field_simp
  rw [Real.log_div hx.ne' hy.ne'] at h ⊢
  rw [← hident]
  linarith

theorem abs_log_ratio_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| / max x y ≤ |Real.log (x / y)| := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    have hlog : Real.log (x / y) ≤ 0 := by
      apply Real.log_nonpos
      · positivity
      exact (div_le_one hy).mpr hxy
    rw [abs_of_nonpos hlog]
    have h := log_ratio_lower_left hx hy
    simpa [neg_sub] using h
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hlog : 0 ≤ Real.log (x / y) := by
      apply Real.log_nonneg
      exact (one_le_div hy).mpr hyx
    rw [abs_of_nonneg hlog]
    exact log_ratio_lower_right hx hy

theorem half_odd_distance (m n : ℕ) :
    (1 / 2 : ℝ) ≤ |((m : ℝ) + 1 / 2) - n| := by
  by_cases h : n ≤ m
  · have hreal : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hmn : m + 1 ≤ n := by omega
    have hreal : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    rw [abs_of_nonpos (by push_cast at hreal; linarith)]
    push_cast at hreal
    linarith

theorem half_odd_log_recip_bound (m n : ℕ) (hn : 0 < n) :
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      max ((m : ℝ) + 1 / 2) n /
        |((m : ℝ) + 1 / 2) - n| := by
  have hx : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  have hy : (0 : ℝ) < n := by exact_mod_cast hn
  have hdist := half_odd_distance m n
  have hmax : 0 < max ((m : ℝ) + 1 / 2) n := lt_max_of_lt_left hx
  have hlog := abs_log_ratio_lower hx hy
  have hden : 0 < |Real.log (((m : ℝ) + 1 / 2) / n)| := by
    have hfrac : 0 < |((m : ℝ) + 1 / 2) - n| / max ((m : ℝ) + 1 / 2) n :=
      div_pos (by linarith) hmax
    linarith
  exact (div_le_div_iff₀ hden (by positivity)).mpr (by
    have hprod := (div_le_iff₀ hmax).mp hlog
    nlinarith)

theorem half_odd_log_recip_le_two_max (m n : ℕ) (hn : 0 < n) :
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      2 * max ((m : ℝ) + 1 / 2) n := by
  have hdist := half_odd_distance m n
  have hmax : 0 ≤ max ((m : ℝ) + 1 / 2) n := by positivity
  calc
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      max ((m : ℝ) + 1 / 2) n / |((m : ℝ) + 1 / 2) - n| :=
        half_odd_log_recip_bound m n hn
    _ ≤ 2 * max ((m : ℝ) + 1 / 2) n := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith

theorem half_odd_log_recip_le_four_x (m n : ℕ) (hn : 0 < n)
    (hnx : (n : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2)) :
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      4 * ((m : ℝ) + 1 / 2) := by
  have hx : (0 : ℝ) ≤ (m : ℝ) + 1 / 2 := by positivity
  calc
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      2 * max ((m : ℝ) + 1 / 2) n := half_odd_log_recip_le_two_max m n hn
    _ ≤ 4 * ((m : ℝ) + 1 / 2) := by
      have hmax := max_le (by linarith : (m : ℝ) + 1 / 2 ≤
        2 * ((m : ℝ) + 1 / 2)) hnx
      nlinarith

/- The finite harmonic-image argument follows the independently proved
   `Salt.MR.PerronZones.sum_inv_image_le` (Apache-2.0, Jason Hickey, Claude).
   The local version has only the full initial interval, enough for this proof. -/
private theorem sum_inv_image_le (F : Finset ℕ) (N : ℕ) (g : ℕ → ℕ)
    (hginj : ∀ a ∈ F, ∀ b ∈ F, g a = g b → a = b)
    (hg1 : ∀ n ∈ F, 1 ≤ g n) (hgN : ∀ n ∈ F, g n ≤ N) :
    ∑ n ∈ F, 1 / ((g n : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hsub : F.image g ⊆ Finset.Icc 1 N := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨hg1 n hn, hgN n hn⟩
  have himg : ∑ j ∈ F.image g, 1 / (j : ℝ) =
      ∑ n ∈ F, 1 / ((g n : ℕ) : ℝ) := Finset.sum_image hginj
  rw [← himg]
  calc
    ∑ j ∈ F.image g, 1 / (j : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

private theorem half_odd_distance_inverse_lower (m n : ℕ) (hn : n ≤ m) :
    1 / |((m : ℝ) + 1 / 2) - n| ≤ 2 / ((m + 1 - n : ℕ) : ℝ) := by
  have hdist : (0 : ℝ) < |((m : ℝ) + 1 / 2) - n| :=
    lt_of_lt_of_le (by norm_num) (half_odd_distance m n)
  have hg : 0 < m + 1 - n := by omega
  have hgr : (0 : ℝ) < (m + 1 - n : ℕ) := by exact_mod_cast hg
  have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - n := by
    rw [Nat.cast_sub (by omega : n ≤ m + 1)]
    push_cast
    ring
  have hnr : (n : ℝ) ≤ m := by exact_mod_cast hn
  rw [abs_of_nonneg (by linarith)] at hdist ⊢
  rw [hcast]
  apply (div_le_div_iff₀ hdist (by linarith : (0 : ℝ) < (m : ℝ) + 1 - n)).mpr
  nlinarith

private theorem half_odd_distance_inverse_upper (m n : ℕ) (hn : m + 1 ≤ n) :
    1 / |((m : ℝ) + 1 / 2) - n| ≤ 2 / ((n - m : ℕ) : ℝ) := by
  have hdist : (0 : ℝ) < |((m : ℝ) + 1 / 2) - n| :=
    lt_of_lt_of_le (by norm_num) (half_odd_distance m n)
  have hg : 0 < n - m := by omega
  have hgr : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast hg
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by
    rw [Nat.cast_sub (by omega : m ≤ n)]
  have hnr : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonpos (by push_cast at hnr; linarith)] at hdist ⊢
  rw [hcast]
  apply (div_le_div_iff₀ hdist (by linarith : (0 : ℝ) < (n : ℝ) - m)).mpr
  push_cast at hnr
  nlinarith

theorem half_odd_inverse_sum_le (F : Finset ℕ) (m N : ℕ)
    (hF : F ⊆ Finset.Icc 1 N) (hmN : m ≤ N) :
    ∑ n ∈ F, 1 / |((m : ℝ) + 1 / 2) - n| ≤
      4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun n : ℕ => n ≤ m)]
  let F₀ := F.filter (fun n : ℕ => n ≤ m)
  let F₁ := F.filter (fun n : ℕ => ¬n ≤ m)
  have hlow : ∑ n ∈ F₀, 1 / |((m : ℝ) + 1 / 2) - n| ≤
      2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    calc
      ∑ n ∈ F₀, 1 / |((m : ℝ) + 1 / 2) - n| ≤
          ∑ n ∈ F₀, 2 / ((m + 1 - n : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            exact half_odd_distance_inverse_lower m n (Finset.mem_filter.mp hn).2
      _ = 2 * ∑ n ∈ F₀, 1 / ((m + 1 - n : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_inv_image_le F₀ (N + 1) (fun n => m + 1 - n)
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          omega
        · intro n hn
          have hn' := (Finset.mem_filter.mp hn).2
          omega
        · intro n hn
          have hn' := (Finset.mem_filter.mp hn).2
          omega
  have hupp : ∑ n ∈ F₁, 1 / |((m : ℝ) + 1 / 2) - n| ≤
      2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    calc
      ∑ n ∈ F₁, 1 / |((m : ℝ) + 1 / 2) - n| ≤
          ∑ n ∈ F₁, 2 / ((n - m : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            exact half_odd_distance_inverse_upper m n
              (by have hn' := (Finset.mem_filter.mp hn).2; omega)
      _ = 2 * ∑ n ∈ F₁, 1 / ((n - m : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_inv_image_le F₁ (N + 1) (fun n => n - m)
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          omega
        · intro n hn
          have hn' := (Finset.mem_filter.mp hn).2
          omega
        · intro n hn
          have hn' := (Finset.mem_filter.mp hn).1
          have hN' := (Finset.mem_Icc.mp (hF hn')).2
          omega
  dsimp [F₀, F₁] at hlow hupp
  nlinarith

theorem half_odd_recip_log_sum_le (F : Finset ℕ) (m N : ℕ)
    (hF : F ⊆ Finset.Icc 1 N)
    (hmN : m ≤ N)
    (hN : (N : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2)) :
    ∑ n ∈ F, 1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      8 * ((m : ℝ) + 1 / 2) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  let x : ℝ := (m : ℝ) + 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hterm : ∀ n ∈ F,
      1 / |Real.log (x / n)| ≤ 2 * x / |x - n| := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (hF hn)
    have hnpos : 0 < n := hnI.1
    have hnR : (n : ℝ) ≤ 2 * x := (by exact_mod_cast hnI.2 :
      (n : ℝ) ≤ N).trans hN
    have hlog := half_odd_log_recip_bound m n hnpos
    have hmax : max x (n : ℝ) ≤ 2 * x := max_le (by linarith) hnR
    have hdist := half_odd_distance m n
    have hden : 0 < |x - n| := by dsimp [x]; linarith
    calc
      1 / |Real.log (x / n)| ≤ max x (n : ℝ) / |x - n| := hlog
      _ ≤ 2 * x / |x - n| :=
        div_le_div_of_nonneg_right hmax hden.le
  calc
    ∑ n ∈ F, 1 / |Real.log (x / n)| ≤
      ∑ n ∈ F, 2 * x / |x - n| := Finset.sum_le_sum hterm
    _ = 2 * x * ∑ n ∈ F, 1 / |x - n| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n hn => by ring)
    _ ≤ 2 * x * (4 * (1 + Real.log ((N + 1 : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact half_odd_inverse_sum_le F m N hF hmN
    _ = 8 * x * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by ring

theorem half_odd_weighted_recip_log_sum_le
    (F : Finset ℕ) (m N : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (hF : F ⊆ Finset.Icc 1 N) (hmN : m ≤ N)
    (hN : (N : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2))
    (hM : 0 ≤ M) (ha : ∀ n ∈ F, a n ≤ M) :
    ∑ n ∈ F, a n / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      M * (8 * ((m : ℝ) + 1 / 2) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ))) := by
  have hpt : ∀ n ∈ F, a n / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      M * (1 / |Real.log (((m : ℝ) + 1 / 2) / n)|) := by
    intro n hn
    simpa [one_div, div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_right (ha n hn)
        (inv_nonneg.mpr (abs_nonneg (Real.log (((m : ℝ) + 1 / 2) / n)))))
  calc
    ∑ n ∈ F, a n / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      ∑ n ∈ F, M * (1 / |Real.log (((m : ℝ) + 1 / 2) / n)|) :=
        Finset.sum_le_sum hpt
    _ = M * ∑ n ∈ F, 1 / |Real.log (((m : ℝ) + 1 / 2) / n)| := by
      rw [Finset.mul_sum]
    _ ≤ M * (8 * ((m : ℝ) + 1 / 2) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (half_odd_recip_log_sum_le F m N hF hmN hN) hM

theorem dk_weight_near_bound (k n : ℕ)
    (δ b x C : ℝ) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hx : 0 < x)
    (hnlo : x / 2 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ 2 * x)
    (hC : 0 ≤ C) (hdk : (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ) :
    (dk k n : ℝ) / (n : ℝ) ^ b ≤ C * (2 * x) ^ δ * (2 / x) ^ b := by
  have hn : (0 : ℝ) < n := by linarith
  have hlo : (0 : ℝ) < x / 2 := by positivity
  have hlowpow : (x / 2) ^ b ≤ (n : ℝ) ^ b :=
    Real.rpow_le_rpow hlo.le hnlo hb
  have hhighpow : (n : ℝ) ^ δ ≤ (2 * x) ^ δ :=
    Real.rpow_le_rpow hn.le hnhi hδ
  have hnum : (dk k n : ℝ) ≤ C * (2 * x) ^ δ :=
    hdk.trans (mul_le_mul_of_nonneg_left hhighpow hC)
  have hden : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn b
  have hxp : (0 : ℝ) < (x / 2) ^ b := Real.rpow_pos_of_pos hlo b
  calc
    (dk k n : ℝ) / (n : ℝ) ^ b ≤
        (C * (2 * x) ^ δ) / (n : ℝ) ^ b :=
      div_le_div_of_nonneg_right hnum hden.le
    _ ≤ (C * (2 * x) ^ δ) / (x / 2) ^ b :=
      div_le_div_of_nonneg_left (by positivity) hxp hlowpow
    _ = C * (2 * x) ^ δ * (2 / x) ^ b := by
      rw [div_eq_mul_inv, ← Real.inv_rpow hlo.le, inv_div]

theorem dk_near_recip_log_sum_le (k m N : ℕ) (F : Finset ℕ)
    (δ b C : ℝ) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hF : F ⊆ Finset.Icc 1 N) (hmN : m ≤ N)
    (hN : (N : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2))
    (hnear : ∀ n ∈ F, ((m : ℝ) + 1 / 2) / 2 ≤ (n : ℝ))
    (hdk : ∀ n ∈ F, (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ) :
    ∑ n ∈ F,
        ((dk k n : ℝ) / (n : ℝ) ^ b) /
          |Real.log (((m : ℝ) + 1 / 2) / n)| ≤
      (C * (2 * ((m : ℝ) + 1 / 2)) ^ δ *
        (2 / ((m : ℝ) + 1 / 2)) ^ b) *
        (8 * ((m : ℝ) + 1 / 2) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ))) := by
  let x : ℝ := (m : ℝ) + 1 / 2
  let M : ℝ := C * (2 * x) ^ δ * (2 / x) ^ b
  have hx : 0 < x := by dsimp [x]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply half_odd_weighted_recip_log_sum_le F m N
    (fun n => (dk k n : ℝ) / (n : ℝ) ^ b) M hF hmN hN hM
  intro n hn
  have hnN := (Finset.mem_Icc.mp (hF hn)).2
  have hnhi : (n : ℝ) ≤ 2 * x := (by exact_mod_cast hnN :
    (n : ℝ) ≤ N).trans hN
  exact dk_weight_near_bound k n δ b x C hδ hb hx
    (hnear n hn) hnhi hC (hdk n hn)

theorem abs_log_ratio_ge_log_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfar : 2 * y ≤ x ∨ 2 * x ≤ y) :
    Real.log 2 ≤ |Real.log (x / y)| := by
  rcases hfar with hleft | hright
  · have hratio : (2 : ℝ) ≤ x / y := (le_div_iff₀ hy).mpr (by linarith)
    have hlog : Real.log 2 ≤ Real.log (x / y) :=
      Real.log_le_log (by norm_num) hratio
    rw [abs_of_nonneg (le_trans (Real.log_nonneg (by norm_num)) hlog)]
    exact hlog
  · have hratio : x / y ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hy).mpr
      nlinarith
    have hlog : Real.log (x / y) ≤ Real.log (1 / 2 : ℝ) :=
      Real.log_le_log (div_pos hx hy) hratio
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hhalf] at hlog
    rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
    linarith

private theorem vertical_s_ne_zero (b t : ℝ) (hb : 0 < b) :
    (b : ℂ) + t * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, zero_mul, Complex.zero_re] at hre
  linarith

private theorem vertical_s_norm_lower (b t : ℝ) (hb : 0 < b) :
    b ≤ ‖(b : ℂ) + t * Complex.I‖ := by
  have h := Complex.abs_re_le_norm ((b : ℂ) + t * Complex.I)
  have hre : ((b : ℂ) + t * Complex.I).re = b := by simp
  rw [hre, abs_of_pos hb] at h
  exact h

private theorem vertical_kernel_norm_bound (x b t : ℝ) (hx : 0 < x) (hb : 0 < b) :
    ‖(x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
      ((b : ℂ) + t * Complex.I) * Complex.I‖ ≤ x ^ b / b := by
  have hs := vertical_s_norm_lower b t hb
  have hnum : ‖(x : ℂ) ^ ((b : ℂ) + t * Complex.I)‖ = x ^ b := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  rw [norm_mul, norm_div, Complex.norm_I, mul_one, hnum]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hb hs

private theorem vertical_kernel_continuous (x b : ℝ) (hx : 0 < x) (hb : 0 < b) :
    Continuous (fun t : ℝ =>
      (x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
        ((b : ℂ) + t * Complex.I) * Complex.I) := by
  have hs : Continuous (fun t : ℝ => (b : ℂ) + t * Complex.I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ => (x : ℂ) ^ ((b : ℂ) + t * Complex.I)) :=
    hs.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hnum.div hs (fun t => vertical_s_ne_zero b t hb)).mul continuous_const

private theorem lseries_term_vertical_continuous (f : ℕ → ℂ) (b : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ =>
      LSeries.term f ((b : ℂ) + t * Complex.I) n) := by
  by_cases hn : n = 0
  · subst n
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · have hs : Continuous (fun t : ℝ => (b : ℂ) + t * Complex.I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hcpow : Continuous (fun t : ℝ =>
        (n : ℂ) ^ ((b : ℂ) + t * Complex.I)) :=
      hs.const_cpow (Or.inl hnC)
    simpa only [LSeries.term_of_ne_zero hn] using
      (continuous_const.div hcpow (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)))

theorem dk_weight_summable (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) :
    Summable (fun n : ℕ => (dk k n : ℝ) / (n : ℝ) ^ b) := by
  have hsum := (dk_lseries_summable k hk (s := (b : ℂ)) (by simpa using hb)).norm
  convert hsum using 1
  funext n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp only [↓reduceIte, Nat.cast_zero]
    simp [Real.zero_rpow (by linarith : b ≠ 0)]
  · simp only [hn, ↓reduceIte, Complex.ofReal_re]
    norm_cast

private theorem vertical_lseries_hasSum (f : ℕ → ℂ) (b t : ℝ)
    (hfs : LSeriesSummable f (b : ℂ)) :
    HasSum (fun n : ℕ => LSeries.term f ((b : ℂ) + t * Complex.I) n)
      (LSeries f ((b : ℂ) + t * Complex.I)) := by
  have hs : ((b : ℂ) + t * Complex.I).re = b := by simp
  have ht : LSeriesSummable f ((b : ℂ) + t * Complex.I) :=
    (LSeriesSummable_iff_of_re_eq_re (s := (b : ℂ))
      (s' := ((b : ℂ) + t * Complex.I)) (by simp)).mp hfs
  exact ht.hasSum

private theorem dk_lseries_vertical_term_norm (k n : ℕ) (b t : ℝ) (hb : 0 < b) :
    ‖LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
      ((b : ℂ) + t * Complex.I) n‖ = (dk k n : ℝ) / (n : ℝ) ^ b := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow hb.ne']
  · simp only [hn, ↓reduceIte]
    have hre : ((b : ℂ) + t * Complex.I).re = b := by simp
    rw [hre]
    norm_cast

theorem dk_vertical_integral_hasSum (k : ℕ) (hk : 1 ≤ k)
    (x b T : ℝ) (hx : 0 < x) (hb : 1 < b) :
    HasSum (fun n : ℕ => ∫ t in (-T)..T,
      LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
          ((b : ℂ) + t * Complex.I) n *
        ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I) * Complex.I))
      (∫ t in (-T)..T,
        LSeries (fun n => ((dk k n : ℕ) : ℂ))
            ((b : ℂ) + t * Complex.I) *
          ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
            ((b : ℂ) + t * Complex.I) * Complex.I)) := by
  let f : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
        ((b : ℂ) + t * Complex.I) n *
      ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
        ((b : ℂ) + t * Complex.I) * Complex.I)
  let B : ℕ → ℝ → ℝ := fun n _ =>
    ((dk k n : ℝ) / (n : ℝ) ^ b) * (x ^ b / b)
  have hb0 : 0 < b := by linarith
  have hweight := dk_weight_summable k hk b hb
  have hL := dk_lseries_summable k hk (s := (b : ℂ)) (by simpa using hb)
  have hmeas : ∀ n, AEStronglyMeasurable (f n)
      (volume.restrict (Ι (-T) T)) := by
    intro n
    have hc := (lseries_term_vertical_continuous
      (fun n => ((dk k n : ℕ) : ℂ)) b n).mul
        (vertical_kernel_continuous x b hx hb0)
    exact hc.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ι (-T) T → ‖f n t‖ ≤ B n t := by
    intro n
    filter_upwards with t ht
    dsimp [f, B]
    rw [norm_mul, dk_lseries_vertical_term_norm k n b t hb0]
    exact mul_le_mul_of_nonneg_left
      (vertical_kernel_norm_bound x b t hx hb0)
      (by positivity : (0 : ℝ) ≤ (dk k n : ℝ) / (n : ℝ) ^ b)
  have hbsum : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (-T) T →
      Summable (fun n => B n t) := by
    filter_upwards with t ht
    exact hweight.mul_right _
  have hbint : IntervalIntegrable (fun t : ℝ => ∑' n, B n t)
      volume (-T) T := by
    change IntervalIntegrable (fun _ : ℝ =>
      ∑' n : ℕ, ((dk k n : ℝ) / (n : ℝ) ^ b) * (x ^ b / b)) volume (-T) T
    exact intervalIntegrable_const
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (-T) T →
      HasSum (fun n => f n t)
        (LSeries (fun n => ((dk k n : ℕ) : ℂ))
          ((b : ℂ) + t * Complex.I) *
          ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
            ((b : ℂ) + t * Complex.I) * Complex.I)) := by
    filter_upwards with t ht
    exact (vertical_lseries_hasSum
      (fun n => ((dk k n : ℕ) : ℂ)) b t hL).mul_right _
  exact intervalIntegral.hasSum_integral_of_dominated_convergence B
    hmeas hbound hbsum hbint hlim

private theorem cpow_div_nat (x : ℝ) (n : ℕ) (hx : 0 < x) (hn : 0 < n)
    (s : ℂ) :
    ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (x / n) * (n : ℝ) = x := div_mul_cancel₀ x hnR.ne'
  have hpow := Complex.mul_cpow_ofReal_nonneg
    (show 0 ≤ x / n by positivity) hnR.le s
  rw [← Complex.ofReal_mul, hmul] at hpow
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnCp : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
  apply (eq_div_iff hnCp).mpr
  exact hpow.symm

noncomputable def rawPerronKernel (y b T : ℝ) : ℂ :=
  ∫ t in (-T)..T, (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
    ((b : ℂ) + t * Complex.I) * Complex.I

theorem dk_vertical_term_integral_eq (k n : ℕ) (x b T : ℝ) (hx : 0 < x)
    (hn : 0 < n) :
    (∫ t in (-T)..T,
      LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
          ((b : ℂ) + t * Complex.I) n *
        ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I) * Complex.I)) =
      (dk k n : ℂ) * rawPerronKernel (x / n) b T := by
  calc
    _ = ∫ t in (-T)..T, (dk k n : ℂ) *
        (((x / n : ℝ) : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp
      rw [LSeries.term_of_ne_zero hn.ne', cpow_div_nat x n hx hn]
      ring
    _ = _ := by
      unfold rawPerronKernel
      exact intervalIntegral.integral_const_mul (dk k n : ℂ)
        (fun t : ℝ => ((x / n : ℝ) : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I) * Complex.I)

theorem dk_raw_perron_hasSum (k : ℕ) (hk : 1 ≤ k) (x b T : ℝ)
    (hx : 0 < x) (hb : 1 < b) :
    HasSum (fun n : ℕ => if n = 0 then 0 else
      (dk k n : ℂ) * rawPerronKernel (x / n) b T)
      (∫ t in (-T)..T,
        riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
          ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
            ((b : ℂ) + t * Complex.I) * Complex.I)) := by
  have h := dk_vertical_integral_hasSum k hk x b T hx hb
  have hfun : (fun n : ℕ => ∫ t in (-T)..T,
      LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
          ((b : ℂ) + t * Complex.I) n *
        ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I) * Complex.I)) =
      (fun n : ℕ => if n = 0 then 0 else
        (dk k n : ℂ) * rawPerronKernel (x / n) b T) := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [if_neg hn]
      exact dk_vertical_term_integral_eq k n x b T hx (Nat.pos_of_ne_zero hn)
  rw [hfun] at h
  convert h using 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp
  rw [← dk_lseries k hk (by simpa using hb)]

noncomputable def normalizedPerronKernel (y b T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
    (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
      ((b : ℂ) + t * Complex.I)

theorem rawPerronKernel_normalize (y b T : ℝ) :
    (1 / (2 * Real.pi * Complex.I) : ℂ) * rawPerronKernel y b T =
      normalizedPerronKernel y b T := by
  unfold rawPerronKernel normalizedPerronKernel
  have hint : (∫ t in (-T)..T,
      (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
        ((b : ℂ) + t * Complex.I) * Complex.I) =
      (∫ t in (-T)..T,
        (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
          ((b : ℂ) + t * Complex.I)) * Complex.I := by
    exact intervalIntegral.integral_mul_const Complex.I
      (fun t : ℝ => (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
        ((b : ℂ) + t * Complex.I))
  rw [hint]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hfactor : (1 / (2 * Real.pi * Complex.I) : ℂ) * Complex.I =
      1 / (2 * Real.pi) := by
    field_simp
  calc
    (1 / (2 * Real.pi * Complex.I) : ℂ) *
        ((∫ t in (-T)..T,
          (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
            ((b : ℂ) + t * Complex.I)) * Complex.I) =
      ((1 / (2 * Real.pi * Complex.I) : ℂ) * Complex.I) *
        (∫ t in (-T)..T,
          (y : ℂ) ^ ((b : ℂ) + t * Complex.I) /
            ((b : ℂ) + t * Complex.I)) := by ring
    _ = _ := by rw [hfactor]

theorem dk_normalized_perron_hasSum (k : ℕ) (hk : 1 ≤ k) (x b T : ℝ)
    (hx : 0 < x) (hb : 1 < b) :
    HasSum (fun n : ℕ => if n = 0 then 0 else
      (dk k n : ℂ) * normalizedPerronKernel (x / n) b T)
      ((1 / (2 * Real.pi * Complex.I) : ℂ) *
        ∫ t in (-T)..T,
          riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
            ((x : ℂ) ^ ((b : ℂ) + t * Complex.I) /
              ((b : ℂ) + t * Complex.I) * Complex.I)) := by
  have h := (dk_raw_perron_hasSum k hk x b T hx hb).mul_left
    (1 / (2 * Real.pi * Complex.I) : ℂ)
  convert h using 1
  funext n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn, if_neg hn]
    rw [← rawPerronKernel_normalize (x / n) b T]
    ring

end NT0377PerronBridge

namespace NT0377PerronBridge

theorem normalized_perron_error {y b T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1)
    (hb : 0 < b) (hT : 0 < T) :
    ‖normalizedPerronKernel y b T - (if 1 < y then (1 : ℂ) else 0)‖
      ≤ y ^ b / |Real.log y| / T / Real.pi := by
  have h := PerronKernel.perron_bound hy hy1 hb hT
  change ‖normalizedPerronKernel y b T - _‖ ≤ _
  rw [Real.rpow_def_of_pos hy]
  exact h

theorem dk_perron_term_error (k n : ℕ) (x b T : ℝ)
    (hx : 0 < x) (hn : 0 < n) (hxn : x ≠ n)
    (hb : 0 < b) (hT : 0 < T) :
    ‖(dk k n : ℂ) * (normalizedPerronKernel (x / n) b T -
      (if 1 < x / n then (1 : ℂ) else 0))‖ ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) /
        |Real.log (x / n)| * (x ^ b / T / Real.pi) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < x / (n : ℝ) := div_pos hx hnR
  have hy1 : x / (n : ℝ) ≠ 1 := by
    intro h
    exact hxn ((div_eq_one_iff_eq hnR.ne').mp h)
  have h := normalized_perron_error hy hy1 hb hT
  rw [norm_mul, Complex.norm_natCast]
  calc
    (dk k n : ℝ) * ‖normalizedPerronKernel (x / n) b T -
        (if 1 < x / n then (1 : ℂ) else 0)‖ ≤
      (dk k n : ℝ) * ((x / n) ^ b / |Real.log (x / n)| / T / Real.pi) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by
      rw [Real.div_rpow hx.le hnR.le]
      ring

theorem half_odd_ne_nat (m n : ℕ) :
    (m : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro h
  have hdoubR : (2 : ℝ) * m + 1 = 2 * n := by rw [← h]; ring
  have hdoub : (2 * m + 1 : ℕ) = 2 * n := by exact_mod_cast hdoubR
  omega

theorem half_odd_perron_term_error (k m n : ℕ) (b T : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hT : 0 < T) :
    ‖(dk k n : ℂ) *
      (normalizedPerronKernel (((m : ℝ) + 1 / 2) / n) b T -
        (if n ≤ m then (1 : ℂ) else 0))‖ ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) /
        |Real.log (((m : ℝ) + 1 / 2) / n)| *
          (((m : ℝ) + 1 / 2) ^ b / T / Real.pi) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiff : (1 < ((m : ℝ) + 1 / 2) / n) ↔ n ≤ m := by
    rw [lt_div_iff₀ hnR]
    constructor
    · intro h
      have : (n : ℝ) < (m : ℝ) + 1 / 2 := by simpa using h
      have hlt : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
      omega
    · intro h
      have : (n : ℝ) ≤ m := by exact_mod_cast h
      linarith
  simpa only [hiff] using dk_perron_term_error k n
    ((m : ℝ) + 1 / 2) b T (by positivity) hn (half_odd_ne_nat m n)
      hb hT

theorem far_recip_log_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hfar : 2 * y ≤ x ∨ 2 * x ≤ y) :
    1 / |Real.log (x / y)| ≤ 1 / Real.log 2 := by
  have hl := abs_log_ratio_ge_log_two hx hy hfar
  exact one_div_le_one_div_of_le (Real.log_pos (by norm_num)) hl

theorem half_odd_far_recip_log_le (m n : ℕ) (hn : 0 < n)
    (hfar : 2 * (n : ℝ) ≤ (m : ℝ) + 1 / 2 ∨
      2 * ((m : ℝ) + 1 / 2) ≤ n) :
    1 / |Real.log (((m : ℝ) + 1 / 2) / n)| ≤ 1 / Real.log 2 := by
  exact far_recip_log_le _ _ (by positivity) (by exact_mod_cast hn) hfar

theorem half_odd_perron_error_summable (k m : ℕ) (hk : 1 ≤ k)
    (b T : ℝ) (hb : 1 < b) (hT : 0 < T) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (dk k n : ℂ) *
        (normalizedPerronKernel (((m : ℝ) + 1 / 2) / n) b T -
          (if n ≤ m then (1 : ℂ) else 0))) := by
  let x : ℝ := (m : ℝ) + 1 / 2
  let A : ℝ := (x ^ b / T / Real.pi) / Real.log 2
  have hA : 0 ≤ A := by
    dsimp [A, x]
    positivity
  have hmajor : Summable (fun n : ℕ =>
      ((dk k n : ℝ) / (n : ℝ) ^ b) * A) :=
    (dk_weight_summable k hk b hb).mul_right A
  apply Summable.of_norm_bounded_eventually_nat hmajor
  filter_upwards [Filter.eventually_ge_atTop (2 * m + 1)] with n hn
  have hn0 : 0 < n := by omega
  rw [if_neg hn0.ne']
  have hfar : 2 * x ≤ (n : ℝ) := by
    dsimp [x]
    have h : (2 * m + 1 : ℕ) ≤ n := hn
    have hR : (2 : ℝ) * m + 1 ≤ n := by exact_mod_cast h
    linarith
  have hrecip := half_odd_far_recip_log_le m n hn0 (Or.inr hfar)
  have hterm := half_odd_perron_term_error k m n b T hn0 (by linarith) hT
  calc
    ‖(dk k n : ℂ) *
      (normalizedPerronKernel (x / n) b T -
        (if n ≤ m then (1 : ℂ) else 0))‖ ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) /
        |Real.log (x / n)| * (x ^ b / T / Real.pi) := hterm
    _ ≤ ((dk k n : ℝ) / (n : ℝ) ^ b) * A := by
      dsimp [A]
      have hw : 0 ≤ (dk k n : ℝ) / (n : ℝ) ^ b := by positivity
      have hf : 0 ≤ x ^ b / T / Real.pi := by dsimp [x]; positivity
      have hmul := mul_le_mul_of_nonneg_left hrecip (mul_nonneg hw hf)
      dsimp [x] at hmul ⊢
      calc
        _ = ((dk k n : ℝ) / (n : ℝ) ^ b *
            (((m : ℝ) + 1 / 2) ^ b / T / Real.pi)) *
              (1 / |Real.log (((m : ℝ) + 1 / 2) / n)|) := by ring
        _ ≤ ((dk k n : ℝ) / (n : ℝ) ^ b *
            (((m : ℝ) + 1 / 2) ^ b / T / Real.pi)) *
              (1 / Real.log 2) := hmul
        _ = _ := by ring

theorem half_odd_indicator_hasSum (k m : ℕ) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (dk k n : ℂ) * (if n ≤ m then (1 : ℂ) else 0))
      (∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ)) := by
  have h : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (dk k n : ℂ) * (if n ≤ m then (1 : ℂ) else 0))
      (∑ n ∈ Finset.Icc 1 m, if n = 0 then (0 : ℂ) else
        (dk k n : ℂ) * (if n ≤ m then (1 : ℂ) else 0)) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 m)
    (f := fun n : ℕ => if n = 0 then (0 : ℂ) else
      (dk k n : ℂ) * (if n ≤ m then (1 : ℂ) else 0)) (by
      intro n hn
      have hn' : n = 0 ∨ m < n := by
        have hnot : ¬(1 ≤ n ∧ n ≤ m) := by simpa using hn
        omega
      rcases hn' with rfl | hgt
      · simp
      · simp [not_le.mpr hgt])
  convert h using 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have h := (Finset.mem_Icc.mp hn).1
    omega
  have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
  simp [hn0, hnm]

theorem half_odd_perron_error_hasSum (k m : ℕ) (hk : 1 ≤ k)
    (b T : ℝ) (hb : 1 < b) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (dk k n : ℂ) *
        (normalizedPerronKernel (((m : ℝ) + 1 / 2) / n) b T -
          (if n ≤ m then (1 : ℂ) else 0)))
      (((1 / (2 * Real.pi * Complex.I) : ℂ) *
        ∫ t in (-T)..T,
          riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
            ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
              ((b : ℂ) + t * Complex.I) /
              ((b : ℂ) + t * Complex.I) * Complex.I)) -
        (∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ))) := by
  have h1 := dk_normalized_perron_hasSum k hk
    ((m : ℝ) + 1 / 2) b T (by positivity) hb
  have h2 := half_odd_indicator_hasSum k m
  convert h1.sub h2 using 1
  funext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [if_neg hn]
    ring

private noncomputable def nearIndices (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * m + 1)).filter
    (fun n => ((m : ℝ) + 1 / 2) / 2 ≤ (n : ℝ))

private theorem nearIndices_subset (m : ℕ) :
    nearIndices m ⊆ Finset.Icc 1 (2 * m + 1) := by
  intro n hn
  exact (Finset.mem_filter.mp hn).1

private theorem nearIndices_lower (m n : ℕ) (hn : n ∈ nearIndices m) :
    ((m : ℝ) + 1 / 2) / 2 ≤ (n : ℝ) :=
  (Finset.mem_filter.mp hn).2

private theorem not_nearIndices_far (m n : ℕ) (hn : 0 < n)
    (hnot : n ∉ nearIndices m) :
    2 * (n : ℝ) ≤ (m : ℝ) + 1 / 2 ∨
      2 * ((m : ℝ) + 1 / 2) ≤ n := by
  by_cases hupper : n ≤ 2 * m + 1
  · have hnotlower : ¬(((m : ℝ) + 1 / 2) / 2 ≤ (n : ℝ)) := by
      intro hlower
      apply hnot
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn, hupper⟩, hlower⟩
    left
    linarith
  · right
    have hlt : 2 * m + 1 < n := by omega
    have hltR : (2 : ℝ) * m + 1 < n := by exact_mod_cast hlt
    linarith

private noncomputable def logWeight (k m : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ((dk k n : ℝ) / (n : ℝ) ^ b) /
      |Real.log (((m : ℝ) + 1 / 2) / n)|

private theorem logWeight_nonneg (k m n : ℕ) (b : ℝ) :
    0 ≤ logWeight k m b n := by
  unfold logWeight
  split_ifs
  · rfl
  · positivity

private theorem logWeight_far_le (k m n : ℕ) (b : ℝ) (hn : 0 < n)
    (hnot : n ∉ nearIndices m) :
    logWeight k m b n ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 := by
  have hrecip := half_odd_far_recip_log_le m n hn
    (not_nearIndices_far m n hn hnot)
  unfold logWeight
  rw [if_neg hn.ne']
  have hw : 0 ≤ (dk k n : ℝ) / (n : ℝ) ^ b := by positivity
  have h := mul_le_mul_of_nonneg_left hrecip hw
  simpa [div_eq_mul_inv, mul_assoc] using h

private theorem logWeight_summable (k m : ℕ) (hk : 1 ≤ k)
    (b : ℝ) (hb : 1 < b) :
    Summable (logWeight k m b) := by
  have hmajor : Summable (fun n : ℕ =>
      ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2) :=
    (dk_weight_summable k hk b hb).div_const (Real.log 2)
  apply Summable.of_norm_bounded_eventually_nat hmajor
  filter_upwards [Filter.eventually_ge_atTop (2 * m + 2)] with n hn
  have hn0 : 0 < n := by omega
  have hnot : n ∉ nearIndices m := by
    intro hmem
    have hupper := (Finset.mem_Icc.mp (nearIndices_subset m hmem)).2
    omega
  rw [Real.norm_eq_abs, abs_of_nonneg (logWeight_nonneg k m n b)]
  exact logWeight_far_le k m n b hn0 hnot

private theorem logWeight_pointwise_le (k m n : ℕ) (b : ℝ) :
    logWeight k m b n ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 +
        (if n ∈ nearIndices m then logWeight k m b n else 0) := by
  by_cases hn0 : n = 0
  · subst n
    have hnot : 0 ∉ nearIndices m := by
      intro h
      have hpos := (Finset.mem_Icc.mp (nearIndices_subset m h)).1
      omega
    simp [logWeight, hnot]
    positivity
  · by_cases hnear : n ∈ nearIndices m
    · rw [if_pos hnear]
      have hw : 0 ≤ ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 := by
        positivity
      linarith
    · rw [if_neg hnear, add_zero]
      exact logWeight_far_le k m n b (Nat.pos_of_ne_zero hn0) hnear

private theorem logWeight_tsum_le (k m : ℕ) (hk : 1 ≤ k)
    (b : ℝ) (hb : 1 < b) :
    (∑' n : ℕ, logWeight k m b n) ≤
      (∑' n : ℕ, (dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 +
        ∑ n ∈ nearIndices m, logWeight k m b n := by
  let g : ℕ → ℝ := fun n =>
    if n ∈ nearIndices m then logWeight k m b n else 0
  have hfinite : HasSum g (∑ n ∈ nearIndices m, logWeight k m b n) := by
    have h : HasSum g (∑ n ∈ nearIndices m, g n) :=
      hasSum_sum_of_ne_finset_zero (s := nearIndices m)
      (f := g) (by
        intro n hn
        simp [g, hn])
    convert h using 1
    apply Finset.sum_congr rfl
    intro n hn
    simp [g, hn]
  have hmajor : Summable (fun n : ℕ =>
      ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2) :=
    (dk_weight_summable k hk b hb).div_const (Real.log 2)
  have hpoint : ∀ n : ℕ, logWeight k m b n ≤
      ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 + g n :=
    fun n => logWeight_pointwise_le k m n b
  have h := (logWeight_summable k m hk b hb).tsum_le_tsum hpoint
    (hmajor.add hfinite.summable)
  calc
    _ ≤ ∑' n : ℕ, (((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 + g n) := h
    _ = (∑' n : ℕ, ((dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2) +
        (∑' n : ℕ, g n) := (hmajor.tsum_add hfinite.summable)
    _ = _ := by rw [tsum_div_const, hfinite.tsum_eq]

private theorem near_logWeight_le (k m : ℕ) (b δ C : ℝ)
    (hδ : 0 < δ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hdk : ∀ n : ℕ, n ≠ 0 → (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ) :
    ∑ n ∈ nearIndices m, logWeight k m b n ≤
      (C * (2 * ((m : ℝ) + 1 / 2)) ^ δ *
        (2 / ((m : ℝ) + 1 / 2)) ^ b) *
        (8 * ((m : ℝ) + 1 / 2) *
          (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)))) := by
  have hsum := dk_near_recip_log_sum_le k m (2 * m + 1)
    (nearIndices m) δ b C hδ.le hb hC (nearIndices_subset m)
    (by omega) (by push_cast; ring_nf; exact le_rfl)
    (nearIndices_lower m) (by
      intro n hn
      have hn0 : n ≠ 0 := by
        have hp := (Finset.mem_Icc.mp (nearIndices_subset m hn)).1
        omega
      exact hdk n hn0)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have hp := (Finset.mem_Icc.mp (nearIndices_subset m hn)).1
    omega
  simp [logWeight, hn0]

theorem half_odd_integral_error_le (k m : ℕ) (hk : 1 ≤ k)
    (b T : ℝ) (hb : 1 < b) (hT : 0 < T) :
    ‖((1 / (2 * Real.pi * Complex.I) : ℂ) *
        ∫ t in (-T)..T,
          riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
            ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
              ((b : ℂ) + t * Complex.I) /
              ((b : ℂ) + t * Complex.I) * Complex.I)) -
        (∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ))‖ ≤
      (((m : ℝ) + 1 / 2) ^ b / T / Real.pi) *
        (∑' n : ℕ, logWeight k m b n) := by
  let A : ℝ := (((m : ℝ) + 1 / 2) ^ b / T / Real.pi)
  have hsum := half_odd_perron_error_hasSum k m hk b T hb
  have hmajor : HasSum (fun n : ℕ => logWeight k m b n * A)
      ((∑' n : ℕ, logWeight k m b n) * A) :=
    (logWeight_summable k m hk b hb).hasSum.mul_right A
  have hterm : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ) else
          (dk k n : ℂ) *
            (normalizedPerronKernel (((m : ℝ) + 1 / 2) / n) b T -
              (if n ≤ m then (1 : ℂ) else 0))‖ ≤
        logWeight k m b n * A := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [logWeight]
    · rw [if_neg hn]
      have h := half_odd_perron_term_error k m n b T
        (Nat.pos_of_ne_zero hn) (by linarith) hT
      simpa only [logWeight, if_neg hn, A] using h
  have h := hsum.norm_le_of_bounded hmajor hterm
  convert h using 1; ring

theorem half_odd_integral_error_explicit (k m : ℕ) (hk : 1 ≤ k)
    (b T δ C : ℝ) (hb : 1 < b) (hT : 0 < T) (hδ : 0 < δ)
    (hC : 0 ≤ C)
    (hdk : ∀ n : ℕ, n ≠ 0 → (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ) :
    ‖((1 / (2 * Real.pi * Complex.I) : ℂ) *
        ∫ t in (-T)..T,
          riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
            ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
              ((b : ℂ) + t * Complex.I) /
              ((b : ℂ) + t * Complex.I) * Complex.I)) -
        (∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ))‖ ≤
      (((m : ℝ) + 1 / 2) ^ b / T / Real.pi) *
        ((∑' n : ℕ, (dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2 +
          (C * (2 * ((m : ℝ) + 1 / 2)) ^ δ *
            (2 / ((m : ℝ) + 1 / 2)) ^ b) *
            (8 * ((m : ℝ) + 1 / 2) *
              (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ))))) := by
  have h1 := half_odd_integral_error_le k m hk b T hb hT
  have h2 := logWeight_tsum_le k m hk b hb
  have h3 := near_logWeight_le k m b δ C hδ (by linarith) hC hdk
  have hfac : 0 ≤ (((m : ℝ) + 1 / 2) ^ b / T / Real.pi) := by
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans
    (add_le_add_right h3 _)) hfac)

private theorem near_power_identity (x b δ C L : ℝ) (hx : 0 < x) :
    (x ^ b) * ((C * (2 * x) ^ δ * (2 / x) ^ b) * (8 * x * L)) =
      (8 * C * 2 ^ (δ + b)) * (x ^ (1 + δ) * L) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
  have hxp : x ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add hx]
  simp only [Real.rpow_one]
  field_simp

private theorem half_odd_log_bound (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ : 0 < δ) :
    1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)) ≤
      (1 + Real.log 3 + 1 / δ) * (((m : ℝ) + 1 / 2) ^ δ) := by
  let x : ℝ := (m : ℝ) + 1 / 2
  have hx : 1 ≤ x := by
    dsimp [x]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hNpos : (0 : ℝ) < (2 * m + 1 + 1 : ℕ) := by positivity
  have hNx : ((2 * m + 1 + 1 : ℕ) : ℝ) ≤ 3 * x := by
    dsimp [x]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  have hlog : Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)) ≤
      Real.log 3 + Real.log x := by
    calc
      _ ≤ Real.log (3 * x) := Real.log_le_log hNpos hNx
      _ = _ := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith)
  have hlogx : Real.log x ≤ x ^ δ / δ :=
    Real.log_le_rpow_div (by linarith) hδ
  have hxpow : 1 ≤ x ^ δ := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx hδ.le
    simpa using h
  have hc : 0 ≤ 1 + Real.log 3 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith
  have hcon := mul_le_mul_of_nonneg_left hxpow hc
  dsimp [x] at *
  calc
    1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)) ≤
        (1 + Real.log 3) + ((m : ℝ) + 1 / 2) ^ δ / δ := by
      linarith
    _ ≤ (1 + Real.log 3) * (((m : ℝ) + 1 / 2) ^ δ) +
        ((m : ℝ) + 1 / 2) ^ δ / δ := by linarith
    _ = _ := by ring

private theorem near_scaled_bound (m : ℕ) (hm : 1 ≤ m)
    (b T δ C : ℝ) (hT : 0 < T) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ((((m : ℝ) + 1 / 2) ^ b / T / Real.pi) *
      ((C * (2 * ((m : ℝ) + 1 / 2)) ^ δ *
        (2 / ((m : ℝ) + 1 / 2)) ^ b) *
        (8 * ((m : ℝ) + 1 / 2) *
          (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)))))) ≤
      (8 * C * 2 ^ (δ + b) * (1 + Real.log 3 + 1 / δ) /
        Real.pi) *
        (((m : ℝ) + 1 / 2) ^ (1 + 2 * δ) / T) := by
  let x : ℝ := (m : ℝ) + 1 / 2
  let L : ℝ := 1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ))
  let K : ℝ := 1 + Real.log 3 + 1 / δ
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 ≤ 8 * C * 2 ^ (δ + b) / Real.pi / T := by positivity
  have hlog := half_odd_log_bound m hm δ hδ
  have hpow : x ^ (1 + δ) * x ^ δ = x ^ (1 + 2 * δ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hident := near_power_identity x b δ C L hx
  dsimp [x, L, K] at *
  calc
    _ = (((m : ℝ) + 1 / 2) ^ b *
        ((C * (2 * ((m : ℝ) + 1 / 2)) ^ δ *
          (2 / ((m : ℝ) + 1 / 2)) ^ b) *
          (8 * ((m : ℝ) + 1 / 2) *
            (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)))))) / T /
            Real.pi := by ring
    _ = (8 * C * 2 ^ (δ + b) / Real.pi / T) *
        (((m : ℝ) + 1 / 2) ^ (1 + δ) *
          (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ)))) := by
      rw [hident]
      ring
    _ ≤ (8 * C * 2 ^ (δ + b) / Real.pi / T) *
        (((m : ℝ) + 1 / 2) ^ (1 + δ) *
          ((1 + Real.log 3 + 1 / δ) * (((m : ℝ) + 1 / 2) ^ δ))) := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply mul_le_mul_of_nonneg_left hlog
      positivity
    _ = _ := by
      calc
        _ = (8 * C * 2 ^ (δ + b) / Real.pi / T) *
          ((1 + Real.log 3 + 1 / δ) *
            (((m : ℝ) + 1 / 2) ^ (1 + δ) *
              ((m : ℝ) + 1 / 2) ^ δ)) := by ring
        _ = _ := by rw [hpow]; ring

private theorem far_scaled_bound (x b ε T W : ℝ) (hx : 1 ≤ x)
    (hbε : b ≤ 1 + ε) (hT : 0 < T) (hW : 0 ≤ W) :
    (x ^ b / T / Real.pi) * W ≤
      (W / Real.pi) * (x ^ (1 + ε) / T) := by
  have hp := Real.rpow_le_rpow_of_exponent_le hx hbε
  have hcoeff : 0 ≤ W / T / Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hcoeff
  calc
    (x ^ b / T / Real.pi) * W = (W / T / Real.pi) * x ^ b := by ring
    _ ≤ (W / T / Real.pi) * x ^ (1 + ε) := hmul
    _ = _ := by ring

theorem half_odd_integral_error_big (k : ℕ) (hk : 1 ≤ k)
    (b : ℝ) (hb : 1 < b) (ε : ℝ) (hε : 0 < ε)
    (hbε : b ≤ 1 + ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (T : ℝ), 2 ≤ T →
      ‖((1 / (2 * Real.pi * Complex.I) : ℂ) *
          ∫ t in (-T)..T,
            riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
              ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
                ((b : ℂ) + t * Complex.I) /
                ((b : ℂ) + t * Complex.I) * Complex.I)) -
          (∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ))‖ ≤
        C * ((((m : ℝ) + 1 / 2) ^ (1 + ε)) / T) := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Cdk, hCdk, hdk⟩ := dk_rpow_bound k hk δ hδ
  let W : ℝ := (∑' n : ℕ, (dk k n : ℝ) / (n : ℝ) ^ b) / Real.log 2
  let A : ℝ := 8 * Cdk * 2 ^ (δ + b) *
    (1 + Real.log 3 + 1 / δ)
  let C : ℝ := (W + A) / Real.pi + 1
  have hW : 0 ≤ W := by
    dsimp [W]
    exact div_nonneg (tsum_nonneg (fun n => by positivity))
      (Real.log_pos (by norm_num)).le
  have hA : 0 ≤ A := by
    dsimp [A]
    have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    positivity
  have hC : 0 < C := by
    dsimp [C]
    have hpi := Real.pi_pos
    positivity
  refine ⟨C, hC, ?_⟩
  intro m hm T hT
  let x : ℝ := (m : ℝ) + 1 / 2
  have hx : 1 ≤ x := by
    dsimp [x]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hTpos : 0 < T := by linarith
  let N : ℝ := (Cdk * (2 * x) ^ δ * (2 / x) ^ b) *
    (8 * x * (1 + Real.log (((2 * m + 1 + 1 : ℕ) : ℝ))))
  have hnear : (x ^ b / T / Real.pi) * N ≤
      (A / Real.pi) * (x ^ (1 + ε) / T) := by
    have h := near_scaled_bound m hm b T δ Cdk hTpos hδ hCdk.le
    have hexp : 1 + 2 * δ = 1 + ε := by dsimp [δ]; ring
    dsimp [x, N, A]
    rw [hexp] at h
    exact h
  have hfar := far_scaled_bound x b ε T W hx hbε hTpos hW
  have hbase := half_odd_integral_error_explicit k m hk b T δ Cdk
    hb hTpos hδ hCdk.le hdk
  have hpow : 0 ≤ x ^ (1 + ε) / T := by positivity
  calc
    _ ≤ (x ^ b / T / Real.pi) * (W + N) := by
      simpa only [x, W, N] using hbase
    _ = (x ^ b / T / Real.pi) * W +
        (x ^ b / T / Real.pi) * N := by ring
    _ ≤ (W / Real.pi) * (x ^ (1 + ε) / T) +
        (A / Real.pi) * (x ^ (1 + ε) / T) :=
          add_le_add hfar hnear
    _ = ((W + A) / Real.pi) * (x ^ (1 + ε) / T) := by ring
    _ ≤ C * (x ^ (1 + ε) / T) := by
      apply mul_le_mul_of_nonneg_right _ hpow
      dsimp [C]
      linarith

noncomputable def DkLocal (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

theorem statement_a_local (k : ℕ) (hk : 1 ≤ k) (b : ℝ)
    (hb : 1 < b) (ε : ℝ) (hε : 0 < ε) (hbε : b ≤ 1 + ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ (x : ℝ), 1 ≤ x →
      (∃ m : ℕ, x = (m : ℝ) + 1 / 2) →
      ‖((DkLocal k x : ℂ))
          - (1 / (2 * Real.pi * Complex.I))
              * ∫ t in (-T)..T,
                  riemannZeta ((b : ℂ) + t * Complex.I) ^ k
                    * (x : ℂ) ^ ((b : ℂ) + t * Complex.I)
                    / ((b : ℂ) + t * Complex.I) * Complex.I‖
        ≤ C * (x ^ (1 + ε) / T) := by
  obtain ⟨C, hC, hbound⟩ :=
    half_odd_integral_error_big k hk b hb ε hε hbε
  refine ⟨C, hC, ?_⟩
  intro T hT x hx hxhalf
  obtain ⟨m, hmx⟩ := hxhalf
  subst x
  have hm : 1 ≤ m := by
    have h : (1 : ℝ) ≤ (m : ℝ) + 1 / 2 := hx
    by_contra hnot
    have hm0 : m = 0 := by omega
    subst m
    norm_num at h
  have hfloor : ⌊(m : ℝ) + 1 / 2⌋₊ = m := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> push_cast <;> linarith
  have hfloor' : ⌊(m : ℝ) + (2 : ℝ)⁻¹⌋₊ = m := by
    simpa [one_div] using hfloor
  have hcast : ((DkLocal k ((m : ℝ) + 1 / 2) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 m, (dk k n : ℂ) := by
    simp [DkLocal, hfloor']
  have hintegral :
      (∫ t in (-T)..T,
        riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
          ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
            ((b : ℂ) + t * Complex.I)) /
            ((b : ℂ) + t * Complex.I) * Complex.I) =
      (∫ t in (-T)..T,
        riemannZeta ((b : ℂ) + t * Complex.I) ^ k *
          (((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^
            ((b : ℂ) + t * Complex.I)) /
            ((b : ℂ) + t * Complex.I) * Complex.I)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp
    ring
  rw [hcast, norm_sub_rev, hintegral]
  exact hbound m hm T hT

end NT0377PerronBridge


/-!
A Mellin integrability bridge for the divisor main-term problem.

The hypothesis `E(t) = O(t^θ)` is the power-saving estimate for the error after
subtracting `t P(log t)` from a summatory function.  The conclusion is the
absolute convergence of its Mellin contribution on every half-plane
`θ < re s`.  This is the analytic fact needed to separate the polar part of
`ζ(s)^k / s` from a regular remainder.
-/

open Finset Filter MeasureTheory Topology Complex Asymptotics Set

namespace PanPan_P437_Ex2.MellinBridge

/-- The zeroth logarithmic moment over `[1, ∞)` is the simple pole at one. -/
theorem integral_cpow_neg_eq_inv_sub_one {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
  rw [integral_Ioi_cpow_of_lt]
  · norm_num
    have h : s - 1 ≠ 0 := by
      intro hz
      have hzre := congrArg Complex.re hz
      simp at hzre
      linarith
    have h' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h))
    rw [show -s + (1 : ℂ) = 1 - s by ring,
      show (s - 1)⁻¹ = 1 / (s - 1) by simp]
    rw [div_eq_iff h']
    field_simp
    ring
  · simp only [neg_re]
    linarith
  · norm_num

/-- A power-saving summatory error has an absolutely convergent Mellin
contribution to the right of its growth exponent. -/
theorem integrableOn_error_mul_cpow
    {E : ℝ → ℂ} {θ : ℝ} {s : ℂ}
    (hE_loc : LocallyIntegrableOn E (Ici 1))
    (hE : E =O[atTop] (fun t : ℝ ↦ t ^ θ))
    (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ ↦ E t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hloc : LocallyIntegrableOn
      (fun t : ℝ ↦ E t * (t : ℂ) ^ (-(s + 1))) (Ici 1) := by
    refine hE_loc.mul_continuousOn ?_ isLocallyClosed_Ici
    intro t ht
    exact (continuousAt_ofReal_cpow_const _ _
      (Or.inr (ne_of_gt (zero_lt_one.trans_le ht)))).continuousWithinAt
  have hO : (fun t : ℝ ↦ E t * (t : ℂ) ^ (-(s + 1))) =O[atTop]
      (fun t : ℝ ↦ t ^ (θ - s.re - 1)) := by
    refine IsBigO.mul_atTop_rpow_of_isBigO_rpow θ (-(s + 1)).re
      (θ - s.re - 1) hE ?_ ?_
    · exact (norm_ofReal_cpow_eventually_eq_atTop (-(s + 1))).isBigO.of_norm_left
    · rw [neg_re, add_re, one_re]
      ring_nf
      exact le_rfl
  have hint : IntegrableOn
      (fun t : ℝ ↦ E t * (t : ℂ) ^ (-(s + 1))) (Ici 1) := by
    refine hloc.integrableOn_of_isBigO_atTop hO ?_
    exact integrableAtFilter_rpow_atTop_iff.mpr (by linarith)
  exact hint.mono_set Ioi_subset_Ici_self

/-- Abel summation with a main term and a power-saving error split into two
Mellin integrals.  The first integral carries the poles; the second converges
absolutely on `θ < re s`. -/
theorem LSeries_eq_main_mellin_add_error
    {f : ℕ → ℂ} {M E : ℝ → ℂ} {r θ : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hrs : r < s.re)
    (hS : LSeriesSummable f s)
    (hpartial : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r))
    (hsplit : ∀ t : ℝ, 1 < t →
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) = M t + E t)
    (hM : IntegrableOn (fun t : ℝ ↦ M t * (t : ℂ) ^ (-(s + 1))) (Ioi 1))
    (hE_loc : LocallyIntegrableOn E (Ici 1))
    (hE : E =O[atTop] (fun t : ℝ ↦ t ^ θ))
    (hθs : θ < s.re) :
    LSeries f s = s *
      ((∫ t in Ioi (1 : ℝ), M t * (t : ℂ) ^ (-(s + 1))) +
       ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-(s + 1))) := by
  have hEi := integrableOn_error_mul_cpow hE_loc hE hθs
  rw [LSeries_eq_mul_integral f hr hrs hS hpartial]
  congr 1
  rw [← integral_add hM hEi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [hsplit t ht]
  ring

/-- The Mellin transform of a power-saving error is complex differentiable
after reflecting the Mellin parameter.  For a summatory error supported on
`[1, ∞)`, the near-zero hypothesis is immediate, and this function is exactly
the regular remainder appearing in the Abel-summation split. -/
theorem differentiableAt_mellin_neg_of_powerSaving
    {E : ℝ → ℂ} {θ : ℝ} {s : ℂ}
    (hE_loc : LocallyIntegrableOn E (Ioi 0))
    (hE_top : E =O[atTop] (fun t : ℝ ↦ t ^ θ))
    (hE_zero : E =ᶠ[𝓝[>] 0] (fun _ : ℝ ↦ (0 : ℂ)))
    (hs : θ < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ mellin E (-z)) s := by
  have hm : DifferentiableAt ℂ (mellin E) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow hE_loc
        (a := -θ) (b := -s.re - 1)
    · simpa only [neg_neg] using hE_top
    · simp only [neg_re]
      linarith
    · apply isBigO_iff.mpr
      refine ⟨0, hE_zero.mono ?_⟩
      intro t ht
      simp [ht]
    · simp only [neg_re]
      linarith
  simpa only [Function.comp_apply] using
    hm.comp s (hasDerivAt_neg s).differentiableAt

end PanPan_P437_Ex2.MellinBridge

open Real Set MeasureTheory Filter
open Asymptotics

private theorem exp_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-a * x) =
      (n.factorial : ℝ) / a ^ (n + 1) := by
  have hi : (∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-a * x)) =
      ∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-a * x ^ (1 : ℝ)) := by
    congr 1; funext x; rw [Real.rpow_one]
  rw [hi, integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (n : ℝ))
    zero_lt_one (by exact_mod_cast (show (-1 : ℤ) < (n : ℤ) by omega)) ha]
  simp only [div_one, mul_one]
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg (le_of_lt ha)]
  norm_cast
  ring

private theorem image_log_Ioi_one : Real.log '' Set.Ioi (1 : ℝ) = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using Real.log_pos ht
  · intro hu
    refine ⟨Real.exp u, ?_, Real.log_exp u⟩
    simpa using (Real.exp_lt_exp.mpr hu)

private theorem image_log_Ici_one : Real.log '' Set.Ici (1 : ℝ) = Set.Ici 0 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Real.log_nonneg ht
  · intro hu
    refine ⟨Real.exp u, ?_, Real.log_exp u⟩
    simpa using (Real.exp_le_exp.mpr hu)

/-- The logarithmic moment after `u = log t`. Integrability is explicit in
this lemma so it can be discharged uniformly for polynomial main terms. -/
theorem integral_log_pow_mul_rpow_of_integrable
    (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hint : IntegrableOn
      (fun t : ℝ => Real.log t ^ n * t ^ (-a - 1)) (Ici 1)) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ n * t ^ (-a - 1) =
      (n.factorial : ℝ) / a ^ (n + 1) := by
  let g : ℝ → ℝ := fun u => u ^ (n : ℝ) * Real.exp (-a * u)
  have hgint : IntegrableOn g (Ioi 0) := by
    dsimp [g]
    simpa [Real.rpow_one] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (n : ℝ)) (b := a) (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith) le_rfl ha)
  have hgcont : ContinuousOn g (Real.log '' Ioi 1) := by
    rw [image_log_Ioi_one]
    exact ((continuousOn_id.rpow_const (fun _ hu => Or.inl hu.ne')).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)))
  have hcomp : (fun x : ℝ => (g ∘ Real.log) x * (1 / x)) =ᶠ[ae (volume.restrict (Ici 1))]
      (fun t : ℝ => Real.log t ^ n * t ^ (-a - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have htpos : 0 < t := zero_lt_one.trans_le ht
    simp only [Function.comp_apply, g]
    rw [Real.rpow_natCast]
    rw [one_div, show -a * Real.log t = Real.log t * (-a) by ring,
      ← Real.rpow_def_of_pos htpos, ← Real.rpow_neg_one]
    rw [mul_assoc, ← Real.rpow_add htpos]
    ring
  have hcompint : IntegrableOn (fun x : ℝ => (g ∘ Real.log) x * (1 / x)) (Ici 1) :=
    hint.congr hcomp.symm
  have htrans := integral_comp_mul_deriv_Ioi (a := (1 : ℝ))
    (f := Real.log) (f' := fun t => 1 / t) (g := g)
    (Real.continuousOn_log.mono (by intro x hx; exact (zero_lt_one.trans_le hx).ne'))
    Real.tendsto_log_atTop
    (fun x hx => by simpa [one_div] using
      (Real.hasDerivAt_log (ne_of_gt (zero_lt_one.trans hx))).hasDerivWithinAt)
    hgcont
    (by rw [image_log_Ici_one]; exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hgint)
    hcompint
  rw [Real.log_one] at htrans
  calc
    _ = ∫ t in Ioi (1 : ℝ), (g ∘ Real.log) t * (1 / t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [Function.comp_apply, g]
      have htpos : 0 < t := zero_lt_one.trans ht
      rw [Real.rpow_natCast]
      rw [one_div, show -a * Real.log t = Real.log t * (-a) by ring,
        ← Real.rpow_def_of_pos htpos, ← Real.rpow_neg_one]
      rw [mul_assoc, ← Real.rpow_add htpos]
      ring
    _ = ∫ u in Ioi (0 : ℝ), g u := htrans
    _ = _ := exp_moment n ha

theorem integrableOn_log_pow_mul_rpow
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.log t ^ n * t ^ (-a - 1)) (Ici 1) := by
  have hloc : LocallyIntegrableOn
      (fun t : ℝ => Real.log t ^ n * t ^ (-a - 1)) (Ici 1) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ici
    apply ContinuousOn.mul
    · exact (Real.continuousOn_log.mono
        (by intro t ht; exact (zero_lt_one.trans_le ht).ne')).pow n
    · exact continuousOn_of_forall_continuousAt (fun t ht =>
        Real.continuousAt_rpow_const _ _
          (Or.inl (ne_of_gt (zero_lt_one.trans_le ht))))
  have hlog : (fun t : ℝ => Real.log t ^ n) =O[atTop]
      (fun t : ℝ => t ^ (a / 2)) :=
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by linarith)).isBigO.congr_left
      (fun t => by simp only [Real.rpow_natCast])
  have hpow : (fun t : ℝ => t ^ (-a - 1)) =O[atTop]
      (fun t : ℝ => t ^ (-a - 1)) := isBigO_refl _ _
  have hO : (fun t : ℝ => Real.log t ^ n * t ^ (-a - 1)) =O[atTop]
      (fun t : ℝ => t ^ (-a / 2 - 1)) := by
    refine IsBigO.mul_atTop_rpow_of_isBigO_rpow
      (a / 2) (-a - 1) (-a / 2 - 1) hlog hpow ?_
    ring_nf
    exact le_rfl
  exact hloc.integrableOn_of_isBigO_atTop hO
    (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))

theorem integral_log_pow_mul_rpow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ n * t ^ (-a - 1) =
      (n.factorial : ℝ) / a ^ (n + 1) :=
  integral_log_pow_mul_rpow_of_integrable n ha
    (integrableOn_log_pow_mul_rpow n ha)

/-- Main-term form used directly in Abel summation: the exponent is `-σ`
and the pole is at `σ = 1`. -/
theorem integral_log_pow_mul_rpow_neg
    (n : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ n * t ^ (-σ) =
      (n.factorial : ℝ) / (σ - 1) ^ (n + 1) := by
  have ha : 0 < σ - 1 := sub_pos.mpr hσ
  convert (integral_log_pow_mul_rpow n ha) using 1 <;> ring

theorem integrableOn_log_pow_mul_rpow_neg
    (n : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => Real.log t ^ n * t ^ (-σ)) (Ici 1) := by
  have ha : 0 < σ - 1 := sub_pos.mpr hσ
  convert (integrableOn_log_pow_mul_rpow n ha) using 1 <;> ring

/-- Mellin transform of a polynomial in `log t`, expressed coefficient by
coefficient as its finite pole part at `σ = 1`. -/
theorem integral_polynomial_log_mul_rpow_neg
    (P : Polynomial ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∫ t in Ioi (1 : ℝ), P.eval (Real.log t) * t ^ (-σ) =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) / (σ - 1) ^ (n + 1) := by
  have hi (n : ℕ) : IntegrableOn
      (fun t : ℝ => P.coeff n * (Real.log t ^ n * t ^ (-σ))) (Ioi 1) :=
    ((integrableOn_log_pow_mul_rpow_neg n hσ).mono_set Ioi_subset_Ici_self).const_mul _
  rw [show (fun t : ℝ => P.eval (Real.log t) * t ^ (-σ)) =
      (fun t : ℝ => ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (Real.log t ^ n * t ^ (-σ))) by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    ring]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [integral_const_mul, integral_log_pow_mul_rpow_neg n hσ]
    ring
  · intro n hn
    exact hi n

open Complex Filter Topology MeasureTheory Set Asymptotics

namespace NT0377MellinIdentity

/-- Real Mellin transform of `t P(log t)`, in the exact principal-part form
used after Abel summation at `s = 1+h`. -/
theorem polynomial_principal_part (P : Polynomial ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t in Ioi (1 : ℝ), P.eval (Real.log t) * t ^ (-(1 + h)) =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) / h ^ (n + 1) := by
  simpa [show (1 + h : ℝ) - 1 = h by ring] using
    integral_polynomial_log_mul_rpow_neg P (by linarith : 1 < (1 + h : ℝ))

/-- Multiplying by `h^k` converts a degree `k-1` polynomial Mellin transform
into an ordinary polynomial jet. -/
theorem scale_principal_part (P : Polynomial ℝ) (k : ℕ)
    (hdeg : P.natDegree < k) {h : ℝ} (hh : h ≠ 0) :
    h ^ k * (∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnle : n + 1 ≤ k := by
    have hnP : n ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    omega
  calc
    h ^ k * (P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) =
        (P.coeff n * (n.factorial : ℝ)) * (h ^ k / h ^ (n + 1)) := by ring
    _ = (P.coeff n * (n.factorial : ℝ)) * h ^ (k - (n + 1)) := by
      rw [pow_sub₀ h hh hnle]
      ring
    _ = P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1) := by
      congr 1

theorem cubic_principal_part (P : Polynomial ℝ) (hdeg : P.natDegree = 2)
    {h : ℝ} (hh : h ≠ 0) :
    h ^ 3 * (∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) =
      2 * P.coeff 2 + P.coeff 1 * h + P.coeff 0 * h ^ 2 := by
  rw [scale_principal_part P 3 (by omega) hh, hdeg]
  norm_num [Finset.sum_range_succ]
  ring

theorem quartic_principal_part (P : Polynomial ℝ) (hdeg : P.natDegree = 3)
    {h : ℝ} (hh : h ≠ 0) :
    h ^ 4 * (∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) =
      6 * P.coeff 3 + 2 * P.coeff 2 * h + P.coeff 1 * h ^ 2 +
        P.coeff 0 * h ^ 3 := by
  rw [scale_principal_part P 4 (by omega) hh, hdeg]
  norm_num [Finset.sum_range_succ]
  ring

end NT0377MellinIdentity


/-!
Algebraic coefficient comparison for the pole of `ζ(s)^k / s` at `s = 1`.
The analytic input needed to use these identities is the holomorphy of the
Mellin error and the Taylor expansion of the regular part of zeta.
-/

namespace NT0377PoleAlgebra

noncomputable section

open LeanNTBench.AnalyticNumberTheory Filter Topology Asymptotics

def realRegular (x : ℝ) : ℝ := (zetaRegularPart x).re

private theorem smooth_realRegular : ContDiff ℝ ⊤ realRegular := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((analyticAt_zetaRegularPart (x : ℂ)).re_ofReal).contDiffAt

private theorem realRegular_zero : realRegular 1 = Real.eulerMascheroniConstant := by
  simp [realRegular]

private theorem realRegular_first :
    deriv realRegular 1 = -stieltjesConstant 1 := by
  change deriv realRegular 1 = -((-1 : ℝ) ^ 1 * iteratedDeriv 1 realRegular 1)
  simp [iteratedDeriv_one]

private theorem realRegular_second :
    iteratedDeriv 2 realRegular 1 = stieltjesConstant 2 := by
  change iteratedDeriv 2 realRegular 1 =
    (-1 : ℝ) ^ 2 * iteratedDeriv 2 realRegular 1
  ring

theorem realRegular_taylor_one :
    (fun x : ℝ => realRegular x -
      (Real.eulerMascheroniConstant - stieltjesConstant 1 * (x - 1)))
      =o[𝓝 (1 : ℝ)] (fun x : ℝ => x - 1) := by
  have h := taylor_isLittleO_univ (f := realRegular) (x₀ := (1 : ℝ))
    (n := 1) (smooth_realRegular.of_le (by norm_num))
  simp only [pow_one] at h
  convert h using 1
  funext x
  simp [taylor_within_apply, realRegular_zero, realRegular_first,
    iteratedDerivWithin_univ]
  ring

/-- The first two derivatives of the regular part use the DLMF alternating
sign convention for the Stieltjes constants. -/
theorem realRegular_taylor_two :
    (fun x : ℝ => realRegular x -
      (Real.eulerMascheroniConstant - stieltjesConstant 1 * (x - 1) +
        stieltjesConstant 2 / 2 * (x - 1) ^ 2))
      =o[𝓝 (1 : ℝ)] (fun x : ℝ => (x - 1) ^ 2) := by
  have h := taylor_isLittleO_univ (f := realRegular) (x₀ := (1 : ℝ))
    (n := 2) (smooth_realRegular.of_le (by norm_num))
  convert h using 1
  funext x
  simp [taylor_within_apply, realRegular_zero,
    realRegular_first, realRegular_second, iteratedDerivWithin_univ]
  ring

theorem realRegular_jet_one :
    (fun h : ℝ => realRegular (1 + h) -
      (Real.eulerMascheroniConstant - stieltjesConstant 1 * h))
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h) := by
  have ht : Filter.Tendsto (fun h : ℝ => 1 + h) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add tendsto_id :
      Filter.Tendsto (fun h : ℝ => (1 : ℝ) + h) (𝓝 0) (𝓝 (1 + 0)))
  convert realRegular_taylor_one.comp_tendsto ht using 1
  all_goals funext h; dsimp; ring

theorem realRegular_jet_two :
    (fun h : ℝ => realRegular (1 + h) -
      (Real.eulerMascheroniConstant - stieltjesConstant 1 * h +
        stieltjesConstant 2 / 2 * h ^ 2))
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 2) := by
  have ht : Filter.Tendsto (fun h : ℝ => 1 + h) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add tendsto_id :
      Filter.Tendsto (fun h : ℝ => (1 : ℝ) + h) (𝓝 0) (𝓝 (1 + 0)))
  convert realRegular_taylor_two.comp_tendsto ht using 1
  all_goals funext h; dsimp; ring

/-- The actual zeta regular part gives the cubic pole jet, with a genuine
second-order little-o remainder. -/
theorem cubic_regular_power_jet :
    (fun h : ℝ => (1 + h * realRegular (1 + h)) ^ 3 -
      (1 + 3 * Real.eulerMascheroniConstant * h +
        (3 * Real.eulerMascheroniConstant ^ 2 -
          3 * stieltjesConstant 1) * h ^ 2))
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 2) := by
  let γ := Real.eulerMascheroniConstant
  let γ₁ := stieltjesConstant 1
  let R : ℝ → ℝ := fun h => realRegular (1 + h)
  have hR : Filter.Tendsto R (𝓝 0) (𝓝 γ) := by
    have hc : ContinuousAt R 0 := by
      exact (smooth_realRegular.continuous.continuousAt.comp
        (continuousAt_const.add continuousAt_id))
    simpa [R, γ, realRegular_zero] using hc.tendsto
  have hrem : Filter.Tendsto
      (fun h : ℝ => (R h - (γ - γ₁ * h)) / h) (𝓝 0) (𝓝 0) := by
    exact (show (fun h : ℝ => R h - (γ - γ₁ * h)) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ => h) from realRegular_jet_one).tendsto_div_nhds_zero
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := (pow_eq_zero hh)
    subst h
    simp [R, γ, realRegular_zero]
  · have hq : (fun h : ℝ =>
      ((1 + h * R h) ^ 3 -
        (1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2)) / h ^ 2) =
        (fun h : ℝ =>
          3 * ((R h - (γ - γ₁ * h)) / h) +
            3 * (R h ^ 2 - γ ^ 2) + h * R h ^ 3) := by
      funext h
      by_cases hh : h = 0
      · subst h
        simp [R, γ, realRegular_zero]
      · field_simp
        ring
    rw [show (fun h : ℝ =>
      ((1 + h * realRegular (1 + h)) ^ 3 -
        (1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2)) / h ^ 2) =
      (fun h : ℝ =>
        ((1 + h * R h) ^ 3 -
          (1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2)) / h ^ 2) by rfl,
      hq]
    have htwo : Filter.Tendsto (fun h : ℝ => R h ^ 2 - γ ^ 2)
        (𝓝 0) (𝓝 0) := by
      convert (hR.pow 2).sub tendsto_const_nhds using 1 <;> norm_num
    have hthree : Filter.Tendsto (fun h : ℝ => h * R h ^ 3)
        (𝓝 0) (𝓝 0) := by
      convert tendsto_id.mul (hR.pow 3) using 1 <;> norm_num
    convert ((tendsto_const_nhds.mul hrem).add
      (tendsto_const_nhds.mul htwo)).add hthree using 1 <;> norm_num

/-- The fourth power of the regularized zeta jet through order three. -/
theorem quartic_regular_power_jet :
    (fun h : ℝ => (1 + h * realRegular (1 + h)) ^ 4 -
      (1 + 4 * Real.eulerMascheroniConstant * h +
        (6 * Real.eulerMascheroniConstant ^ 2 -
          4 * stieltjesConstant 1) * h ^ 2 +
        (4 * Real.eulerMascheroniConstant ^ 3 -
          12 * Real.eulerMascheroniConstant * stieltjesConstant 1 +
          2 * stieltjesConstant 2) * h ^ 3))
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 3) := by
  let γ := Real.eulerMascheroniConstant
  let γ₁ := stieltjesConstant 1
  let γ₂ := stieltjesConstant 2
  let R : ℝ → ℝ := fun h => realRegular (1 + h)
  have hR : Filter.Tendsto R (𝓝 0) (𝓝 γ) := by
    have hc : ContinuousAt R 0 := by
      exact (smooth_realRegular.continuous.continuousAt.comp
        (continuousAt_const.add continuousAt_id))
    simpa [R, γ, realRegular_zero] using hc.tendsto
  have hrem1 : Filter.Tendsto
      (fun h : ℝ => (R h - (γ - γ₁ * h)) / h) (𝓝 0) (𝓝 0) :=
    (show (fun h : ℝ => R h - (γ - γ₁ * h)) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ => h) from realRegular_jet_one).tendsto_div_nhds_zero
  have hrem2 : Filter.Tendsto
      (fun h : ℝ =>
        (R h - (γ - γ₁ * h + γ₂ / 2 * h ^ 2)) / h ^ 2)
      (𝓝 0) (𝓝 0) :=
    (show (fun h : ℝ =>
        R h - (γ - γ₁ * h + γ₂ / 2 * h ^ 2)) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ => h ^ 2) from realRegular_jet_two).tendsto_div_nhds_zero
  have hsq : Filter.Tendsto
      (fun h : ℝ => (R h ^ 2 - γ ^ 2 + 2 * γ * γ₁ * h) / h)
      (𝓝 0) (𝓝 0) := by
    have heq : (fun h : ℝ => (R h ^ 2 - γ ^ 2 + 2 * γ * γ₁ * h) / h) =
      (fun h : ℝ => ((R h - (γ - γ₁ * h)) / h) * (R h + γ) -
        γ₁ * (R h - γ)) := by
      funext h
      by_cases hh : h = 0
      · subst h
        simp [R, γ, realRegular_zero]
      · field_simp
        ring
    rw [heq]
    convert (hrem1.mul (hR.add tendsto_const_nhds)).sub
      (tendsto_const_nhds.mul (hR.sub tendsto_const_nhds)) using 1 <;> norm_num
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := eq_zero_of_pow_eq_zero hh
    subst h
    simp [R, realRegular_zero]
  · have hq : (fun h : ℝ =>
      ((1 + h * R h) ^ 4 -
        (1 + 4 * γ * h + (6 * γ ^ 2 - 4 * γ₁) * h ^ 2 +
          (4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂) * h ^ 3)) / h ^ 3) =
      (fun h : ℝ =>
        4 * ((R h - (γ - γ₁ * h + γ₂ / 2 * h ^ 2)) / h ^ 2) +
          6 * ((R h ^ 2 - γ ^ 2 + 2 * γ * γ₁ * h) / h) +
          4 * (R h ^ 3 - γ ^ 3) + h * R h ^ 4) := by
      funext h
      by_cases hh : h = 0
      · subst h
        simp [R, γ, realRegular_zero]
      · field_simp
        ring
    rw [show (fun h : ℝ =>
      ((1 + h * realRegular (1 + h)) ^ 4 -
        (1 + 4 * γ * h + (6 * γ ^ 2 - 4 * γ₁) * h ^ 2 +
          (4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂) * h ^ 3)) / h ^ 3) =
      (fun h : ℝ =>
        ((1 + h * R h) ^ 4 -
          (1 + 4 * γ * h + (6 * γ ^ 2 - 4 * γ₁) * h ^ 2 +
            (4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂) * h ^ 3)) / h ^ 3) by rfl,
      hq]
    have hcub : Filter.Tendsto (fun h : ℝ => R h ^ 3 - γ ^ 3)
        (𝓝 0) (𝓝 0) := by
      convert (hR.pow 3).sub tendsto_const_nhds using 1 <;> norm_num
    have hfour : Filter.Tendsto (fun h : ℝ => h * R h ^ 4)
        (𝓝 0) (𝓝 0) := by
      convert tendsto_id.mul (hR.pow 4) using 1 <;> norm_num
    convert (((tendsto_const_nhds.mul hrem2).add
      (tendsto_const_nhds.mul hsq)).add
      (tendsto_const_nhds.mul hcub)).add hfour using 1 <;> norm_num

/-- Uniqueness of a quadratic jet at zero. -/
theorem quadratic_jet_unique (a b c : ℝ)
    (h : (fun t : ℝ => a + b * t + c * t ^ 2) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ => t ^ 2)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ht2 : Filter.Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    convert (tendsto_id.pow 2 : Filter.Tendsto (fun t : ℝ => t ^ 2)
      (𝓝 0) (𝓝 (0 ^ 2))) using 1 <;> norm_num
  have hnum := h.trans_tendsto ht2
  have hnum' : Filter.Tendsto (fun t : ℝ => a + b * t + c * t ^ 2)
      (𝓝 0) (𝓝 a) := by
    convert (tendsto_const_nhds.add
      (tendsto_const_nhds.mul tendsto_id)).add
      (tendsto_const_nhds.mul ht2) using 1 <;> norm_num
  have ha : a = 0 := tendsto_nhds_unique hnum' hnum
  subst a
  have hsmall1 : (fun t : ℝ => b * t + c * t ^ 2) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ => t) := by
    have hpow : (fun t : ℝ => t ^ 2) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ => t) := by
      simpa [pow_one] using (isLittleO_pow_pow (by omega : 1 < 2))
    convert h.trans hpow using 1 <;> ext t <;> ring
  have hquot := hsmall1.tendsto_div_nhds_zero
  have hquot' : Filter.Tendsto (fun t : ℝ => b + c * t)
      (𝓝[≠] (0 : ℝ)) (𝓝 b) := by
    have hc : Filter.Tendsto (fun t : ℝ => b + c * t) (𝓝 0) (𝓝 (b + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hb : b = 0 := by
    have heq : (fun t : ℝ => (b * t + c * t ^ 2) / t) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => b + c * t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      field_simp
    exact tendsto_nhds_unique hquot' (hquot.mono_left nhdsWithin_le_nhds |>.congr' heq)
  subst b
  have hquot2 := h.tendsto_div_nhds_zero
  have hquot2' : (fun t : ℝ => (0 + 0 * t + c * t ^ 2) / t ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun _ : ℝ => c) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [ht0]
  have hc : c = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds
      (hquot2.mono_left nhdsWithin_le_nhds |>.congr' hquot2')
  exact ⟨rfl, rfl, hc⟩

theorem cubic_jet_unique (a b c d : ℝ)
    (h : (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3)
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 3)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ht3 : Filter.Tendsto (fun t : ℝ => t ^ 3) (𝓝 0) (𝓝 0) := by
    convert (tendsto_id.pow 3 : Filter.Tendsto (fun t : ℝ => t ^ 3)
      (𝓝 0) (𝓝 (0 ^ 3))) using 1 <;> norm_num
  have ha : a = 0 := by
    have hnum := h.trans_tendsto ht3
    have hnum' : Filter.Tendsto (fun t : ℝ =>
        a + b * t + c * t ^ 2 + d * t ^ 3) (𝓝 0) (𝓝 a) := by
      have h0 : Filter.Tendsto (fun t : ℝ =>
          a + b * t + c * t ^ 2 + d * t ^ 3) (𝓝 0)
          (𝓝 (a + b * 0 + c * 0 ^ 2 + d * 0 ^ 3)) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).add
          (tendsto_const_nhds.mul (tendsto_id.pow 2))).add
          (tendsto_const_nhds.mul (tendsto_id.pow 3))
      simpa using h0
    exact tendsto_nhds_unique hnum' hnum
  have htwo : (fun t : ℝ => b * t + c * t ^ 2 + d * t ^ 3)
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
    have hp : (fun t : ℝ => t ^ 3) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ => t ^ 2) := isLittleO_pow_pow (by omega : 2 < 3)
    convert h.trans hp using 1 <;> ext t <;> simp [ha]
  have hdsmall : (fun t : ℝ => d * t ^ 3) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ => t ^ 2) := by
    exact (isLittleO_pow_pow (by omega : 2 < 3)).const_mul_left d
  have hquadratic : (fun t : ℝ => (0 : ℝ) + b * t + c * t ^ 2)
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
    convert htwo.sub hdsmall using 1 <;> ext t <;> ring
  obtain ⟨_, hb, hc⟩ := quadratic_jet_unique 0 b c hquadratic
  subst b
  subst c
  have hq := h.tendsto_div_nhds_zero
  have hconst : (fun t : ℝ =>
      (a + 0 * t + 0 * t ^ 2 + d * t ^ 3) / t ^ 3) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun _ : ℝ => d) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [ha, ht0]
  have hd : d = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (hq.mono_left nhdsWithin_le_nhds |>.congr' hconst)
  exact ⟨ha, rfl, rfl, hd⟩

/-- If the Mellin pole identity holds through a continuous regular error,
the cubic principal part is forced to have the stated Stieltjes coefficients. -/
theorem cubic_coefficients_of_pole_identity
    (a b c : ℝ) (E : ℝ → ℝ) (hE : ContinuousAt E 0)
    (hidentity : ∀ h : ℝ,
      (1 + h * realRegular (1 + h)) ^ 3 =
        (1 + h) * (a + b * h + c * h ^ 2 + h ^ 3 * E h)) :
    a = 1 ∧ b = 3 * Real.eulerMascheroniConstant - 1 ∧
      c = 3 * Real.eulerMascheroniConstant ^ 2 -
        3 * Real.eulerMascheroniConstant - 3 * stieltjesConstant 1 + 1 := by
  let γ := Real.eulerMascheroniConstant
  let γ₁ := stieltjesConstant 1
  have ha : a = 1 := by
    simpa using (hidentity 0).symm
  have hjet := cubic_regular_power_jet.tendsto_div_nhds_zero
  have hEq : (fun h : ℝ =>
      ((a - 1) + (a + b - 3 * γ) * h +
        (b + c - (3 * γ ^ 2 - 3 * γ₁)) * h ^ 2) / h ^ 2) =
      (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 3 -
          (1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2)) / h ^ 2 -
          c * h - (1 + h) * h * E h) := by
    funext h
    by_cases hh : h = 0
    · subst h
      simp [ha, realRegular_zero]
    · have hi := hidentity h
      field_simp
      nlinarith [hi]
  have hright : Filter.Tendsto (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 3 -
          (1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2)) / h ^ 2 -
          c * h - (1 + h) * h * E h)
      (𝓝 0) (𝓝 0) := by
    have hc : Filter.Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using h0
    have he : Filter.Tendsto (fun h : ℝ => (1 + h) * h * E h)
        (𝓝 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun h : ℝ => ((1 : ℝ) + h) * h * E h)
          (𝓝 0) (𝓝 (((1 : ℝ) + 0) * 0 * E 0)) :=
        ((tendsto_const_nhds.add tendsto_id).mul tendsto_id).mul hE.tendsto
      simpa using h0
    simpa [γ, γ₁] using (hjet.sub hc).sub he
  have hsmall : (fun h : ℝ =>
      (a - 1) + (a + b - 3 * γ) * h +
        (b + c - (3 * γ ^ 2 - 3 * γ₁)) * h ^ 2)
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 2) := by
    apply Asymptotics.isLittleO_of_tendsto
    · intro h hh
      have hz : h = 0 := eq_zero_of_pow_eq_zero hh
      subst h
      simp [ha]
    · rwa [hEq]
  obtain ⟨_, hb, hc⟩ := quadratic_jet_unique _ _ _ hsmall
  constructor
  · exact ha
  constructor
  · dsimp [γ] at hb ⊢
    linarith
  · dsimp [γ, γ₁] at hc ⊢
    linarith

theorem quartic_coefficients_of_pole_identity
    (a b c d : ℝ) (E : ℝ → ℝ) (hE : ContinuousAt E 0)
    (hidentity : ∀ h : ℝ,
      (1 + h * realRegular (1 + h)) ^ 4 =
        (1 + h) * (a + b * h + c * h ^ 2 + d * h ^ 3 + h ^ 4 * E h)) :
    a = 1 ∧ b = 4 * Real.eulerMascheroniConstant - 1 ∧
      c = 6 * Real.eulerMascheroniConstant ^ 2 -
        4 * Real.eulerMascheroniConstant - 4 * stieltjesConstant 1 + 1 ∧
      d = 4 * Real.eulerMascheroniConstant ^ 3 -
        6 * Real.eulerMascheroniConstant ^ 2 + 4 * Real.eulerMascheroniConstant - 1 -
        12 * Real.eulerMascheroniConstant * stieltjesConstant 1 +
        4 * stieltjesConstant 1 + 2 * stieltjesConstant 2 := by
  let γ := Real.eulerMascheroniConstant
  let γ₁ := stieltjesConstant 1
  let γ₂ := stieltjesConstant 2
  let q2 := 6 * γ ^ 2 - 4 * γ₁
  let q3 := 4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂
  have ha : a = 1 := by simpa using (hidentity 0).symm
  have hjet := quartic_regular_power_jet.tendsto_div_nhds_zero
  have hEq : (fun h : ℝ =>
      ((a - 1) + (a + b - 4 * γ) * h + (b + c - q2) * h ^ 2 +
        (c + d - q3) * h ^ 3) / h ^ 3) =
      (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 4 -
          (1 + 4 * γ * h + q2 * h ^ 2 + q3 * h ^ 3)) / h ^ 3 -
          d * h - (1 + h) * h * E h) := by
    funext h
    by_cases hh : h = 0
    · subst h
      simp [ha, realRegular_zero]
    · have hi := hidentity h
      field_simp
      nlinarith [hi]
  have hright : Filter.Tendsto (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 4 -
          (1 + 4 * γ * h + q2 * h ^ 2 + q3 * h ^ 3)) / h ^ 3 -
          d * h - (1 + h) * h * E h) (𝓝 0) (𝓝 0) := by
    have hd : Filter.Tendsto (fun h : ℝ => d * h) (𝓝 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun h : ℝ => d * h) (𝓝 0) (𝓝 (d * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using h0
    have he : Filter.Tendsto (fun h : ℝ => (1 + h) * h * E h)
        (𝓝 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun h : ℝ => ((1 : ℝ) + h) * h * E h)
          (𝓝 0) (𝓝 (((1 : ℝ) + 0) * 0 * E 0)) :=
        ((tendsto_const_nhds.add tendsto_id).mul tendsto_id).mul hE.tendsto
      simpa using h0
    simpa [γ, γ₁, γ₂, q2, q3] using (hjet.sub hd).sub he
  have hsmall : (fun h : ℝ =>
      (a - 1) + (a + b - 4 * γ) * h + (b + c - q2) * h ^ 2 +
        (c + d - q3) * h ^ 3) =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 3) := by
    apply Asymptotics.isLittleO_of_tendsto
    · intro h hh
      have hz : h = 0 := eq_zero_of_pow_eq_zero hh
      subst h
      simp [ha]
    · rwa [hEq]
  obtain ⟨_, hb, hc, hd⟩ := cubic_jet_unique _ _ _ _ hsmall
  refine ⟨ha, ?_, ?_, ?_⟩
  · dsimp [γ] at hb ⊢
    linarith
  · dsimp [γ, γ₁, q2] at hc ⊢
    linarith
  · dsimp [γ, γ₁, γ₂, q2, q3] at hd ⊢
    linarith

/-- An identity holding for all sufficiently small positive real parameters
extends to a full neighborhood when both sides are real analytic. -/
theorem analytic_identity_of_eventually_pos
    {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hfg : ∀ᶠ h in 𝓝[>] (0 : ℝ), f h = g h) :
    ∀ᶠ h in 𝓝 (0 : ℝ), f h = g h := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have hfreq : ∃ᶠ h in 𝓝[>] (0 : ℝ), f h = g h :=
    hfg.frequently
  exact hfreq.filter_mono (nhdsWithin_mono _ (by
    intro h hh
    exact hh.ne'))

theorem cubic_coefficients_of_eventual_pole_identity
    (a b c : ℝ) (E : ℝ → ℝ) (hE : AnalyticAt ℝ E 0)
    (hidentity : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 + h * realRegular (1 + h)) ^ 3 =
        (1 + h) * (a + b * h + c * h ^ 2 + h ^ 3 * E h)) :
    a = 1 ∧ b = 3 * Real.eulerMascheroniConstant - 1 ∧
      c = 3 * Real.eulerMascheroniConstant ^ 2 -
        3 * Real.eulerMascheroniConstant - 3 * stieltjesConstant 1 + 1 := by
  let F : ℝ → ℝ := fun h => (1 + h * realRegular (1 + h)) ^ 3
  let G : ℝ → ℝ := fun h =>
    (1 + h) * (a + b * h + c * h ^ 2 + h ^ 3 * E h)
  have hF : AnalyticAt ℝ F 0 := by
    dsimp [F]
    have hR : AnalyticAt ℝ realRegular 1 :=
      (analyticAt_zetaRegularPart (1 : ℂ)).re_ofReal
    have hshift : AnalyticAt ℝ (fun h : ℝ => (1 : ℝ) + h) 0 := by fun_prop
    have hRc : AnalyticAt ℝ (fun h : ℝ => realRegular (1 + h)) 0 := by
      exact hR.comp_of_eq hshift (by norm_num)
    exact (analyticAt_const.add (analyticAt_id.mul hRc)).pow 3
  have hG : AnalyticAt ℝ G 0 := by
    dsimp [G]
    fun_prop
  have hall : F =ᶠ[𝓝 (0 : ℝ)] G :=
    analytic_identity_of_eventually_pos hF hG hidentity
  have h0 : F 0 = G 0 := hall.eq_of_nhds
  have ha : a = 1 := by
    simpa [F, G] using h0.symm
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ),
      (1 + h * realRegular (1 + h)) ^ 3 =
        (1 + h) * (a + b * h + c * h ^ 2 + h ^ 3 * E h) := hall
  have hEcont := hE.continuousAt
  have hjet := cubic_regular_power_jet.tendsto_div_nhds_zero
  have hEq : (fun h : ℝ =>
      ((a - 1) + (a + b - 3 * Real.eulerMascheroniConstant) * h +
        (b + c - (3 * Real.eulerMascheroniConstant ^ 2 -
          3 * stieltjesConstant 1)) * h ^ 2) / h ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 3 -
          (1 + 3 * Real.eulerMascheroniConstant * h +
            (3 * Real.eulerMascheroniConstant ^ 2 -
              3 * stieltjesConstant 1) * h ^ 2)) / h ^ 2 -
          c * h - (1 + h) * h * E h) := by
    filter_upwards [hnear] with h hi
    by_cases hh : h = 0
    · subst h
      simp [ha, realRegular_zero]
    · field_simp
      nlinarith [hi]
  have hc0 : Filter.Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using h0
  have he0 : Filter.Tendsto (fun h : ℝ => (1 + h) * h * E h)
      (𝓝 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ => ((1 : ℝ) + h) * h * E h)
        (𝓝 0) (𝓝 (((1 : ℝ) + 0) * 0 * E 0)) :=
      ((tendsto_const_nhds.add tendsto_id).mul tendsto_id).mul hEcont.tendsto
    simpa using h0
  have hlimit : Filter.Tendsto (fun h : ℝ =>
      ((a - 1) + (a + b - 3 * Real.eulerMascheroniConstant) * h +
        (b + c - (3 * Real.eulerMascheroniConstant ^ 2 -
          3 * stieltjesConstant 1)) * h ^ 2) / h ^ 2)
      (𝓝 0) (𝓝 0) :=
    by simpa using ((hjet.sub hc0).sub he0).congr' hEq.symm
  have hsmall : (fun h : ℝ =>
      (a - 1) + (a + b - 3 * Real.eulerMascheroniConstant) * h +
        (b + c - (3 * Real.eulerMascheroniConstant ^ 2 -
          3 * stieltjesConstant 1)) * h ^ 2)
      =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 2) := by
    apply Asymptotics.isLittleO_of_tendsto
    · intro h hh
      have hz : h = 0 := eq_zero_of_pow_eq_zero hh
      subst h
      simp [ha]
    · exact hlimit
  obtain ⟨_, hb, hc⟩ := quadratic_jet_unique _ _ _ hsmall
  refine ⟨ha, ?_, ?_⟩ <;> linarith

theorem quartic_coefficients_of_eventual_pole_identity
    (a b c d : ℝ) (E : ℝ → ℝ) (hE : AnalyticAt ℝ E 0)
    (hidentity : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 + h * realRegular (1 + h)) ^ 4 =
        (1 + h) * (a + b * h + c * h ^ 2 + d * h ^ 3 + h ^ 4 * E h)) :
    a = 1 ∧ b = 4 * Real.eulerMascheroniConstant - 1 ∧
      c = 6 * Real.eulerMascheroniConstant ^ 2 -
        4 * Real.eulerMascheroniConstant - 4 * stieltjesConstant 1 + 1 ∧
      d = 4 * Real.eulerMascheroniConstant ^ 3 -
        6 * Real.eulerMascheroniConstant ^ 2 + 4 * Real.eulerMascheroniConstant - 1 -
        12 * Real.eulerMascheroniConstant * stieltjesConstant 1 +
        4 * stieltjesConstant 1 + 2 * stieltjesConstant 2 := by
  let γ := Real.eulerMascheroniConstant
  let γ₁ := stieltjesConstant 1
  let γ₂ := stieltjesConstant 2
  let q2 := 6 * γ ^ 2 - 4 * γ₁
  let q3 := 4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂
  let F : ℝ → ℝ := fun h => (1 + h * realRegular (1 + h)) ^ 4
  let G : ℝ → ℝ := fun h =>
    (1 + h) * (a + b * h + c * h ^ 2 + d * h ^ 3 + h ^ 4 * E h)
  have hR : AnalyticAt ℝ realRegular 1 :=
    (analyticAt_zetaRegularPart (1 : ℂ)).re_ofReal
  have hshift : AnalyticAt ℝ (fun h : ℝ => (1 : ℝ) + h) 0 := by fun_prop
  have hRc : AnalyticAt ℝ (fun h : ℝ => realRegular (1 + h)) 0 :=
    hR.comp_of_eq hshift (by norm_num)
  have hF : AnalyticAt ℝ F 0 := by
    dsimp [F]
    exact (analyticAt_const.add (analyticAt_id.mul hRc)).pow 4
  have hG : AnalyticAt ℝ G 0 := by dsimp [G]; fun_prop
  have hall : F =ᶠ[𝓝 (0 : ℝ)] G :=
    analytic_identity_of_eventually_pos hF hG hidentity
  have ha : a = 1 := by simpa [F, G] using hall.eq_of_nhds.symm
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ),
      (1 + h * realRegular (1 + h)) ^ 4 =
        (1 + h) * (a + b * h + c * h ^ 2 + d * h ^ 3 + h ^ 4 * E h) := hall
  have hEq : (fun h : ℝ =>
      ((a - 1) + (a + b - 4 * γ) * h + (b + c - q2) * h ^ 2 +
        (c + d - q3) * h ^ 3) / h ^ 3) =ᶠ[𝓝 (0 : ℝ)]
      (fun h : ℝ =>
        ((1 + h * realRegular (1 + h)) ^ 4 -
          (1 + 4 * γ * h + q2 * h ^ 2 + q3 * h ^ 3)) / h ^ 3 -
          d * h - (1 + h) * h * E h) := by
    filter_upwards [hnear] with h hi
    by_cases hh : h = 0
    · subst h
      simp [ha, realRegular_zero]
    · field_simp
      nlinarith [hi]
  have hd0 : Filter.Tendsto (fun h : ℝ => d * h) (𝓝 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ => d * h) (𝓝 0) (𝓝 (d * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using h0
  have he0 : Filter.Tendsto (fun h : ℝ => (1 + h) * h * E h)
      (𝓝 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ => ((1 : ℝ) + h) * h * E h)
        (𝓝 0) (𝓝 (((1 : ℝ) + 0) * 0 * E 0)) :=
      ((tendsto_const_nhds.add tendsto_id).mul tendsto_id).mul hE.continuousAt.tendsto
    simpa using h0
  have hlimit : Filter.Tendsto (fun h : ℝ =>
      ((a - 1) + (a + b - 4 * γ) * h + (b + c - q2) * h ^ 2 +
        (c + d - q3) * h ^ 3) / h ^ 3) (𝓝 0) (𝓝 0) := by
    simpa [γ, γ₁, γ₂, q2, q3] using
      ((quartic_regular_power_jet.tendsto_div_nhds_zero.sub hd0).sub he0).congr' hEq.symm
  have hsmall : (fun h : ℝ =>
      (a - 1) + (a + b - 4 * γ) * h + (b + c - q2) * h ^ 2 +
        (c + d - q3) * h ^ 3) =o[𝓝 (0 : ℝ)] (fun h : ℝ => h ^ 3) := by
    apply Asymptotics.isLittleO_of_tendsto
    · intro h hh
      have hz : h = 0 := eq_zero_of_pow_eq_zero hh
      subst h
      simp [ha]
    · exact hlimit
  obtain ⟨_, hb, hc, hd⟩ := cubic_jet_unique _ _ _ _ hsmall
  refine ⟨ha, ?_, ?_, ?_⟩
  · dsimp [γ] at hb ⊢; linarith
  · dsimp [γ, γ₁, q2] at hc ⊢; linarith
  · dsimp [γ, γ₁, γ₂, q2, q3] at hd ⊢; linarith

private def cubicCoeff (γ γ₁ : ℝ) (y : ℝ) : ℝ :=
  y ^ 2 / 2 + (3 * γ - 1) * y + 3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1

private def quarticCoeff (γ γ₁ γ₂ : ℝ) (y : ℝ) : ℝ :=
  y ^ 3 / 6 + (4 * γ - 1) * y ^ 2 / 2 +
    (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) * y +
    4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 - 12 * γ * γ₁ + 4 * γ₁ + 2 * γ₂

/-- The main Mellin transform of the cubic divisor polynomial is the
principal part with coefficients in ascending powers of `s - 1`. -/
theorem cubic_mellin_coefficients (γ γ₁ h : ℝ) (hh : h ≠ 0) :
    (1 / 2 : ℝ) * (2 / h ^ 3) + (3 * γ - 1) / h ^ 2 +
      (3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1) / h =
      (1 + (3 * γ - 1) * h +
        (3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1) * h ^ 2) / h ^ 3 := by
  field_simp

/-- The quartic analogue has coefficients `1, 4γ-1, ...` after multiplication
by `(s-1)^4`. -/
theorem quartic_mellin_coefficients (γ γ₁ γ₂ h : ℝ) (hh : h ≠ 0) :
    (1 / 6 : ℝ) * (6 / h ^ 4) +
      ((4 * γ - 1) / 2) * (2 / h ^ 3) +
      (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) / h ^ 2 +
      (4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 -
        12 * γ * γ₁ + 4 * γ₁ + 2 * γ₂) / h =
      (1 + (4 * γ - 1) * h +
        (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) * h ^ 2 +
        (4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 -
          12 * γ * γ₁ + 4 * γ₁ + 2 * γ₂) * h ^ 3) / h ^ 4 := by
  field_simp

/-- Cubic pole coefficients obtained by multiplying the zeta jet by
the geometric jet of `1/(1+h)`. -/
theorem cubic_jet_identity (γ γ₁ h : ℝ) :
    1 + 3 * γ * h + (3 * γ ^ 2 - 3 * γ₁) * h ^ 2 =
    (1 + h) *
      (1 + (3 * γ - 1) * h +
        (3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1) * h ^ 2) -
      (3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1) * h ^ 3 := by
  ring

/-- The quartic coefficient `h³` includes the second Stieltjes constant. -/
theorem quartic_jet_identity (γ γ₁ γ₂ h : ℝ) :
    1 + 4 * γ * h + (6 * γ ^ 2 - 4 * γ₁) * h ^ 2 +
      (4 * γ ^ 3 - 12 * γ * γ₁ + 2 * γ₂) * h ^ 3 =
    (1 + h) *
      (1 + (4 * γ - 1) * h +
        (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) * h ^ 2 +
        (4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 - 12 * γ * γ₁ +
          4 * γ₁ + 2 * γ₂) * h ^ 3) -
      (4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 - 12 * γ * γ₁ +
        4 * γ₁ + 2 * γ₂) * h ^ 4 := by
  ring

end

end NT0377PoleAlgebra

#print axioms NT0377PoleAlgebra.cubic_coefficients_of_pole_identity
#print axioms NT0377PoleAlgebra.quartic_coefficients_of_pole_identity
#print axioms NT0377PoleAlgebra.cubic_coefficients_of_eventual_pole_identity
#print axioms NT0377PoleAlgebra.quartic_coefficients_of_eventual_pole_identity


open Complex Filter Topology MeasureTheory Set Asymptotics Finset

namespace NT0377MellinActual

private theorem dk_eq_work (k n : ℕ) :
    NT0377PerronBridge.dk k n = NT0376Work.dk k n := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [NT0377PerronBridge.dk, NT0376Work.dk]
      apply Finset.sum_congr rfl
      intro l hl
      exact dk_eq_work (k + 1) l

theorem partial_sum_bigO (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    (fun n ↦ ∑ j ∈ Icc 1 n, ((NT0377PerronBridge.dk k j : ℕ) : ℂ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 + ε)) := by
  have hle : ∀ n : ℕ,
      ‖∑ j ∈ Icc 1 n, ((NT0377PerronBridge.dk k j : ℕ) : ℂ)‖ ≤
        (n : ℝ) * (1 + Real.log n) ^ (k - 1) := by
    intro n
    have hk' : k - 1 + 1 = k := by omega
    calc
      _ ≤ ∑ j ∈ Icc 1 n, ‖((NT0377PerronBridge.dk k j : ℕ) : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Icc 1 n, ((NT0377PerronBridge.dk k j : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp
      _ ≤ _ := by
        simpa only [← dk_eq_work, hk', Finset.Icc_add_one_left_eq_Ioc,
          zero_add] using NT0376Work.sum_dk_le_log_pow (k - 1) n
  have hlog : (fun n : ℕ => (n : ℝ) * (1 + Real.log n) ^ (k - 1))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
    have hn : (fun n : ℕ => Real.log (n : ℝ) ^ (k - 1)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ ε) := by
      have hr := isLittleO_log_rpow_rpow_atTop ((k - 1 : ℕ) : ℝ) hε
      have hc := hr.comp_tendsto tendsto_natCast_atTop_atTop
      simpa only [Real.rpow_natCast] using hc
    have hadd : (fun n : ℕ => (1 + Real.log n) ^ (k - 1)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ ε) := by
      apply Asymptotics.IsBigO.of_bound (2 ^ (k - 1))
      filter_upwards [hn.eventuallyLE, eventually_ge_atTop (Nat.ceil (Real.exp 1))] with n hb hne
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hne)
        simpa using Real.log_le_log (Real.exp_pos 1) he
      have hp : (1 + Real.log (n : ℝ)) ^ (k - 1) ≤
          2 ^ (k - 1) * Real.log (n : ℝ) ^ (k - 1) := by
        rw [← mul_pow]
        gcongr
        linarith
      have he : Real.exp 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hne)
      have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 1) he
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_of_nonneg
        (Real.rpow_nonneg hnpos.le ε)]
      exact hp.trans (by
        have hb' : Real.log (n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ ε := by
          have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
          simpa [Real.norm_eq_abs, abs_of_nonneg hlog0,
            abs_of_nonneg (Real.rpow_nonneg hnpos.le ε)] using hb
        exact mul_le_mul_of_nonneg_left hb' (by positivity))
    convert (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul hadd using 1
    · funext n
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (by linarith : 1 + ε ≠ 0)]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_ne_zero hn
        rw [Real.rpow_add hnpos, Real.rpow_one]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hlog
  apply Asymptotics.IsBigO.of_bound |C|
  filter_upwards [hC] with n hn
  exact (hle n).trans (by
    have hn' : (n : ℝ) * (1 + Real.log n) ^ (k - 1) ≤
        |C| * ‖(n : ℝ) ^ (1 + ε)‖ := by
      have hnonneg : 0 ≤ (n : ℝ) * (1 + Real.log n) ^ (k - 1) := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
          positivity
      have hb : (n : ℝ) * (1 + Real.log n) ^ (k - 1) ≤
          C * ‖(n : ℝ) ^ (1 + ε)‖ := by
        have hbase : 0 ≤ 1 + Real.log (n : ℝ) := by
          by_cases hn0 : n = 0
          · simp [hn0]
          · have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg
                (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
            linarith
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hbase] using hn
      exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    have hrnonneg : 0 ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
    simpa [Real.norm_eq_abs, abs_of_nonneg hrnonneg] using hn')

theorem dk_lseries_real (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 1 < s) :
    LSeries (fun n => ((NT0377PerronBridge.dk k n : ℕ) : ℝ)) s =
      riemannZeta (s : ℂ) ^ k := by
  have h := NT0377PerronBridge.dk_lseries k hk (s := (s : ℂ)) (by simpa using hs)
  simpa using h

/-- Abel summation at `s = 1+h`, with enough room in the partial-sum exponent. -/
theorem dk_abel_at_one_add (k : ℕ) (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) :
    riemannZeta ((1 + h : ℝ) : ℂ) ^ k =
      ((1 + h : ℝ) : ℂ) *
        ∫ t in Ioi (1 : ℝ),
          (∑ j ∈ Icc 1 ⌊t⌋₊,
            (((NT0377PerronBridge.dk k j : ℕ) : ℝ) : ℂ)) *
              (t : ℂ) ^ (-(((1 + h : ℝ) : ℂ) + 1)) := by
  rw [← dk_lseries_real k hk (by linarith : 1 < 1 + h)]
  exact LSeries_eq_mul_integral
    (fun n => ((NT0377PerronBridge.dk k n : ℕ) : ℂ))
    (r := 1 + h / 2) (by linarith) (by simp; linarith)
    (NT0377PerronBridge.dk_lseries_summable k hk (by simp; linarith))
    (partial_sum_bigO k hk (h / 2) (by linarith))

theorem general_power_saving (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
      (fun x : ℝ => NT0376Work.Dk k x - x * P.eval (Real.log x)) =O[atTop]
        (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)) := by
  obtain ⟨P, hdeg, hO⟩ := NT0376Final.general_real_asymptotic k hk
  refine ⟨P, hdeg, hO.trans ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ : 0 < (2 * (k : ℝ))⁻¹ := by positivity
  have hlog : (fun x : ℝ => Real.log x ^ (k - 2)) =O[atTop]
      (fun x : ℝ => x ^ ((2 * (k : ℝ))⁻¹)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((k - 2 : ℕ) : ℝ) hδ).isBigO
  have hmul := (isBigO_refl
    (fun x : ℝ => x ^ (1 - (k : ℝ)⁻¹)) atTop).mul hlog
  apply hmul.congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx]
  congr 1
  field_simp
  ring

theorem residual_locallyIntegrableOn (k : ℕ) (P : Polynomial ℝ) :
    LocallyIntegrableOn (fun t : ℝ =>
      ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ)) (Ici 1) := by
  have hsum : LocallyIntegrableOn (fun t : ℝ =>
      ((∑ j ∈ Icc 1 ⌊t⌋₊, (NT0376Work.dk k j : ℝ) : ℝ) : ℂ)) (Ici 1) := by
    simpa [mul_comm] using (locallyIntegrableOn_mul_sum_Icc
      (c := fun j => ((NT0376Work.dk k j : ℝ) : ℂ))
      (m := 1) zero_le_one (locallyIntegrableOn_const (1 : ℂ)))
  have hmainR : LocallyIntegrableOn
      (fun t : ℝ => t * P.eval (Real.log t)) (Ici 1) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ici
    exact continuousOn_id.mul
      (P.continuous.continuousOn.comp
        (Real.continuousOn_log.mono (by
          intro t ht
          exact (zero_lt_one.trans_le ht).ne')) (by intro t ht; exact Set.mem_univ _))
  have hmain : LocallyIntegrableOn
      (fun t : ℝ => ((t * P.eval (Real.log t) : ℝ) : ℂ)) (Ici 1) := by
    intro x hx
    obtain ⟨u, hu, hi⟩ := hmainR x hx
    exact ⟨u, hu, hi.ofReal⟩
  apply hsum.sub hmain |>.congr
  filter_upwards with t
  simp only [NT0376Work.Dk]
  push_cast
  rfl

theorem general_power_saving_complex (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
      (fun x : ℝ => ((NT0376Work.Dk k x -
        x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
        (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)) := by
  obtain ⟨P, hdeg, hO⟩ := general_power_saving k hk
  refine ⟨P, hdeg, ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with x hx
  simpa only [Complex.norm_real] using hx

theorem polynomial_moment_integrable (P : Polynomial ℝ) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun t : ℝ =>
      P.eval (Real.log t) * t ^ (-(1 + h))) (Ioi 1) := by
  have hsum : (fun t : ℝ => P.eval (Real.log t) * t ^ (-(1 + h))) =
      (fun t : ℝ => ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (Real.log t ^ n * t ^ (-(1 + h)))) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsum]
  apply integrable_finset_sum
  intro n hn
  exact ((integrableOn_log_pow_mul_rpow_neg n
    (by linarith : 1 < 1 + h)).mono_set Ioi_subset_Ici_self).const_mul _

theorem main_mellin_integrable (P : Polynomial ℝ) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun t : ℝ =>
      (((t * P.eval (Real.log t) : ℝ) : ℂ)) *
        (t : ℂ) ^ (-((((1 + h : ℝ) : ℂ)) + 1))) (Ioi 1) := by
  have hi : IntegrableOn (fun t : ℝ =>
      ((P.eval (Real.log t) * t ^ (-(1 + h)) : ℝ) : ℂ)) (Ioi 1) :=
    (polynomial_moment_integrable P hh).ofReal
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow htpos.le]
  rw [show -(((1 + h : ℝ) : ℂ) + 1) = (-1 : ℂ) + (-(1 + h : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.cpow_add _ _ (by exact_mod_cast htpos.ne'), Complex.cpow_neg_one]
  push_cast
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  field_simp [htne]

theorem main_mellin_principal_part (P : Polynomial ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t in Ioi (1 : ℝ),
      (((t * P.eval (Real.log t) : ℝ) : ℂ)) *
        (t : ℂ) ^ (-((((1 + h : ℝ) : ℂ)) + 1))) =
      ((∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) := by
  have hi : IntegrableOn (fun t : ℝ =>
      ((P.eval (Real.log t) * t ^ (-(1 + h)) : ℝ) : ℂ)) (Ioi 1) :=
    (polynomial_moment_integrable P hh).ofReal
  have heq : (∫ t in Ioi (1 : ℝ),
      (((t * P.eval (Real.log t) : ℝ) : ℂ)) *
        (t : ℂ) ^ (-((((1 + h : ℝ) : ℂ)) + 1))) =
      (∫ t in Ioi (1 : ℝ),
        ((P.eval (Real.log t) * t ^ (-(1 + h)) : ℝ) : ℂ)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    rw [Complex.ofReal_cpow htpos.le]
    rw [show -(((1 + h : ℝ) : ℂ) + 1) = (-1 : ℂ) +
        (-(1 + h : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.cpow_add _ _ (by exact_mod_cast htpos.ne'), Complex.cpow_neg_one]
    push_cast
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    field_simp [htne]
  rw [heq]
  calc
    _ = (((∫ t in Ioi (1 : ℝ),
        P.eval (Real.log t) * t ^ (-(1 + h) : ℝ)) : ℝ) : ℂ) := by
          exact integral_ofReal
    _ = _ := by
      rw [NT0377MellinIdentity.polynomial_principal_part P hh]
      push_cast
      rfl

theorem abel_split_for_power_saving (k : ℕ) (hk : 2 ≤ k)
    (P : Polynomial ℝ)
    (hO : (fun x : ℝ => ((NT0376Work.Dk k x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)))
    {h : ℝ} (hh : 0 < h) :
    riemannZeta ((1 + h : ℝ) : ℂ) ^ k =
      ((1 + h : ℝ) : ℂ) *
        (((∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) +
        ∫ t in Ioi (1 : ℝ),
          ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ) *
            (t : ℂ) ^ (-((((1 + h : ℝ) : ℂ)) + 1))) := by
  let E : ℝ → ℂ := fun t =>
    ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ)
  have hθ : 1 - (2 * (k : ℝ))⁻¹ < (1 + h : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : 0 < (2 * (k : ℝ))⁻¹ := by positivity
    linarith
  have hsumm := NT0377PerronBridge.dk_lseries_summable k (by omega)
    (s := ((1 + h : ℝ) : ℂ)) (by simp; linarith)
  have hid := PanPan_P437_Ex2.MellinBridge.LSeries_eq_main_mellin_add_error
    (f := fun n => ((NT0377PerronBridge.dk k n : ℕ) : ℂ))
    (M := fun t => ((t * P.eval (Real.log t) : ℝ) : ℂ))
    (E := E) (r := 1 + h / 2) (θ := 1 - (2 * (k : ℝ))⁻¹)
    (s := ((1 + h : ℝ) : ℂ)) (by linarith) (by simp; linarith)
    hsumm (partial_sum_bigO k (by omega) (h / 2) (by linarith))
    (by
      intro t ht
      dsimp [E]
      have heq : (∑ j ∈ Icc 1 ⌊t⌋₊,
          ((NT0377PerronBridge.dk k j : ℕ) : ℂ)) =
          ((NT0376Work.Dk k t : ℝ) : ℂ) := by
        simp only [NT0376Work.Dk]
        push_cast
        apply Finset.sum_congr rfl
        intro j hj
        rw [dk_eq_work]
      rw [heq]
      push_cast
      ring)
    (main_mellin_integrable P hh)
    (residual_locallyIntegrableOn k P) hO hθ
  rw [NT0377PerronBridge.dk_lseries k (by omega) (by simp; linarith)] at hid
  rw [main_mellin_principal_part P hh] at hid
  exact hid

private noncomputable def supportedResidual (k : ℕ) (P : Polynomial ℝ) : ℝ → ℂ :=
  (Ici (1 : ℝ)).indicator (fun t =>
    ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ))

theorem supportedResidual_locallyIntegrableOn (k : ℕ) (P : Polynomial ℝ) :
    LocallyIntegrableOn (supportedResidual k P) (Ioi 0) := by
  apply (locallyIntegrableOn_iff isLocallyClosed_Ioi).2
  intro K hK hcomp
  rw [supportedResidual, integrableOn_indicator_iff measurableSet_Ici]
  have hcompact : IsCompact ((Ici (1 : ℝ)) ∩ K) :=
    hcomp.inter_left isClosed_Ici
  exact (residual_locallyIntegrableOn k P).integrableOn_compact_subset
    (by intro t ht; exact ht.1) hcompact

theorem supportedResidual_analyticAt_one (k : ℕ) (hk : 2 ≤ k)
    (P : Polynomial ℝ)
    (hO : (fun x : ℝ => ((NT0376Work.Dk k x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹))) :
    AnalyticAt ℂ (fun s : ℂ => mellin (supportedResidual k P) (-s)) 1 := by
  let θ : ℝ := 1 - (2 * (k : ℝ))⁻¹
  have hθ : θ < 1 := by
    dsimp [θ]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : 0 < (2 * (k : ℝ))⁻¹ := by positivity
    linarith
  have htop : supportedResidual k P =O[atTop] (fun t : ℝ => t ^ θ) := by
    apply hO.congr'
    · filter_upwards [eventually_ge_atTop 1] with t ht
      simp [supportedResidual, ht]
    · exact Filter.EventuallyEq.rfl
  have hzero : supportedResidual k P =ᶠ[𝓝[>] 0]
      (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp [supportedResidual, not_le.mpr ht.2]
  have hd : DifferentiableOn ℂ
      (fun s : ℂ => mellin (supportedResidual k P) (-s))
      {s : ℂ | θ < s.re} := by
    intro s hs
    exact PanPan_P437_Ex2.MellinBridge.differentiableAt_mellin_neg_of_powerSaving
      (supportedResidual_locallyIntegrableOn k P) htop hzero hs |>.differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by simpa using hθ))

theorem residual_integral_eq_mellin (k : ℕ) (P : Polynomial ℝ) {h : ℝ} :
    (∫ t in Ioi (1 : ℝ),
      ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-((((1 + h : ℝ) : ℂ)) + 1))) =
      mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ)) := by
  rw [mellin]
  have hfun : (fun t : ℝ => (t : ℂ) ^ (-((1 + h : ℝ) : ℂ) - 1) •
      supportedResidual k P t) =
      (Ici (1 : ℝ)).indicator (fun t : ℝ =>
        (t : ℂ) ^ (-((1 + h : ℝ) : ℂ) - 1) *
          ((NT0376Work.Dk k t - t * P.eval (Real.log t) : ℝ) : ℂ)) := by
    funext t
    by_cases ht : 1 ≤ t
    · simp [supportedResidual, ht, smul_eq_mul]
    · simp [supportedResidual, ht]
  rw [hfun]
  rw [setIntegral_indicator measurableSet_Ici]
  rw [show Set.Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 by
    ext t
    constructor
    · exact fun ht => ht.2
    · intro ht
      change 0 < t ∧ 1 ≤ t
      exact ⟨zero_lt_one.trans_le ht, ht⟩]
  rw [integral_Ici_eq_integral_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_comm]
  congr 1
  push_cast
  ring

theorem abel_pole_identity (k : ℕ) (hk : 2 ≤ k)
    (P : Polynomial ℝ)
    (hO : (fun x : ℝ => ((NT0376Work.Dk k x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)))
    {h : ℝ} (hh : 0 < h) :
    riemannZeta ((1 + h : ℝ) : ℂ) ^ k =
      ((1 + h : ℝ) : ℂ) *
        (((∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) +
          mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ))) := by
  rw [← residual_integral_eq_mellin k P]
  exact abel_split_for_power_saving k hk P hO hh

private noncomputable def realMellinError (k : ℕ) (P : Polynomial ℝ) (h : ℝ) : ℝ :=
  (mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ))).re

theorem realMellinError_analyticAt_zero (k : ℕ) (hk : 2 ≤ k)
    (P : Polynomial ℝ)
    (hO : (fun x : ℝ => ((NT0376Work.Dk k x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹))) :
    AnalyticAt ℝ (realMellinError k P) 0 := by
  have ha := (supportedResidual_analyticAt_one k hk P hO).re_ofReal
  have hshift : AnalyticAt ℝ (fun h : ℝ => (1 : ℝ) + h) 0 := by fun_prop
  exact ha.comp_of_eq hshift (by norm_num)

theorem real_scaled_pole_identity (k : ℕ) (hk : 2 ≤ k)
    (P : Polynomial ℝ) (hdeg : P.natDegree < k)
    (hO : (fun x : ℝ => ((NT0376Work.Dk k x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)))
    {h : ℝ} (hh : 0 < h) :
    (1 + h * NT0377PoleAlgebra.realRegular (1 + h)) ^ k =
      (1 + h) *
        ((∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1)) +
          h ^ k * realMellinError k P h) := by
  have hhne : h ≠ 0 := ne_of_gt hh
  have hzeta : ((h : ℂ) * riemannZeta ((1 + h : ℝ) : ℂ)) =
      1 + (h : ℂ) *
        LeanNTBench.AnalyticNumberTheory.zetaRegularPart ((1 + h : ℝ) : ℂ) := by
    have hsne : ((1 + h : ℝ) : ℂ) ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith
    rw [LeanNTBench.AnalyticNumberTheory.zetaRegularPart_of_ne_one hsne]
    have hsub : (((1 + h : ℝ) : ℂ) - 1) = (h : ℂ) := by push_cast; ring
    rw [hsub]
    field_simp [show (h : ℂ) ≠ 0 by exact_mod_cast hhne]
    ring
  have hid := abel_pole_identity k hk P hO hh
  have hprincipal := NT0377MellinIdentity.scale_principal_part P k hdeg hhne
  have hscaleC : (h : ℂ) ^ k *
      ((∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) =
      ((∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1)) : ℂ) := by
    exact_mod_cast hprincipal
  have hc : (1 + (h : ℂ) *
      LeanNTBench.AnalyticNumberTheory.zetaRegularPart ((1 + h : ℝ) : ℂ)) ^ k =
      ((1 + h : ℝ) : ℂ) *
        (((∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1)) : ℂ) +
          (h : ℂ) ^ k * mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ))) := by
    calc
      _ = (h : ℂ) ^ k * riemannZeta ((1 + h : ℝ) : ℂ) ^ k := by
        rw [← mul_pow, hzeta]
      _ = (h : ℂ) ^ k * (((1 + h : ℝ) : ℂ) *
          (((∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) +
            mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ)))) :=
        congrArg _ hid
      _ = _ := by
        calc
          _ = ((1 + h : ℝ) : ℂ) *
              ((h : ℂ) ^ k *
                (((∑ n ∈ Finset.range (P.natDegree + 1),
                  P.coeff n * (n.factorial : ℝ) / h ^ (n + 1)) : ℂ) +
                  mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ)))) := by ring
          _ = _ := by rw [mul_add, hscaleC]
  have hsne : ((1 + h : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have him : (LeanNTBench.AnalyticNumberTheory.zetaRegularPart
      ((1 + h : ℝ) : ℂ)).im = 0 := by
    rw [LeanNTBench.AnalyticNumberTheory.zetaRegularPart_of_ne_one hsne]
    have hsub : (((1 + h : ℝ) : ℂ) - 1) = (h : ℂ) := by push_cast; ring
    rw [hsub]
    simpa using (riemannZeta_im_eq_zero_of_one_lt
      (by linarith : 1 < 1 + h))
  have hreg : LeanNTBench.AnalyticNumberTheory.zetaRegularPart
      ((1 + h : ℝ) : ℂ) =
      (NT0377PoleAlgebra.realRegular (1 + h) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him
  rw [hreg] at hc
  have hreal := congrArg Complex.re hc
  have hright :
      (((∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1)) : ℂ) +
          (h : ℂ) ^ k * mellin (supportedResidual k P) (-((1 + h : ℝ) : ℂ))).re =
      (∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1)) +
          h ^ k * realMellinError k P h := by
    rw [Complex.add_re]
    have hsumre :
      (∑ n ∈ Finset.range (P.natDegree + 1),
          ((P.coeff n : ℂ) * (n.factorial : ℂ) *
            (h : ℂ) ^ (k - n - 1))).re =
      ∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro n hn
      norm_cast
    have hcastsum :
        (∑ n ∈ Finset.range (P.natDegree + 1),
          (P.coeff n : ℂ) * (n.factorial : ℂ) *
            (h : ℂ) ^ (k - n - 1)) =
        (∑ n ∈ Finset.range (P.natDegree + 1),
          ((P.coeff n * (n.factorial : ℝ) * h ^ (k - n - 1) : ℝ) : ℂ)) := by
      push_cast
      rfl
    change (∑ n ∈ Finset.range (P.natDegree + 1),
      (P.coeff n : ℂ) * (n.factorial : ℂ) *
        (h : ℂ) ^ (k - n - 1)).re + _ = _ at *
    rw [hsumre]
    rw [show (h : ℂ) ^ k = ((h ^ k : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, realMellinError]
  convert hreal using 1
  · norm_cast
  · rw [Complex.re_ofReal_mul]
    rw [hright]

theorem cubic_polynomial_identification (P : Polynomial ℝ)
    (hdeg : P.natDegree = 2)
    (hO : (fun x : ℝ => ((NT0376Work.Dk 3 x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (3 : ℝ))⁻¹))) :
    ∀ y : ℝ, P.eval y =
      y ^ 2 / 2 + (3 * Real.eulerMascheroniConstant - 1) * y +
        3 * Real.eulerMascheroniConstant ^ 2 -
        3 * Real.eulerMascheroniConstant -
        3 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 + 1 := by
  have hid : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 + h * NT0377PoleAlgebra.realRegular (1 + h)) ^ 3 =
        (1 + h) * (2 * P.coeff 2 + P.coeff 1 * h + P.coeff 0 * h ^ 2 +
          h ^ 3 * realMellinError 3 P h) := by
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hs := real_scaled_pole_identity 3 (by omega) P (by omega) hO hh
    rw [hdeg] at hs
    norm_num [Finset.sum_range_succ] at hs
    convert hs using 1 <;> ring
  have hc := NT0377PoleAlgebra.cubic_coefficients_of_eventual_pole_identity
    (2 * P.coeff 2) (P.coeff 1) (P.coeff 0) (realMellinError 3 P)
    (realMellinError_analyticAt_zero 3 (by omega) P hO) hid
  intro y
  rw [Polynomial.eval_eq_sum_range, hdeg]
  norm_num [Finset.sum_range_succ]
  rcases hc with ⟨hc2, hc1, hc0⟩
  rw [show P.coeff 2 = 1 / 2 by linarith, hc1, hc0]
  ring

theorem quartic_polynomial_identification (P : Polynomial ℝ)
    (hdeg : P.natDegree = 3)
    (hO : (fun x : ℝ => ((NT0376Work.Dk 4 x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (4 : ℝ))⁻¹))) :
    ∀ y : ℝ, P.eval y =
      y ^ 3 / 6 + (4 * Real.eulerMascheroniConstant - 1) * y ^ 2 / 2 +
      (6 * Real.eulerMascheroniConstant ^ 2 - 4 * Real.eulerMascheroniConstant -
        4 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 + 1) * y +
      4 * Real.eulerMascheroniConstant ^ 3 -
        6 * Real.eulerMascheroniConstant ^ 2 + 4 * Real.eulerMascheroniConstant - 1 -
        12 * Real.eulerMascheroniConstant *
          LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 +
        4 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 +
        2 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 2 := by
  have hid : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 + h * NT0377PoleAlgebra.realRegular (1 + h)) ^ 4 =
        (1 + h) * (6 * P.coeff 3 + 2 * P.coeff 2 * h +
          P.coeff 1 * h ^ 2 + P.coeff 0 * h ^ 3 +
          h ^ 4 * realMellinError 4 P h) := by
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hs := real_scaled_pole_identity 4 (by omega) P (by omega) hO hh
    rw [hdeg] at hs
    norm_num [Finset.sum_range_succ] at hs
    convert hs using 1 <;> ring
  have hc := NT0377PoleAlgebra.quartic_coefficients_of_eventual_pole_identity
    (6 * P.coeff 3) (2 * P.coeff 2) (P.coeff 1) (P.coeff 0)
    (realMellinError 4 P)
    (realMellinError_analyticAt_zero 4 (by omega) P hO) hid
  intro y
  rw [Polynomial.eval_eq_sum_range, hdeg]
  norm_num [Finset.sum_range_succ]
  rcases hc with ⟨hc3, hc2, hc1, hc0⟩
  rw [show P.coeff 3 = 1 / 6 by linarith,
    show P.coeff 2 = (4 * Real.eulerMascheroniConstant - 1) / 2 by linarith,
    hc1, hc0]
  ring

theorem power_saving_isLittleO (k : ℕ) (hk : 2 ≤ k) :
    (fun x : ℝ => x ^ (1 - (2 * (k : ℝ))⁻¹)) =o[atTop]
      (fun x : ℝ => x) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ : 0 < (2 * (k : ℝ))⁻¹ := by positivity
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_ne_atTop 0] with x hx
    exact fun hzero => (hx hzero).elim
  · apply (tendsto_rpow_neg_atTop hδ).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_sub hx]
    rw [Real.rpow_one]
    rw [show (-(2 * (k : ℝ))⁻¹) =
      (1 - (2 * (k : ℝ))⁻¹) - 1 by ring]
    rw [Real.rpow_sub hx, Real.rpow_one]
    rw [Real.rpow_sub hx, Real.rpow_one]

theorem cubic_explicit_asymptotic :
    (fun x : ℝ => NT0376Work.Dk 3 x - x *
      ((Real.log x) ^ 2 / 2 +
        (3 * Real.eulerMascheroniConstant - 1) * Real.log x +
        3 * Real.eulerMascheroniConstant ^ 2 -
        3 * Real.eulerMascheroniConstant -
        3 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 + 1))
      =o[atTop] (fun x : ℝ => x) := by
  obtain ⟨P, hdeg, hO⟩ := general_power_saving 3 (by omega)
  have hOc : (fun x : ℝ => ((NT0376Work.Dk 3 x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (3 : ℝ))⁻¹)) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC] with x hx
    simpa only [Complex.norm_real] using hx
  have hP := cubic_polynomial_identification P hdeg hOc
  exact (hO.congr_left (fun x => by rw [hP])).trans_isLittleO
    (power_saving_isLittleO 3 (by omega))

theorem quartic_explicit_asymptotic :
    (fun x : ℝ => NT0376Work.Dk 4 x - x *
      ((Real.log x) ^ 3 / 6 +
        (4 * Real.eulerMascheroniConstant - 1) * (Real.log x) ^ 2 / 2 +
        (6 * Real.eulerMascheroniConstant ^ 2 - 4 * Real.eulerMascheroniConstant -
          4 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 + 1) * Real.log x +
        4 * Real.eulerMascheroniConstant ^ 3 -
        6 * Real.eulerMascheroniConstant ^ 2 + 4 * Real.eulerMascheroniConstant - 1 -
        12 * Real.eulerMascheroniConstant *
          LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 +
        4 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1 +
        2 * LeanNTBench.AnalyticNumberTheory.stieltjesConstant 2))
      =o[atTop] (fun x : ℝ => x) := by
  obtain ⟨P, hdeg, hO⟩ := general_power_saving 4 (by omega)
  have hOc : (fun x : ℝ => ((NT0376Work.Dk 4 x -
      x * P.eval (Real.log x) : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (1 - (2 * (4 : ℝ))⁻¹)) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC] with x hx
    simpa only [Complex.norm_real] using hx
  have hP := quartic_polynomial_identification P hdeg hOc
  exact (hO.congr_left (fun x => by rw [hP])).trans_isLittleO
    (power_saving_isLittleO 4 (by omega))

end NT0377MellinActual


namespace PanPan_P437_Ex2



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- The generalized divisor function `d_k(n)` with the book's 1-indexing:
`d₁(n) = 1`, and for `k ≥ 1`, `d_{k+1}(n) = ∑_{l ∣ n} d_k(l)`; in particular
`d₂ = d` is the ordinary divisor count.  Honest recursive definition via Dirichlet
convolution with the constant‑`1` function (`dk 0` is the unused all‑`1` unit). -/
noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

/-- The ordinary divisor function `d(n) = d₂(n)` = number of divisors of `n`. -/
noncomputable def dDiv (n : ℕ) : ℕ := n.divisors.card

/-- The summatory divisor function `D(x) = ∑_{n≤x} d(n)`, `x ≥ 1`. -/
noncomputable def D (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dDiv n : ℝ)

/-- The general summatory divisor function `D_k(x) = ∑_{n≤x} d_k(n)`. -/
noncomputable def Dk (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

/-- The general divisor-problem remainder `Δ_k(x) = D_k(x) − x P_k(log x)`,
with `P_k` the degree-`(k−1)` main polynomial (carried as a parameter). -/
noncomputable def DeltaK (Pk : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := Dk k x - x * Pk (Real.log x)


/- ═══════════════ P437, 习题2 — Perron + main polynomial (Chapter 27) ═══════════════ -/

namespace P437_Ex2


private theorem dk_eq_actual_work (k n : ℕ) :
    dk k n = NT0376Work.dk k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one => rfl
  | more k ih₁ ih₂ =>
      simp only [dk, NT0376Work.dk]
      apply Finset.sum_congr rfl
      intro l hl
      exact ih₂ l

private theorem Dk_eq_actual_work (k : ℕ) (x : ℝ) :
    Dk k x = NT0376Work.Dk k x := by
  unfold Dk NT0376Work.Dk
  apply Finset.sum_congr rfl
  intro n hn
  rw [dk_eq_actual_work]

private theorem dk_eq_perron (k n : ℕ) :
    dk k n = NT0377PerronBridge.dk k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one => rfl
  | more k ih₁ ih₂ =>
      simp only [dk, NT0377PerronBridge.dk]
      apply Finset.sum_congr rfl
      intro l hl
      exact ih₂ l

private theorem Dk_eq_perron (k : ℕ) (x : ℝ) :
    Dk k x = NT0377PerronBridge.DkLocal k x := by
  unfold Dk NT0377PerronBridge.DkLocal
  apply Finset.sum_congr rfl
  intro n hn
  rw [dk_eq_perron]

private theorem Dk_one_eq_floor (x : ℝ) :
    Dk 1 x = (⌊x⌋₊ : ℝ) := by
  simp [Dk, dk]

private theorem one_remainder_isLittleO :
    (fun x : ℝ => Dk 1 x - x) =o[atTop] (fun x : ℝ => x) := by
  have hO : (fun x : ℝ => Dk 1 x - x)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Dk_one_eq_floor]
    have hlo := Nat.floor_le hx
    have hhi := Nat.lt_floor_add_one x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    rw [abs_le]
    constructor <;> linarith
  exact hO.trans_isLittleO (by
    simpa only [id_eq] using
      (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)))


/-- (P437, 习题2(a)).  *With `D_k` as above, `b > 1`, `T ≥ 2`, and `x` a half-odd
integer, for every `ε > 0` the truncated Perron formula represents `D_k(x)`:*
`D_k(x) = (2πi)^{-1} ∫_{b−iT}^{b+iT} ζ(s)^k x^s s^{-1} ds + O(x^{1+ε} T^{-1})`.
The displayed error requires `b ≤ 1 + ε`; the source's unrestricted `b > 1`
does not imply an error of this order. -/
theorem statement_a (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) (ε : ℝ) (hε : 0 < ε)
    (hbε : b ≤ 1 + ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ (x : ℝ), 1 ≤ x →
      (∃ m : ℕ, x = (m : ℝ) + 1 / 2) →
      ‖((Dk k x : ℂ))
          - (1 / (2 * Real.pi * Complex.I))
              * ∫ t in (-T)..T,
                  riemannZeta ((b : ℂ) + t * Complex.I) ^ k
                    * (x : ℂ) ^ ((b : ℂ) + t * Complex.I)
                    / ((b : ℂ) + t * Complex.I) * Complex.I‖
        ≤ C * (x ^ (1 + ε) / T) := by
  simpa only [Dk_eq_perron] using
    (NT0377PerronBridge.statement_a_local k hk b hb ε hε hbε)

/-- (P437, 习题2(b)).  *There is a polynomial `P_k(y)` of degree `k−1` such that for
all `x > 0`, `D_k(x) = x P_k(log x) + Δ_k(x)` with `Δ_k(x) = o(x)`* (the residue
polynomial makes the remainder a genuine sublinear error term). -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Pk : ℝ → ℝ) (degPk : Polynomial ℝ),
      degPk.natDegree = k - 1 ∧ (∀ y : ℝ, Pk y = degPk.eval y) ∧
      (∀ x : ℝ, 0 < x → Dk k x = x * Pk (Real.log x) + DeltaK Pk k x) ∧
      (fun x : ℝ => DeltaK Pk k x) =o[atTop] (fun x : ℝ => x) := by
  by_cases hk1 : k = 1
  · subst k
    refine ⟨fun _ => 1, Polynomial.C 1, by simp, by simp, ?_, ?_⟩
    · intro x hx
      simp [DeltaK]
    · simpa [DeltaK] using one_remainder_isLittleO
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨P, hdeg, hO⟩ := NT0377MellinActual.general_power_saving k hk2
    refine ⟨fun y => P.eval y, P, hdeg, fun y => rfl, ?_, ?_⟩
    · intro x hx
      simp [DeltaK]
    · have hsmall := hO.trans_isLittleO
        (NT0377MellinActual.power_saving_isLittleO k hk2)
      simpa only [DeltaK, Dk_eq_actual_work] using hsmall

/-- (P437, 习题2(c)).  *The certain explicit case `k = 2`: the Dirichlet divisor
theorem* `D₂(x) = ∑_{n≤x} d(n) = x(log x + 2γ − 1) + O(√x)`, with `γ` the
Euler–Mascheroni constant.

The k = 3 and k = 4 main polynomials from the same source part are stated
below using the actual Stieltjes constants, with the DLMF alternating-sign
convention. This target retains the existing k = 2 error bound. -/
theorem statement_c :
    (fun x : ℝ => D x - x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1))
      =O[atTop] (fun x : ℝ => Real.sqrt x) := by
  have hbase := NT0376Final.base_real_asymptotic
  convert hbase using 1
  · funext x
    simp only [NT0376Final.basePolynomial, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have hD : D x = NT0376Work.Dk 2 x := by
      simp [D, dDiv, NT0376Work.Dk, NT0376Work.dk]
    rw [hD]
    ring
  · funext x
    rw [Real.sqrt_eq_rpow]


/-- The degree-two main polynomial of D₃. The Stieltjes convention is
ζ(1+z) = z⁻¹ + γ − γ₁ z + γ₂ z²/2 + ⋯. -/
noncomputable def P3 (y : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let γ₁ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1
  y ^ 2 / 2 + (3 * γ - 1) * y + 3 * γ ^ 2 - 3 * γ - 3 * γ₁ + 1

/-- The degree-three main polynomial of D₄, in the same Stieltjes convention. -/
noncomputable def P4 (y : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let γ₁ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 1
  let γ₂ := LeanNTBench.AnalyticNumberTheory.stieltjesConstant 2
  y ^ 3 / 6 + (4 * γ - 1) * y ^ 2 / 2 +
    (6 * γ ^ 2 - 4 * γ - 4 * γ₁ + 1) * y +
    4 * γ ^ 3 - 6 * γ ^ 2 + 4 * γ - 1 - 12 * γ * γ₁ + 4 * γ₁ + 2 * γ₂

/-- P437 Exercise 2(c), the explicit degree-two main term of D₃.
The o(x) assertion identifies this polynomial as the main polynomial from (b),
not merely an unrelated expression in named constants. -/
theorem statement_c_three :
    (fun x : ℝ => DeltaK P3 3 x) =o[atTop] (fun x : ℝ => x) := by
  simpa only [DeltaK, Dk_eq_actual_work, P3] using
    NT0377MellinActual.cubic_explicit_asymptotic

/-- P437 Exercise 2(c), the explicit degree-three main term of D₄. -/
theorem statement_c_four :
    (fun x : ℝ => DeltaK P4 4 x) =o[atTop] (fun x : ℝ => x) := by
  simpa only [DeltaK, Dk_eq_actual_work, P4] using
    NT0377MellinActual.quartic_explicit_asymptotic

end P437_Ex2

end PanPan.FoundationsAnalyticNT

end PanPan_P437_Ex2
