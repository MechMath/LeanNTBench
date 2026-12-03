/- @problem
id:          NT-0376
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P436.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P436_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/385
upstream:
reviewed_by:
defects:
-/
import Mathlib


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

namespace PanPan_P436_Ex1
namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

noncomputable def Dk (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

noncomputable def DeltaK (Pk : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Dk k x - x * Pk (Real.log x)

private theorem dk_eq_work (k n : ℕ) : dk k n = NT0376Work.dk k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one => rfl
  | more k ih₁ ih₂ =>
      simp only [dk, NT0376Work.dk]
      apply Finset.sum_congr rfl
      intro l hl
      exact ih₂ l

private theorem Dk_eq_work (k : ℕ) (x : ℝ) :
    Dk k x = NT0376Work.Dk k x := by
  unfold Dk NT0376Work.Dk
  apply Finset.sum_congr rfl
  intro n hn
  rw [dk_eq_work]

namespace P436_Ex1

theorem statement (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Pk : ℝ → ℝ) (degPk : Polynomial ℝ),
      degPk.natDegree = k - 1 ∧ (∀ y : ℝ, Pk y = degPk.eval y) ∧
      (fun x : ℝ => DeltaK Pk k x)
        =O[atTop] (fun x : ℝ => x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ (k - 2)) := by
  obtain ⟨P, hdeg, hO⟩ := NT0376Final.general_real_asymptotic k hk
  refine ⟨fun y => P.eval y, P, hdeg, fun y => rfl, ?_⟩
  convert hO using 1
  funext x
  simp only [DeltaK, Dk_eq_work]

end P436_Ex1
end PanPan.FoundationsAnalyticNT
end PanPan_P436_Ex1

