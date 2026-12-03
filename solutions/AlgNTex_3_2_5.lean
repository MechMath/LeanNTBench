/- @problem
id:          NT-9016
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 3.2.5
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_3_2_5.lean
status:      accepted
targets:     algNTex_3_2_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/80 https://github.com/ahhwuhu/LeanANT/pull/199
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_3_2_5

/-- Roth theorem statement -/
def RothTheorem : Prop :=
  ∀ (α : ℝ) (n : ℕ), n ≠ 1 →
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree = n →
    ∀ (ε : ℝ), 0 < ε → ∃ (c : ℝ), 0 < c ∧ ∀ (q : ℚ),
      c / (q.den : ℝ) ^ (2 + ε) < |α - (q : ℝ)|

open Filter
open scoped Topology

private theorem transcendental_of_liouvilleWith (h_roth : RothTheorem)
    {s α : ℝ} (hs : 2 < s) (hα : LiouvilleWith s α) : Transcendental ℚ α := by
  intro ha
  have hi := hα.irrational (by linarith)
  have hd : (minpoly ℚ α).natDegree ≠ 1 := by
    intro h
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hi ⟨q, hq⟩
  let u : ℝ := (s + 2) / 2
  let v : ℝ := (s + u) / 2
  have hu : 2 < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hvs : v < s := by dsimp [u, v]; linarith
  obtain ⟨c, hc, hcq⟩ := h_roth α _ hd ⟨ha, rfl⟩ (u - 2) (by linarith)
  have he : ∀ᶠ n : ℕ in atTop, 1 / c < (n : ℝ) ^ (v - u) :=
    ((tendsto_rpow_atTop (sub_pos.mpr huv)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨n, ⟨hn, hnc⟩, m, hne, hm⟩ :=
    ((eventually_gt_atTop 0).and he).and_frequently
      (hα.frequently_lt_rpow_neg hvs) |>.exists
  let q : ℚ := (m : ℚ) / n
  have hqn : q.den ≤ n := by
    apply Nat.le_of_dvd hn
    have hh := Rat.den_dvd m (n : ℤ)
    exact_mod_cast (show (q.den : ℤ) ∣ (n : ℤ) by simpa [q, Rat.divInt_eq_div] using hh)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hqcast : (q : ℝ) = (m : ℝ) / n := by simp [q]
  have hlow : c / (n : ℝ) ^ u < |α - (m : ℝ) / n| := by
    apply lt_of_le_of_lt _ (by simpa [hqcast] using hcq q)
    gcongr
  have hpow : (n : ℝ) ^ (-v) < c / (n : ℝ) ^ u := by
    apply (lt_div_iff₀ (Real.rpow_pos_of_pos hnp _)).mpr
    rw [← Real.rpow_add hnp, show -v + u = -(v - u) by ring, Real.rpow_neg hnp.le]
    exact (inv_lt_comm₀ (Real.rpow_pos_of_pos hnp _) hc).mpr (by simpa [one_div] using hnc)
  exact (hlow.trans (hm.trans hpow)).false

private theorem lacunary_liouvilleWith (f : ℕ → ℕ) (hf : StrictMono f)
    {s : ℝ} (hgrowth : ∀ n, s * (f n : ℝ) ≤ f (n + 1)) :
    LiouvilleWith s (∑' n, (1 / 2 : ℝ) ^ f n) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ha : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ f n) := hg.comp_injective hf.injective
  let a : ℝ := ∑' n, (1 / 2 : ℝ) ^ f n
  have ht (k : ℕ) : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ f (i + k)) :=
    ha.comp_injective (add_left_injective k)
  have htail (k : ℕ) : ∑' i, (1 / 2 : ℝ) ^ f (i + k) ≤
      2 * (1 / 2 : ℝ) ^ f k := by
    calc
      _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + f k) := by
        apply (ht k).tsum_le_tsum _
        · simpa [pow_add] using hg.mul_right ((1 / 2 : ℝ) ^ f k)
        · intro i
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hf.add_le_nat i k)
      _ = 2 * (1 / 2 : ℝ) ^ f k := by
        simp_rw [pow_add, tsum_mul_right]
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
  refine ⟨3, ?_⟩
  have hd : Tendsto (fun n => 2 ^ f n : ℕ → ℕ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))).comp
      hf.tendsto_atTop
  apply hd.frequently
  apply Filter.Eventually.frequently
  filter_upwards [] with n
  let m : ℤ := ∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ (f n - f i)
  have hm : (m : ℝ) / (2 ^ f n : ℕ) =
      ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ f i := by
    simp only [m, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hif : f i ≤ f n := hf.monotone (by simpa using Finset.mem_range.mp hi)
    rw [pow_sub₀ (2 : ℝ) (by norm_num) hif]
    simp
  have hsplit := ha.sum_add_tsum_nat_add (n + 1)
  have hpos : 0 < ∑' i, (1 / 2 : ℝ) ^ f (i + (n + 1)) :=
    (ht (n + 1)).tsum_pos (fun _ => by positivity) 0 (by positivity)
  refine ⟨m, ?_, ?_⟩
  · rw [hm]
    dsimp [a] at *
    linarith
  · rw [hm, abs_of_pos (by linarith : 0 < a - ∑ i ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) ^ f i)]
    have he : a - ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ f i =
        ∑' i, (1 / 2 : ℝ) ^ f (i + (n + 1)) := by dsimp [a]; linarith
    rw [he]
    have hp : (1 / 2 : ℝ) ^ f (n + 1) ≤ 1 / ((2 ^ f n : ℕ) : ℝ) ^ s := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [one_div, one_div, inv_pow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_natCast]
      apply inv_le_inv₀ (by positivity) (by positivity) |>.mpr
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simpa [mul_comm] using hgrowth n
    calc
      _ ≤ 2 * (1 / 2 : ℝ) ^ f (n + 1) := htail (n + 1)
      _ ≤ 2 / ((2 ^ f n : ℕ) : ℝ) ^ s := by simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)
      _ < 3 / ((2 ^ f n : ℕ) : ℝ) ^ s := by gcongr; norm_num

/-- We admit the Roth’s theorem, i.e. given $\alpha$, a real algebraic number of degree $n\ne1$,
 for any $\varepsilon > 0$, there is a positive constant $c=c(\alpha, \varepsilon)$ such that
  for all rational numbers $p/q$, $(p,q)=1$ and $q>0$,
  the inequality $|\alpha-\frac{p}{q}|>\frac{c(\alpha, \varepsilon)}{q^{2 + \varepsilon}}$ holds.
Show that, $\sum_{n=1}^{\infty}2^{-f(n)}$ is transcendental
when $$\lim_{n\rightarrow\infty}\frac{f(n+1)}{f(n)}>2.$$ -/
theorem algNTex_3_2_5
    (f : ℕ → ℕ) (r : ℝ)
    (h_limit : Filter.Tendsto (fun n => (f (n + 1) : ℝ) / (f n : ℝ)) Filter.atTop (nhds r))
    (hr : 2 < r)
    (h_roth : RothTheorem) :
    Transcendental ℚ (∑' n : ℕ, (2 : ℝ) ^ (- f n : ℤ)) := by
  let s : ℝ := (r + 2) / 2
  have hs : 2 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_limit.eventually (eventually_gt_nhds hsr))
  have hpos (n : ℕ) (hn : N ≤ n) : (0 : ℝ) < f n := by
    have hh := hN n hn
    have : f n ≠ 0 := by intro hz; simp [hz] at hh; linarith
    exact_mod_cast Nat.pos_of_ne_zero this
  have hgrow (n : ℕ) (hn : N ≤ n) : s * (f n : ℝ) < f (n + 1) := by
    have hh := (lt_div_iff₀ (hpos n hn)).mp (hN n hn)
    exact hh
  let g : ℕ → ℕ := fun n => f (n + N)
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h1 := hgrow (n + N) (by omega)
    have h2 := hpos (n + N) (by omega)
    have : (f (n + N) : ℝ) < f (n + N + 1) := by nlinarith
    dsimp [g]
    exact_mod_cast (show (f (n + N) : ℝ) < f (n + 1 + N) by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
  have hl : LiouvilleWith s (∑' n, (1 / 2 : ℝ) ^ g n) :=
    lacunary_liouvilleWith g hg (fun n => by
      simpa [g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (hgrow (n + N) (by omega)).le)
  let q : ℚ := ∑ i ∈ Finset.range N, (1 / 2 : ℚ) ^ f i
  have hq : (q : ℝ) = ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ f i := by simp [q]
  have hsum : Summable (fun n => (1 / 2 : ℝ) ^ f n) := by
    apply (summable_nat_add_iff N).mp
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp_injective hg.injective
  have heq : (∑' n, (1 / 2 : ℝ) ^ g n) + (q : ℝ) =
      ∑' n, (2 : ℝ) ^ (- f n : ℤ) := by
    rw [hq, add_comm, show (fun n => (1 / 2 : ℝ) ^ g n) =
      (fun n => (1 / 2 : ℝ) ^ f (n + N)) from rfl,
      hsum.sum_add_tsum_nat_add N]
    apply tsum_congr
    intro n
    simp [zpow_neg]
  rw [← heq]
  exact transcendental_of_liouvilleWith h_roth hs (hl.add_rat q)

end AlgNTex_3_2_5
