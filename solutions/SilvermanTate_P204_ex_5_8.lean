/- @problem
id:          NT-0407
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P204.ex.5.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P204_ex_5_8.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/407
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ P204, Exercise 5.8 — gap principle for |p/q − β| ≤ 1/q³ ═══════════════ -/

namespace P204_ex_5_8

/-- A rational number `r = p/q` (in lowest terms, `q = r.den ≥ 1`) is a *solution* for `β` if it
satisfies the inequality `|p/q − β| ≤ 1/q³`.

FIDELITY: as in Exercise 5.7, the fraction `p/q` is taken in lowest terms, so `q = r.den`. -/
def IsSolution (β : ℝ) (r : ℚ) : Prop := |(r : ℝ) - β| ≤ 1 / (r.den : ℝ) ^ 3

private theorem rat_abs_sub_lower_bound (r r' : ℚ) (hne : r ≠ r') :
    1 / ((r.den : ℝ) * (r'.den : ℝ)) ≤ |(r : ℝ) - (r' : ℝ)| := by
  let d : ℤ := r.num * (r'.den : ℤ) - r'.num * (r.den : ℤ)
  have hq : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero r.den_nz
  have hq' : (0 : ℝ) < (r'.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero r'.den_nz
  have hform (x : ℚ) : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
    rw [Rat.cast_def]
  have heq : (r : ℝ) - (r' : ℝ) = (d : ℝ) / ((r.den : ℝ) * (r'.den : ℝ)) := by
    rw [hform r, hform r']
    dsimp [d]
    push_cast
    field_simp
  have hd : d ≠ 0 := by
    intro hz
    apply hne
    apply Rat.cast_injective (α := ℝ)
    have heq0 : (r : ℝ) - (r' : ℝ) = 0 := by
      rw [heq, hz]
      simp
    linarith
  have habs : (1 : ℝ) ≤ |(d : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hd)
  rw [heq, abs_div, abs_of_pos (mul_pos hq hq')]
  exact div_le_div_of_nonneg_right habs (le_of_lt (mul_pos hq hq'))

/-- **Silverman–Tate, Exercise 5.8(a).** Suppose that `p/q` and `p′/q′` are distinct solutions of
`|p/q − β| ≤ 1/q³` with `q′ ≥ q`. Then `q′ ≥ q²/2`.

FIDELITY: `q′ ≥ q²/2` is encoded in ℕ as `q² ≤ 2·q′`, which is equivalent. -/
theorem statement_a (β : ℝ) (r r' : ℚ) (hr : IsSolution β r) (hr' : IsSolution β r')
    (hne : r ≠ r') (hden : r.den ≤ r'.den) :
    r.den ^ 2 ≤ 2 * r'.den := by
  have hq : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero r.den_nz
  have hq' : (0 : ℝ) < (r'.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero r'.den_nz
  have hqle : (r.den : ℝ) ≤ (r'.den : ℝ) := by exact_mod_cast hden
  have hgap := rat_abs_sub_lower_bound r r' hne
  have habs : |(r : ℝ) - (r' : ℝ)| ≤ 2 / (r.den : ℝ) ^ 3 := by
    calc
      |(r : ℝ) - (r' : ℝ)| = |((r : ℝ) - β) + (β - (r' : ℝ))| := by congr 1 <;> ring
      _ ≤ |(r : ℝ) - β| + |β - (r' : ℝ)| := abs_add_le _ _
      _ ≤ 1 / (r.den : ℝ) ^ 3 + 1 / (r'.den : ℝ) ^ 3 := by
        rw [abs_sub_comm β (r' : ℝ)]
        exact add_le_add hr hr'
      _ ≤ 2 / (r.den : ℝ) ^ 3 := by
        have hpow : (r.den : ℝ) ^ 3 ≤ (r'.den : ℝ) ^ 3 := by gcongr
        have hinv : 1 / (r'.den : ℝ) ^ 3 ≤ 1 / (r.den : ℝ) ^ 3 := by
          exact one_div_le_one_div_of_le (by positivity) hpow
        calc
          1 / (r.den : ℝ) ^ 3 + 1 / (r'.den : ℝ) ^ 3 ≤
              1 / (r.den : ℝ) ^ 3 + 1 / (r.den : ℝ) ^ 3 :=
            add_le_add (le_refl _) hinv
          _ = 2 / (r.den : ℝ) ^ 3 := by ring
  have hmul := (div_le_iff₀ (mul_pos hq hq')).mp hgap
  have hmul' := (le_div_iff₀ (pow_pos hq 3)).mp habs
  have hstep : (r.den : ℝ) ^ 2 ≤ |(r : ℝ) - (r' : ℝ)| *
      ((r.den : ℝ) ^ 3 * (r'.den : ℝ)) := by
    calc
      (r.den : ℝ) ^ 2 = 1 * (r.den : ℝ) ^ 2 := by ring
      _ ≤ (|(r : ℝ) - (r' : ℝ)| * ((r.den : ℝ) * (r'.den : ℝ))) * (r.den : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = |(r : ℝ) - (r' : ℝ)| * ((r.den : ℝ) ^ 3 * (r'.den : ℝ)) := by ring
  have hstep' : |(r : ℝ) - (r' : ℝ)| * ((r.den : ℝ) ^ 3 * (r'.den : ℝ)) ≤
      2 * (r'.den : ℝ) := by
    calc
      _ = (|(r : ℝ) - (r' : ℝ)| * (r.den : ℝ) ^ 3) * (r'.den : ℝ) := by ring
      _ ≤ 2 * (r'.den : ℝ) := mul_le_mul_of_nonneg_right hmul' (le_of_lt hq')
  have : (r.den : ℝ) ^ 2 ≤ 2 * (r'.den : ℝ) := le_trans hstep hstep'
  exact_mod_cast this

/-- **Silverman–Tate, Exercise 5.8(b).** Suppose that `p₀/q₀, p₁/q₁, …, p_r/q_r` is a list of
distinct solutions of `|p/q − β| ≤ 1/q³` with `4 ≤ q₀ ≤ q₁ ≤ ⋯ ≤ q_r`. Then `q_r ≥ 2^(2^r)`.

FIDELITY: the list is encoded as an injective function `s : Fin (N+1) → ℚ` (so the rationals are
pairwise distinct) whose denominators are monotone with `(s 0).den ≥ 4`; the book's index `r` is
`N` here. -/
theorem statement_b (β : ℝ) (N : ℕ) (s : Fin (N + 1) → ℚ)
    (hsol : ∀ i, IsSolution β (s i)) (hinj : Function.Injective s)
    (hmono : Monotone fun i => (s i).den) (h4 : 4 ≤ (s 0).den) :
    2 ^ 2 ^ N ≤ (s (Fin.last N)).den := by
  have hmain : ∀ i : Fin (N + 1),
      2 ^ (2 ^ (i : ℕ) + 1) ≤ (s i).den := by
    refine Fin.induction (motive := fun i => 2 ^ (2 ^ (i : ℕ) + 1) ≤ (s i).den) ?_ ?_
    · simpa using h4
    · intro i ih
      have hdistinct : s i.castSucc ≠ s i.succ := by
        intro heq
        have hidx := hinj heq
        have hidx_ne : i.castSucc ≠ i.succ := by
          intro heq'
          have hv := congrArg Fin.val heq'
          simp at hv
        exact hidx_ne hidx
      have hden := hmono (Fin.castSucc_le_succ i)
      have hrec := statement_a β (s i.castSucc) (s i.succ)
        (hsol i.castSucc) (hsol i.succ) hdistinct hden
      have hpow : (2 ^ (2 ^ (i : ℕ) + 1)) ^ 2 ≤ (s i.castSucc).den ^ 2 :=
        Nat.pow_le_pow_left ih 2
      have hpow' : 2 ^ (2 * (2 ^ (i : ℕ) + 1)) ≤ 2 * (s i.succ).den := by
        calc
          2 ^ (2 * (2 ^ (i : ℕ) + 1)) = (2 ^ (2 ^ (i : ℕ) + 1)) ^ 2 := by
            rw [Nat.mul_comm]
            rw [pow_mul]
          _ ≤ (s i.castSucc).den ^ 2 := hpow
          _ ≤ 2 * (s i.succ).den := hrec
      have hgoal : 2 * (2 ^ (2 ^ (i.succ : ℕ) + 1)) ≤ 2 * (s i.succ).den := by
        have hexp : 2 ^ (i.succ : ℕ) + 2 = 2 * (2 ^ (i : ℕ) + 1) := by
          simp [pow_succ]
          omega
        calc
          2 * (2 ^ (2 ^ (i.succ : ℕ) + 1)) =
              2 ^ (2 ^ (i.succ : ℕ) + 2) := by rw [pow_succ]; ring
          _ = 2 ^ (2 * (2 ^ (i : ℕ) + 1)) := by rw [hexp]
          _ ≤ 2 * (s i.succ).den := hpow'
      omega
  have hlast := hmain (Fin.last N)
  have hpow : 2 ^ (2 ^ N) ≤ 2 ^ (2 ^ N + 1) := by
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
  exact le_trans hpow hlast

end P204_ex_5_8
