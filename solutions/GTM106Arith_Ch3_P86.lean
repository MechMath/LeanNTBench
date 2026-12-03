/- @problem
id:          NT-0178
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P86
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch3_P86.lean
status:      in-review
targets:     cor_6_4_a, cor_6_4_b, cor_6_4_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/188
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-! ===== coprime ===== -/
/-
NT0190CHARP enabler, 2026-10-21.
Characteristic-free division-polynomial coprimality. The elliptic-net/EDS proof
below is copied inline from solutions/GTM106_Ch3_Ex_3_8.lean, preserving its
attribution to Junyan Xu and David Angdinata (Mathlib PR #13155).
The nonsingularity replacement for the characteristic-zero cubic-separability
argument is new to this port. No characteristic assumption is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace NT0190CharP
/-
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/

/-!
# Port of the net-relation proof that `normEDS` is an elliptic sequence

This file ports the "net-relation" machinery of the elliptic-divisibility-sequence
development from **mathlib4 PR #13155**
(`Mathlib/NumberTheory/EllipticDivisibilitySequence.lean` at that PR's head),
authored by **Junyan Xu (`alreadydone`)** and **David Angdinata**. The mathematical
content, the proof strategy, and every certificate below are THEIR work; this file
only transcribes their `namespace EllSequence` block onto the installed
Mathlib v4.29.1 (adapting for API drift) and is *not* original work of
this repository.

The installed Mathlib already provides `IsEllSequence`, `normEDS`, `preNormEDS`,
`normEDS_odd`, `normEDS_even`, `normEDS_neg`, `map_normEDS`, etc., but leaves open the
TODO that `normEDS` satisfies `IsEllSequence`. The ported block is wrapped in a fresh
`namespace EDSPort` so that its local `IsEllSequence` / `Rel₃` definitions do not clash
with Mathlib's top-level `IsEllSequence` (to which they are definitionally equal).

The block is self-contained over a free sequence `W : ℤ → R` and culminates in
`EDSPort.of_oddRec_evenRec`. The final theorem `normEDS_isEllSequence` instantiates it
over the integral domain `MvPolynomial (Fin 3) ℤ` and transports to an arbitrary
`CommRing` via the evaluation homomorphism and `map_normEDS`, mirroring the transport
idiom used elsewhere in this repository.
-/

universe u v w

variable {R : Type u} [CommRing R] (W : ℤ → R)

open scoped nonZeroDivisors

namespace EDSPort

/-- The expression `W((m+n)/2) * W((m-n)/2)` is the basic building block of elliptic relations,
where integers `m` and `n` should have the same parity. -/
private def addMulSub (m n : ℤ) : R := W ((m + n).tdiv 2) * W ((m - n).tdiv 2)
/- Implementation note: we use `Int.tdiv _ 2` instead of `_ / 2` so that `(-m).tdiv 2 = -(m.tdiv 2)`
and lemmas like `addMulSub_neg_left` hold unconditionally, even though in the case we care about
(`m` and `n` both even or both odd) both are equal. -/

/-- The four-index elliptic relation, defined in terms of `addMulSub`,
featuring the three partitions of four indices into two pairs.
Intended to apply to four integers of the same parity. -/
private def rel₄ (a b c d : ℤ) : R :=
  addMulSub W a b * addMulSub W c d
    - addMulSub W a c * addMulSub W b d
    + addMulSub W a d * addMulSub W b c

/-- The defining property of elliptic nets in [Stange2011],
equivalent to a suitable valid (same-parity indices) `rel₄` relation,
but here only the first three indices enjoy symmetry under permutation,
while in `rel₄` all four indices can be freely permuted.

The order of the last two terms are changed and two signs are swapped compared to Stange's
paper to make the equivalence with elliptic relations unconditional (indepedent of W
being an odd function). This should also avoid peculiarities in characteristic 3. -/
def net (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r
    - W (p + r + s) * W (p - r) * W (q + s) * W q
    + W (q + r + s) * W (q - r) * W (p + s) * W p

variable {W} in
private lemma net_eq_rel₄ {p q r s : ℤ} :
    net W p q r s = rel₄ W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [net, rel₄, addMulSub, add_add_add_comm _ s, add_sub_add_comm, sub_self, add_zero,
    add_assoc, ← two_mul, add_sub_cancel_right, ← left_distrib, ← mul_sub_left_distrib,
    Int.mul_tdiv_cancel_left _ two_ne_zero]
  ring

/-- The three-index elliptic relation, obtained by
specializing to `d = 0` in the four-index relation. -/
def Rel₃ (m n r : ℤ) : Prop :=
  W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

/-- The proposition that a sequence indexed by integers is an elliptic sequence. -/
def IsEllSequence : Prop :=
  ∀ m n r : ℤ, Rel₃ W m n r

/-- The numerator of an invariant of an elliptic sequence, such that for each `s`,
`invarNum s n / invarDenom s n` is a constant independent of `n`. -/
def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

/-- The denominator of an invariant of an elliptic sequence. -/
def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

theorem invarNum_mul_invarDenom_of_net (net_eq_zero : ∀ p q r s, net W p q r s = 0) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  linear_combination (norm := (simp_rw [invarNum, invarDenom, net]; ring_nf))
    net_eq_zero m n s 0 * W m * W n * W (2 * s) ^ 2
      - (net_eq_zero m n s s * W (m - s) * W (n - s)
        + net_eq_zero (m - s) (n - s) s s * W (m + s) * W (n + s)
        - net_eq_zero (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

lemma net_add_sub_iff (m n : ℤ) :
    net W (m + n) m (m - n) n = 0 ↔
      W (2 * (m + n)) * W (m - n) * W m * W n =
        (W (2 * m + n) * W (2 * n) * W m - W (m + 2 * n) * W (2 * m) * W n) * W (m + n) := by
  rw [net]
  conv_rhs => rw [← sub_eq_zero]
  ring_nf


private lemma addMulSub_even (m n : ℤ) : addMulSub W (2 * m) (2 * n) = W (m + n) * W (m - n) := by
  simp_rw [addMulSub, ← left_distrib, ← mul_sub_left_distrib, Int.mul_tdiv_cancel_left _ two_ne_zero]

private lemma addMulSub_odd (m n : ℤ) :
    addMulSub W (2 * m + 1) (2 * n + 1) = W (m + n + 1) * W (m - n) := by
  have h k := Int.mul_tdiv_cancel_left k two_ne_zero
  rw [addMulSub, ← h (m + n + 1), ← h (m - n)]; congr <;> ring

private lemma addMulSub_self (zero : W 0 = 0) (m : ℤ) : addMulSub W m m = 0 := by
  rw [addMulSub, sub_self, Int.zero_tdiv, zero, mul_zero]

private lemma addMulSub_neg_left (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W (-m) n = addMulSub W m n := by
  simp_rw [addMulSub, ← neg_add', neg_add_eq_sub, ← neg_sub m, Int.neg_tdiv, neg]; ring

private lemma addMulSub_neg_right (m n : ℤ) : addMulSub W m (-n) = addMulSub W m n := by
  rw [addMulSub, addMulSub, mul_comm]; abel_nf

private lemma addMulSub_abs_left (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W |m| n = addMulSub W m n := by
  obtain h | h := abs_choice m <;> simp only [h, addMulSub_neg_left W neg]

private lemma addMulSub_abs_right (m n : ℤ) : addMulSub W m |n| = addMulSub W m n := by
  obtain h | h := abs_choice n <;> simp only [h, addMulSub_neg_right]

private lemma addMulSub_swap (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W m n = - addMulSub W n m := by
  rw [addMulSub, addMulSub, ← neg_sub, Int.neg_tdiv, neg]; ring_nf

private lemma rel₃_iff_rel₄_eq_zero (m n r : ℤ) :
    Rel₃ W m n r ↔ rel₄ W (2 * m) (2 * n) (2 * r) 0 = 0 := by
  rw [rel₄, ← mul_zero 2, Rel₃]
  simp_rw [addMulSub_even, add_zero, sub_zero]
  convert sub_eq_zero.symm using 2; ring

section transf

variable (a b c d : ℤ)

/-- The proposition that the four indices are all nonnegative and strictly decreasing. -/
def StrictAnti₄ : Prop := 0 ≤ d ∧ d < c ∧ c < b ∧ b < a

/-- The proposition that the four indices are of the same parity. -/
def HaveSameParity₄ : Prop :=
  a.negOnePow = b.negOnePow ∧ b.negOnePow = c.negOnePow ∧ c.negOnePow = d.negOnePow

/-- The average of four indices. -/
def avg₄ : ℤ := (a + b + c + d) / 2

namespace HaveSameParity₄
open Int Equiv

variable {W a b c d} (same : HaveSameParity₄ a b c d)

include same in
private lemma rel₄_eq_net : rel₄ W a b c d = net W ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d := by
  have h := @Int.two_mul_ediv_two_of_even
  rw [net_eq_rel₄, h, h, h]; · simp_rw [sub_add_cancel]
  all_goals simp only [← negOnePow_eq_iff, same.1, same.2.1, same.2.2]

include same in
lemma even_sum : Even (a + b + c + d) := by
  simp_rw [← negOnePow_eq_one_iff, negOnePow_add,
    same.1, same.2.1, same.2.2, units_mul_self, one_mul, units_mul_self]

include same in
lemma avg₄_add_avg₄ : avg₄ a b c d + avg₄ a b c d = a + b + c + d := by
  rw [← two_mul]; exact Int.mul_ediv_cancel' same.even_sum.two_dvd

include same in
lemma same₀₃ : a.negOnePow = d.negOnePow := by rw [same.1, same.2.1, same.2.2]

include same in
protected lemma abs : HaveSameParity₄ |a| |b| |c| |d| := by
  simpa only [HaveSameParity₄, negOnePow_abs] using same

lemma perm (σ : Perm (Fin 4)) :
    ∀ t : Fin 4 → ℤ, HaveSameParity₄ (t 0) (t 1) (t 2) (t 3) →
      HaveSameParity₄ (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) := by
  have h := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rintro t ⟨h₀₁, h₁₂, h₂₃⟩; fin_cases i
    exacts [⟨h₀₁.symm, h₀₁ ▸ h₁₂, h₂₃⟩, ⟨h₀₁ ▸ h₁₂, h₁₂.symm, h₁₂ ▸ h₂₃⟩,
      ⟨h₀₁, h₁₂ ▸ h₂₃, h₂₃.symm⟩]
  | one => exact fun _ ↦ id
  | mul σ τ _ _ ihσ ihτ =>
    intro t same; simp_rw [Perm.mul_apply]; exact ihτ (t ∘ σ) (ihσ _ same)

include same in
lemma six_le_of_strictAnti₄ (anti : StrictAnti₄ a b c d) : 6 ≤ a := by
  simp_rw [HaveSameParity₄, negOnePow_eq_iff] at same
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  rw [← add_two_le_iff_lt_of_even_sub] at hdc hcb hba
  · linarith
  exacts [same.1, same.2.1, same.2.2]

variable (W) in
/-- A hybrid product formed by one factor from an `addMulSub` and one from another `addMulSub`. -/
private def addMulSub₄ (a b c d : ℤ) : R := W ((a + b).tdiv 2) * W ((c - d).tdiv 2)

private lemma addMulSub₄_mul_addMulSub₄ :
    addMulSub₄ W a b c d * addMulSub₄ W c d a b = addMulSub W a b * addMulSub W c d := by
  simp_rw [addMulSub₄, addMulSub]; ring

/-! Preservation of `rel₄`, `HaveSameParity₄`, and `strictAnti₄` under the transformation
  `(a,b,c,d) ↦ (avg₄ a b c d - d, avg₄ a b c d - c, avg₄ a b c d - b, |avg₄ a b c d - a|)`. -/

include same in
private lemma addMulSub_transf :
    addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - c) = addMulSub₄ W a b c d ∧
      addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - b) = addMulSub₄ W a c b d ∧
      addMulSub W (avg₄ a b c d - d) |avg₄ a b c d - a| = addMulSub₄ W b c a d ∧
      addMulSub W (avg₄ a b c d - c) (avg₄ a b c d - b) = addMulSub₄ W a d b c ∧
      addMulSub W (avg₄ a b c d - c) |avg₄ a b c d - a| = addMulSub₄ W b d a c ∧
      addMulSub W (avg₄ a b c d - b) |avg₄ a b c d - a| = addMulSub₄ W c d a b := by
  simp_rw [addMulSub_abs_right, addMulSub, addMulSub₄, sub_add_sub_comm, same.avg₄_add_avg₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

include same in
private theorem rel₄_transf :
    rel₄ W (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| =
      rel₄ W a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := same.addMulSub_transf (W := W)
  simp_rw [rel₄, h₁, h₂, h₃, h₄, h₅, h₆, addMulSub₄_mul_addMulSub₄, mul_comm]

include same in
theorem transf : HaveSameParity₄
    (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  simp_rw [HaveSameParity₄, negOnePow_abs, negOnePow_sub, same.1, same.2.1, same.2.2, true_and]

include same in
theorem strictAnti₄_transf (anti : StrictAnti₄ a b c d) :
    StrictAnti₄ (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← sub_pos]
  · rw [sub_neg_eq_add, sub_add_sub_comm, same.avg₄_add_avg₄]; linarith only [hd, hdc]
  all_goals linarith only [hdc, hcb, hba]

end HaveSameParity₄

end transf

/-- The four-index elliptic relation multiplied by a two-index "coefficient". -/
def rel₆ (k l a b c d : ℤ) : R := addMulSub W k l * rel₄ W a b c d

/-! In the following three key lemmas we use `m`, `n`, `r`, `s` to denote "free" indices and
`c`, `d` to denote "fixed" indices. -/

/-- A `rel₄` with a fixed index and three free indices can be expressed in terms of
three `rel₄`s with two fixed indices and two free indices that share one fixed index
(the larger one) and two free indices with the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private lemma rel₆_eq₃ (c d m n r : ℤ) :
    rel₆ W c d m n r c = rel₆ W m c n r c d - rel₆ W n c m r c d + rel₆ W r c m n c d := by
  simp_rw [rel₆, rel₄]; ring

/-- A `rel₄` with a fixed index and three free indices can be expressed in terms of
three `rel₄`s with two fixed indices and two free indices that share one fixed index
(the smaller one) and two free indices with the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private lemma rel₆_eq₃' (c d m n r : ℤ) :
    rel₆ W c d m n r d = rel₆ W m d n r c d - rel₆ W n d m r c d + rel₆ W r d m n c d := by
  simp_rw [rel₆, rel₄]; ring

/-- A `rel₄` with four free indices can be expressed in terms of ten `rel₄`s
with one or two indices chosen from two possibilities (fixed indices) and
the other indices chosen from the indices of the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private theorem rel₆_eq₁₀ (c d m n r s : ℤ) :
    rel₆ W c d m n r s =
      rel₆ W n d m r s c - rel₆ W r d m n s c + rel₆ W s d m n r c
      + rel₆ W n c m r s d - rel₆ W r c m n s d + rel₆ W s c m n r d
      + rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d
      - 2 * rel₆ W m d n r s c := by
  simp_rw [rel₆, rel₄]; ring

/-- It is also possible to directly express an arbitrary `rel₄`
in terms of `rel₄`s with the last two indices fixed. -/
private theorem addMulSub_sq_mul_rel₄_eq₉ (c d m n r s : ℤ) :
    (addMulSub W c d) ^ 2 * rel₄ W m n r s =
      addMulSub W m c * (rel₆ W n d r s c d - rel₆ W r d n s c d + rel₆ W s d n r c d)
                    -- = rel₆ W c d n r s d ↑ by rel₆_eq₃'   = rel₆ W c d n r s c ↓ by rel₆_eq₃
      - addMulSub W m d * (rel₆ W n c r s c d - rel₆ W r c n s c d + rel₆ W s c n r c d)
      + addMulSub W c d * (rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d) := by
                         -- the third row in RHS of rel₆_eq₁₀
  simp_rw [rel₆, rel₄]; ring

/-- The recurrence defining odd terms of an elliptic sequence,
a particular case of the elliptic relation according to `rel₃_iff_oddRec`. -/
def OddRec (m : ℤ) : Prop :=
  W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

/-- The recurrence defining even terms of an elliptic sequence, a particular case
of the elliptic relation according to `rel₃_iff_evenRec` and `rel₄_iff_evenRec`. -/
def EvenRec (m : ℤ) : Prop :=
  W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)

private lemma rel₃_iff_oddRec (m : ℤ) : Rel₃ W (m + 1) m 1 ↔ OddRec W m := by
  rw [Rel₃, OddRec]; ring_nf

private lemma rel₃_iff_evenRec (m : ℤ) : Rel₃ W (m + 1) (m - 1) 1 ↔ EvenRec W m := by
  rw [Rel₃, EvenRec]; ring_nf

private lemma rel₄_iff_evenRec (m : ℤ) : rel₄ W (2 * m + 1) (2 * m - 1) 3 1 = 0 ↔ EvenRec W m := by
  rw [iff_comm, EvenRec, ← sub_eq_zero, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
  show _ ↔ rel₄ W (2 * m + 1) (2 * (m - 1) + 1) (2 * 1 + 1) (2 * 0 + 1) = 0
  simp_rw [rel₄, addMulSub_odd]; ring_nf

/-- The minimal possible fourth index in the four-index elliptic relation given the first index. -/
def dMin (a : ℤ) : ℤ := if Even a then 0 else 1
/-- The minimal possible third index in the four-index elliptic relation given the first index. -/
def cMin (a : ℤ) : ℤ := dMin a + 2

lemma dMin_nonneg (a : ℤ) : 0 ≤ dMin a := by rw [dMin]; split_ifs <;> decide

lemma dMin_lt_cMin (a : ℤ) : dMin a < cMin a := lt_add_of_pos_right _ zero_lt_two

lemma negOnePow_cMin_eq_dMin (a : ℤ) : (cMin a).negOnePow = (dMin a).negOnePow := by
  rw [cMin, Int.negOnePow_add]; exact mul_one _

lemma negOnePow_dMin (a : ℤ) : (dMin a).negOnePow = a.negOnePow := by
  rw [dMin]
  split_ifs with h
  · rw [Int.negOnePow_even _ h, Int.negOnePow_even (0 : ℤ) ⟨0, by ring⟩]
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h), Int.negOnePow_odd (1 : ℤ) ⟨0, by ring⟩]

lemma negOnePow_cMin (a : ℤ) : (cMin a).negOnePow = a.negOnePow := by
  rw [negOnePow_cMin_eq_dMin, negOnePow_dMin]

variable {W}
private lemma addMulSub_mem_nonZeroDivisors (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (a : ℤ) :
    addMulSub W (cMin a) (dMin a) ∈ R⁰ := by
  rw [cMin, dMin]; split_ifs; exacts [mul_mem one one, mul_mem two one]

lemma dMin_le {a b : ℤ} (same : a.negOnePow = b.negOnePow) (h : 0 ≤ b) : dMin a ≤ b := by
  rw [dMin]; split_ifs with odd
  exacts [h, h.lt_of_ne (by rintro rfl; exact odd (a.negOnePow_eq_one_iff.mp same))]

open Int

section Rel₄OfValid

variable (W) in
/-- The four-index elliptic relation restricted to the case where the four indices are
nonnegative, have the same parity and are strictly decreasing. -/
private def Rel₄OfValid (a b c d : ℤ) : Prop :=
  HaveSameParity₄ a b c d → StrictAnti₄ a b c d → rel₄ W a b c d = 0

variable {a c₀ d₀ : ℤ} (par : c₀.negOnePow = d₀.negOnePow) (le : 0 ≤ d₀) (lt : d₀ < c₀)
  (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b c₀ d₀) (mem : addMulSub W c₀ d₀ ∈ R⁰)

include par le lt rel mem in
/-- If `rel₄` holds for all quadruples of the form `(a', b, c₀, d₀)` for arbitrary `b` and
`a' < a`, then it holds for `(a, b, c, c₀)` and `(a, b, c, d₀)` for arbitrary `b` and `c`
(subject to some technical conditions). -/
private lemma rel₄_fix₁_of_fix₂ (b c : ℤ) :
    Rel₄OfValid W a b c c₀ ∧ (c₀ < c → Rel₄OfValid W a b c d₀) := by
  refine ⟨fun same anti ↦ mem.2 _ ?_, fun _hc same anti ↦ mem.2 _ ?_⟩ <;> rw [mul_comm, ← rel₆]
  on_goal 1 => rw [rel₆_eq₃]; have _hc := trivial
  on_goal 2 => rw [rel₆_eq₃']
  all_goals simp_rw [rel₆]; rw [rel le_rfl, rel le_rfl, rel anti.2.2.2.le]
  iterate 2
    simp_rw [mul_zero, add_zero, sub_zero]
    iterate 3
      simp only [HaveSameParity₄, par, same.1, same.2.1, same.2.2, true_and]
      refine ⟨le, lt, ?_, ?_⟩ <;> linarith only [_hc, anti.2.1, anti.2.2.1, anti.2.2.2]

include par le lt rel mem in
/-- If `rel₄` holds for all quadruples of the form `(a', b, c₀, d₀)` for arbitrary `b` and
`a' < a`, then it holds for `(a, b, c, d)` for arbitrary `b`, `c` and `d`
(subject to some technical conditions). -/
private lemma rel₄_of_fix₂ (b c d : ℤ) (hc : c₀ < d) (par' : d.negOnePow = d₀.negOnePow) :
    Rel₄OfValid W a b c d := fun same ⟨_, hdc, hcb, hba⟩ ↦ mem.2 _ <| by
  rw [mul_comm, ← rel₆, rel₆_eq₁₀]; simp_rw [rel₆]
  have fix₁ b c := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).1
  have fix₂ {b c} := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).2
  rw [fix₁, fix₁, fix₁, fix₂ hc, fix₂ hc, fix₂ (hc.trans hdc), rel le_rfl, rel le_rfl,
    rel le_rfl, (rel₄_fix₁_of_fix₂ par le lt (fun h ↦ rel <| h.trans hba.le) mem _ _).1]
  · simp_rw [mul_zero, add_zero, sub_zero]
  iterate 10
    simp only [HaveSameParity₄, par, par', same.1, same.2.1, same.2.2, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hc, le, lt, hdc, hcb, hba]

/-- Specialize previous lemmas to the case `c₀ = cMin a` and `d₀ = dMin a`,
and combine them to remove technical conditions about the relative order of the indices. -/
private theorem rel₄_of_min₂ (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b (cMin a) (dMin a)) (b c d : ℤ) :
    Rel₄OfValid W a b c d := fun same anti ↦ by
  obtain hc|hc := lt_or_ge (cMin a) d
  · refine rel₄_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
      (addMulSub_mem_nonZeroDivisors one two a) _ _ _ hc ?_ same anti
    rw [negOnePow_dMin, same.1, same.2.1, same.2.2]
  have fix := rel₄_fix₁_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
    (addMulSub_mem_nonZeroDivisors one two a) b c
  obtain rfl|hc := hc.eq_or_lt
  · exact fix.1 same anti
  obtain rfl : dMin a = d := (dMin_le same.same₀₃ anti.1).antisymm <| by
    rwa [← add_two_le_iff_lt_of_even_sub, cMin, add_le_add_iff_right] at hc
    rw [← negOnePow_eq_iff, negOnePow_cMin, same.same₀₃]
  obtain rfl|hc : cMin a = c ∨ _ := ((add_two_le_iff_lt_of_even_sub <| by
    rw [← negOnePow_eq_iff, negOnePow_dMin, same.1, same.2.1]).mpr anti.2.1).eq_or_lt
  exacts [rel le_rfl same anti, fix.2 hc same anti]

-- The main inductive argument.
private theorem rel₄_of_anti_oddRec_evenRec (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m) :
    ∀ ⦃a b c d : ℤ⦄, Rel₄OfValid W a b c d :=
  -- apply induction on `a`
  Int.strongRec (m := 6) -- if `a < 6` the conclusion holds vacuously
    (fun a ha b c d same anti ↦ absurd (same.six_le_of_strictAnti₄ anti) (by omega))
    -- otherwise, it suffices to deal with the "minimal" case `c = cMin a` and `d = dMin a`
    fun a h6 ih ↦ rel₄_of_min₂ one two fun {a' b} haa same anti ↦ by
  obtain ha'|ha' := haa.lt_or_eq
  · -- if `a' < a`, apply the inductive hypothesis
    exact ih _ ha' same anti
  obtain hba|rfl := lt_or_eq_of_le <| show b + 2 ≤ a' from
    (add_two_le_iff_lt_of_even_sub <| (negOnePow_eq_iff _ _).1 same.1).mpr anti.2.2.2
  · -- if `b + 2 < a'`, apply `transf` and then the inductive hypothesis is applicable
    rw [← same.rel₄_transf]
    refine ih _ ?_ same.transf (same.strictAnti₄_transf anti)
    rw [avg₄, sub_lt_iff_lt_add, Int.ediv_lt_iff_lt_mul zero_lt_two, ← ha', cMin]
    linarith only [hba]
  obtain ⟨m, rfl|rfl⟩ := b.even_or_odd'
  -- the `b + 2 = a'` case is handled by oddRec or evenRec depending on the parity of `b`
  · have ea : Even a := by rw [← ha']; exact (even_two_mul _).add even_two
    have hm2 : m ≥ 2 := by linarith only [h6, ha']
    simp_rw [cMin, dMin, if_pos ea]
    convert (rel₃_iff_rel₄_eq_zero W (m + 1) m 1).mp
      ((rel₃_iff_oddRec W m).mpr <| oddRec _ hm2) using 2 <;> ring
  · have nea : ¬ Even a := by
      rw [← ha', Int.not_even_iff_odd]; convert odd_two_mul_add_one (m + 1) using 1; ring
    have hm3 : m + 1 ≥ 3 := by linarith only [h6, ha']
    simp_rw [cMin, dMin, if_neg nea]
    convert (rel₄_iff_evenRec W (m + 1)).mpr (evenRec _ hm3) using 2 <;> ring

end Rel₄OfValid

section Perm

variable (neg : ∀ k, W (-k) = -W k)

include neg in
private lemma rel₄_abs {m n r s : ℤ} : rel₄ W |m| |n| |r| |s| = rel₄ W m n r s := by
  simp_rw [rel₄, addMulSub_abs_left W neg, addMulSub_abs_right]

include neg in
private lemma rel₄_swap₀₁ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W n m r s := by
  simp_rw [rel₄, addMulSub_swap W neg n m]; ring

include neg in
private lemma rel₄_swap₁₂ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m r n s := by
  simp_rw [rel₄, addMulSub_swap W neg r n]; ring

include neg in
private lemma rel₄_swap₂₃ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m n s r := by
  simp_rw [rel₄, addMulSub_swap W neg s r]; ring

open Equiv

variable (W) in
/-- The four-index elliptic relation with a tuple as input. -/
private def rel₄Fin4 (t : Fin 4 → ℤ) : R := rel₄ W (t 0) (t 1) (t 2) (t 3)

include neg in
/-- `rel₄` is invariant (up to sign) under permutation of the four indices. -/
private theorem rel₄Fin4_perm (σ : Perm (Fin 4)) :
    ∀ t, rel₄Fin4 W (t ∘ σ) = Perm.sign σ • rel₄Fin4 W t := by
  have h := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro t; fin_cases i <;>
      rw [Perm.sign_swap Fin.castSucc_lt_succ.ne, Units.neg_smul, one_smul]
    exacts [rel₄_swap₀₁ neg, rel₄_swap₁₂ neg, rel₄_swap₂₃ neg]
  | one => simp
  | mul σ τ _ _ ihσ ihτ =>
    intro t
    rw [Perm.coe_mul, ← Function.comp_assoc, ihτ, ihσ, map_mul, mul_comm, mul_smul]

include neg in
private lemma rel₄Fin4_perm' (σ : Perm (Fin 4)) (t) :
    Perm.sign σ • rel₄Fin4 W (t ∘ σ) = rel₄Fin4 W t := by
  rw [rel₄Fin4_perm neg, ← mul_smul, Int.units_mul_self, one_smul]

variable (zero : W 0 = 0)

/-! `rel₄` is trivial when two indices are equal. -/

include zero in
private lemma rel₄_same₀₁ (m r s : ℤ) : rel₄ W m m r s = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

include zero in
private lemma rel₄_same₁₂ (m n s : ℤ) : rel₄ W m n n s = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

include zero in
private lemma rel₄_same₂₃ (m n r : ℤ) : rel₄ W m n r r = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m)

include neg zero one two oddRec evenRec in
/-- The four-index `rel₄` relations follow from
the single-index `oddRec` and `evenRec` recursive relations. -/
private theorem rel₄_of_oddRec_evenRec {a b c d : ℤ} (same : HaveSameParity₄ a b c d) :
    rel₄ W a b c d = 0 := by
  let t := ![|a|, |b|, |c|, |d|]
  have nonneg i : 0 ≤ t i := by fin_cases i <;> exact abs_nonneg _
  let σ := Fin.revPerm.trans (Tuple.sort t)
  have anti : Antitone (t ∘ σ) := by
    simp_rw [σ, coe_trans, ← Function.comp_assoc]
    exact (Tuple.monotone_sort t).comp_antitone fun _ _ ↦ Fin.rev_le_rev.mpr
  clear_value σ -- otherwise, unifying `t (σ i)` with `(t ∘ σ) i` is extremely slow
  rw [← rel₄_abs neg]; change rel₄Fin4 W t = 0
  rw [← rel₄Fin4_perm' neg σ, rel₄Fin4]; simp_rw [Function.comp]
  by_cases h₃₂ : t (σ 3) = t (σ 2); · rw [h₃₂, rel₄_same₂₃ zero, smul_zero]
  by_cases h₂₁ : t (σ 2) = t (σ 1); · rw [h₂₁, rel₄_same₁₂ zero, smul_zero]
  by_cases h₁₀ : t (σ 1) = t (σ 0); · rw [h₁₀, rel₄_same₀₁ zero, smul_zero]
  rw [rel₄_of_anti_oddRec_evenRec one two oddRec evenRec (same.abs.perm _ _), smul_zero]
  exact ⟨nonneg _, (anti <| by decide).lt_of_ne h₃₂,
    (anti <| by decide).lt_of_ne h₂₁, (anti <| by decide).lt_of_ne h₁₀⟩

include neg zero one two oddRec evenRec in
/-- An ℕ-indexed sequence defined recursively by the even-odd recurrence, after extension to
all integers by symmetry (to make an odd function), is an elliptic sequence, provided its
first two terms are not zero divisors. -/
theorem of_oddRec_evenRec : IsEllSequence W := fun m n r ↦ by
  rw [rel₃_iff_rel₄_eq_zero, rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [negOnePow_two_mul, negOnePow_zero]

include neg zero one two oddRec evenRec in
/-- The four-term net relation supplied by the same recurrence proof. -/
theorem net_of_oddRec_evenRec (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  apply rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul,
    true_and]

end Perm

end EDSPort

/-- **`normEDS` is an elliptic sequence** (Mathlib's `IsEllSequence`), the open Mathlib
TODO, obtained by instantiating the ported net-relation proof of Junyan Xu and David
Angdinata over the integral domain `MvPolynomial (Fin 3) ℤ` and transporting to an
arbitrary `CommRing` via the evaluation homomorphism. -/
theorem normEDS_isEllSequence {R : Type*} [CommRing R] (b c d : R) :
    IsEllSequence (normEDS b c d) := by
  have hne : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hell0 : IsEllSequence
      (normEDS (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) :=
    EDSPort.of_oddRec_evenRec
      (W := normEDS (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
      (fun k => normEDS_neg _ _ _ k)
      (normEDS_zero _ _ _)
      (by rw [normEDS_one]; exact one_mem _)
      (by rw [normEDS_two]; exact mem_nonZeroDivisors_of_ne_zero hne)
      (fun m _ => by
        unfold EDSPort.OddRec
        rw [normEDS_one, normEDS_odd]; ring)
      (fun m _ => by
        unfold EDSPort.EvenRec
        rw [normEDS_one, normEDS_two]
        linear_combination
          normEDS_even (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
            (MvPolynomial.X 1) (MvPolynomial.X 2) m)
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c, d]
  intro m n r
  have h := congrArg f (hell0 m n r)
  simp only [map_mul, map_sub, map_pow, map_normEDS] at h
  have hB : f (MvPolynomial.X 0) = b := by simp [f]
  have hC : f (MvPolynomial.X 1) = c := by simp [f]
  have hD : f (MvPolynomial.X 2) = d := by simp [f]
  rw [hB, hC, hD] at h
  exact h

namespace NormEDS

variable {R : Type*}

/-- **Translation identity at a zero.** If `W ρ = 0` for `W = normEDS b c d`, then
`W (n + ρ) * W (n - ρ) = -(W (ρ + 1) * W (ρ - 1)) * W n ^ 2` for every `n` — the
`r = 1` slice of `IsEllSequence` at the zero position. This is Ward's key tool for
the rank of apparition. -/
theorem normEDS_shift_mul_shift_of_eq_zero [CommRing R] (b c d : R) {ρ : ℤ}
    (hρ : normEDS b c d ρ = 0) (n : ℤ) :
    normEDS b c d (n + ρ) * normEDS b c d (n - ρ)
      = -(normEDS b c d (ρ + 1) * normEDS b c d (ρ - 1)) * normEDS b c d n ^ 2 := by
  have h := normEDS_isEllSequence b c d n ρ 1
  rw [normEDS_one, hρ] at h
  linear_combination h

/-- **The descent step.** If `W ρ = 0` with both neighbours `W (ρ ± 1)` nonzero
(over a domain), then every zero descends by `ρ`: `W k = 0 → W (k - ρ) = 0`.
No case split — the square in the translation identity absorbs the ambiguity. -/
theorem normEDS_sub_eq_zero_of_eq_zero [CommRing R] [IsDomain R] (b c d : R) {ρ : ℤ}
    (hρ : normEDS b c d ρ = 0) (hA : normEDS b c d (ρ + 1) ≠ 0)
    (hB : normEDS b c d (ρ - 1) ≠ 0) {k : ℤ} (hk : normEDS b c d k = 0) :
    normEDS b c d (k - ρ) = 0 := by
  have h := normEDS_shift_mul_shift_of_eq_zero b c d hρ (k - ρ)
  rw [show k - ρ + ρ = k by ring, hk, zero_mul] at h
  have h2 : normEDS b c d (ρ + 1) * (normEDS b c d (ρ - 1) *
      (normEDS b c d (k - ρ) * normEDS b c d (k - ρ))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h2 with h' | h2
  · exact absurd h' hA
  rcases mul_eq_zero.mp h2 with h' | h2
  · exact absurd h' hB
  exact mul_self_eq_zero.mp h2

/-- ℕ-indexed core: consecutive zeros at `(N, N+1)` are impossible. -/
private theorem no_consec_aux [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (N : ℕ)
    (h0 : normEDS b c d (N : ℤ) = 0) (h1 : normEDS b c d ((N : ℤ) + 1) = 0) : False := by
  -- `W 1 = 1 ≠ 0` kills `N = 0`.
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, normEDS_one] at h1
    exact one_ne_zero h1
  -- The minimal positive zero `ρ`.
  obtain ⟨ρ, ⟨hρpos, hρ0Z⟩, hmin⟩ : ∃ ρ : ℕ, (0 < ρ ∧ normEDS b c d (ρ : ℤ) = 0) ∧
      ∀ k : ℕ, 0 < k → normEDS b c d (k : ℤ) = 0 → ρ ≤ k := by
    have hne : {k : ℕ | 0 < k ∧ normEDS b c d (k : ℤ) = 0}.Nonempty := ⟨N, hNpos, h0⟩
    exact ⟨sInf _, Nat.sInf_mem hne, fun k hk hkz => Nat.sInf_le ⟨hk, hkz⟩⟩
  -- Minimality, phrased over ℤ.
  have hminZ : ∀ j : ℤ, 0 < j → j < (ρ : ℤ) → normEDS b c d j ≠ 0 := by
    intro j hj hjρ hzero
    have hk : ρ ≤ j.toNat := hmin j.toNat (by omega) (by rwa [Int.toNat_of_nonneg hj.le])
    omega
  -- `ρ ≥ 2`, since `W 1 = 1`.
  have hρ2 : 2 ≤ ρ := by
    rcases Nat.lt_or_ge ρ 2 with h | h
    · exfalso
      have hρ1 : ρ = 1 := by omega
      rw [hρ1, show ((1 : ℕ) : ℤ) = 1 by norm_num, normEDS_one] at hρ0Z
      exact one_ne_zero hρ0Z
    · exact h
  by_cases hcase : normEDS b c d ((ρ : ℤ) + 1) = 0
  · -- Case B: `ρ` and `ρ + 1` are both zeros.
    rcases Nat.lt_or_ge ρ 4 with hρ4 | hρ4
    · rcases Nat.lt_or_ge ρ 3 with hρ3 | hρ3
      · -- `ρ = 2`: `b = 0` and `c = 0`.
        have hρeq : ρ = 2 := by omega
        subst hρeq
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, normEDS_two] at hρ0Z
        rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, normEDS_three] at hcase
        exact h23 ⟨hρ0Z, hcase⟩
      · -- `ρ = 3`: `c = 0` and (since `b = W 2 ≠ 0` by minimality) `d = 0`.
        have hρeq : ρ = 3 := by omega
        subst hρeq
        have hbne : b ≠ 0 := by
          have h2 := hminZ 2 (by norm_num) (by omega)
          rwa [normEDS_two] at h2
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, normEDS_three] at hρ0Z
        rw [show ((3 : ℕ) : ℤ) + 1 = 4 by norm_num, normEDS_four] at hcase
        rcases mul_eq_zero.mp hcase with hd | hb'
        · exact h34 ⟨hρ0Z, hd⟩
        · exact hbne hb'
    · -- `ρ ≥ 4` is self-contradictory.
      have h3ne : normEDS b c d 3 ≠ 0 := hminZ 3 (by norm_num) (by omega)
      -- (∗) at `n = ρ - 3`, with `W (ρ+1) = 0`: `W (2ρ-3) * W (-3) = 0`.
      have hs := normEDS_shift_mul_shift_of_eq_zero b c d hρ0Z ((ρ : ℤ) - 3)
      rw [show (ρ : ℤ) - 3 + ρ = 2 * ρ - 3 by ring, show (ρ : ℤ) - 3 - ρ = -3 by ring,
        hcase] at hs
      have hz : normEDS b c d (2 * (ρ : ℤ) - 3) * normEDS b c d (-3) = 0 := by
        linear_combination hs
      rw [normEDS_neg] at hz
      have h2ρ3 : normEDS b c d (2 * (ρ : ℤ) - 3) = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd (neg_eq_zero.mp h) h3ne
      -- The odd doubling formula at `m = ρ - 2` then hits inside `(0, ρ)`.
      have hodd := normEDS_odd b c d ((ρ : ℤ) - 2)
      rw [show 2 * ((ρ : ℤ) - 2) + 1 = 2 * ρ - 3 by ring, show (ρ : ℤ) - 2 + 2 = ρ by ring,
        show (ρ : ℤ) - 2 - 1 = ρ - 3 by ring, show (ρ : ℤ) - 2 + 1 = ρ - 1 by ring,
        h2ρ3, hρ0Z] at hodd
      have hprod : normEDS b c d ((ρ : ℤ) - 3) * (normEDS b c d ((ρ : ℤ) - 1) *
          (normEDS b c d ((ρ : ℤ) - 1) * normEDS b c d ((ρ : ℤ) - 1))) = 0 := by
        linear_combination hodd
      rcases mul_eq_zero.mp hprod with h | hp
      · exact absurd h (hminZ ((ρ : ℤ) - 3) (by omega) (by omega))
      rcases mul_eq_zero.mp hp with h | hp
      · exact absurd h (hminZ ((ρ : ℤ) - 1) (by omega) (by omega))
      exact absurd (mul_self_eq_zero.mp hp) (hminZ ((ρ : ℤ) - 1) (by omega) (by omega))
  · -- Case A: descend by `ρ` — every zero index is divisible by `ρ`.
    have hρm1 : normEDS b c d ((ρ : ℤ) - 1) ≠ 0 := hminZ ((ρ : ℤ) - 1) (by omega) (by omega)
    have hdesc : ∀ M k : ℕ, k ≤ M → normEDS b c d (k : ℤ) = 0 → ρ ∣ k := by
      intro M
      induction M with
      | zero =>
        intro k hk _
        have hk0 : k = 0 := by omega
        subst hk0
        exact dvd_zero ρ
      | succ M IH =>
        intro k hk hkz
        rcases Nat.lt_or_ge k ρ with hlt | hge
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact dvd_zero ρ
          · exact absurd hkz (hminZ (k : ℤ) (by omega) (by omega))
        · rcases Nat.lt_or_ge k (M + 1) with hkM | hkM
          · exact IH k (by omega) hkz
          · have hstep : normEDS b c d ((k : ℤ) - ρ) = 0 :=
              normEDS_sub_eq_zero_of_eq_zero b c d hρ0Z hcase hρm1 hkz
            have hdvd' : ρ ∣ k - ρ := by
              refine IH (k - ρ) (by omega) ?_
              rw [show (((k - ρ : ℕ)) : ℤ) = (k : ℤ) - ρ by omega]
              exact hstep
            have h' : ρ ∣ k - ρ + ρ := dvd_add hdvd' dvd_rfl
            rwa [Nat.sub_add_cancel hge] at h'
    have hdvd0 : ρ ∣ N := hdesc N N le_rfl h0
    have hdvd1 : ρ ∣ N + 1 := by
      refine hdesc (N + 1) (N + 1) le_rfl ?_
      push_cast
      exact h1
    have hone : ρ ∣ 1 := by
      have h' := Nat.dvd_sub hdvd1 hdvd0
      rwa [show N + 1 - N = 1 by omega] at h'
    have : ρ = 1 := Nat.dvd_one.mp hone
    omega

/-- **`normEDS` has no two consecutive zeros** (Ward's apparition rigidity). Over an
integral domain, if `¬(b = 0 ∧ c = 0)` and `¬(c = 0 ∧ d = 0)` — both necessary — then
`normEDS b c d` never vanishes at both `n` and `n + 1`. This is the scalar heart of
N5: composed with the evaluation bridge, a common root of `ΨSq n` / `Φ n` would force
exactly such a pair. -/
theorem normEDS_not_consecutive_zeros [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (n : ℤ) :
    ¬(normEDS b c d n = 0 ∧ normEDS b c d (n + 1) = 0) := by
  rintro ⟨h0, h1⟩
  by_cases hn : 0 ≤ n
  · refine no_consec_aux b c d h23 h34 n.toNat ?_ ?_
    · rwa [Int.toNat_of_nonneg hn]
    · rw [Int.toNat_of_nonneg hn]
      exact h1
  · -- reflect via `W (-k) = -W k`
    have h0' : normEDS b c d (-n - 1) = 0 := by
      rw [show -n - 1 = -(n + 1) by ring, normEDS_neg, h1, neg_zero]
    have h1' : normEDS b c d (-n) = 0 := by
      rw [normEDS_neg, h0, neg_zero]
    refine no_consec_aux b c d h23 h34 (-n - 1).toNat ?_ ?_
    · rwa [Int.toNat_of_nonneg (by omega)]
    · rw [show (((-n - 1).toNat : ℤ)) + 1 = -n by omega]
      exact h1'

/-- Variant with the pair `(n - 1, n)` — the shape the evaluation-bridge descent
produces (`w n = 0` and `w (n - 1) = 0 ∨ w (n + 1) = 0`). -/
theorem normEDS_not_consecutive_zeros' [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (n : ℤ) :
    ¬(normEDS b c d n = 0 ∧ normEDS b c d (n - 1) = 0) := by
  rintro ⟨h0, h1⟩
  refine normEDS_not_consecutive_zeros b c d h23 h34 (n - 1) ⟨h1, ?_⟩
  rwa [show n - 1 + 1 = n by ring]

end NormEDS


open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
variable {F : Type*} [Field F] [IsAlgClosed F]
  (W : WeierstrassCurve F) [W.IsElliptic]
variable [DecidableEq F]

private theorem exists_curve_y (x : F) : ∃ y : F, W.toAffine.Equation x y := by
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hc : q.coeff 2 = 1 := by
      dsimp [q]
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X]
      simp only [coeff_C, coeff_X_pow]
      norm_num
    intro hd
    have hz := (Polynomial.degree_le_iff_coeff_zero q 0).mp (le_of_eq hd) 2 (by norm_num)
    rw [hc] at hz
    exact one_ne_zero hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  have hy' := hy.eq_zero
  dsimp [q] at hy'
  rw [WeierstrassCurve.Affine.equation_iff']
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_mul, add_assoc] using hy'

/-- The small division polynomials do not vanish together, in every characteristic. -/
theorem no_psi2Sq_psi3_common_zero (x : F) :
    ¬ (W.Ψ₂Sq.eval x = 0 ∧ W.Ψ₃.eval x = 0) := by
  rintro ⟨h2, h3⟩
  obtain ⟨y, hxy⟩ := exists_curve_y W x
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  have hsq : W.Ψ₂Sq.eval x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    simp only [WeierstrassCurve.Ψ₂Sq, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, eval_ofNat, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * heq
  have hd : 2 * y + W.a₁ * x + W.a₃ = 0 :=
    sq_eq_zero_iff.mp (hsq.symm.trans h2)
  have hi : W.Ψ₃.eval x =
      (3 * x + W.a₂) * (2 * y + W.a₁ * x + W.a₃) ^ 2 -
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 -
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
          (2 * y + W.a₁ * x + W.a₃) := by
    simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, eval_ofNat, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * heq
  rw [h3, hd] at hi
  have ht : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination hi
  have hns := WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns
  rcases hns.2 with hx | hy
  · apply hx
    linear_combination -ht
  · exact hy hd

private theorem eval_prePsi_eq_preNormEDS {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.preΨ n).eval x =
      preNormEDS (beta ^ 4) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n := by
  have hb : (W.Ψ₂Sq.eval x) ^ 2 = beta ^ 4 := by rw [← hbeta]; ring
  have h := map_preNormEDS (b := W.Ψ₂Sq ^ 2) (c := W.Ψ₃)
    (d := W.preΨ₄) (Polynomial.evalRingHom x) n
  simp only [coe_evalRingHom, eval_pow] at h
  rw [hb] at h
  simpa only [WeierstrassCurve.preΨ] using h

private theorem eval_psiSq_eq_normEDS_sq {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.ΨSq n).eval x =
      normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n ^ 2 := by
  rcases Int.even_or_odd n with hn | hn
  · simp only [WeierstrassCurve.ΨSq, normEDS, if_pos hn, eval_mul, eval_pow,
      mul_one, eval_prePsi_eq_preNormEDS W hbeta n]
    rw [← hbeta]; ring
  · have hne : ¬ Even n := by simpa [Int.not_even_iff_odd] using hn
    simp only [WeierstrassCurve.ΨSq, normEDS, if_neg hne, eval_mul, eval_pow,
      mul_one, eval_prePsi_eq_preNormEDS W hbeta n]

private theorem eval_phi_eq_normEDS {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.Φ n).eval x =
      x * normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n ^ 2 -
        normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) *
          normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) := by
  have hpsi := eval_psiSq_eq_normEDS_sq W hbeta n
  have hp1 := eval_prePsi_eq_preNormEDS W hbeta (n + 1)
  have hm1 := eval_prePsi_eq_preNormEDS W hbeta (n - 1)
  rcases Int.even_or_odd n with hn | hn
  · have h1 : ¬ Even (n + 1) := by simp [Int.even_add_one, hn]
    have h2 : ¬ Even (n - 1) := by simp [Int.even_sub_one, hn]
    simp only [WeierstrassCurve.Φ, if_pos hn, eval_sub, eval_mul, eval_X,
      one_mul, hpsi, normEDS, if_neg h1, if_neg h2, mul_one, hp1, hm1]
  · have hne : ¬ Even n := by simpa [Int.not_even_iff_odd] using hn
    have h1 : Even (n + 1) := Int.even_add_one.mpr hne
    have h2 : Even (n - 1) := Int.even_sub_one.mpr hne
    simp only [WeierstrassCurve.Φ, if_neg hne, eval_sub, eval_mul, eval_X,
      hpsi, normEDS, if_pos h1, if_pos h2, hp1, hm1]
    rw [← hbeta]; ring

private theorem consecutive_zeros_of_common_root {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) {n : ℤ}
    (hpsi : (W.ΨSq n).eval x = 0) (hphi : (W.Φ n).eval x = 0) :
    normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n = 0 ∧
      (normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) = 0 ∨
       normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) = 0) := by
  have hwn : normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n = 0 := by
    have h := eval_psiSq_eq_normEDS_sq W hbeta n
    rw [hpsi] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm
  refine ⟨hwn, ?_⟩
  have h := eval_phi_eq_normEDS W hbeta n
  rw [hphi, hwn] at h
  have hp : normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) *
      normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem no_beta_psi3_zero {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) :
    ¬ (beta = 0 ∧ W.Ψ₃.eval x = 0) := by
  rintro ⟨rfl, h3⟩
  exact no_psi2Sq_psi3_common_zero W x ⟨by simpa using hbeta.symm, h3⟩

private theorem prePsi4_relation :
    W.preΨ₄ + W.Ψ₂Sq ^ 2 =
      (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ := by
  rw [WeierstrassCurve.preΨ₄, WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.Ψ₃]
  have hb := congrArg C W.b_relation
  simp only [map_ofNat, map_mul, map_sub, map_pow] at hb ⊢
  linear_combination X ^ 2 * hb

private theorem no_psi3_prePsi4_zero (x : F) :
    ¬ (W.Ψ₃.eval x = 0 ∧ W.preΨ₄.eval x = 0) := by
  rintro ⟨h3, h4⟩
  have hr := congrArg (Polynomial.eval x) (prePsi4_relation W)
  simp only [eval_add, eval_pow, eval_mul, h3, h4, zero_add, mul_zero] at hr
  have h2 : W.Ψ₂Sq.eval x = 0 := sq_eq_zero_iff.mp hr
  exact no_psi2Sq_psi3_common_zero W x ⟨h2, h3⟩

theorem coprime_phi_psiSq (n : ℤ) : IsCoprime (W.Φ n) (W.ΨSq n) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F
    (W.Φ n) (W.ΨSq n)).2
  intro x
  by_contra h
  push Not at h
  obtain ⟨hphi, hpsi⟩ := h
  have hphi' : (W.Φ n).eval x = 0 := by simpa [aeval_def] using hphi
  have hpsi' : (W.ΨSq n).eval x = 0 := by simpa [aeval_def] using hpsi
  obtain ⟨beta, hbeta⟩ := IsAlgClosed.exists_pow_nat_eq
    (W.Ψ₂Sq.eval x) (by norm_num : 0 < (2 : ℕ))
  obtain ⟨hwn, hc⟩ := consecutive_zeros_of_common_root W hbeta hpsi' hphi'
  have h23 := no_beta_psi3_zero W hbeta
  have h34 := no_psi3_prePsi4_zero W x
  rcases hc with hm | hp
  · exact NormEDS.normEDS_not_consecutive_zeros' beta
      (W.Ψ₃.eval x) (W.preΨ₄.eval x) h23 h34 n ⟨hwn, hm⟩
  · exact NormEDS.normEDS_not_consecutive_zeros beta
      (W.Ψ₃.eval x) (W.preΨ₄.eval x) h23 h34 n ⟨hwn, hp⟩

end NT0190CharP

/-! ===== ward ===== -/
/-
NT0190CHARP characteristic-free x and tangent-coordinate multiplication formulas.
The elliptic-net identities and doubled x formula are copied inline from
solutions/GTM106_Ch3_Ex_3_8.lean (see that file and nt0190charp_coprime.lean
for attribution). The actual-point (x, y-negY) induction avoids dividing by 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped nonZeroDivisors
namespace NT0190CharP
/-- The four-term elliptic-net relation for `normEDS`. -/
theorem normEDS_net {R : Type*} [CommRing R] (b c d : R) (p q r s : ℤ) :
    EDSPort.net (normEDS b c d) p q r s = 0 := by
  let B : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let C : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let D : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hne : B ≠ 0 := MvPolynomial.X_ne_zero 0
  have h0 : EDSPort.net (normEDS B C D) p q r s = 0 :=
    EDSPort.net_of_oddRec_evenRec
      (W := normEDS B C D)
      (fun k => normEDS_neg _ _ _ k)
      (normEDS_zero _ _ _)
      (by rw [normEDS_one]; exact one_mem _)
      (by rw [normEDS_two]; exact mem_nonZeroDivisors_of_ne_zero hne)
      (fun m _ => by unfold EDSPort.OddRec; rw [normEDS_one, normEDS_odd]; ring)
      (fun m _ => by
        unfold EDSPort.EvenRec
        rw [normEDS_one, normEDS_two]
        linear_combination normEDS_even B C D m)
      p q r s
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c, d]
  have h := congrArg f h0
  simp only [EDSPort.net, map_sub, map_add, map_mul, map_normEDS, map_zero] at h
  have hB : f B = b := by simp [f, B]
  have hC : f C = c := by simp [f, C]
  have hD : f D = d := by simp [f, D]
  rw [hB, hC, hD] at h
  exact h

namespace WardIdentity

open Polynomial

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- Division polynomials satisfy Ward's three-index elliptic-sequence relation.

The proof is the specialization of `normEDS_isEllSequence`, since Mathlib defines
`W.ψ` as the normalized EDS with initial parameters `ψ₂`, `Ψ₃`, and `preΨ₄`. -/
theorem psi_isEllSequence (m n r : ℤ) :
    W.ψ (m + n) * W.ψ (m - n) * W.ψ r ^ 2 =
      W.ψ (m + r) * W.ψ (m - r) * W.ψ n ^ 2 -
        W.ψ (n + r) * W.ψ (n - r) * W.ψ m ^ 2 :=
  normEDS_isEllSequence W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) m n r

/-- The adjacent-index Ward relation.  This is the `r = 1`, second index `2`
specialization of the full elliptic-sequence relation. -/
theorem psi_adjacent_ward (n : ℤ) :
    W.ψ (n + 2) * W.ψ (n - 2) =
      W.ψ (n + 1) * W.ψ (n - 1) * W.ψ 2 ^ 2 - W.ψ 3 * W.ψ n ^ 2 := by
  simpa only [show (2 + 1 : ℤ) = 3 by norm_num,
    show (2 - 1 : ℤ) = 1 by norm_num,
    W.ψ_one, one_pow, mul_one] using psi_isEllSequence W n 2 1

/-- The numerator made from five adjacent terms is the even recurrence in factored
form.  This version avoids division by either `ψ n` or `ψ 2`. -/
theorem psi_double_adjacent (n : ℤ) :
    W.ψ (2 * n) * W.ψ 2 =
      W.ψ n *
        (W.ψ (n - 1) ^ 2 * W.ψ (n + 2) -
          W.ψ (n - 2) * W.ψ (n + 1) ^ 2) := by
  rw [W.ψ_two]
  have h := W.ψ_even n
  linear_combination h

end WardIdentity


namespace Ward

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

variable [DecidableEq F]

noncomputable def v (n : ℤ) (x y : F) : F :=
  ((W.ψ n).eval (C y)).eval x

private theorem net_eval (x y : F) (p q r s : ℤ) :
    EDSPort.net (fun k => v W k x y) p q r s = 0 := by
  have h := normEDS_net W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) p q r s
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simpa only [EDSPort.net, v, WeierstrassCurve.ψ, eval_sub, eval_add, eval_mul,
    eval_zero] using he

theorem psiSq_eval_eq_v_sq {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = v W n x y ^ 2 := by
  have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n) ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (W.ΨSq n)) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have he := congrArg (AdjoinRoot.evalEval hxy) hm
  simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  exact he.symm

private theorem phi_eval_eq_ward_numerator {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.Φ n).eval x =
      x * v W n x y ^ 2 - v W (n + 1) x y * v W (n - 1) x y := by
  have he := congrArg (AdjoinRoot.evalEval hxy)
    (WeierstrassCurve.Affine.CoordinateRing.mk_φ W.toAffine n)
  simp only [AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  have he' : (W.Φ n).eval x = (W.φ n).evalEval x y := he.symm
  rw [he']
  simp only [WeierstrassCurve.φ, Polynomial.evalEval, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X]
  rfl

/-- Difference of the rational x coordinates attached to two Ward indices. -/
theorem ward_x_sub (x y : F)
    (m n : ℤ) (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0) :
    (x - v W (m + 1) x y * v W (m - 1) x y / v W m x y ^ 2) -
      (x - v W (n + 1) x y * v W (n - 1) x y / v W n x y ^ 2) =
      v W (n + m) x y * v W (n - m) x y /
        (v W n x y * v W m x y) ^ 2 := by
  have h := WardIdentity.psi_isEllSequence W n m 1
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simp only [eval_mul, eval_sub, eval_pow] at he
  change v W (n + m) x y * v W (n - m) x y * v W 1 x y ^ 2 =
    v W (n + 1) x y * v W (n - 1) x y * v W m x y ^ 2 -
      v W (m + 1) x y * v W (m - 1) x y * v W n x y ^ 2 at he
  have h1 : v W 1 x y = 1 := by simp [v]
  rw [h1, one_pow, mul_one] at he
  field_simp [hm, hn]
  linear_combination -he

noncomputable def wardX (n : ℤ) (x y : F) : F :=
  x - v W (n + 1) x y * v W (n - 1) x y / v W n x y ^ 2

theorem wardX_eq_divisionX {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) (hn : v W n x y ≠ 0) :
    wardX W n x y = (W.Φ n).eval x / (W.ΨSq n).eval x := by
  rw [psiSq_eval_eq_v_sq W hxy n, phi_eval_eq_ward_numerator W hxy n]
  dsimp [wardX]
  field_simp [hn]

noncomputable def wardZ (n : ℤ) (x y : F) : F :=
  v W (2 * n) x y / v W n x y ^ 4

private theorem ward_completed_square_eq_Z (n : ℤ) (x y : F)
    (hn : v W n x y ≠ 0) (h₂ : v W 2 x y ≠ 0) :
    (v W (n - 1) x y ^ 2 * v W (n + 2) x y -
        v W (n - 2) x y * v W (n + 1) x y ^ 2) /
      (v W 2 x y * v W n x y ^ 3) = wardZ W n x y := by
  have h := WardIdentity.psi_double_adjacent W n
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simp only [eval_mul, eval_sub, eval_pow] at he
  change v W (2 * n) x y * v W 2 x y =
    v W n x y * (v W (n - 1) x y ^ 2 * v W (n + 2) x y -
      v W (n - 2) x y * v W (n + 1) x y ^ 2) at he
  rw [wardZ]
  field_simp [hn, h₂]
  linear_combination -he

theorem wardZ_one (x y : F) (_h₂ : v W 2 x y ≠ 0) :
    wardZ W 1 x y = v W 2 x y := by
  simp [wardZ, v]

theorem wardX_one (x y : F) : wardX W 1 x y = x := by
  simp [wardX, v]

theorem wardX_sub (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0) :
    wardX W m x y - wardX W n x y =
      v W (n + m) x y * v W (n - m) x y /
        (v W n x y * v W m x y) ^ 2 := by
  exact ward_x_sub W x y m n hm hn

theorem wardX_ne (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardX W m x y ≠ wardX W n x y := by
  intro he
  have hdiff := wardX_sub W m n x y hm hn
  rw [he, sub_self] at hdiff
  exact (div_ne_zero (mul_ne_zero hadd hsub)
    (pow_ne_zero 2 (mul_ne_zero hn hm))) hdiff.symm

theorem wardX_sub_add (m n : ℤ) (x y : F)
    (hsub : v W (n - m) x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0) :
    wardX W (n - m) x y - wardX W (n + m) x y =
      v W (2 * n) x y * v W (2 * m) x y /
        (v W (n + m) x y * v W (n - m) x y) ^ 2 := by
  have h := wardX_sub W (n - m) (n + m) x y hsub hadd
  convert h using 1 <;> ring

theorem wardX_add (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardX W (n + m) x y = wardX W (n - m) x y -
      wardZ W n x y * wardZ W m x y /
        (wardX W m x y - wardX W n x y) ^ 2 := by
  have hdiff := wardX_sub W m n x y hm hn
  have hsum := wardX_sub_add W m n x y hsub hadd
  rw [hdiff]
  have hfrac :
      wardZ W n x y * wardZ W m x y /
          (v W (n + m) x y * v W (n - m) x y /
            (v W n x y * v W m x y) ^ 2) ^ 2 =
        v W (2 * n) x y * v W (2 * m) x y /
          (v W (n + m) x y * v W (n - m) x y) ^ 2 := by
    dsimp [wardZ]
    field_simp [hm, hn, hadd, hsub]
  rw [hfrac]
  linear_combination -hsum

private theorem wardZ_add_aux {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) -
        n₂ / n ^ 4 * (am * n / (a * m) ^ 2)) /
      (a * s / (n * m) ^ 2) =
        (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by
  field_simp [hm, hn, ha, hs]
  <;> ring

theorem wardZ_add (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardZ W (n + m) x y =
      (wardZ W m x y * (wardX W n x y - wardX W (n + m) x y) -
        wardZ W n x y * (wardX W m x y - wardX W (n + m) x y)) /
          (wardX W m x y - wardX W n x y) := by
  have hnet := (EDSPort.net_add_sub_iff (fun k => v W k x y) n m).mp
    (net_eval W x y (n + m) n (n - m) m)
  have hdiff := wardX_sub W m n x y hm hn
  have hdiffm := wardX_sub W m (n + m) x y hm hadd
  have hdiffn := wardX_sub W n (n + m) x y hn hadd
  have hdiffm' : wardX W m x y - wardX W (n + m) x y =
      v W (n + 2 * m) x y * v W n x y /
        (v W (n + m) x y * v W m x y) ^ 2 := by
    convert hdiffm using 1 <;> ring
  have hdiffn' : wardX W n x y - wardX W (n + m) x y =
      v W (2 * n + m) x y * v W m x y /
        (v W (n + m) x y * v W n x y) ^ 2 := by
    convert hdiffn using 1 <;> ring
  rw [hdiff, hdiffm', hdiffn']
  dsimp [wardZ]
  rw [wardZ_add_aux hm hn hadd hsub]
  rw [eq_div_iff (pow_ne_zero 4 hadd)]
  field_simp [hm, hn, hsub]
  linear_combination hnet

/-- The polynomial formula for the x-coordinate of a doubled affine point. -/
theorem doubling_x_coordinate {x y : F}
    (hxy : W.toAffine.Equation x y)
    (hy : y ≠ W.toAffine.negY x y) :
    (W.Φ 2).eval x =
      (W.ΨSq 2).eval x *
        W.toAffine.addX x x (W.toAffine.slope x x y y) := by
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  rw [W.Φ_two, W.ΨSq_two, W.toAffine.slope_of_Y_ne rfl hy]
  simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Affine.addX, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  field_simp [hd]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    WeierstrassCurve.Affine.negY] at ⊢
  linear_combination
    (4 * (x ^ 4 - (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 -
      2 * (W.a₃ ^ 2 + 4 * W.a₆) * x -
      (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
        W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) +
      (4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 +
        2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
        (W.a₃ ^ 2 + 4 * W.a₆)) * ((W.a₁ ^ 2 + 4 * W.a₂) + 8 * x)) * heq

/-- The point addition operation uses precisely the x-coordinate in the
division-polynomial doubling identity. -/
theorem doubling_point {x y : F} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) :
    2 • (Point.some x y h) =
      Point.some
        (W.toAffine.addX x x (W.toAffine.slope x x y y))
        (W.toAffine.addY x x y (W.toAffine.slope x x y y))
        (W.toAffine.nonsingular_add h h (fun hxy => hy hxy.right)) := by
  rw [two_nsmul]
  exact Point.add_self_of_Y_ne hy

theorem v_two (x y : F) : v W 2 x y = y - W.toAffine.negY x y := by
  simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
    WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.negY]
  ring

set_option maxRecDepth 8192 in
/-- The tangent-coordinate doubling identity has no factor of 2 to invert. -/
theorem doubling_z_coordinate {x y : F}
    (hxy : W.toAffine.Equation x y) (hy : y ≠ W.toAffine.negY x y) :
    let u := W.toAffine.addX x x (W.toAffine.slope x x y y)
    let z := W.toAffine.addY x x y (W.toAffine.slope x x y y)
    z - W.toAffine.negY u z = W.preΨ₄.eval x / (y - W.toAffine.negY x y) ^ 3 := by

  let d : F := y - W.toAffine.negY x y
  let t : F := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hd : d ≠ 0 := sub_ne_zero.mpr hy
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  have halg : -(2 * (t / d) + W.a₁) *
        ((t / d) ^ 2 + W.a₁ * (t / d) - W.a₂ - x - x) +
      2 * (t / d) * x - 2 * y - W.a₃ = W.preΨ₄.eval x / d ^ 3 := by
    field_simp [hd]
    simp only [WeierstrassCurve.preΨ₄, eval_add, eval_mul,
      eval_pow, eval_C, eval_X, eval_ofNat,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    dsimp [d, t, WeierstrassCurve.Affine.negY]
    linear_combination
      (W.a₁ ^ 4 * x + W.a₁ ^ 3 * W.a₃ + 8 * W.a₁ ^ 2 * W.a₂ * x +
        2 * W.a₁ ^ 2 * W.a₄ + 10 * W.a₁ ^ 2 * x ^ 2 +
        4 * W.a₁ * W.a₂ * W.a₃ - 4 * W.a₁ * W.a₃ * x -
        16 * W.a₁ * x * y + 16 * W.a₂ ^ 2 * x + 8 * W.a₂ * W.a₄ +
        56 * W.a₂ * x ^ 2 - 8 * W.a₃ ^ 2 - 16 * W.a₃ * y +
        8 * W.a₄ * x - 16 * W.a₆ + 56 * x ^ 3 - 16 * y ^ 2) * heq
  dsimp only
  rw [W.toAffine.slope_of_Y_ne rfl hy]
  change _ = W.preΨ₄.eval x / d ^ 3
  rw [← halg]
  dsimp only [d, t, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY]
  ring

/-- A Ward index agrees with the actual multiple in x and tangent coordinates.
Keeping its actual y-coordinate allows this assertion in characteristic 2. -/
def ActualCoordinates {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) : Prop :=
  ∃ (z : F) (hz : W.toAffine.Nonsingular (wardX W n x y) z),
    n • Point.some x y h = Point.some (wardX W n x y) z hz ∧
    z - W.toAffine.negY (wardX W n x y) z = wardZ W n x y

theorem actualCoordinates_one {x y : F} (h : W.toAffine.Nonsingular x y) :
    ActualCoordinates W h 1 := by
  have hx := wardX_one W x y
  refine ⟨y, hx.symm ▸ h, ?_, ?_⟩
  · simp only [one_zsmul, Point.some.injEq]
    exact ⟨hx.symm, trivial⟩
  · rw [hx, wardZ, show (2 * 1 : ℤ) = 2 by norm_num]
    simpa [v] using (v_two W x y).symm

theorem actualCoordinates_two {x y : F} (h : W.toAffine.Nonsingular x y)
    (h₂ : v W 2 x y ≠ 0) : ActualCoordinates W h 2 := by
  have hy : y ≠ W.toAffine.negY x y := sub_ne_zero.mp (by
    simpa only [v_two W] using h₂)
  have hs := psiSq_eval_eq_v_sq W h.left 2
  have hX : W.toAffine.addX x x (W.toAffine.slope x x y y) =
      wardX W 2 x y := by
    rw [wardX_eq_divisionX W h.left 2 h₂, doubling_x_coordinate W h.left hy]
    rw [hs]
    field_simp [h₂]
  let z := W.toAffine.addY x x y (W.toAffine.slope x x y y)
  have hz : W.toAffine.Nonsingular (wardX W 2 x y) z := by
    rw [← hX]
    exact W.toAffine.nonsingular_add h h (fun he => hy he.right)
  refine ⟨z, hz, ?_, ?_⟩
  · rw [show (2 : ℤ) • Point.some x y h = (2 : ℕ) • Point.some x y h
      from natCast_zsmul _ _, doubling_point W h hy, Point.some.injEq]
    exact ⟨hX, rfl⟩
  · have hZ := doubling_z_coordinate W h.left hy
    dsimp only at hZ
    rw [hX] at hZ
    change z - W.toAffine.negY (wardX W 2 x y) z = _ at hZ
    rw [hZ, wardZ, show (2 * 2 : ℤ) = 4 by norm_num]
    have hv4 : v W 4 x y = W.preΨ₄.eval x * v W 2 x y := by
      simp [v, W.ψ_four]
    rw [hv4, ← v_two W x y]
    field_simp [h₂]

/-- Differential addition of actual points, proved without solving for y. -/
theorem actualCoordinates_add {x y : F} (h : W.toAffine.Nonsingular x y)
    (m n : ℤ) (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0) (hsub : v W (n - m) x y ≠ 0)
    (hM : ActualCoordinates W h m) (hN : ActualCoordinates W h n)
    (hS : ActualCoordinates W h (n - m)) :
    ActualCoordinates W h (n + m) := by
  obtain ⟨ym, hym, hM, hMz⟩ := hM
  obtain ⟨yn, hyn, hN, hNz⟩ := hN
  obtain ⟨ys, hys, hS, _⟩ := hS
  have hx := (wardX_ne W m n x y hm hn hadd hsub).symm
  have hminus :
      W.toAffine.addX (wardX W n x y) (wardX W m x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y) yn
          (W.toAffine.negY (wardX W m x y) ym)) = wardX W (n - m) x y := by
    have hg : n • Point.some x y h + -(m • Point.some x y h) =
        (n - m) • Point.some x y h := by rw [sub_zsmul]
    rw [hN, hM, hS, Point.neg_some, Point.add_of_X_ne hx, Point.some.injEq] at hg
    exact hg.1
  have hX :
      W.toAffine.addX (wardX W n x y) (wardX W m x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y) yn ym) =
        wardX W (n + m) x y := by
    rw [W.toAffine.addX_eq_addX_negY_sub _ _ hx, hminus, hMz, hNz]
    exact (wardX_add W m n x y hm hn hadd hsub).symm
  let z := W.toAffine.addY (wardX W n x y) (wardX W m x y) yn
    (W.toAffine.slope (wardX W n x y) (wardX W m x y) yn ym)
  have hz : W.toAffine.Nonsingular (wardX W (n + m) x y) z := by
    rw [← hX]
    exact W.toAffine.nonsingular_add hyn hym (fun he => hx he.left)
  refine ⟨z, hz, ?_, ?_⟩
  · rw [add_zsmul, hN, hM, Point.add_of_X_ne hx, Point.some.injEq]
    exact ⟨hX, rfl⟩
  · have hZ := W.toAffine.addY_sub_negY_addY yn ym hx
    dsimp only at hZ
    rw [hX, hMz, hNz, ← wardZ_add W m n x y hm hn hadd hsub] at hZ
    exact hZ

/-- Bounded multiplication formula in all characteristics. -/
theorem actualCoordinates_upto {x y : F} (h : W.toAffine.Nonsingular x y)
    (N : ℕ) (hψ : ∀ k : ℕ, 0 < k → k ≤ N → v W (k : ℤ) x y ≠ 0) :
    ∀ k : ℕ, 0 < k → k ≤ N → ActualCoordinates W h (k : ℤ) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro hk; omega
  | one => intro _ _; exact actualCoordinates_one W h
  | more k ih₀ ih₁ =>
    intro _ hkN
    by_cases hk : k = 0
    · subst k
      exact actualCoordinates_two W h (hψ 2 (by omega) hkN)
    have hk₀ := ih₀ (by omega) (by omega)
    have hk₁ := ih₁ (by omega) (by omega)
    have hm : v W 1 x y ≠ 0 := by simp [v]
    have hn : v W ((k : ℤ) + 1) x y ≠ 0 := by
      simpa only [Int.natCast_add, Int.natCast_one] using hψ (k + 1) (by omega) (by omega)
    have ha : v W (((k : ℤ) + 1) + 1) x y ≠ 0 := by
      convert hψ (k + 2) (by omega) hkN using 1 <;> push_cast <;> ring
    have hs : v W (((k : ℤ) + 1) - 1) x y ≠ 0 := by
      simpa using hψ k (by omega) (by omega)
    have h1 := actualCoordinates_one W h
    have h2 : ActualCoordinates W h ((k : ℤ) + 1) := by
      simpa only [Int.natCast_add, Int.natCast_one] using hk₁
    have h0 : ActualCoordinates W h (((k : ℤ) + 1) - 1) := by simpa using hk₀
    have h3 := actualCoordinates_add W h 1 ((k : ℤ) + 1) hm hn ha hs h1 h2 h0
    simpa only [Int.natCast_add, Int.natCast_one, add_assoc] using h3

end Ward
end NT0190CharP

/-! ===== torsion ===== -/
/-
NT0190CHARP torsion finiteness and exact division-polynomial root criterion.
EDS zero propagation and finite-root set arguments are copied inline from
solutions/GTM106_Ch3_Ex_3_8.lean, with all characteristic restrictions removed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NT0190CharP
namespace EDSZeroMultiples

open MvPolynomial

private theorem normEDS_two_three_two (n : ℤ) :
    normEDS (2 : ℤ) 3 2 n = n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using normEDSRec with
    | zero => simp
    | one => simp
    | two => simp
    | three => simp
    | four => simp
    | even m h₁ h₂ h₃ h₄ h₅ =>
      have he := normEDS_even (2 : ℤ) 3 2 ((m : ℤ) + 3)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by
        simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by
        simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by
        simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by
        simpa [add_comm] using h₄
      have h₅' : normEDS (2 : ℤ) 3 2 (5 + (m : ℤ)) = 5 + (m : ℤ) := by
        simpa [add_comm] using h₅
      rw [h₁', h₂', h₃', h₄', h₅'] at he
      have ht : ((6 + m * 2 : ℕ) : ℤ) = 6 + (m : ℤ) * 2 := by omega
      rw [ht]
      have hpoly :
          (2 + (m : ℤ)) ^ 2 * (3 + m) * (5 + m) -
            (3 + m) * (1 + m) * (4 + m) ^ 2 =
          2 * (6 + m * 2) := by ring
      rw [hpoly] at he
      exact (mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0)) (by simpa [mul_comm] using he)
    | odd m h₁ h₂ h₃ h₄ =>
      have he := normEDS_odd (2 : ℤ) 3 2 ((m : ℤ) + 2)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by
        simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by
        simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by
        simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by
        simpa [add_comm] using h₄
      rw [h₁', h₂', h₃', h₄'] at he
      have ht : ((5 + m * 2 : ℕ) : ℤ) = 5 + (m : ℤ) * 2 := by omega
      rw [ht]
      linear_combination he
  | neg ih n =>
    simp only [normEDS_neg]
    congr 1
    simpa using ih n

private noncomputable abbrev U := MvPolynomial (Fin 3) ℤ
private noncomputable abbrev uW : ℤ → U := normEDS (X 0) (X 1) (X 2)

private theorem uW_ne_zero {n : ℤ} (hn : n ≠ 0) : uW n ≠ 0 := by
  intro hz
  let f : U →+* ℤ := eval₂Hom (Int.castRingHom ℤ) ![2, 3, 2]
  have he := congrArg f hz
  simp only [uW, map_normEDS, map_zero] at he
  have h0 : f (X 0) = 2 := by simp [f]
  have h1 : f (X 1) = 3 := by simp [f]
  have h2 : f (X 2) = 2 := by simp [f]
  rw [h0, h1, h2, normEDS_two_three_two] at he
  exact hn he

private theorem universal_mul_compl_nat (k : ℤ) (n : ℕ) :
    uW k * complEDS (X 0 : U) (X 1) (X 2) k (n : ℤ) = uW ((n : ℤ) * k) := by
  by_cases hk : k = 0
  · subst k
    simp [uW]
  induction n using complEDSRec with
  | zero => simp [uW]
  | one => simp [uW]
  | even m ih =>
      rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by omega,
        complEDS_even]
      calc
        uW k * (complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ) *
            complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k)) =
            (uW k * complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ)) *
              complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k) := by ring
        _ = uW (((m + 1 : ℕ) : ℤ) * k) *
              complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k) := by rw [ih]
        _ = uW (2 * (((m + 1 : ℕ) : ℤ) * k)) :=
          normEDS_mul_complEDS₂ (X 0 : U) (X 1) (X 2) _
        _ = uW ((2 * ((m + 1 : ℕ) : ℤ)) * k) := by congr 1 <;> ring
  | odd m ih₁ ih₂ =>
      rw [show ((2 * (m + 1) + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + 1 by omega,
        complEDS_odd]
      have hs₁ : uW k ^ 2 *
          complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ) ^ 2 =
          uW (((m + 1 : ℕ) : ℤ) * k) ^ 2 := by
        rw [← mul_pow, ih₁]
      have hs₂ : uW k ^ 2 *
          complEDS (X 0) (X 1) (X 2) k ((m + 2 : ℕ) : ℤ) ^ 2 =
          uW (((m + 2 : ℕ) : ℤ) * k) ^ 2 := by
        rw [← mul_pow, ih₂]
      have hward := normEDS_isEllSequence (X 0 : U) (X 1) (X 2)
        (((m + 2 : ℕ) : ℤ) * k) (((m + 1 : ℕ) : ℤ) * k) 1
      have hsum : (((m + 2 : ℕ) : ℤ) * k) + (((m + 1 : ℕ) : ℤ) * k) =
          (2 * ((m + 1 : ℕ) : ℤ) + 1) * k := by push_cast; ring
      have hdiff : (((m + 2 : ℕ) : ℤ) * k) - (((m + 1 : ℕ) : ℤ) * k) = k := by
        push_cast
        ring
      have hward' :
          uW ((2 * ((m + 1 : ℕ) : ℤ) + 1) * k) * uW k =
            uW (((m + 2 : ℕ) : ℤ) * k + 1) *
                uW (((m + 2 : ℕ) : ℤ) * k - 1) *
                uW (((m + 1 : ℕ) : ℤ) * k) ^ 2 -
              uW (((m + 1 : ℕ) : ℤ) * k + 1) *
                uW (((m + 1 : ℕ) : ℤ) * k - 1) *
                uW (((m + 2 : ℕ) : ℤ) * k) ^ 2 := by
        simp only [uW, normEDS_one, one_pow, mul_one] at hward ⊢
        simpa only [uW, normEDS_one, one_pow, mul_one, hsum, hdiff] using hward
      have hh :
          uW ((2 * ((m + 1 : ℕ) : ℤ) + 1) * k) * uW k =
            uW k ^ 2 * complEDS (X 0) (X 1) (X 2) k
              (2 * ((m + 1 : ℕ) : ℤ) + 1) := by
        rw [complEDS_odd]
        rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega]
        rw [hward', ← hs₁, ← hs₂]
        ring
      apply (mul_left_cancel₀ (uW_ne_zero hk))
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega]
      have := hh.symm
      rw [complEDS_odd] at this
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega] at this
      convert this using 1 <;> ring



/-- Every zero of a normalized EDS propagates to all of its natural multiples. -/
theorem normEDS_zero_nat_mul {R : Type*} [CommRing R] (b c d : R)
    {r : ℤ} (hr : normEDS b c d r = 0) (q : ℕ) :
    normEDS b c d ((q : ℤ) * r) = 0 := by
  let f : U →+* R := eval₂Hom (Int.castRingHom R) ![b, c, d]
  have h := congrArg f (universal_mul_compl_nat r q)
  simp only [map_mul, map_normEDS, map_complEDS] at h
  have h0 : f (X 0) = b := by simp [f]
  have h1 : f (X 1) = c := by simp [f]
  have h2 : f (X 2) = d := by simp [f]
  rw [h0, h1, h2, hr, zero_mul] at h
  exact h.symm


end EDSZeroMultiples
namespace Ward
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [DecidableEq F]
private lemma v_eq_normEDS {x y : F} (k : ℤ) :
    v W k x y =
      normEDS (v W 2 x y)
        (v W 3 x y) (W.preΨ₄.eval x) k := by
  let f : F[X][Y] →+* F :=
    (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (C y))
  have hb : f W.ψ₂ = v W 2 x y := by
    simp [f, v, W.ψ_two]
  have hc : f (C W.Ψ₃) = v W 3 x y := by
    simp [f, v, W.ψ_three]
  have hd : f (C W.preΨ₄) = W.preΨ₄.eval x := by simp [f]
  have hm := map_normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) f k
  rw [hb, hc, hd] at hm
  exact hm

theorem v_zero_nat_mul {x y : F} {r : ℕ}
    (hr : v W (r : ℤ) x y = 0) (q : ℕ) :
    v W ((q * r : ℕ) : ℤ) x y = 0 := by
  rw [v_eq_normEDS W] at hr ⊢
  convert EDSZeroMultiples.normEDS_zero_nat_mul
    (v W 2 x y) (v W 3 x y)
      (W.preΨ₄.eval x) hr q using 1 <;> push_cast <;> ring


/-- The first positive zero of the division sequence is the order of the point.
This direction only uses the characteristic-free bounded coordinate formula. -/
theorem nsmul_eq_zero_of_first_v_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {r : ℕ} (hr2 : 2 ≤ r)
    (hzero : v W (r : ℤ) x y = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < r → v W (k : ℤ) x y ≠ 0) :
    r • Point.some x y h = 0 := by
  by_cases hr : r = 2
  · subst r
    have hy : y = W.toAffine.negY x y := by
      have hz : v W 2 x y = 0 := by simpa using hzero
      exact sub_eq_zero.mp ((v_two W x y).symm.trans hz)
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq hy
  have hrgt : 2 < r := by omega
  obtain ⟨z, hz, hmul, _⟩ := actualCoordinates_upto W h (r - 1)
    (fun k hk hkr => hmin k hk (by omega)) (r - 1) (by omega) le_rfl
  have hp : v W ((r - 1 : ℕ) : ℤ) x y ≠ 0 := hmin _ (by omega) (by omega)
  have h1 : v W 1 x y ≠ 0 := by simp [v]
  have hx : wardX W ((r - 1 : ℕ) : ℤ) x y = x := by
    have hd := wardX_sub W 1 ((r - 1 : ℕ) : ℤ) x y h1 hp
    have hcast : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by omega
    rw [hcast, hzero, zero_mul, zero_div, wardX_one] at hd
    exact (sub_eq_zero.mp hd).symm
  let R := Point.some (wardX W ((r - 1 : ℕ) : ℤ) x y) z hz
  have hxrep : R.xRep = (Point.some x y h).xRep := by
    exact Matrix.vecCons_inj.mpr ⟨hx, rfl⟩
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with heq | hneg
  · have hprev : (r - 1) • Point.some x y h = Point.some x y h := by
      exact (show (r - 1) • Point.some x y h = R from
        by simpa only [natCast_zsmul] using hmul).trans heq
    have hsub : (r - 2) • Point.some x y h = 0 := by
      have hind : r - 2 + 1 = r - 1 := by omega
      have hs : (r - 2) • Point.some x y h + Point.some x y h =
          0 + Point.some x y h := by
        rw [← succ_nsmul, hind, hprev, zero_add]
      exact add_right_cancel hs
    obtain ⟨u, hu, hformula, _⟩ := actualCoordinates_upto W h (r - 2)
      (fun k hk hkr => hmin k hk (by omega)) (r - 2) (by omega) le_rfl
    rw [natCast_zsmul, hsub] at hformula
    exact (Point.some_ne_zero _ hformula.symm).elim
  · have hprev : (r - 1) • Point.some x y h = -Point.some x y h := by
      exact (show (r - 1) • Point.some x y h = R from
        by simpa only [natCast_zsmul] using hmul).trans hneg
    calc
      r • Point.some x y h = (r - 1) • Point.some x y h + Point.some x y h := by
        rw [← succ_nsmul]
        congr 1
        omega
      _ = 0 := by rw [hprev, neg_add_cancel]

/-- A killed affine point has an exact zero at the killing index, even when
some earlier division polynomials vanish identically in the characteristic. -/
theorem v_eq_zero_of_nsmul_eq_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {m : ℕ} (hm : 0 < m)
    (htor : m • Point.some x y h = 0) : v W (m : ℤ) x y = 0 := by
  have hex : ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ v W (r : ℤ) x y = 0 := by
    by_contra hn
    push_neg at hn
    have hall : ∀ k : ℕ, 0 < k → k ≤ m → v W (k : ℤ) x y ≠ 0 := hn
    obtain ⟨z, hz, hmul, _⟩ := actualCoordinates_upto W h m hall m hm le_rfl
    rw [natCast_zsmul, htor] at hmul
    exact Point.some_ne_zero _ hmul.symm
  let r := Nat.find hex
  have hrpos : 0 < r := (Nat.find_spec hex).1
  have hrle : r ≤ m := (Nat.find_spec hex).2.1
  have hrzero : v W (r : ℤ) x y = 0 := (Nat.find_spec hex).2.2
  have hmin : ∀ k : ℕ, 0 < k → k < r → v W (k : ℤ) x y ≠ 0 := by
    intro k hk hkr hkzero
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hk, by omega, hkzero⟩)) hkr
  have hr2 : 2 ≤ r := by
    by_contra hn
    have hr1 : r = 1 := by omega
    rw [hr1] at hrzero
    simpa [v] using hrzero
  have hrP := nsmul_eq_zero_of_first_v_zero W h hr2 hrzero hmin
  have hrem : (m % r) • Point.some x y h = 0 := by
    have he : m • Point.some x y h = (m % r) • Point.some x y h := by
      conv_lhs => rw [← Nat.div_add_mod m r]
      rw [add_nsmul, mul_nsmul, hrP, nsmul_zero, zero_add]
    exact he.symm.trans htor
  have hrem0 : m % r = 0 := by
    by_contra hn
    have hlt := Nat.mod_lt m hrpos
    obtain ⟨z, hz, hmul, _⟩ := actualCoordinates_upto W h (m % r)
      (fun k hk hkr => hmin k hk (lt_of_le_of_lt hkr hlt))
      (m % r) (Nat.pos_of_ne_zero hn) le_rfl
    rw [natCast_zsmul, hrem] at hmul
    exact Point.some_ne_zero _ hmul.symm
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hrem0
  have hz := v_zero_nat_mul W hrzero q
  simpa only [hq, Nat.mul_comm] using hz


/-- Nonzero torsion points are roots of the single squared division polynomial. -/
theorem psiSq_isRoot_of_nsmul_eq_zero (m : ℕ) (hm : 0 < m)
    (P : W.toAffine.Point) (htor : m • P = 0) (hP : P ≠ 0) :
    (W.ΨSq (m : ℤ)).IsRoot (P.xRep 0) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have hv := v_eq_zero_of_nsmul_eq_zero W h hm htor
    change (W.ΨSq (m : ℤ)).eval x = 0
    rw [psiSq_eval_eq_v_sq W h.left, hv, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Ward

end NT0190CharP

namespace NT0190CharP.Ward
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [DecidableEq F]
/-- The exact nonvanishing division criterion identifies the x coordinate of
an actual multiple, without a restriction on the characteristic. -/
theorem xRep_nsmul_of_v_ne_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ} (hn : 0 < n)
    (hvn : v W (n : ℤ) x y ≠ 0) :
    (n • Point.some x y h).xRep = ![wardX W (n : ℤ) x y, 1] := by
  let Z : Set ℕ := {k | 0 < k ∧ v W (k : ℤ) x y = 0}
  by_cases hZ : Z.Nonempty
  · let r := sInf Z
    have hrmem : r ∈ Z := Nat.sInf_mem hZ
    have hrpos : 0 < r := hrmem.1
    have hrzero : v W (r : ℤ) x y = 0 := hrmem.2
    have hrmin : ∀ k : ℕ, 0 < k → k < r → v W (k : ℤ) x y ≠ 0 := by
      intro k hk hkr hkz
      exact (Nat.not_lt_of_ge (Nat.sInf_le (show k ∈ Z from ⟨hk, hkz⟩))) hkr
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      rw [hr1] at hrzero
      simpa [v] using hrzero
    have hrP := nsmul_eq_zero_of_first_v_zero W h hr2 hrzero hrmin
    let q := n / r
    let s := n % r
    have hnqr : n = q * r + s := by
      simpa [q, s, Nat.mul_comm] using (Nat.div_add_mod n r).symm
    have hslt : s < r := Nat.mod_lt n hrpos
    have hsne : s ≠ 0 := by
      intro hs0
      apply hvn
      have hz := v_zero_nat_mul W hrzero q
      convert hz using 1
      rw [hnqr, hs0, add_zero]
    have hvs : v W (s : ℤ) x y ≠ 0 := hrmin s (Nat.pos_of_ne_zero hsne) hslt
    have hdiffzero : v W ((n : ℤ) - (s : ℤ)) x y = 0 := by
      have hz := v_zero_nat_mul W hrzero q
      convert hz using 1
      rw [hnqr]
      push_cast
      ring
    have hwardeq : wardX W (s : ℤ) x y = wardX W (n : ℤ) x y := by
      have hd := wardX_sub W (s : ℤ) (n : ℤ) x y hvs hvn
      rw [hdiffzero, mul_zero, zero_div] at hd
      exact sub_eq_zero.mp hd
    have hnP : n • Point.some x y h = s • Point.some x y h := by
      rw [hnqr, add_nsmul, mul_nsmul]
      rw [show r • q • Point.some x y h = q • (r • Point.some x y h) by
        rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]]
      rw [hrP, nsmul_zero, zero_add]
    obtain ⟨z, hz, hmul, _⟩ := actualCoordinates_upto W h s
      (fun k hk hks => hrmin k hk (lt_of_le_of_lt hks hslt))
      s (Nat.pos_of_ne_zero hsne) le_rfl
    have hmul' : s • Point.some x y h = Point.some (wardX W (s : ℤ) x y) z hz := by
      simpa only [natCast_zsmul] using hmul
    rw [hnP, hmul', Point.xRep_some]
    exact Matrix.vecCons_inj.mpr ⟨hwardeq, rfl⟩
  · have hall : ∀ k : ℕ, 0 < k → k ≤ n → v W (k : ℤ) x y ≠ 0 := by
      intro k hk _ hkz
      exact hZ ⟨k, hk, hkz⟩
    obtain ⟨z, hz, hmul, _⟩ := actualCoordinates_upto W h n hall n hn le_rfl
    have hmul' : n • Point.some x y h = Point.some (wardX W (n : ℤ) x y) z hz := by
      simpa only [natCast_zsmul] using hmul
    rw [hmul', Point.xRep_some]



theorem exists_coordinates_of_v_ne_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ} (hn : 0 < n)
    (hvn : v W (n : ℤ) x y ≠ 0) :
    ∃ (z : F) (hz : W.toAffine.Nonsingular (wardX W (n : ℤ) x y) z),
      n • Point.some x y h = Point.some (wardX W (n : ℤ) x y) z hz := by
  have hx := xRep_nsmul_of_v_ne_zero W h hn hvn
  cases he : n • Point.some x y h with
  | zero =>
    have hh := congrFun hx 1
    rw [he] at hh
    simpa [Point.xRep] using hh
  | some u z hz =>
    rw [he, Point.xRep_some] at hx
    have hu : u = wardX W (n : ℤ) x y := (Matrix.vecCons_inj.mp hx).1
    subst u
    exact ⟨z, hz, rfl⟩

end NT0190CharP.Ward
/-! ===== fiber ===== -/
/- NT0190CHARP: separable fibers of the rational division-coordinate map. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial WeierstrassCurve
namespace NT0190CharP
section PolynomialFiber
variable {F : Type*} [Field F]

/-- A numerator whose degree exceeds the denominator degree by one has a
nonzero rational derivative in every characteristic. -/
theorem wronskian_ne_zero_of_degree_succ (p q : F[X]) (N : ℕ)
    (hp : p.natDegree = N + 1) (hq : q.natDegree = N) (hq0 : q ≠ 0) :
    derivative p * q - p * derivative q ≠ 0 := by
  have hp0 : p ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hp; omega
  have hcoeff : (derivative p * q - p * derivative q).coeff (2 * N) =
      p.leadingCoeff * q.leadingCoeff := by
    rw [coeff_sub]
    have h₁ : (derivative p * q).coeff (2 * N) =
        p.leadingCoeff * (N + 1 : F) * q.leadingCoeff := by
      rw [show 2 * N = N + N by omega,
        coeff_mul_add_eq_of_natDegree_le
          ((natDegree_derivative_le p).trans (by omega)) hq.le,
        coeff_derivative, ← hp, coeff_natDegree, ← hq, coeff_natDegree]
    rw [h₁]
    by_cases hN : N = 0
    · have hqdeg : q.natDegree = 0 := hq.trans hN
      rw [derivative_of_natDegree_zero hqdeg, mul_zero, coeff_zero]
      rw [hN]
      simp
    · have h₂ : (p * derivative q).coeff (2 * N) =
          p.leadingCoeff * (q.leadingCoeff * (N : F)) := by
        rw [show 2 * N = (N + 1) + (N - 1) by omega,
          coeff_mul_add_eq_of_natDegree_le hp.le
            ((natDegree_derivative_le q).trans (by omega)),
          coeff_derivative,
          show N - 1 + 1 = N by omega, ← hp, coeff_natDegree, ← hq, coeff_natDegree]
        rw [hq]
        norm_num [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN)]
      rw [h₂]
      push_cast
      ring
  intro hz
  have hc := congrArg (fun z : F[X] => z.coeff (2 * N)) hz
  change (derivative p * q - p * derivative q).coeff (2 * N) = 0 at hc
  rw [hcoeff] at hc
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (leadingCoeff_ne_zero.mpr hq0)) hc

variable [IsAlgClosed F]

/-- Excluding finitely many critical values gives a separable fiber, and an
additional nonzero polynomial can exclude any prescribed finite exceptional set. -/
theorem exists_separable_fiber (p q g : F[X]) (hq : q ≠ 0) (hg : g ≠ 0)
    (hcop : IsCoprime p q)
    (hw : derivative p * q - p * derivative q ≠ 0) :
    ∃ a : F, g.eval a ≠ 0 ∧ (p - C a * q).Separable := by
  classical
  let w := derivative p * q - p * derivative q
  let bad : Set F := (fun z : F => p.eval z / q.eval z) '' {z | w.IsRoot z}
  have hbad : bad.Finite := (finite_setOf_isRoot hw).image _
  have hbad' : (bad ∪ {a | g.IsRoot a}).Finite := hbad.union (finite_setOf_isRoot hg)
  obtain ⟨a, ha⟩ := hbad'.exists_notMem
  refine ⟨a, ?_, ?_⟩
  · exact fun h => ha (Or.inr h)
  · apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F
      (p - C a * q) (derivative (p - C a * q))).mpr
    intro z
    by_cases hf : (p - C a * q).eval z = 0
    · right
      change (derivative (p - C a * q)).eval z ≠ 0
      intro hd
      have hqz : q.eval z ≠ 0 := by
        intro hz
        rcases aeval_ne_zero_of_isCoprime hcop z with hpz | hqz
        · apply hpz
          simpa [eval_sub, eval_mul, eval_C, hz] using hf
        · exact hqz (by simpa only [aeval_def] using hz)
      have hpa : p.eval z = a * q.eval z := by
        simpa only [eval_sub, eval_mul, eval_C, sub_eq_zero] using hf
      have hdpa : (derivative p).eval z = a * (derivative q).eval z := by
        exact sub_eq_zero.mp (by simpa [derivative_sub, derivative_mul, derivative_C] using hd)
      have hwz : w.IsRoot z := by
        change (derivative p * q - p * derivative q).eval z = 0
        simp only [eval_sub, eval_mul, hpa, hdpa]
        ring
      apply ha
      left
      exact ⟨z, hwz, (div_eq_iff hqz).mpr hpa⟩
    · left
      simpa only [aeval_def] using hf

end PolynomialFiber

section DivisionFiber
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

theorem division_wronskian_ne_zero (m : ℕ) [NeZero (m : F)] :
    derivative (W.Φ (m : ℤ)) * W.ΨSq (m : ℤ) -
      W.Φ (m : ℤ) * derivative (W.ΨSq (m : ℤ)) ≠ 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => by simpa [hm] using NeZero.ne (m : F))
  have hcast : ((m : ℤ) : F) ≠ 0 := by exact_mod_cast NeZero.ne (m : F)
  apply wronskian_ne_zero_of_degree_succ _ _ (m ^ 2 - 1)
  · rw [W.natDegree_Φ]
    simp only [Int.natAbs_natCast]
    have : 0 < m ^ 2 := pow_pos hm _
    omega
  · simpa using W.natDegree_ΨSq hcast
  · exact W.ΨSq_ne_zero hcast

end DivisionFiber
end NT0190CharP
/-! ===== cardinality ===== -/
/- NT0190CHARP: exact torsion criterion and cardinality in all characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NT0190CharP
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
section EDSApparition
variable {R : Type*} [CommRing R] [IsDomain R]
/-- Rank of apparition divisibility for a normalized elliptic divisibility sequence. -/
theorem first_zero_dvd (b c d : R) {ρ n : ℕ}
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0))
    (hρpos : 0 < ρ) (hρ : normEDS b c d (ρ : ℤ) = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < ρ → normEDS b c d (k : ℤ) ≠ 0)
    (hn : normEDS b c d (n : ℤ) = 0) : ρ ∣ n := by
  have hρp1 : normEDS b c d ((ρ : ℤ) + 1) ≠ 0 := by
    intro hz
    exact NormEDS.normEDS_not_consecutive_zeros b c d h23 h34 (ρ : ℤ)
      ⟨hρ, hz⟩
  have hρm1 : normEDS b c d ((ρ : ℤ) - 1) ≠ 0 := by
    intro hz
    exact NormEDS.normEDS_not_consecutive_zeros' b c d h23 h34 (ρ : ℤ)
      ⟨hρ, hz⟩
  have hdesc : ∀ M k : ℕ, k ≤ M → normEDS b c d (k : ℤ) = 0 → ρ ∣ k := by
    intro M
    induction M with
    | zero =>
        intro k hk _
        have hk0 : k = 0 := by omega
        subst hk0
        exact dvd_zero ρ
    | succ M ih =>
        intro k hk hkz
        rcases Nat.lt_or_ge k ρ with hlt | hge
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact dvd_zero ρ
          · exact absurd hkz (hmin k hkpos hlt)
        · rcases Nat.lt_or_ge k (M + 1) with hkM | hkM
          · exact ih k (by omega) hkz
          · have hstep : normEDS b c d ((k : ℤ) - ρ) = 0 :=
              NormEDS.normEDS_sub_eq_zero_of_eq_zero
                b c d hρ hρp1 hρm1 hkz
            have hdvd : ρ ∣ k - ρ := by
              refine ih (k - ρ) (by omega) ?_
              rw [show (((k - ρ : ℕ)) : ℤ) = (k : ℤ) - ρ by omega]
              exact hstep
            have hadd : ρ ∣ k - ρ + ρ := dvd_add hdvd dvd_rfl
            rwa [Nat.sub_add_cancel hge] at hadd
  exact hdesc n n le_rfl hn



end EDSApparition

section TorsionCriterion
variable {F : Type*} [Field F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [DecidableEq F]
theorem v_eq_normEDS_for_card {x y : F} (k : ℤ) :
    Ward.v W k x y =
      normEDS (Ward.v W 2 x y)
        (Ward.v W 3 x y) (W.preΨ₄.eval x) k := by
  let f : F[X][Y] →+* F :=
    (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (C y))
  have hb : f W.ψ₂ = Ward.v W 2 x y := by
    simp [f, Ward.v, W.ψ_two]
  have hc : f (C W.Ψ₃) = Ward.v W 3 x y := by
    simp [f, Ward.v, W.ψ_three]
  have hd : f (C W.preΨ₄) = W.preΨ₄.eval x := by simp [f]
  have hm := map_normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) f k
  rw [hb, hc, hd] at hm
  exact hm


theorem nsmul_eq_zero_of_v_eq_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ} (hn : 0 < n)
    (hv : Ward.v W (n : ℤ) x y = 0) : n • Point.some x y h = 0 := by
  let Z : Set ℕ := {k | 0 < k ∧ Ward.v W (k : ℤ) x y = 0}
  have hZ : Z.Nonempty := ⟨n, hn, hv⟩
  let r := sInf Z
  have hrmem : r ∈ Z := Nat.sInf_mem hZ
  have hrpos : 0 < r := hrmem.1
  have hrzero : Ward.v W (r : ℤ) x y = 0 := hrmem.2
  have hrmin : ∀ k : ℕ, 0 < k → k < r → Ward.v W (k : ℤ) x y ≠ 0 := by
    intro k hk hkr hkz
    exact (Nat.not_lt_of_ge (Nat.sInf_le (show k ∈ Z from ⟨hk, hkz⟩))) hkr
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1] at hrzero
    simpa [Ward.v] using hrzero
  have hrP := Ward.nsmul_eq_zero_of_first_v_zero W h hr2 hrzero hrmin
  have h23 : ¬(Ward.v W 2 x y = 0 ∧ Ward.v W 3 x y = 0) := by
    intro hz
    apply no_psi2Sq_psi3_common_zero W x
    refine ⟨?_, ?_⟩
    · have he := Ward.psiSq_eval_eq_v_sq W h.left 2
      simpa [W.ΨSq_two, hz.1] using he
    · simpa [Ward.v, W.ψ_three] using hz.2
  have h34 : ¬(Ward.v W 3 x y = 0 ∧ W.preΨ₄.eval x = 0) := by
    intro hz
    have h3 : W.Ψ₃.eval x = 0 := by simpa [Ward.v, W.ψ_three] using hz.1
    have hp : (W.Φ 3).eval x = 0 := by simp [W.Φ_three, h3, hz.2]
    have hq : (W.ΨSq 3).eval x = 0 := by simp [W.ΨSq_three, h3]
    rcases aeval_ne_zero_of_isCoprime (coprime_phi_psiSq W 3) x with hp' | hq'
    · exact hp' (by simpa only [aeval_def] using hp)
    · exact hq' (by simpa only [aeval_def] using hq)
  have hdvd : r ∣ n := by
    apply first_zero_dvd (Ward.v W 2 x y) (Ward.v W 3 x y) (W.preΨ₄.eval x)
      h23 h34 hrpos
    · rwa [← v_eq_normEDS_for_card W]
    · intro k hk hkr
      rw [← v_eq_normEDS_for_card W]
      exact hrmin k hk hkr
    · rwa [← v_eq_normEDS_for_card W]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, mul_nsmul, hrP, nsmul_zero]

/-- The exact torsion/vanishing criterion in every characteristic. -/
theorem nsmul_eq_zero_iff_v_eq_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ} (hn : 0 < n) :
    n • Point.some x y h = 0 ↔ Ward.v W (n : ℤ) x y = 0 :=
  ⟨Ward.v_eq_zero_of_nsmul_eq_zero W h hn, nsmul_eq_zero_of_v_eq_zero W h hn⟩

/-- On an elliptic curve the tangent-denominator polynomial is nonzero even
in characteristic 2. -/
theorem psi2Sq_ne_zero : W.Ψ₂Sq ≠ 0 := by
  intro hz
  have hc3 := congrArg (fun p : F[X] => p.coeff 3) hz
  have hc2 := congrArg (fun p : F[X] => p.coeff 2) hz
  have hc0 := congrArg (fun p : F[X] => p.coeff 0) hz
  simp [WeierstrassCurve.Ψ₂Sq] at hc3 hc2 hc0
  have htwo : (2 : F) = 0 := by
    apply sq_eq_zero_iff.mp
    norm_num
    exact hc3
  have ha1 : W.a₁ = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [WeierstrassCurve.b₂, show (4 : F) = 0 by linear_combination 2 * htwo] using hc2
  have ha3 : W.a₃ = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [WeierstrassCurve.b₆, show (4 : F) = 0 by linear_combination 2 * htwo] using hc0
  apply W.isUnit_Δ.ne_zero
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, ha1, ha3,
    show (4 : F) = 0 by linear_combination 2 * htwo,
    show (8 : F) = 0 by linear_combination 4 * htwo]


private theorem exists_curve_y_card (x : F) : ∃ y : F, W.toAffine.Equation x y := by
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hcoeff : q.coeff 2 = 1 := by
      dsimp [q]
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X]
      simp only [coeff_C, coeff_X_pow]
      norm_num
    intro hd
    have hle := (Polynomial.degree_le_iff_coeff_zero q 0).mp hd.le 2 (by norm_num)
    rw [hcoeff] at hle
    exact one_ne_zero hle
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  have hy' := hy.eq_zero
  dsimp [q] at hy'
  rw [WeierstrassCurve.Affine.equation_iff']
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_mul, add_assoc] using hy'

/-- Each finite division fiber polynomial has degree m². -/
theorem natDegree_division_fiber (m : ℕ) (hm : 0 < m) (a : F) :
    (W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)).natDegree = m ^ 2 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simpa using W.natDegree_Φ (m : ℤ)
  · have hN : 0 < m ^ 2 := pow_pos hm _
    calc
      (C a * W.ΨSq (m : ℤ)).natDegree ≤ (W.ΨSq (m : ℤ)).natDegree := natDegree_C_mul_le _ _
      _ ≤ m ^ 2 - 1 := by simpa using W.natDegree_ΨSq_le (m : ℤ)
      _ < (W.Φ (m : ℤ)).natDegree := by simpa [W.natDegree_Φ] using Nat.sub_lt hN (by decide : 0 < 1)

/-- A fiber above a point distinct from its negative is in bijection with the
roots of its x-coordinate division equation. -/
theorem division_fiber_equiv_roots (m : ℕ) (hm : 0 < m)
    {a b : F} (h : W.toAffine.Nonsingular a b)
    (hne : (Point.some a b h : W.toAffine.Point) ≠ -Point.some a b h) :
    Nonempty ({Q : W.toAffine.Point // m • Q = Point.some a b h} ≃
      (W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)).rootSet F) := by
  classical
  let f := W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)
  have hf : f ≠ 0 := by
    apply ne_zero_of_natDegree_gt
    rw [natDegree_division_fiber W m hm]
    exact pow_pos hm _
  let toX : {Q : W.toAffine.Point // m • Q = Point.some a b h} → F := fun Q => Q.1.xRep 0
  have hroot : ∀ Q : {Q : W.toAffine.Point // m • Q = Point.some a b h},
      f.IsRoot (toX Q) := by
    rintro ⟨Q, hQ⟩
    cases Q with
    | zero =>
      change m • (0 : W.toAffine.Point) = Point.some a b h at hQ
      rw [nsmul_zero] at hQ
      exact (Point.some_ne_zero h hQ.symm).elim
    | some x y hxy =>
      have hv : Ward.v W (m : ℤ) x y ≠ 0 := by
        intro hv
        have hz := nsmul_eq_zero_of_v_eq_zero W hxy hm hv
        rw [hQ] at hz
        exact Point.some_ne_zero h hz
      have hxrep := Ward.xRep_nsmul_of_v_ne_zero W hxy hm hv
      rw [hQ, Point.xRep_some] at hxrep
      have hx : Ward.wardX W (m : ℤ) x y = a := (Matrix.vecCons_inj.mp hxrep).1.symm
      have hdiv := Ward.wardX_eq_divisionX W hxy.left (m : ℤ) hv
      have hq : (W.ΨSq (m : ℤ)).eval x ≠ 0 := by
        rw [Ward.psiSq_eval_eq_v_sq W hxy.left]
        exact pow_ne_zero 2 hv
      have hp := (div_eq_iff hq).mp (hdiv.symm.trans hx)
      change (W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)).eval x = 0
      simpa only [eval_sub, eval_mul, eval_C] using sub_eq_zero.mpr hp
  let toRoot : {Q : W.toAffine.Point // m • Q = Point.some a b h} → f.rootSet F :=
    fun Q => ⟨toX Q, (mem_rootSet_of_ne hf).mpr (by simpa only [aeval_def] using hroot Q)⟩
  have hinj : Function.Injective toRoot := by
    rintro ⟨Q, hQ⟩ ⟨R, hR⟩ he
    have hx : Q.xRep 0 = R.xRep 0 := congrArg Subtype.val he
    have hQ0 : Q ≠ 0 := by
      intro hz
      subst Q
      exact Point.some_ne_zero h (by simpa using hQ.symm)
    have hR0 : R ≠ 0 := by
      intro hz
      subst R
      exact Point.some_ne_zero h (by simpa using hR.symm)
    have hxrep : Q.xRep = R.xRep := by
      cases Q with
      | zero => exact (hQ0 rfl).elim
      | some x y hxy =>
        cases R with
        | zero => exact (hR0 rfl).elim
        | some u v huv => exact Matrix.vecCons_inj.mpr ⟨hx, rfl⟩
    apply Subtype.ext
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with heq | hneg
    · exact heq
    · exfalso
      apply hne
      calc
        Point.some a b h = m • Q := hQ.symm
        _ = -(m • R) := by rw [hneg, smul_neg]
        _ = -Point.some a b h := by rw [hR]
  have hsurj : Function.Surjective toRoot := by
    rintro ⟨x, hx⟩
    have hfx : f.eval x = 0 := by simpa only [aeval_def] using (mem_rootSet_of_ne hf).mp hx
    have hq : (W.ΨSq (m : ℤ)).eval x ≠ 0 := by
      intro hz
      rcases aeval_ne_zero_of_isCoprime (coprime_phi_psiSq W (m : ℤ)) x with hp | hq
      · apply hp
        simpa only [f, eval_sub, eval_mul, eval_C, hz, mul_zero, sub_zero] using hfx
      · exact hq (by simpa only [aeval_def] using hz)
    obtain ⟨y, hy⟩ := exists_curve_y_card W x
    have hxy := WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy
    have hv : Ward.v W (m : ℤ) x y ≠ 0 := by
      intro hz
      apply hq
      rw [Ward.psiSq_eval_eq_v_sq W hy, hz]
      simp
    have hdiv : Ward.wardX W (m : ℤ) x y = a := by
      rw [Ward.wardX_eq_divisionX W hy _ hv]
      apply (div_eq_iff hq).mpr
      exact sub_eq_zero.mp (by simpa only [f, eval_sub, eval_mul, eval_C] using hfx)
    have hxrep := Ward.xRep_nsmul_of_v_ne_zero W hxy hm hv
    rw [hdiv] at hxrep
    have heq : (m • Point.some x y hxy).xRep = (Point.some a b h).xRep := hxrep
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep heq with hmul | hmul
    · refine ⟨⟨Point.some x y hxy, hmul⟩, ?_⟩
      apply Subtype.ext
      rfl
    · have hmul' : m • (-Point.some x y hxy) = Point.some a b h := by
        rw [smul_neg, hmul, neg_neg]
      refine ⟨⟨-Point.some x y hxy, hmul'⟩, ?_⟩
      apply Subtype.ext
      simp [toRoot, toX, Point.neg_some]
  exact ⟨Equiv.ofBijective toRoot ⟨hinj, hsurj⟩⟩

/-- The kernel of multiplication is equivalent to any nonempty fiber. -/
noncomputable def kernelEquivFiber (m : ℕ) (P Q : W.toAffine.Point) (hQ : m • Q = P) :
    {R : W.toAffine.Point // m • R = 0} ≃ {R : W.toAffine.Point // m • R = P} where
  toFun R := ⟨R.1 + Q, by rw [smul_add, R.2, hQ, zero_add]⟩
  invFun R := ⟨R.1 - Q, by rw [smul_sub, R.2, hQ, sub_self]⟩
  left_inv R := by ext; simp
  right_inv R := by ext; simp

/-- The prime-to-characteristic torsion subgroup has exactly m² elements. -/
theorem card_torsionBy (m : ℕ) [NeZero (m : F)] :
    Nat.card {P : W.toAffine.Point // m • P = 0} = m ^ 2 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => by simpa [hm] using NeZero.ne (m : F))
  have hcast : ((m : ℤ) : F) ≠ 0 := by exact_mod_cast NeZero.ne (m : F)
  obtain ⟨a, ha, hsep⟩ := exists_separable_fiber (W.Φ (m : ℤ)) (W.ΨSq (m : ℤ))
    W.Ψ₂Sq (W.ΨSq_ne_zero hcast) (psi2Sq_ne_zero W)
    (coprime_phi_psiSq W (m : ℤ)) (division_wronskian_ne_zero W m)
  obtain ⟨b, hb⟩ := exists_curve_y_card W a
  have h : W.toAffine.Nonsingular a b := WeierstrassCurve.Affine.equation_iff_nonsingular.mp hb
  have hne : (Point.some a b h : W.toAffine.Point) ≠ -Point.some a b h := by
    intro he
    rw [Point.neg_some, Point.some.injEq] at he
    have hv : Ward.v W 2 a b = 0 := by rw [Ward.v_two, ← he.2, sub_self]
    have heval := Ward.psiSq_eval_eq_v_sq W hb 2
    rw [W.ΨSq_two, hv, zero_pow (by decide : (2 : ℕ) ≠ 0)] at heval
    exact ha heval
  obtain ⟨e⟩ := division_fiber_equiv_roots W m hm h hne
  let f := W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)
  have hcard : Nat.card (f.rootSet F) = m ^ 2 := by
    rw [Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep
      (IsAlgClosed.splits _), natDegree_division_fiber W m hm]
  have hfiber : Nonempty {Q : W.toAffine.Point // m • Q = Point.some a b h} := by
    apply (Equiv.nonempty_congr e).mpr
    exact (Nat.card_pos_iff.mp (show 0 < Nat.card (f.rootSet F) by
      rw [hcard]
      exact pow_pos hm _)).1
  obtain ⟨⟨Q, hQ⟩⟩ := hfiber
  exact (Nat.card_congr (kernelEquivFiber W m _ Q hQ)).trans ((Nat.card_congr e).trans hcard)

/-- A point whose x-coordinate avoids the two-torsion polynomial is different
from its negative. -/
theorem exists_point_ne_neg : ∃ P : W.toAffine.Point, P ≠ -P := by
  have ha : ∃ a : F, W.Ψ₂Sq.eval a ≠ 0 := by
    by_contra h
    push_neg at h
    exact psi2Sq_ne_zero W (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := exists_curve_y_card W a
  have h : W.toAffine.Nonsingular a b :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hb
  refine ⟨Point.some a b h, ?_⟩
  intro he
  rw [Point.neg_some, Point.some.injEq] at he
  have hv : Ward.v W 2 a b = 0 := by rw [Ward.v_two, ← he.2, sub_self]
  have heval := Ward.psiSq_eval_eq_v_sq W hb 2
  rw [W.ΨSq_two, hv, zero_pow (by decide : (2 : ℕ) ≠ 0)] at heval
  exact ha heval

/-- The division-fiber equivalence gives a preimage of any point that is not
equal to its negative.  No separability hypothesis is needed here. -/
theorem exists_preimage_of_ne_neg (m : ℕ) (hm : 0 < m)
    {P : W.toAffine.Point} (hne : P ≠ -P) : ∃ Q, m • Q = P := by
  cases P with
  | zero => exact (hne rfl).elim
  | some a b h =>
    obtain ⟨e⟩ := division_fiber_equiv_roots W m hm h hne
    let f := W.Φ (m : ℤ) - C a * W.ΨSq (m : ℤ)
    have hf : f ≠ 0 := by
      apply ne_zero_of_natDegree_gt
      rw [natDegree_division_fiber W m hm]
      exact pow_pos hm _
    have hdeg : f.degree ≠ 0 := by
      apply ne_of_gt
      rw [← Polynomial.natDegree_pos_iff_degree_pos, natDegree_division_fiber W m hm]
      exact pow_pos hm _
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg
    have hxmem : x ∈ f.rootSet F := (mem_rootSet_of_ne hf).mpr (by
      simpa only [aeval_def] using hx.eq_zero)
    obtain ⟨⟨Q, hQ⟩⟩ := (Equiv.nonempty_congr e).mpr (show Nonempty (f.rootSet F) from ⟨⟨x, hxmem⟩⟩)
    exact ⟨Q, hQ⟩

/-- Multiplication by a positive integer is surjective on points over an
algebraically closed field, in every characteristic. -/
theorem nsmul_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (fun P : W.toAffine.Point => m • P) := by
  intro P
  by_cases hne : P ≠ -P
  · exact exists_preimage_of_ne_neg W m hm hne
  · have hself : P = -P := not_not.mp hne
    obtain ⟨R, hR⟩ := exists_point_ne_neg W
    have hPR : P + R ≠ -(P + R) := by
      intro he
      apply hR
      rw [neg_add, hself.symm] at he
      exact add_left_cancel he
    obtain ⟨Q₁, hQ₁⟩ := exists_preimage_of_ne_neg W m hm hR
    obtain ⟨Q₂, hQ₂⟩ := exists_preimage_of_ne_neg W m hm hPR
    refine ⟨Q₂ - Q₁, ?_⟩
    change m • (Q₂ - Q₁) = P
    rw [smul_sub, hQ₂, hQ₁]
    abel

/-- The squared division polynomial is nonzero for every positive index, even
when that index vanishes in the base field. -/
theorem psiSq_ne_zero_of_pos (m : ℕ) (hm : 0 < m) : W.ΨSq (m : ℤ) ≠ 0 := by
  intro hq
  have hdeg : (W.Φ (m : ℤ)).degree ≠ 0 := by
    apply ne_of_gt
    rw [← Polynomial.natDegree_pos_iff_degree_pos, W.natDegree_Φ]
    simpa using pow_pos hm 2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  rcases aeval_ne_zero_of_isCoprime (coprime_phi_psiSq W (m : ℤ)) x with hp | hq'
  · exact hp (by simpa only [aeval_def] using hx.eq_zero)
  · exact hq' (by simp [aeval_def, hq])

/-- A polynomial whose roots contain all nonzero x-coordinates of an
`m`-torsion kernel, and whose roots produce kernel points, bounds the kernel
by twice its number of roots plus the point at infinity. -/
theorem card_kernel_le_two_mul_natDegree_add_one (m : ℕ) (hm : 0 < m)
    (f : F[X]) (hf : f ≠ 0)
    (hforward : ∀ P : W.toAffine.Point, m • P = 0 → P ≠ 0 → f.IsRoot (P.xRep 0))
    (hbackward : ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
      f.IsRoot x → m • Point.some x y h = 0) :
    Finite {P : W.toAffine.Point // m • P = 0} ∧
      Nat.card {P : W.toAffine.Point // m • P = 0} ≤ 2 * f.natDegree + 1 := by
  classical
  let y (x : F) : F := (exists_curve_y_card W x).choose
  have hy (x : F) : W.toAffine.Equation x (y x) := (exists_curve_y_card W x).choose_spec
  let Q (x : F) : W.toAffine.Point :=
    Point.some x (y x) (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (hy x))
  have hQ (x : F) (hx : f.IsRoot x) : m • Q x = 0 := hbackward x (y x) _ hx
  have rootOfMem (x : f.rootSet F) : f.IsRoot x.1 := by
    simpa only [aeval_def] using (mem_rootSet_of_ne hf).mp x.2
  let cover : Option (f.rootSet F × Bool) → {P : W.toAffine.Point // m • P = 0}
    | none => ⟨0, nsmul_zero m⟩
    | some (x, false) => ⟨Q x.1, hQ x.1 (rootOfMem x)⟩
    | some (x, true) => ⟨-Q x.1, by rw [smul_neg, hQ x.1 (rootOfMem x), neg_zero]⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨P, hP⟩
    cases P with
    | zero =>
      refine ⟨none, ?_⟩
      apply Subtype.ext
      rfl
    | some x y hxy =>
      have hx : f.IsRoot x := by
        simpa using hforward (Point.some x y hxy) hP (Point.some_ne_zero hxy)
      have hxmem : x ∈ f.rootSet F := (mem_rootSet_of_ne hf).mpr (by
        simpa only [aeval_def] using hx)
      have hxrep : (Q x).xRep = (Point.some x y hxy).xRep := by
        simp [Q]
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with heq | heq
      · refine ⟨some (⟨x, hxmem⟩, false), ?_⟩
        apply Subtype.ext
        exact heq
      · refine ⟨some (⟨x, hxmem⟩, true), ?_⟩
        apply Subtype.ext
        change -Q x = Point.some x y hxy
        rw [heq, neg_neg]
  letI : Finite {P : W.toAffine.Point // m • P = 0} := Finite.of_surjective cover hsurj
  refine ⟨inferInstance, ?_⟩
  calc
    Nat.card {P : W.toAffine.Point // m • P = 0} ≤
        Nat.card (Option (f.rootSet F × Bool)) := Nat.card_le_card_of_surjective cover hsurj
    _ = 2 * Nat.card (f.rootSet F) + 1 := by
      rw [Finite.card_option, Nat.card_prod]
      simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
      omega
    _ ≤ 2 * f.natDegree + 1 := by
      have hroots : Nat.card (f.rootSet F) ≤ f.natDegree := Polynomial.ncard_rootSet_le f F
      omega

/-- The analogous bound when each x-coordinate determines at most one kernel
point.  This is the form needed in characteristic two. -/
theorem card_kernel_le_natDegree_add_one (m : ℕ) (hm : 0 < m)
    (f : F[X]) (hf : f ≠ 0)
    (hforward : ∀ P : W.toAffine.Point, m • P = 0 → P ≠ 0 → f.IsRoot (P.xRep 0))
    (hbackward : ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
      f.IsRoot x → m • Point.some x y h = 0)
    (hsame : ∀ P Q : W.toAffine.Point, m • P = 0 → m • Q = 0 →
      P.xRep = Q.xRep → P = Q) :
    Finite {P : W.toAffine.Point // m • P = 0} ∧
      Nat.card {P : W.toAffine.Point // m • P = 0} ≤ f.natDegree + 1 := by
  classical
  let y (x : F) : F := (exists_curve_y_card W x).choose
  have hy (x : F) : W.toAffine.Equation x (y x) := (exists_curve_y_card W x).choose_spec
  let Q (x : F) : W.toAffine.Point :=
    Point.some x (y x) (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (hy x))
  have hQ (x : F) (hx : f.IsRoot x) : m • Q x = 0 := hbackward x (y x) _ hx
  have rootOfMem (x : f.rootSet F) : f.IsRoot x.1 := by
    simpa only [aeval_def] using (mem_rootSet_of_ne hf).mp x.2
  let cover : Option (f.rootSet F) → {P : W.toAffine.Point // m • P = 0}
    | none => ⟨0, nsmul_zero m⟩
    | some x => ⟨Q x.1, hQ x.1 (rootOfMem x)⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨P, hP⟩
    cases P with
    | zero =>
      refine ⟨none, ?_⟩
      apply Subtype.ext
      rfl
    | some x y hxy =>
      have hx : f.IsRoot x := by
        simpa using hforward (Point.some x y hxy) hP (Point.some_ne_zero hxy)
      have hxmem : x ∈ f.rootSet F := (mem_rootSet_of_ne hf).mpr (by
        simpa only [aeval_def] using hx)
      refine ⟨some ⟨x, hxmem⟩, ?_⟩
      apply Subtype.ext
      exact hsame (Q x) (Point.some x y hxy) (hQ x hx) hP (by simp [Q])
  letI : Finite {P : W.toAffine.Point // m • P = 0} := Finite.of_surjective cover hsurj
  refine ⟨inferInstance, ?_⟩
  calc
    Nat.card {P : W.toAffine.Point // m • P = 0} ≤ Nat.card (Option (f.rootSet F)) :=
      Nat.card_le_card_of_surjective cover hsurj
    _ = Nat.card (f.rootSet F) + 1 := Finite.card_option
    _ ≤ f.natDegree + 1 := by
      have hroots : Nat.card (f.rootSet F) ≤ f.natDegree := Polynomial.ncard_rootSet_le f F
      omega

/-- Every positive torsion kernel is finite, independently of the
characteristic. -/
theorem finite_kernel (m : ℕ) (hm : 0 < m) :
    Finite {P : W.toAffine.Point // m • P = 0} := by
  apply (card_kernel_le_two_mul_natDegree_add_one W m hm (W.ΨSq (m : ℤ))
    (psiSq_ne_zero_of_pos W m hm) ?_ ?_).1
  · exact Ward.psiSq_isRoot_of_nsmul_eq_zero W m hm
  · intro x y h hx
    apply nsmul_eq_zero_of_v_eq_zero W h hm
    have hs := Ward.psiSq_eval_eq_v_sq W h.left (m : ℤ)
    change (W.ΨSq (m : ℤ)).eval x = 0 at hx
    rw [hx] at hs
    exact sq_eq_zero_iff.mp hs.symm

/-- In characteristic `p`, the `p`-torsion kernel has fewer than `p²`
elements.  The proof only counts distinct x-coordinates; it does not need to
compute the inseparable degree. -/
theorem card_prime_kernel_lt_sq (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    Finite {P : W.toAffine.Point // p • P = 0} ∧
      Nat.card {P : W.toAffine.Point // p • P = 0} < p ^ 2 := by
  have hppos : 0 < p := hp.out.pos
  by_cases hp2 : p = 2
  · subst p
    have hfwd : ∀ P : W.toAffine.Point, 2 • P = 0 → P ≠ 0 →
        W.Ψ₂Sq.IsRoot (P.xRep 0) := by
      intro P hP hP0
      rw [← W.ΨSq_two]
      exact Ward.psiSq_isRoot_of_nsmul_eq_zero W 2 (by decide) P hP hP0
    have hbck : ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
        W.Ψ₂Sq.IsRoot x → 2 • Point.some x y h = 0 := by
      intro x y h hx
      apply nsmul_eq_zero_of_v_eq_zero W h (by decide)
      have hs := Ward.psiSq_eval_eq_v_sq W h.left 2
      rw [W.ΨSq_two] at hs
      change W.Ψ₂Sq.eval x = 0 at hx
      rw [hx] at hs
      exact sq_eq_zero_iff.mp hs.symm
    have hsame : ∀ P Q : W.toAffine.Point, 2 • P = 0 → 2 • Q = 0 →
        P.xRep = Q.xRep → P = Q := by
      intro P Q hP hQ hxrep
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with heq | heq
      · exact heq
      · have hQself : Q = -Q := by
          apply eq_neg_of_add_eq_zero_left
          rw [← two_nsmul]
          exact hQ
        exact heq.trans hQself.symm
    obtain ⟨hfin, hcard⟩ := card_kernel_le_natDegree_add_one W 2 (by decide)
      W.Ψ₂Sq (psi2Sq_ne_zero W) hfwd hbck hsame
    have hdeg : W.Ψ₂Sq.natDegree < 3 := by
      apply lt_of_le_of_ne W.natDegree_Ψ₂Sq_le
      intro heq
      have hc : W.Ψ₂Sq.coeff W.Ψ₂Sq.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (psi2Sq_ne_zero W)
      rw [heq, W.coeff_Ψ₂Sq] at hc
      apply hc
      linear_combination 2 * CharP.cast_eq_zero F 2
    exact ⟨hfin, by omega⟩
  · obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two hp2
    have hEven : ¬ Even (((2 * k + 1 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        (Int.not_even_two_mul_add_one (k : ℤ))
    have hPsiSq : W.ΨSq (((2 * k + 1 : ℕ) : ℤ)) =
        (W.preΨ (((2 * k + 1 : ℕ) : ℤ))) ^ 2 := by
      rw [WeierstrassCurve.ΨSq, if_neg hEven, mul_one]
    have hf : W.preΨ (((2 * k + 1 : ℕ) : ℤ)) ≠ 0 := by
      intro hf
      apply psiSq_ne_zero_of_pos W (2 * k + 1) (by omega)
      rw [hPsiSq, hf]
      simp
    have hfwd : ∀ P : W.toAffine.Point, (2 * k + 1) • P = 0 → P ≠ 0 →
        (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).IsRoot (P.xRep 0) := by
      intro P hP hP0
      have hs := Ward.psiSq_isRoot_of_nsmul_eq_zero W (2 * k + 1) (by omega) P hP hP0
      change (W.ΨSq (((2 * k + 1 : ℕ) : ℤ))).eval (P.xRep 0) = 0 at hs
      change (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).eval (P.xRep 0) = 0
      rw [hPsiSq] at hs
      simp only [eval_pow] at hs
      exact sq_eq_zero_iff.mp hs
    have hbck : ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
        (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).IsRoot x →
          (2 * k + 1) • Point.some x y h = 0 := by
      intro x y h hx
      apply nsmul_eq_zero_of_v_eq_zero W h (by omega)
      have hs := Ward.psiSq_eval_eq_v_sq W h.left (((2 * k + 1 : ℕ) : ℤ))
      have hz : (W.ΨSq (((2 * k + 1 : ℕ) : ℤ))).eval x = 0 := by
        rw [hPsiSq, eval_pow]
        have hx' : (W.preΨ (2 * (k : ℤ) + 1)).eval x = 0 := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hx
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hx',
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [hz] at hs
      exact sq_eq_zero_iff.mp hs.symm
    obtain ⟨hfin, hcard⟩ := card_kernel_le_two_mul_natDegree_add_one W (2 * k + 1)
      (by omega) (W.preΨ (((2 * k + 1 : ℕ) : ℤ))) hf hfwd hbck
    have hle : (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).natDegree ≤
        ((2 * k + 1) ^ 2 - 1) / 2 := by
      simpa only [Int.natAbs_natCast, hEven, if_false] using
        W.natDegree_preΨ_le (((2 * k + 1 : ℕ) : ℤ))
    have hdeg : (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).natDegree <
        ((2 * k + 1) ^ 2 - 1) / 2 := by
      apply lt_of_le_of_ne hle
      intro heq
      have hc : (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).coeff
          (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hf
      rw [heq] at hc
      apply hc
      have hcoeff : (W.preΨ (((2 * k + 1 : ℕ) : ℤ))).coeff
          (((2 * k + 1) ^ 2 - 1) / 2) = ((((2 * k + 1 : ℕ) : ℤ)) : F) := by
        simpa only [Int.natAbs_natCast, hEven, if_false] using
          (W.coeff_preΨ (R := F) (((2 * k + 1 : ℕ) : ℤ)))
      rw [hcoeff, Int.cast_natCast, CharP.cast_eq_zero]
    have hN : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k * (k + 1) := by
      have hid : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
      omega
    have hid : 2 * (2 * k * (k + 1)) + 1 = (2 * k + 1) ^ 2 := by ring
    exact ⟨hfin, by omega⟩


end TorsionCriterion
end NT0190CharP

namespace GTM106Arith_Ch3_P86

set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch3

open scoped Classical
open WeierstrassCurve

structure Isogeny {K : Type*} [Field K] [DecidableEq K] (W₁ W₂ : WeierstrassCurve K) where
  toHom : W₁.toAffine.Point →+ W₂.toAffine.Point
  degree : ℕ
  sepDegree : ℕ
  insepDegree : ℕ
  deg_eq : degree = sepDegree * insepDegree

namespace Isogeny

variable {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}

def toFun (φ : Isogeny W₁ W₂) : W₁.toAffine.Point → W₂.toAffine.Point := φ.toHom

instance : CoeFun (Isogeny W₁ W₂) (fun _ => W₁.toAffine.Point → W₂.toAffine.Point) :=
  ⟨toFun⟩

end Isogeny

class IsogenyOps (K : Type*) [Field K] [DecidableEq K] where
  comp : ∀ {W₁ W₂ W₃ : WeierstrassCurve K}, Isogeny W₂ W₃ → Isogeny W₁ W₂ → Isogeny W₁ W₃
  add : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂ → Isogeny W₁ W₂ → Isogeny W₁ W₂
  neg : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂ → Isogeny W₁ W₂
  zero : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂
  id' : ∀ {W : WeierstrassCurve K}, Isogeny W W
  mulByM : ∀ {W : WeierstrassCurve K}, ℤ → Isogeny W W
  deg_comp : ∀ {W₁ W₂ W₃ : WeierstrassCurve K} (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂),
    (comp ψ φ).degree = ψ.degree * φ.degree
  comp_toHom : ∀ {W₁ W₂ W₃ : WeierstrassCurve K} (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂),
    (comp ψ φ).toHom = ψ.toHom.comp φ.toHom
  add_toHom : ∀ {W₁ W₂ : WeierstrassCurve K} (φ ψ : Isogeny W₁ W₂),
    (add φ ψ).toHom = φ.toHom + ψ.toHom
  neg_toHom : ∀ {W₁ W₂ : WeierstrassCurve K} (φ : Isogeny W₁ W₂),
    (neg φ).toHom = -φ.toHom
  zero_toHom : ∀ {W₁ W₂ : WeierstrassCurve K}, (zero (W₁ := W₁) (W₂ := W₂)).toHom = 0
  zero_degree : ∀ {W₁ W₂ : WeierstrassCurve K}, (zero (W₁ := W₁) (W₂ := W₂)).degree = 0
  id_toHom : ∀ {W : WeierstrassCurve K}, (id' (W := W)).toHom = AddMonoidHom.id _
  mulByM_toHom : ∀ {W : WeierstrassCurve K} (m : ℤ) (P : W.toAffine.Point),
    (mulByM (W := W) m).toHom P = m • P
  mulByM_degree : ∀ {W : WeierstrassCurve K} (m : ℤ),
    (mulByM (W := W) m).degree = (W.Φ m).natDegree

def torsionSubgroup {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (m : ℕ) : Set W.toAffine.Point := {P | (m : ℤ) • P = 0}

def torsionAddSubgroup {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (m : ℕ) : AddSubgroup W.toAffine.Point where
  carrier := torsionSubgroup W m
  add_mem' := by
    intro a b ha hb
    simp only [torsionSubgroup, Set.mem_setOf_eq] at *
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp [torsionSubgroup]
  neg_mem' := by
    intro a ha
    simp only [torsionSubgroup, Set.mem_setOf_eq] at *
    rw [smul_neg, ha, neg_zero]

theorem cor_6_4_a {K : Type*} [Field K] [DecidableEq K] [IsogenyOps K]
    {W : WeierstrassCurve K} [W.IsElliptic] (m : ℤ) (hm : m ≠ 0) :
    (IsogenyOps.mulByM (W := W) m).degree = (m ^ 2).natAbs := by
  rw [IsogenyOps.mulByM_degree, W.natDegree_Φ]
  simp [Int.natAbs_pow]

namespace NT0178Group

universe u

open AddSubgroup

set_option maxHeartbeats 1000000

/- The generic classification proof below is reused from
`solutions/SilvermanTate_ST_2_ex2_1.lean`, lines 29–165. -/

def T (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  AddSubgroup.torsionBy A (m : ℤ)

private def torsionDivEquiv {A : Type*} [AddCommGroup A] (m d : ℕ) (hd : d ∣ m) :
    {x : T A m // d • x = 0} ≃ T A d where
  toFun x := ⟨x.1.1, by
    change (d : ℤ) • x.1.1 = 0
    simpa only [natCast_zsmul] using congrArg Subtype.val x.2⟩
  invFun y := ⟨⟨y.1, by
    change (m : ℤ) • y.1 = 0
    rw [natCast_zsmul]
    obtain ⟨k, rfl⟩ := hd
    rw [mul_nsmul]
    have hy : d • y.1 = 0 := by
      exact (AddSubgroup.torsionBy.nsmul_iff.mp y.property)
    rw [hy, smul_zero]⟩, by
      apply Subtype.ext
      exact AddSubgroup.torsionBy.nsmul_iff.mp y.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

private theorem cyclic_retraction (A : Type*) [AddCommGroup A] (M : ℕ) [NeZero M]
    (hkill : ∀ a : A, M • a = 0) (x : A) (hx : addOrderOf x = M) :
    ∃ (j : ZMod M →+ A) (r : A →+ ZMod M), ∀ z, r (j z) = z := by
  classical
  let H := zmultiples x
  have hc : Nat.card H = M := (Nat.card_zmultiples x).trans hx
  let e : ZMod M ≃+ H := hc ▸ zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic H)
  let j : ZMod M →+ A := H.subtype.comp e.toAddMonoidHom
  let f : H →+ UnitAddCircle := ZMod.toAddCircle.comp e.symm.toAddMonoidHom
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective f
  have hi (a : A) : ∃ z : ZMod M, ZMod.toAddCircle z = g a := by
    have hz : M • g a = 0 := by rw [← map_nsmul, hkill, map_zero]
    obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos M)).mp hz
    exact ⟨m, by simpa [ZMod.toAddCircle_natCast] using he⟩
  let r : A →+ ZMod M :=
    { toFun := fun a => (hi a).choose
      map_zero' := by
        apply ZMod.toAddCircle_injective M
        rw [(hi 0).choose_spec, map_zero, map_zero]
      map_add' := fun a b => by
        apply ZMod.toAddCircle_injective M
        rw [(hi (a+b)).choose_spec, map_add, map_add,
          (hi a).choose_spec, (hi b).choose_spec] }
  refine ⟨j, r, fun z => ?_⟩
  apply ZMod.toAddCircle_injective M
  change ZMod.toAddCircle ((hi (j z)).choose) = _
  rw [(hi (j z)).choose_spec]
  have he := congrArg (fun k : H →+ UnitAddCircle => k (e z)) hg
  simpa [j, f] using he

private noncomputable def splitRetraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : B →+ A) (r : A →+ B) (hr : ∀ b, r (j b) = b) : A ≃+ r.ker × B where
  toFun a := (⟨a - j (r a), by simp [AddMonoidHom.mem_ker, hr]⟩, r a)
  invFun b := b.1.val + j b.2
  left_inv a := by simp
  right_inv b := by
    rcases b with ⟨a,b⟩
    have ha : r a = 0 := a.property
    apply Prod.ext
    · apply Subtype.ext
      simp [ha,hr]
    · simp [ha,hr]
  map_add' a b := by
    apply Prod.ext
    · apply Subtype.ext
      change a + b - j (r (a + b)) = (a - j (r a)) + (b - j (r b))
      simp only [map_add]
      abel
    · exact map_add r a b

private def torsionEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) : {a : A // m • a = 0} ≃ {b : B // m • b = 0} where
  toFun a := ⟨e a, by rw [← map_nsmul, a.property, map_zero]⟩
  invFun b := ⟨e.symm b, by rw [← map_nsmul, b.property, map_zero]⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp

private def torsionProd (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) : {a : A × B // m • a = 0} ≃
      {a : A // m • a = 0} × {b : B // m • b = 0} where
  toFun a := (⟨a.val.1, congrArg Prod.fst a.property⟩,
    ⟨a.val.2, congrArg Prod.snd a.property⟩)
  invFun a := ⟨(a.1.val,a.2.val), Prod.ext a.1.property a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cyclic_torsion_card (M m : ℕ) [NeZero M] (hm : m ∣ M) :
    Nat.card {z : ZMod M // m • z = 0} = m := by
  change Nat.card (nsmulAddMonoidHom m : ZMod M →+ ZMod M).ker = m
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card,
    Nat.gcd_eq_right hm]

private theorem all_torsion (A : Type*) [AddCommGroup A] [Finite A] (m : ℕ)
    (hc : Nat.card {a : A // m • a = 0} = Nat.card A) : ∀ a : A, m • a = 0 := by
  have hs : Function.Bijective (Subtype.val : {a : A // m • a = 0} → A) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hc⟩
  intro a
  obtain ⟨b,rfl⟩ := hs.2 a
  exact b.property

private theorem maximal_order (A : Type*) [AddCommGroup A] [Finite A] (M d : ℕ)
    (hd : 0 < d) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m, m ∣ M → Nat.card {a : A // m • a = 0} = m ^ d) :
    (∀ a : A, M • a = 0) ∧ ∃ x : A, addOrderOf x = M := by
  have hkill := all_torsion A M ((hAm M (dvd_refl M)).trans hA.symm)
  have hdiv : AddMonoid.exponent A ∣ M :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hkill
  have hekill : ∀ a : A, AddMonoid.exponent A • a = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_refl _)
  have hc : Nat.card {a : A // AddMonoid.exponent A • a = 0} = Nat.card A := by
    simp only [hekill, Nat.card_subtype_true]
  have he : AddMonoid.exponent A = M :=
    Nat.pow_left_injective hd.ne' ((hAm _ hdiv).symm.trans (hc.trans hA))
  obtain ⟨x,hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.exponent_ne_zero.mp AddMonoid.exponent_ne_zero_of_finite : AddMonoid.ExponentExists A)
  exact ⟨hkill,x,hx.trans he⟩

private noncomputable def piSucc (d M : ℕ) :
    (Fin d → ZMod M) × ZMod M ≃+ (Fin (d+1) → ZMod M) where
  toFun a := Fin.cons a.2 a.1
  invFun a := (fun i => a i.succ, a 0)
  left_inv a := by rfl
  right_inv a := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  map_add' a b := by ext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem classification (d : ℕ) (A : Type*) [AddCommGroup A] [Finite A]
    (M : ℕ) (hM : 0 < M) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m, m ∣ M → Nat.card {a : A // m • a = 0} = m ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod M)) := by
  classical
  letI : NeZero M := ⟨hM.ne'⟩
  induction d generalizing A with
  | zero =>
    have hc : Nat.card A = 1 := by simpa using hA
    haveI : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hc).1
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
             left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _,
             map_add' := fun _ _ => by simp }⟩
  | succ d ih =>
    obtain ⟨hkill,x,hx⟩ := maximal_order A M (d+1) (by omega) hA hAm
    obtain ⟨j,r,hr⟩ := cyclic_retraction A M hkill x hx
    let e := splitRetraction j r hr
    have hb : Nat.card r.ker = M ^ d := by
      have hc := Nat.card_congr e.toEquiv
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod M), ZMod.card,
        hA, pow_succ] at hc
      exact Nat.eq_of_mul_eq_mul_right hM hc.symm
    have hbm (m : ℕ) (hm : m ∣ M) :
        Nat.card {b : r.ker // m • b = 0} = m ^ d := by
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hM
      have hc := Nat.card_congr ((torsionEquiv e m).trans (torsionProd r.ker (ZMod M) m))
      rw [Nat.card_prod, cyclic_torsion_card M m hm, hAm m hm, pow_succ] at hc
      exact Nat.eq_of_mul_eq_mul_right hmpos hc.symm
    obtain ⟨eb⟩ := ih r.ker hb hbm
    exact ⟨e.trans ((eb.prodCongr (AddEquiv.refl (ZMod M))).trans (piSucc d M))⟩

theorem generic_classification (A : Type*) [AddCommGroup A] [Finite A] (M : ℕ)
    (hM : 0 < M) (hA : Nat.card A = M ^ 2)
    (hAm : ∀ d, d ∣ M → Nat.card {a : A // d • a = 0} = d ^ 2) :
    Nonempty (A ≃+ ZMod M × ZMod M) := by
  obtain ⟨e⟩ := classification 2 A M hM hA hAm
  exact ⟨e.trans (LinearEquiv.finTwoArrow (ZMod M) (ZMod M)).toAddEquiv⟩

theorem adapter (A : Type u) [AddCommGroup A] (M : ℕ) (hM : 0 < M)
    (hAm : ∀ d, d ∣ M → Nat.card (T A d) = d ^ 2) :
    Nonempty (T A M ≃+ ZMod M × ZMod M) := by
  letI : Finite (↥(T A M)) := Nat.finite_of_card_ne_zero (by
    rw [hAm M (dvd_refl M)]
    exact pow_ne_zero 2 hM.ne')
  apply generic_classification ↥(T A M) M hM (hAm M (dvd_refl M))
  intro d hd
  rw [Nat.card_congr (torsionDivEquiv M d hd)]
  exact hAm d hd

/-- The kernel of multiplication by a natural number, with the scalar action
kept as `nsmul` for compatibility with the geometric point formulas. -/
def N (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom m).ker

theorem prime_card_eq_one_or_self (A : Type*) [AddCommGroup A] [Finite A]
    (p : ℕ) [hp : Fact p.Prime] (hkill : ∀ a : A, p • a = 0)
    (hcard : Nat.card A < p ^ 2) : Nat.card A = 1 ∨ Nat.card A = p := by
  classical
  letI : Module (ZMod p) A := AddCommGroup.zmodModule hkill
  have hpg : IsPGroup p (Multiplicative A) := ZModModule.isPGroup_multiplicative
  obtain ⟨n, hn⟩ := hpg.exists_card_eq
  have hn' : Nat.card A = p ^ n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using hn
  have hlt : p ^ n < p ^ 2 := by rwa [← hn']
  have hn2 : n < 2 := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · exact Or.inl (by simpa using hn')
  · exact Or.inr (by simpa using hn')

/-- Multiplication by `p`, regarded between consecutive `p`-power kernels. -/
def step (A : Type*) [AddCommGroup A] (p e : ℕ) :
    N A (p ^ (e + 1)) →+ N A (p ^ e) where
  toFun x := ⟨p • x.1, by
    change p ^ e • (p • (x.1 : A)) = 0
    rw [← mul_nsmul, ← pow_succ']
    exact x.2⟩
  map_zero' := by apply Subtype.ext; exact smul_zero p
  map_add' := by intro x y; apply Subtype.ext; exact smul_add p x.1 y.1

theorem step_surjective (A : Type*) [AddCommGroup A] (p : ℕ)
    (hsurj : Function.Surjective (fun x : A => p • x)) (e : ℕ) :
    Function.Surjective (step A p e) := by
  intro y
  obtain ⟨x, hx⟩ := hsurj y.1
  change p • x = y.1 at hx
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change p ^ (e + 1) • x = 0
    calc
      p ^ (e + 1) • x = p ^ e • (p • x) := by rw [pow_succ', mul_nsmul]
      _ = p ^ e • y.1 := by rw [hx]
      _ = 0 := y.2
  · apply Subtype.ext
    exact hx

/-- The kernel of the step map is the original `p`-torsion kernel. -/
def stepKernelEquiv (A : Type*) [AddCommGroup A] (p e : ℕ) :
    (step A p e).ker ≃+ N A p where
  toFun x := ⟨x.1.1, by
    have hx := x.2
    change step A p e x.1 = 0 at hx
    exact congrArg Subtype.val hx⟩
  invFun x := ⟨⟨x.1, by
    change p ^ (e + 1) • x.1 = 0
    have hx : p • (x.1 : A) = 0 := x.2
    calc
      p ^ (e + 1) • x.1 = p ^ e • (p • x.1) := by rw [pow_succ', mul_nsmul]
      _ = 0 := by rw [hx, smul_zero]⟩, by
    apply Subtype.ext
    exact x.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl

theorem card_step (A : Type*) [AddCommGroup A] (p : ℕ)
    (hsurj : Function.Surjective (fun x : A => p • x)) (e : ℕ) :
    Nat.card (N A (p ^ (e + 1))) = Nat.card (N A p) * Nat.card (N A (p ^ e)) := by
  let f := step A p e
  have hf : Function.Surjective f := step_surjective A p hsurj e
  have hindex : f.ker.index = Nat.card (N A (p ^ e)) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf]
    exact AddSubgroup.card_top
  calc
    Nat.card (N A (p ^ (e + 1))) = Nat.card f.ker * f.ker.index :=
      (AddSubgroup.card_mul_index f.ker).symm
    _ = Nat.card f.ker * Nat.card (N A (p ^ e)) := by rw [hindex]
    _ = Nat.card (N A p) * Nat.card (N A (p ^ e)) := by
      rw [Nat.card_congr (stepKernelEquiv A p e).toEquiv]

theorem card_N_pow (A : Type*) [AddCommGroup A] (p : ℕ)
    (hsurj : Function.Surjective (fun x : A => p • x)) (e : ℕ) (he : 1 ≤ e) :
    Nat.card (N A (p ^ e)) = (Nat.card (N A p)) ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he0 : e = 0
    · subst e
      simp
    · have hepos : 1 ≤ e := by omega
      rw [card_step A p hsurj e, ih hepos, pow_succ']

/-- A finite cyclic tower is detected by lifting generators through the
successive multiplication-by-`p` maps. -/
theorem pPowerSubgroups_cyclic
    {G : Type*} [AddCommGroup G] (p : ℕ) [hp : Fact p.Prime]
    (A : ℕ → AddSubgroup G)
    (hcard : ∀ e : ℕ, 1 ≤ e → Nat.card (A e) = p ^ e)
    (hkill : ∀ e : ℕ, 1 ≤ e → ∀ x : A e, p ^ e • (x : G) = 0)
    (hlift : ∀ e : ℕ, 1 ≤ e → ∀ y : A e,
      ∃ x : A (e + 1), p • (x : G) = (y : G)) :
    ∀ e : ℕ, 1 ≤ e → Nonempty (A e ≃+ ZMod (p ^ e)) := by
  have hcyc : ∀ e : ℕ, 1 ≤ e → IsAddCyclic (A e) := by
    intro e
    induction e with
    | zero => intro he; omega
    | succ e ih =>
      intro he
      by_cases he0 : e = 0
      · subst e
        apply isAddCyclic_of_prime_card (p := p)
        simpa using hcard 1 (by norm_num)
      · have hepos : 1 ≤ e := by omega
        letI : Finite (A e) := Nat.finite_of_card_ne_zero (by
          rw [hcard e hepos]
          exact pow_ne_zero _ hp.out.ne_zero)
        have hprev : IsAddCyclic (A e) := ih hepos
        letI : IsAddCyclic (A e) := hprev
        obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := A e)
        have horder : addOrderOf g = p ^ e := by
          rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard e hepos]
        obtain ⟨x, hx⟩ := hlift e hepos g
        have hkillx : p ^ (e + 1) • (x : G) = 0 := by
          calc
            p ^ (e + 1) • (x : G) = p ^ e • (p • (x : G)) := by
              rw [pow_succ', mul_nsmul]
            _ = p ^ e • (g : G) := by rw [hx]
            _ = 0 := hkill e hepos g
        have hgprev : p ^ (e - 1) • (g : G) ≠ 0 := by
          intro hz
          have hdvd : p ^ e ∣ p ^ (e - 1) := by
            rw [← horder]
            apply (addOrderOf_dvd_iff_nsmul_eq_zero).2
            apply Subtype.ext
            simpa using hz
          have hle : e ≤ e - 1 :=
            (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
          omega
        have hnotkill : p ^ e • (x : G) ≠ 0 := by
          intro hz
          apply hgprev
          calc
            p ^ (e - 1) • (g : G) = p ^ (e - 1) • (p • (x : G)) := by rw [hx]
            _ = p ^ e • (x : G) := by
              rw [← mul_nsmul, ← pow_succ']
              rw [Nat.sub_add_cancel hepos]
            _ = 0 := hz
        have hkillx' : p ^ (e + 1) • x = 0 := by
          apply Subtype.ext
          simpa using hkillx
        have hnotkill' : p ^ e • x ≠ 0 := by
          intro hz
          apply hnotkill
          simpa using congrArg Subtype.val hz
        have horderx : addOrderOf x = p ^ (e + 1) :=
          addOrderOf_eq_prime_pow (x := x) (n := e) hnotkill' hkillx'
        have hcycNext : IsAddCyclic (A (e + 1)) := by
          letI : Finite (A (e + 1)) := Nat.finite_of_card_ne_zero (by
            rw [hcard (e + 1) (by omega)]
            exact pow_ne_zero _ hp.out.ne_zero)
          apply isAddCyclic_of_addOrderOf_eq_card x
          rw [horderx, hcard (e + 1) (by omega)]
        letI : IsAddCyclic (A (e + 1)) := hcycNext
        exact hcycNext
  intro e he
  letI : IsAddCyclic (A e) := hcyc e he
  have heq := hcard e he
  exact ⟨heq ▸ (zmodAddCyclicAddEquiv (G := A e) inferInstance).symm⟩

theorem N_classification (A : Type*) [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (hsurj : Function.Surjective (fun x : A => p • x))
    (hbase : Nat.card (N A p) = 1 ∨ Nat.card (N A p) = p) :
    (∀ e : ℕ, 1 ≤ e → (N A (p ^ e) : Set A) = {0}) ∨
      (∀ e : ℕ, 1 ≤ e → Nonempty (N A (p ^ e) ≃+ ZMod (p ^ e))) := by
  rcases hbase with hbase | hbase
  · left
    intro e he
    have hc : Nat.card (N A (p ^ e)) = 1 := by
      rw [card_N_pow A p hsurj e he, hbase, one_pow]
    letI : Finite (N A (p ^ e)) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
    have hsub : Subsingleton (N A (p ^ e)) := (Nat.card_eq_one_iff_unique.mp hc).1
    ext x
    constructor
    · intro hx
      have hx0 : (⟨x, hx⟩ : N A (p ^ e)) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val hx0
    · intro hx
      have hx0 : x = 0 := hx
      simpa only [hx0] using (N A (p ^ e)).zero_mem
  · right
    apply pPowerSubgroups_cyclic p (fun e => N A (p ^ e))
    · intro e he
      rw [card_N_pow A p hsurj e he, hbase]
    · intro e he x
      exact x.2
    · intro e he y
      obtain ⟨x, hx⟩ := step_surjective A p hsurj e y
      exact ⟨x, congrArg Subtype.val hx⟩

end NT0178Group

theorem torsionCard (K : Type*) [Field K] [DecidableEq K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (d : ℕ) (hd : (d : K) ≠ 0) :
    Nat.card (torsionAddSubgroup W d) = d ^ 2 := by
  letI : NeZero (d : K) := ⟨hd⟩
  let e : torsionAddSubgroup W d ≃ {P : W.toAffine.Point // d • P = 0} :=
    { toFun := fun P => ⟨P.1, by
        have hP := P.2
        change (d : ℤ) • P.1 = 0 at hP
        simpa only [natCast_zsmul] using hP⟩
      invFun := fun P => ⟨P.1, by
        change (d : ℤ) • P.1 = 0
        simpa only [natCast_zsmul] using P.2⟩
      left_inv := fun P => by apply Subtype.ext; rfl
      right_inv := fun P => by apply Subtype.ext; rfl }
  rw [Nat.card_congr e]
  exact NT0190CharP.card_torsionBy W d

theorem cor_6_4_b {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) (hmK : (m : K) ≠ 0) :
    Nonempty (torsionAddSubgroup W m ≃+ (ZMod m × ZMod m)) := by
  change Nonempty (NT0178Group.T W.toAffine.Point m ≃+ (ZMod m × ZMod m))
  apply NT0178Group.adapter W.toAffine.Point m (by omega)
  intro d hd
  change Nat.card (torsionAddSubgroup W d) = d ^ 2
  apply torsionCard K W d
  intro hd0
  obtain ⟨k, rfl⟩ := hd
  apply hmK
  rw [Nat.cast_mul, hd0, zero_mul]

/-- Identify the geometric `nsmul` kernel with the benchmark's `zsmul`
torsion subgroup. -/
def nsmulShellEquiv {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (m : ℕ) :
    NT0178Group.N W.toAffine.Point m ≃+ torsionAddSubgroup W m where
  toFun P := ⟨P.1, by
    change (m : ℤ) • P.1 = 0
    rw [natCast_zsmul]
    exact P.2⟩
  invFun P := ⟨P.1, by
    change m • P.1 = 0
    have hP := P.2
    change (m : ℤ) • P.1 = 0 at hP
    simpa only [natCast_zsmul] using hP⟩
  left_inv P := by apply Subtype.ext; rfl
  right_inv P := by apply Subtype.ext; rfl
  map_add' P Q := by apply Subtype.ext; rfl

theorem cor_6_4_c {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ e : ℕ, 1 ≤ e → (torsionSubgroup W (p ^ e) = {0})) ∨
    (∀ e : ℕ, 1 ≤ e → Nonempty (torsionAddSubgroup W (p ^ e) ≃+ ZMod (p ^ e))) := by
  classical
  have hp : Fact p.Prime := inferInstance
  have hsurj : Function.Surjective (fun P : W.toAffine.Point => p • P) :=
    NT0190CharP.nsmul_surjective W p hp.out.pos
  obtain ⟨hfin, hlt⟩ := NT0190CharP.card_prime_kernel_lt_sq W p
  letI : Finite (NT0178Group.N W.toAffine.Point p) := hfin
  have hkill : ∀ x : NT0178Group.N W.toAffine.Point p, p • x = 0 := by
    intro x
    apply Subtype.ext
    exact x.2
  have hbase : Nat.card (NT0178Group.N W.toAffine.Point p) = 1 ∨
      Nat.card (NT0178Group.N W.toAffine.Point p) = p :=
    NT0178Group.prime_card_eq_one_or_self (NT0178Group.N W.toAffine.Point p) p hkill hlt
  rcases NT0178Group.N_classification W.toAffine.Point p hsurj hbase with htriv | hcyc
  · left
    intro e he
    have hsets : torsionSubgroup W (p ^ e) =
        (NT0178Group.N W.toAffine.Point (p ^ e) : Set W.toAffine.Point) := by
      ext P
      change ((p ^ e : ℕ) : ℤ) • P = 0 ↔ p ^ e • P = 0
      rw [natCast_zsmul]
    exact hsets.trans (htriv e he)
  · right
    intro e he
    obtain ⟨equiv⟩ := hcyc e he
    exact ⟨(nsmulShellEquiv W (p ^ e)).symm.trans equiv⟩

end GTM106.NumberTheoryBenchmark.Ch3

end GTM106Arith_Ch3_P86

#print axioms GTM106Arith_Ch3_P86.GTM106.NumberTheoryBenchmark.Ch3.cor_6_4_a
#print axioms GTM106Arith_Ch3_P86.GTM106.NumberTheoryBenchmark.Ch3.cor_6_4_b
#print axioms GTM106Arith_Ch3_P86.GTM106.NumberTheoryBenchmark.Ch3.cor_6_4_c
