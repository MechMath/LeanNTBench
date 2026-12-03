import Mathlib
import Common.EllipticCurve.GaloisTorsion
import Common.LocalField.CompleteDiscrete

/-! NT0187 standalone proof of the exact authority statement.
All auxiliary material is inlined with attribution. The actual bad-reduction
bound is proved below, followed by the exact theorem thm_7_1.
-/

/- Division-polynomial machinery copied inline from verified
solutions/GTM106Arith_Ch3_P86.lean. Original attribution to Junyan Xu and
David Angdinata and all source notices retained below. -/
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
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

namespace NT0187Division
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

end NT0187Division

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
namespace NT0187Division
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
end NT0187Division

/-! ===== torsion ===== -/
/-
NT0190CHARP torsion finiteness and exact division-polynomial root criterion.
EDS zero propagation and finite-root set arguments are copied inline from
solutions/GTM106_Ch3_Ex_3_8.lean, with all characteristic restrictions removed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NT0187Division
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

end NT0187Division

namespace NT0187Division.Ward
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

end NT0187Division.Ward
/-! ===== fiber ===== -/
/- NT0190CHARP: separable fibers of the rational division-coordinate map. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial WeierstrassCurve
namespace NT0187Division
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
end NT0187Division
/-! ===== cardinality ===== -/
/- NT0190CHARP: exact torsion criterion and cardinality in all characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NT0187Division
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


end TorsionCriterion
end NT0187Division


/-
Easy NOS direction copied inline from the verified Greenberg_Ex_2_5 solution
and nt0213-frob/NeronOggShafarevichPort.lean, originally MetaMathlibExt.
Copyright (c) Meta Platforms, Inc. and affiliates.
Original license: LICENSE in the reference atlas repository.
The variable-change transport is adapted from NT0213PadicNOS in the same solution.
-/
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace NT0187NOSPort

section

open scoped WeierstrassCurve.Affine

private lemma nos_mem_of_mem_range {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range)
    {x : k} (hx : x ∈ (algebraMap R k).range) : algebraMap k K x ∈ A := by
  rw [← ValuationSubring.mem_comap]
  change x ∈ (A.comap (algebraMap k K)).toSubring
  rw [hA]
  exact hx

private def nosToValuationSubring {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) : R →+* A :=
  ((algebraMap k K).comp (algebraMap R k)).codRestrict A.toSubring fun r ↦ by
    apply nos_mem_of_mem_range A hA
    exact ⟨r, rfl⟩

private lemma nos_coefficients_mem {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (E : WeierstrassCurve k) [E.IsIntegral R]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    algebraMap k K E.a₁ ∈ A ∧ algebraMap k K E.a₂ ∈ A ∧
      algebraMap k K E.a₃ ∈ A ∧ algebraMap k K E.a₄ ∈ A ∧
      algebraMap k K E.a₆ ∈ A ∧ algebraMap k K E.Δ ∈ A := by
  constructor
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).a₁, E.integralModel_a₁_eq R⟩
  constructor
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).a₂, E.integralModel_a₂_eq R⟩
  constructor
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).a₃, E.integralModel_a₃_eq R⟩
  constructor
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).a₄, E.integralModel_a₄_eq R⟩
  constructor
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).a₆, E.integralModel_a₆_eq R⟩
  · apply nos_mem_of_mem_range A hA
    exact ⟨(E.integralModel R).Δ, E.integralModel_Δ_eq R⟩

private lemma nos_discriminant_unit {R k K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [Algebra R k] [IsFractionRing R k]
    [Field K] [Algebra k K] (E : WeierstrassCurve k) [E.HasGoodReduction R]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    ∃ d : A, (d : K) = algebraMap k K E.Δ ∧ IsUnit d := by
  let r : R := (E.integralModel R).Δ
  have hrval :
      IsDedekindDomain.HeightOneSpectrum.valuation
        k (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R k r) = 1 := by
    rw [show algebraMap R k r = E.Δ from E.integralModel_Δ_eq R]
    exact WeierstrassCurve.HasGoodReduction.goodReduction
  have hrnot : r ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal := by
    intro hmem
    have hlt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (K := k) (IsDiscreteValuationRing.maximalIdeal R) r).mpr hmem
    rw [hrval] at hlt
    exact (lt_irrefl 1) hlt
  have hr : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp (by
    simpa [IsDiscreteValuationRing.maximalIdeal] using hrnot)
  let f := nosToValuationSubring A hA
  refine ⟨f r, ?_, hr.map f⟩
  change algebraMap k K (algebraMap R k r) = algebraMap k K E.Δ
  rw [show algebraMap R k r = E.Δ from E.integralModel_Δ_eq R]

private lemma nos_nat_unit {R k K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [Algebra R k] [IsFractionRing R k]
    [Field K] [Algebra k K] (n : ℕ) [NeZero (n : IsLocalRing.ResidueField R)]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    ∃ u : A, (u : K) = (n : K) ∧ IsUnit u := by
  have hnres : IsLocalRing.residue R (n : R) ≠ 0 := by
    simpa using (NeZero.ne (n : IsLocalRing.ResidueField R))
  have hnnot : (n : R) ∉ IsLocalRing.maximalIdeal R := fun hn ↦
    hnres ((IsLocalRing.residue_eq_zero_iff (n : R)).mpr hn)
  have hn : IsUnit (n : R) := IsLocalRing.notMem_maximalIdeal.mp hnnot
  let f := nosToValuationSubring A hA
  refine ⟨f (n : R), ?_, hn.map f⟩
  change algebraMap k K (algebraMap R k (n : R)) = (n : K)
  simp

private def nosLocalEquation {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z w : K) : Prop :=
  w = z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 +
    W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3

private def nosChordU {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z₁ w₁ w₂ : K) : K :=
  1 - W.a₁ * z₁ - W.a₂ * z₁ ^ 2 - W.a₃ * (w₂ + w₁) -
    W.a₄ * z₁ * (w₂ + w₁) - W.a₆ * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)

private def nosChordV {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z₁ z₂ w₂ : K) : K :=
  z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₂ +
    W.a₂ * (z₂ + z₁) * w₂ + W.a₄ * w₂ ^ 2

private def nosLineC₃ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (a : K) : K :=
  1 + W.a₂ * a + W.a₄ * a ^ 2 + W.a₆ * a ^ 3

private def nosLineC₂ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (a b : K) : K :=
  W.a₁ * a + W.a₂ * b + W.a₃ * a ^ 2 + 2 * W.a₄ * a * b +
    3 * W.a₆ * a ^ 2 * b

private def nosLineQ₂ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (l : K) : K :=
  l ^ 2 + W.a₁ * l - W.a₂

private def nosLineQ₁ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (l c : K) : K :=
  2 * l * c + W.a₁ * c + W.a₃ * l - W.a₄

private def nosLineQ₀ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (c : K) : K :=
  c ^ 2 + W.a₃ * c - W.a₆

private lemma nos_local_equation {F : Type*} [Field F] (W : WeierstrassCurve F)
    {x y : F} (h : WeierstrassCurve.Affine.Equation W x y) (hy : y ≠ 0) :
    let z := -x / y
    let w := -1 / y
    nosLocalEquation W z w := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at h
  dsimp [nosLocalEquation]
  field_simp [hy]
  linear_combination -h

private lemma nos_chord_identity {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    {z₁ z₂ w₁ w₂ : K} (h₁ : nosLocalEquation W z₁ w₁)
    (h₂ : nosLocalEquation W z₂ w₂) :
    (w₂ - w₁) * nosChordU W z₁ w₁ w₂ =
      (z₂ - z₁) * nosChordV W z₁ z₂ w₂ := by
  dsimp [nosLocalEquation, nosChordU, nosChordV] at h₁ h₂ ⊢
  linear_combination h₂ - h₁

private lemma nos_line_root {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y l c : K} (h : WeierstrassCurve.Affine.Equation W x y)
    (hline : y = l * x + c) :
    -x ^ 3 + nosLineQ₂ W l * x ^ 2 + nosLineQ₁ W l c * x + nosLineQ₀ W c = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at h
  rw [hline] at h
  dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀]
  linear_combination h

private lemma nos_secant_symmetric {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ l c : K}
    (h₁ : -x₁ ^ 3 + nosLineQ₂ W l * x₁ ^ 2 + nosLineQ₁ W l c * x₁ +
      nosLineQ₀ W c = 0)
    (h₂ : -x₂ ^ 3 + nosLineQ₂ W l * x₂ ^ 2 + nosLineQ₁ W l c * x₂ +
      nosLineQ₀ W c = 0)
    (hx : x₁ ≠ x₂) :
    let x₃ := nosLineQ₂ W l - x₁ - x₂
    nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃) ∧
      nosLineQ₀ W c = x₁ * x₂ * x₃ := by
  dsimp
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hdiff : (x₁ - x₂) *
      (-(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + nosLineQ₂ W l * (x₁ + x₂) +
        nosLineQ₁ W l c) = 0 := by
    linear_combination h₁ - h₂
  have hs := (mul_eq_zero.mp hdiff).resolve_left hdx
  constructor
  · linear_combination hs
  · linear_combination h₁ - x₁ * hs

private lemma nos_transformed_vieta {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ y₁ y₂ y₃ l c : K}
    (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (hs₂ : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃))
    (hs₃ : nosLineQ₀ W c = x₁ * x₂ * x₃)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hy₃eq : y₃ = l * x₃ + c)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) * (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) +
      nosLineC₂ W (-l / c) (-1 / c) = 0 := by
  have hD : (l * x₁ + c) * (l * x₂ + c) * (l * x₃ + c) =
      c ^ 3 - W.a₂ * l * c ^ 2 + W.a₄ * l ^ 2 * c - W.a₆ * l ^ 3 := by
    dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀] at hs₁ hs₂ hs₃
    linear_combination -l * c ^ 2 * hs₁ + l ^ 2 * c * hs₂ - l ^ 3 * hs₃
  have hN :
      x₁ * (l * x₂ + c) * (l * x₃ + c) +
          x₂ * (l * x₁ + c) * (l * x₃ + c) +
          x₃ * (l * x₁ + c) * (l * x₂ + c) =
        -W.a₁ * l * c ^ 2 - W.a₂ * c ^ 2 + W.a₃ * l ^ 2 * c +
          2 * W.a₄ * l * c - 3 * W.a₆ * l ^ 2 := by
    dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀] at hs₁ hs₂ hs₃
    linear_combination -c ^ 2 * hs₁ + 2 * l * c * hs₂ - 3 * l ^ 2 * hs₃
  have hC₃ : nosLineC₃ W (-l / c) =
      ((l * x₁ + c) * (l * x₂ + c) * (l * x₃ + c)) / c ^ 3 := by
    rw [hD]
    dsimp [nosLineC₃]
    field_simp [hc]
    ring
  have hC₂ : nosLineC₂ W (-l / c) (-1 / c) =
      (x₁ * (l * x₂ + c) * (l * x₃ + c) +
          x₂ * (l * x₁ + c) * (l * x₃ + c) +
          x₃ * (l * x₁ + c) * (l * x₂ + c)) / c ^ 3 := by
    rw [hN]
    dsimp [nosLineC₂]
    field_simp [hc]
    ring
  rw [hy₁eq] at hy₁ ⊢
  rw [hy₂eq] at hy₂ ⊢
  rw [hy₃eq] at hy₃ ⊢
  rw [hC₃, hC₂]
  field_simp [hy₁, hy₂, hy₃, hc]
  ring

private lemma nos_secant_vieta {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ y₁ y₂ y₃ l c : K}
    (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂) (hx : x₁ ≠ x₂)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hy₃eq : y₃ = l * x₃ + c) (hx₃ : x₃ = nosLineQ₂ W l - x₁ - x₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) * (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) +
      nosLineC₂ W (-l / c) (-1 / c) = 0 := by
  have hr₁ := nos_line_root W h₁ hy₁eq
  have hr₂ := nos_line_root W h₂ hy₂eq
  obtain ⟨hs₂, hs₃⟩ := nos_secant_symmetric W hr₁ hr₂ hx
  apply nos_transformed_vieta W (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (y₁ := y₁) (y₂ := y₂) (y₃ := y₃) (l := l) (c := c)
  · rw [hx₃]
    ring
  · simpa only [hx₃] using hs₂
  · simpa only [hx₃] using hs₃
  · exact hy₁eq
  · exact hy₂eq
  · exact hy₃eq
  · exact hy₁
  · exact hy₂
  · exact hy₃
  · exact hc

private lemma nos_tangent_symmetric {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x l c : K}
    (hroot : -x ^ 3 + nosLineQ₂ W l * x ^ 2 + nosLineQ₁ W l c * x +
      nosLineQ₀ W c = 0)
    (hderiv : -3 * x ^ 2 + 2 * nosLineQ₂ W l * x + nosLineQ₁ W l c = 0) :
    let x₃ := nosLineQ₂ W l - 2 * x
    nosLineQ₁ W l c = -(x * x + x * x₃ + x * x₃) ∧
      nosLineQ₀ W c = x * x * x₃ := by
  dsimp
  constructor
  · linear_combination hderiv
  · linear_combination hroot - x * hderiv

private lemma nos_tangent_derivative_of_mul {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y l c : K} (hc : c = y - l * x)
    (hl : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    -3 * x ^ 2 + 2 * nosLineQ₂ W l * x + nosLineQ₁ W l c = 0 := by
  rw [hc]
  dsimp [nosLineQ₂, nosLineQ₁]
  linear_combination hl

private lemma nos_tangent_vieta {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x x₃ y y₃ l c : K} (h : WeierstrassCurve.Affine.Equation W x y)
    (hyEq : y = l * x + c) (hy₃eq : y₃ = l * x₃ + c)
    (hx₃ : x₃ = nosLineQ₂ W l - 2 * x)
    (hderiv : -3 * x ^ 2 + 2 * nosLineQ₂ W l * x + nosLineQ₁ W l c = 0)
    (hy : y ≠ 0) (hy₃ : y₃ ≠ 0) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) * (-x / y + -x / y + -x₃ / y₃) +
      nosLineC₂ W (-l / c) (-1 / c) = 0 := by
  have hr := nos_line_root W h hyEq
  obtain ⟨hs₂, hs₃⟩ := nos_tangent_symmetric W hr hderiv
  apply nos_transformed_vieta W (x₁ := x) (x₂ := x) (x₃ := x₃)
    (y₁ := y) (y₂ := y) (y₃ := y₃) (l := l) (c := c)
  · rw [hx₃]
    ring
  · simpa only [hx₃] using hs₂
  · simpa only [hx₃] using hs₃
  · exact hyEq
  · exact hyEq
  · exact hy₃eq
  · exact hy
  · exact hy
  · exact hy₃
  · exact hc

private lemma nos_transformed_line {K : Type*} [Field K]
    {x y l c : K} (hy : y ≠ 0) (hc : c ≠ 0) (hline : y = l * x + c) :
    -1 / y = (-l / c) * (-x / y) + -1 / c := by
  field_simp [hy, hc]
  linear_combination hline

private lemma nos_line_slope {K : Type*} [Field K]
    {z₁ z₂ w₁ w₂ a b : K} (hz : z₁ ≠ z₂)
    (h₁ : w₁ = a * z₁ + b) (h₂ : w₂ = a * z₂ + b) :
    a = (w₂ - w₁) / (z₂ - z₁) ∧ b = w₁ - a * z₁ := by
  have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  constructor
  · apply (eq_div_iff hdz).mpr
    linear_combination h₁ - h₂
  · linear_combination -h₁

private lemma nos_tangent_transform {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y z w l c : K} (h : WeierstrassCurve.Affine.Equation W x y) (hy : y ≠ 0)
    (hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0)
    (hz : z = -x / y) (hw : w = -1 / y)
    (hl : l = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃))
    (hc : c = y - l * x) (hU : nosChordU W z w w ≠ 0) :
    c ≠ 0 ∧ -l / c = nosChordV W z z w / nosChordU W z w w ∧
      -1 / c = w - (nosChordV W z z w / nosChordU W z w w) * z := by
  have hlmul : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hl]
    exact div_mul_cancel₀ _ hden
  have hcurve := (WeierstrassCurve.Affine.equation_iff (W := W) x y).mp h
  have hUy : nosChordU W z w w * y ^ 2 = x ^ 3 - W.a₄ * x - 2 * W.a₆ + W.a₃ * y := by
    rw [hz, hw]
    dsimp [nosChordU]
    field_simp [hy]
    linear_combination hcurve
  have hVy : nosChordV W z z w * y ^ 2 =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hz, hw]
    dsimp [nosChordV]
    field_simp [hy]
    ring
  have hcD : c * (2 * y + W.a₁ * x + W.a₃) = -(nosChordU W z w w * y ^ 2) := by
    rw [hc]
    linear_combination 2 * hcurve + hUy - x * hlmul
  have hc0 : c ≠ 0 := by
    intro hczero
    rw [hczero, zero_mul] at hcD
    have hzero : nosChordU W z w w * y ^ 2 = 0 := by
      linear_combination hcD
    exact (mul_ne_zero hU (pow_ne_zero 2 hy)) hzero
  refine ⟨hc0, ?_, ?_⟩
  · apply (div_eq_div_iff hc0 hU).mpr
    apply mul_right_cancel₀ hden
    linear_combination -nosChordU W z w w * hlmul - nosChordV W z z w * hcD +
      nosChordU W z w w * hVy
  · have hline : y = l * x + c := by
      rw [hc]
      ring
    have htrans := nos_transformed_line hy hc0 hline
    have ha : -l / c = nosChordV W z z w / nosChordU W z w w := by
      apply (div_eq_div_iff hc0 hU).mpr
      apply mul_right_cancel₀ hden
      linear_combination -nosChordU W z w w * hlmul - nosChordV W z z w * hcD +
        nosChordU W z w w * hVy
    rw [← ha, hw, hz]
    linear_combination -htrans

private lemma nos_chord_z_ne {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : K} (hx : x₁ ≠ x₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hz₁ : z₁ = -x₁ / y₁) (hz₂ : z₂ = -x₂ / y₂)
    (hw₁ : w₁ = -1 / y₁) (hw₂ : w₂ = -1 / y₂)
    (h₁ : nosLocalEquation W z₁ w₁) (h₂ : nosLocalEquation W z₂ w₂)
    (hU : nosChordU W z₁ w₁ w₂ ≠ 0) : z₁ ≠ z₂ := by
  intro hz
  have hid := nos_chord_identity W h₁ h₂
  have hzsub : z₂ - z₁ = 0 := sub_eq_zero.mpr hz.symm
  rw [hzsub, zero_mul] at hid
  have hwsub : w₂ - w₁ = 0 := (mul_eq_zero.mp hid).resolve_right hU
  have hw : w₁ = w₂ := (sub_eq_zero.mp hwsub).symm
  apply hx
  rw [hz₁, hz₂] at hz
  rw [hw₁, hw₂] at hw
  field_simp [hy₁, hy₂] at hz hw
  have hyEq : y₁ = y₂ := by
    linear_combination hw
  rw [hyEq] at hz
  apply mul_right_cancel₀ hy₂
  simpa only [neg_inj, mul_comm] using hz

private lemma nos_line_intercept_ne {K : Type*} [Field K]
    {x₁ x₂ y₁ y₂ l c : K} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hz : -x₁ / y₁ ≠ -x₂ / y₂) : c ≠ 0 := by
  intro hc
  apply hz
  apply (div_eq_div_iff hy₁ hy₂).mpr
  rw [hy₁eq, hy₂eq, hc]
  ring

private lemma nos_transformed_leading {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ y₁ y₂ y₃ l c : K}
    (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (hs₂ : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃))
    (hs₃ : nosLineQ₀ W c = x₁ * x₂ * x₃)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hy₃eq : y₃ = l * x₃ + c) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) = y₁ * y₂ * y₃ / c ^ 3 := by
  have hD : (l * x₁ + c) * (l * x₂ + c) * (l * x₃ + c) =
      c ^ 3 - W.a₂ * l * c ^ 2 + W.a₄ * l ^ 2 * c - W.a₆ * l ^ 3 := by
    dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀] at hs₁ hs₂ hs₃
    linear_combination -l * c ^ 2 * hs₁ + l ^ 2 * c * hs₂ - l ^ 3 * hs₃
  rw [hy₁eq, hy₂eq, hy₃eq, hD]
  dsimp [nosLineC₃]
  field_simp [hc]
  ring

private lemma nos_chord_U_unit {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₁ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₁ : A.valuation w₁ = A.valuation z₁ ^ 3)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3) :
    A.valuation (nosChordU W z₁ w₁ w₂) = 1 := by
  let v := A.valuation
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₂v : v W.a₂ ≤ 1 := (A.valuation_le_one_iff W.a₂).mpr ha₂
  have ha₃v : v W.a₃ ≤ 1 := (A.valuation_le_one_iff W.a₃).mpr ha₃
  have ha₄v : v W.a₄ ≤ 1 := (A.valuation_le_one_iff W.a₄).mpr ha₄
  have ha₆v : v W.a₆ ≤ 1 := (A.valuation_le_one_iff W.a₆).mpr ha₆
  have hz₂' : v z₂ < 1 := hz₂.trans_lt hz₁
  have hw₁' : v w₁ < 1 := by
    rw [hw₁]
    exact pow_lt_one₀ zero_le' hz₁ (by decide)
  have hw₂' : v w₂ < 1 := by
    rw [hw₂]
    exact pow_lt_one₀ zero_le' hz₂' (by decide)
  have hwadd : v (w₂ + w₁) < 1 := v.map_add_lt hw₂' hw₁'
  have hwquad : v (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) < 1 := by
    apply v.map_add_lt
    · apply v.map_add_lt <;> simp only [v, Valuation.map_mul, Valuation.map_pow]
      · exact pow_lt_one₀ zero_le' hw₂' (by decide)
      · exact (mul_le_of_le_one_right zero_le' hw₁'.le).trans_lt hw₂'
    · simp only [v, Valuation.map_pow]
      exact pow_lt_one₀ zero_le' hw₁' (by decide)
  have hsmall : v (W.a₁ * z₁ + W.a₂ * z₁ ^ 2 + W.a₃ * (w₂ + w₁) +
      W.a₄ * z₁ * (w₂ + w₁) + W.a₆ * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) < 1 := by
    apply v.map_add_lt
    · apply v.map_add_lt
      · apply v.map_add_lt
        · apply v.map_add_lt
          · simp only [v, Valuation.map_mul]
            exact (mul_le_of_le_one_left zero_le' ha₁v).trans_lt hz₁
          · simp only [v, Valuation.map_mul, Valuation.map_pow]
            exact (mul_le_of_le_one_left zero_le' ha₂v).trans_lt
              (pow_lt_one₀ zero_le' hz₁ (by decide))
        · simp only [v, Valuation.map_mul]
          exact (mul_le_of_le_one_left zero_le' ha₃v).trans_lt hwadd
      · simp only [v, Valuation.map_mul]
        apply (mul_le_of_le_one_left zero_le' ?_).trans_lt hwadd
        exact (mul_le_of_le_one_left zero_le' ha₄v).trans hz₁.le
    · simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_left zero_le' ha₆v).trans_lt hwquad
  rw [show nosChordU W z₁ w₁ w₂ =
      1 - (W.a₁ * z₁ + W.a₂ * z₁ ^ 2 + W.a₃ * (w₂ + w₁) +
        W.a₄ * z₁ * (w₂ + w₁) +
          W.a₆ * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) by
      simp only [nosChordU]
      ring]
  exact v.map_one_sub_of_lt hsmall

private lemma nos_chord_V_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₄ : W.a₄ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3) :
    A.valuation (nosChordV W z₁ z₂ w₂) ≤ A.valuation z₁ ^ 2 := by
  let v := A.valuation
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₂v : v W.a₂ ≤ 1 := (A.valuation_le_one_iff W.a₂).mpr ha₂
  have ha₄v : v W.a₄ ≤ 1 := (A.valuation_le_one_iff W.a₄).mpr ha₄
  have hw₂b : v w₂ ≤ v z₁ ^ 2 := by
    rw [hw₂]
    exact (pow_le_pow_left₀ zero_le' hz₂ 3).trans
      (pow_right_anti₀ zero_le' hz₁.le (by decide : 2 ≤ 3))
  have hw₂one : v w₂ ≤ 1 := hw₂b.trans (pow_le_one₀ zero_le' hz₁.le)
  have hzsum : v (z₂ + z₁) ≤ v z₁ :=
    (v.map_add z₂ z₁).trans (max_le hz₂ le_rfl)
  have h₁ : v (z₂ ^ 2) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_pow]
    exact pow_le_pow_left₀ zero_le' hz₂ 2
  have h₂ : v (z₂ * z₁) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_mul, pow_two]
    exact mul_le_mul_of_nonneg_right hz₂ zero_le'
  have h₃ : v (z₁ ^ 2) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_pow]
    exact le_rfl
  have h₄ : v (W.a₁ * w₂) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₁v).trans hw₂b
  have h₅ : v (W.a₂ * (z₂ + z₁) * w₂) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_mul]
    apply (mul_le_of_le_one_left zero_le' ?_).trans hw₂b
    exact (mul_le_of_le_one_left zero_le' ha₂v).trans (hzsum.trans hz₁.le)
  have h₆ : v (W.a₄ * w₂ ^ 2) ≤ v z₁ ^ 2 := by
    simp only [v, Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left zero_le' ha₄v).trans
      ((sq_le zero_le' hw₂one).trans hw₂b)
  have hadd {a b : K} (ha : v a ≤ v z₁ ^ 2) (hb : v b ≤ v z₁ ^ 2) :
      v (a + b) ≤ v z₁ ^ 2 :=
    (v.map_add a b).trans (max_le ha hb)
  exact hadd (hadd (hadd (hadd (hadd h₁ h₂) h₃) h₄) h₅) h₆

private lemma nos_chord_slope_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₁ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₁ : A.valuation w₁ = A.valuation z₁ ^ 3)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3)
    (h₁ : nosLocalEquation W z₁ w₁) (h₂ : nosLocalEquation W z₂ w₂)
    (hz : z₁ ≠ z₂) :
    A.valuation ((w₂ - w₁) / (z₂ - z₁)) ≤ A.valuation z₁ ^ 2 := by
  let v := A.valuation
  have hU := nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz₁ hz₂ hw₁ hw₂
  have hV := nos_chord_V_bound W A ha₁ ha₂ ha₄ hz₁ hz₂ hw₂
  have hU0 : nosChordU W z₁ w₁ w₂ ≠ 0 := by
    apply v.ne_zero_iff.mp
    rw [hU]
    exact one_ne_zero
  have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hslope : (w₂ - w₁) / (z₂ - z₁) =
      nosChordV W z₁ z₂ w₂ / nosChordU W z₁ w₁ w₂ := by
    field_simp [hdz, hU0]
    simpa only [mul_comm] using nos_chord_identity W h₁ h₂
  rw [hslope, v.map_div, hU, div_one]
  exact hV

private lemma nos_tangent_U_unit {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz : A.valuation z < 1) (hw : A.valuation w = A.valuation z ^ 3) :
    A.valuation (nosChordU W z w w) = 1 :=
  nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz le_rfl hw hw

private lemma nos_tangent_V_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₄ : W.a₄ ∈ A)
    (hz : A.valuation z < 1) (hw : A.valuation w = A.valuation z ^ 3) :
    A.valuation (nosChordV W z z w) ≤ A.valuation z ^ 2 :=
  nos_chord_V_bound W A ha₁ ha₂ ha₄ hz le_rfl hw

private lemma nos_tangent_slope_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz : A.valuation z < 1) (hw : A.valuation w = A.valuation z ^ 3) :
    A.valuation (nosChordV W z z w / nosChordU W z w w) ≤ A.valuation z ^ 2 := by
  rw [A.valuation.map_div, nos_tangent_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz hw,
    div_one]
  exact nos_tangent_V_bound W A ha₁ ha₂ ha₄ hz hw

private lemma nos_line_coefficients_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {a b : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hs : s < 1) (ha : A.valuation a ≤ s ^ 2)
    (hb : A.valuation b ≤ s ^ 3) :
    A.valuation (nosLineC₃ W a) = 1 ∧
      A.valuation (nosLineC₂ W a b) ≤ s ^ 2 := by
  let v := A.valuation
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₂v : v W.a₂ ≤ 1 := (A.valuation_le_one_iff W.a₂).mpr ha₂
  have ha₃v : v W.a₃ ≤ 1 := (A.valuation_le_one_iff W.a₃).mpr ha₃
  have ha₄v : v W.a₄ ≤ 1 := (A.valuation_le_one_iff W.a₄).mpr ha₄
  have ha₆v : v W.a₆ ≤ 1 := (A.valuation_le_one_iff W.a₆).mpr ha₆
  have hs₂one : s ^ 2 ≤ 1 := pow_le_one₀ zero_le' hs.le
  have hs₃₂ : s ^ 3 ≤ s ^ 2 := pow_right_anti₀ zero_le' hs.le (by decide)
  have haone : v a ≤ 1 := ha.trans hs₂one
  have hbone : v b ≤ 1 := hb.trans (hs₃₂.trans hs₂one)
  have haa : v (a ^ 2) ≤ v a := by
    simp only [v, Valuation.map_pow]
    exact sq_le zero_le' haone
  have haaa : v (a ^ 3) ≤ v a := by
    simp only [v, Valuation.map_pow]
    exact pow_le_of_le_one zero_le' haone (by decide)
  have h₂a₄v : v ((2 : K) * W.a₄) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (A.mul_mem (2 : K) W.a₄ (natCast_mem A 2) ha₄)
  have h₃a₆v : v ((3 : K) * W.a₆) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (A.mul_mem (3 : K) W.a₆ (natCast_mem A 3) ha₆)
  have halt : v a < 1 := ha.trans_lt (pow_lt_one₀ zero_le' hs (by decide))
  have hc₃₂ : v (W.a₂ * a) < 1 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₂v).trans_lt (ha.trans_lt
      (pow_lt_one₀ zero_le' hs (by decide)))
  have hc₃₄ : v (W.a₄ * a ^ 2) < 1 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₄v).trans_lt
      (haa.trans_lt halt)
  have hc₃₆ : v (W.a₆ * a ^ 3) < 1 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₆v).trans_lt
      (haaa.trans_lt halt)
  constructor
  · rw [show nosLineC₃ W a =
        1 + (W.a₂ * a + W.a₄ * a ^ 2 + W.a₆ * a ^ 3) by
      simp only [nosLineC₃]
      ring]
    exact v.map_one_add_of_lt (v.map_add_lt (v.map_add_lt hc₃₂ hc₃₄) hc₃₆)
  · have h₁ : v (W.a₁ * a) ≤ s ^ 2 := by
      simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_left zero_le' ha₁v).trans ha
    have h₂ : v (W.a₂ * b) ≤ s ^ 2 := by
      simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_left zero_le' ha₂v).trans (hb.trans hs₃₂)
    have h₃ : v (W.a₃ * a ^ 2) ≤ s ^ 2 := by
      simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_left zero_le' ha₃v).trans (haa.trans ha)
    have h₄ : v (2 * W.a₄ * a * b) ≤ s ^ 2 := by
      simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_right zero_le' hbone).trans
        ((mul_le_of_le_one_left zero_le' h₂a₄v).trans ha)
    have h₆ : v (3 * W.a₆ * a ^ 2 * b) ≤ s ^ 2 := by
      simp only [v, Valuation.map_mul]
      exact (mul_le_of_le_one_right zero_le' hbone).trans
        ((mul_le_of_le_one_left zero_le' h₃a₆v).trans (haa.trans ha))
    have hadd {x y : K} (hx : v x ≤ s ^ 2) (hy : v y ≤ s ^ 2) :
        v (x + y) ≤ s ^ 2 := (v.map_add x y).trans (max_le hx hy)
    exact hadd (hadd (hadd (hadd h₁ h₂) h₃) h₄) h₆

private lemma nos_line_intercept_bound {K : Type*} [Field K]
    (A : ValuationSubring K) {z w a : K} {s : A.ValueGroup}
    (hz : A.valuation z = s) (hw : A.valuation w = s ^ 3)
    (ha : A.valuation a ≤ s ^ 2) :
    A.valuation (w - a * z) ≤ s ^ 3 := by
  let v := A.valuation
  apply (v.map_sub w (a * z)).trans
  apply max_le
  · exact hw.le
  · simp only [v, Valuation.map_mul, hz]
    calc
      A.valuation a * s ≤ s ^ 2 * s := mul_le_mul_of_nonneg_right ha zero_le'
      _ = s ^ 3 := (pow_succ s 2).symm

private lemma nos_vieta_sum_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ z₃ a b : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hs : s < 1)
    (ha : A.valuation a ≤ s ^ 2) (hb : A.valuation b ≤ s ^ 3)
    (hvieta : nosLineC₃ W a * (z₁ + z₂ + z₃) + nosLineC₂ W a b = 0) :
    A.valuation (z₁ + z₂ + z₃) ≤ s ^ 2 := by
  let v := A.valuation
  obtain ⟨hC₃, hC₂⟩ := nos_line_coefficients_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs ha hb
  have heq : nosLineC₃ W a * (z₁ + z₂ + z₃) = -nosLineC₂ W a b := by
    linear_combination hvieta
  have hval := congrArg v heq
  simp only [Valuation.map_mul, Valuation.map_neg] at hval
  change v (nosLineC₃ W a) = 1 at hC₃
  rw [hC₃, one_mul] at hval
  change v (z₁ + z₂ + z₃) ≤ s ^ 2
  rw [hval]
  exact hC₂

private lemma nos_neg_z_formula {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y : K} (hy : y ≠ 0) (hneg : WeierstrassCurve.Affine.negY W x y ≠ 0) :
    -x / WeierstrassCurve.Affine.negY W x y =
      -(-x / y) / (1 - W.a₁ * (-x / y) - W.a₃ * (-1 / y)) := by
  simp only [WeierstrassCurve.Affine.negY] at hneg ⊢
  have hpos : x * W.a₁ + y + W.a₃ ≠ 0 := by
    intro h
    apply hneg
    linear_combination -h
  field_simp [hy, hneg, hpos]
  rw [show -y - x * W.a₁ - W.a₃ = -(x * W.a₁ + y + W.a₃) by ring,
    show y - -(x * W.a₁) - -W.a₃ = x * W.a₁ + y + W.a₃ by ring, div_neg]
  ring

private lemma nos_neg_parameter {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₃ : W.a₃ ∈ A)
    (hz : A.valuation z < 1) (hz0 : z ≠ 0)
    (hw : A.valuation w = A.valuation z ^ 3) :
    let d := 1 - W.a₁ * z - W.a₃ * w
    A.valuation d = 1 ∧ A.valuation (-z / d + z) < A.valuation z ∧
      A.valuation (-z / d) = A.valuation z := by
  let v := A.valuation
  let d := 1 - W.a₁ * z - W.a₃ * w
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₃v : v W.a₃ ≤ 1 := (A.valuation_le_one_iff W.a₃).mpr ha₃
  have hw' : v w < 1 := by
    rw [hw]
    exact pow_lt_one₀ zero_le' hz (by decide)
  have ha₁z : v (W.a₁ * z) < 1 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₁v).trans_lt hz
  have ha₃w : v (W.a₃ * w) < 1 := by
    simp only [v, Valuation.map_mul]
    exact (mul_le_of_le_one_left zero_le' ha₃v).trans_lt hw'
  have ht : v (W.a₁ * z + W.a₃ * w) < 1 := v.map_add_lt ha₁z ha₃w
  have hd : v d = 1 := by
    change v (1 - W.a₁ * z - W.a₃ * w) = 1
    rw [show 1 - W.a₁ * z - W.a₃ * w = 1 - (W.a₁ * z + W.a₃ * w) by ring]
    exact v.map_one_sub_of_lt ht
  have hd0 : d ≠ 0 := by
    apply v.ne_zero_iff.mp
    rw [hd]
    exact one_ne_zero
  have hdsub : v (d - 1) < 1 := by
    change v ((1 - W.a₁ * z - W.a₃ * w) - 1) < 1
    rw [show (1 - W.a₁ * z - W.a₃ * w) - 1 =
      -(W.a₁ * z + W.a₃ * w) by ring, v.map_neg]
    exact ht
  refine ⟨hd, ?_, ?_⟩
  · rw [show -z / d + z = z * (d - 1) / d by field_simp [hd0]; ring,
      v.map_div, v.map_mul, hd, div_one]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hdsub (v.pos_iff.mpr hz0)
  · change v (-z / d) = v z
    rw [v.map_div, v.map_neg, hd, div_one]

private lemma nos_y_mem_of_x_mem {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∈ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) : y ∈ A := by
  let a₁ : A := ⟨W.a₁, ha₁⟩
  let a₂ : A := ⟨W.a₂, ha₂⟩
  let a₃ : A := ⟨W.a₃, ha₃⟩
  let a₄ : A := ⟨W.a₄, ha₄⟩
  let a₆ : A := ⟨W.a₆, ha₆⟩
  let xA : A := ⟨x, hx⟩
  let p : Polynomial A := Polynomial.X ^ 2 + Polynomial.C (a₁ * xA + a₃) * Polynomial.X -
    Polynomial.C (xA ^ 3 + a₂ * xA ^ 2 + a₄ * xA + a₆)
  have hp : p.Monic := by
    dsimp [p]
    monicity!
  have hpy : Polynomial.aeval y p = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at hxy
    simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change y ^ 2 + (W.a₁ * x + W.a₃) * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
    linear_combination hxy
  have hy : IsIntegral A y := ⟨p, hp, hpy⟩
  obtain ⟨yA, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  rw [← hyA]
  exact yA.property

private lemma nos_x_mem_of_y_mem {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hy : y ∈ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) : x ∈ A := by
  let a₁ : A := ⟨W.a₁, ha₁⟩
  let a₂ : A := ⟨W.a₂, ha₂⟩
  let a₃ : A := ⟨W.a₃, ha₃⟩
  let a₄ : A := ⟨W.a₄, ha₄⟩
  let a₆ : A := ⟨W.a₆, ha₆⟩
  let yA : A := ⟨y, hy⟩
  let p : Polynomial A := Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C (a₄ - a₁ * yA) * Polynomial.X +
      Polynomial.C (a₆ - yA ^ 2 - a₃ * yA)
  have hp : p.Monic := by
    dsimp [p]
    monicity!
  have hpx : Polynomial.aeval x p = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at hxy
    simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change x ^ 3 + W.a₂ * x ^ 2 + (W.a₄ - W.a₁ * y) * x +
      (W.a₆ - y ^ 2 - W.a₃ * y) = 0
    linear_combination -hxy
  have hx : IsIntegral A x := ⟨p, hp, hpx⟩
  obtain ⟨xA, hxA⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  rw [← hxA]
  exact xA.property

private lemma nos_cubic_dominant {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x : K} (ha₂ : W.a₂ ∈ A) (ha₄ : W.a₄ ∈ A)
    (ha₆ : W.a₆ ∈ A) (hx : x ∉ A) :
    A.valuation (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      A.valuation (x ^ 3) := by
  let v := A.valuation
  have hxv : 1 < v x := by
    rw [← not_le]
    exact fun h ↦ hx ((A.valuation_le_one_iff x).mp h)
  have ha₂v : v W.a₂ ≤ 1 := (A.valuation_le_one_iff W.a₂).mpr ha₂
  have ha₄v : v W.a₄ ≤ 1 := (A.valuation_le_one_iff W.a₄).mpr ha₄
  have ha₆v : v W.a₆ ≤ 1 := (A.valuation_le_one_iff W.a₆).mpr ha₆
  have h₂ : v (W.a₂ * x ^ 2) < v (x ^ 3) := by
    simp only [v, Valuation.map_mul, Valuation.map_pow]
    exact mul_lt_of_le_one_of_lt ha₂v (pow_lt_pow_right₀ hxv (by decide))
  have h₄ : v (W.a₄ * x) < v (x ^ 3) := by
    simp only [v, Valuation.map_mul, Valuation.map_pow]
    exact mul_lt_of_le_one_of_lt ha₄v (by
      simpa only [pow_one] using pow_lt_pow_right₀ hxv (by decide : 1 < 3))
  have h₆ : v W.a₆ < v (x ^ 3) := by
    simp only [v, Valuation.map_pow]
    exact ha₆v.trans_lt (by
      simpa only [pow_zero] using pow_lt_pow_right₀ hxv (by decide : 0 < 3))
  have h₃₂ : v (x ^ 3 + W.a₂ * x ^ 2) = v (x ^ 3) :=
    v.map_add_eq_of_lt_left h₂
  have h₃₂₄ : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x) = v (x ^ 3) := by
    rw [v.map_add_eq_of_lt_left]
    · exact h₃₂
    · rwa [h₃₂]
  rw [v.map_add_eq_of_lt_left]
  · exact h₃₂₄
  · rwa [h₃₂₄]

private lemma nos_nonintegral_valuations {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) :
    y ∉ A ∧ A.valuation x < A.valuation y ∧
      A.valuation (y ^ 2) = A.valuation (x ^ 3) := by
  let v := A.valuation
  have hy : y ∉ A := fun hy ↦ hx (nos_x_mem_of_y_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hy hxy)
  have hxv : 1 < v x := by
    rw [← not_le]
    exact fun h ↦ hx ((A.valuation_le_one_iff x).mp h)
  have hyv : 1 < v y := by
    rw [← not_le]
    exact fun h ↦ hy ((A.valuation_le_one_iff y).mp h)
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₃v : v W.a₃ ≤ 1 := (A.valuation_le_one_iff W.a₃).mpr ha₃
  have hrhs := nos_cubic_dominant W A ha₂ ha₄ ha₆ hx
  have heq := congrArg v ((WeierstrassCurve.Affine.equation_iff (W := W) x y).mp hxy)
  have hvxy : v x < v y := by
    by_contra h
    have hyx : v y ≤ v x := le_of_not_gt h
    have hy2 : v (y ^ 2) < v (x ^ 3) := by
      simp only [v, Valuation.map_pow]
      exact (pow_le_pow_left₀ zero_le' hyx 2).trans_lt
        (pow_lt_pow_right₀ hxv (by decide : 2 < 3))
    have ha₁xy : v (W.a₁ * x * y) < v (x ^ 3) := by
      simp only [v, Valuation.map_mul, Valuation.map_pow]
      calc
        v W.a₁ * v x * v y ≤ 1 * v x * v y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁v zero_le') zero_le'
        _ = v x * v y := by rw [one_mul]
        _ ≤ v x * v x := mul_le_mul_of_nonneg_left hyx zero_le'
        _ = (v x) ^ 2 := (pow_two _).symm
        _ < (v x) ^ 3 := pow_lt_pow_right₀ hxv (by decide)
    have ha₃y : v (W.a₃ * y) < v (x ^ 3) := by
      simp only [v, Valuation.map_mul, Valuation.map_pow]
      calc
        v W.a₃ * v y ≤ 1 * v y := mul_le_mul_of_nonneg_right ha₃v zero_le'
        _ = v y := one_mul _
        _ ≤ v x := hyx
        _ = (v x) ^ 1 := (pow_one _).symm
        _ < (v x) ^ 3 := pow_lt_pow_right₀ hxv (by decide)
    have hlhs : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) < v (x ^ 3) :=
      v.map_add_lt (v.map_add_lt hy2 ha₁xy) ha₃y
    rw [hrhs] at heq
    exact (ne_of_lt hlhs) heq
  have ha₁xy : v (W.a₁ * x * y) < v (y ^ 2) := by
    simp only [v, Valuation.map_mul, Valuation.map_pow]
    calc
      v W.a₁ * v x * v y ≤ 1 * v x * v y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁v zero_le') zero_le'
      _ = v x * v y := by rw [one_mul]
      _ < v y * v y := mul_lt_mul_of_pos_right hvxy (zero_lt_one.trans hyv)
      _ = (v y) ^ 2 := (pow_two _).symm
  have ha₃y : v (W.a₃ * y) < v (y ^ 2) := by
    simp only [v, Valuation.map_mul, Valuation.map_pow]
    calc
      v W.a₃ * v y ≤ 1 * v y := mul_le_mul_of_nonneg_right ha₃v zero_le'
      _ = v y := one_mul _
      _ < v y * v y := lt_mul_self hyv
      _ = (v y) ^ 2 := (pow_two _).symm
  have hlhs : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = v (y ^ 2) := by
    rw [v.map_add_eq_of_lt_left]
    · exact v.map_add_eq_of_lt_left ha₁xy
    · rwa [v.map_add_eq_of_lt_left ha₁xy]
  refine ⟨hy, hvxy, ?_⟩
  rw [← hlhs, heq, hrhs]

private lemma nos_local_coordinate_valuations {K : Type*} [Field K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) :
    y ≠ 0 ∧ -x / y ∈ A.nonunits ∧
      A.valuation (-1 / y) = A.valuation (-x / y) ^ 3 := by
  let v := A.valuation
  obtain ⟨hy, hvxy, hpow⟩ := nos_nonintegral_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx hxy
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ A.zero_mem)
  have hvy0 : v y ≠ 0 := v.ne_zero_iff.mpr hy0
  refine ⟨hy0, ?_, ?_⟩
  · rw [A.mem_nonunits_iff]
    simp only [Valuation.map_div, Valuation.map_neg]
    exact (div_lt_one₀ (v.pos_iff.mpr hy0)).mpr hvxy
  · simp only [Valuation.map_div, Valuation.map_neg, Valuation.map_one]
    rw [div_pow]
    have hpow' : (v y) ^ 2 = (v x) ^ 3 := by
      simpa only [v, Valuation.map_pow] using hpow
    rw [← hpow']
    apply (div_eq_div_iff hvy0 (pow_ne_zero 3 hvy0)).mpr
    simp only [one_mul, pow_succ]

private lemma nos_finish_add {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x₃ y₃ z₁ z₂ z₃ a b : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h₃ : WeierstrassCurve.Affine.Equation W x₃ y₃) (hy₃ : y₃ ≠ 0)
    (hz₃ : z₃ = -x₃ / y₃) (hline₃ : -1 / y₃ = a * z₃ + b)
    (hs0 : 0 < s) (hs : s < 1) (hz₁ : A.valuation z₁ = s)
    (hz₂ : A.valuation z₂ ≤ s) (ha : A.valuation a ≤ s ^ 2)
    (hb : A.valuation b ≤ s ^ 3)
    (hsum : A.valuation (z₁ + z₂ + z₃) ≤ s ^ 2) :
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - z₁ - z₂) < s := by
  let v := A.valuation
  have hs₂s : s ^ 2 < s := pow_lt_self_of_lt_one₀ hs0 hs (by decide)
  have hz₃le : v z₃ ≤ s := by
    rw [show z₃ = (z₁ + z₂ + z₃) - z₁ - z₂ by ring]
    exact (v.map_sub _ _).trans (max_le
      ((v.map_sub _ _).trans (max_le (hsum.trans hs₂s.le) hz₁.le)) hz₂)
  have haw : v (a * z₃) ≤ s ^ 3 := by
    simp only [v, Valuation.map_mul]
    calc
      v a * v z₃ ≤ s ^ 2 * s :=
        mul_le_mul ha hz₃le zero_le' (pow_nonneg zero_le' 2)
      _ = s ^ 3 := (pow_succ s 2).symm
  have hw₃ : v (-1 / y₃) ≤ s ^ 3 := by
    rw [hline₃]
    exact (v.map_add _ _).trans (max_le haw hb)
  have hw₃lt : v (-1 / y₃) < 1 :=
    hw₃.trans_lt (pow_lt_one₀ zero_le' hs (by decide))
  have hy₃not : y₃ ∉ A := by
    intro hyA
    have hyv : v y₃ ≤ 1 := (A.valuation_le_one_iff y₃).mpr hyA
    have hyv0 : 0 < v y₃ := v.pos_iff.mpr hy₃
    have hone : 1 ≤ v (-1 / y₃) := by
      simp only [v, Valuation.map_div, Valuation.map_neg, Valuation.map_one]
      simpa only [one_div] using (one_le_inv₀ hyv0).mpr hyv
    exact (not_lt_of_ge hone) hw₃lt
  have hx₃not : x₃ ∉ A := fun hxA ↦ hy₃not
    (nos_y_mem_of_x_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hxA h₃)
  refine ⟨hx₃not, ?_⟩
  obtain ⟨_, hz₃nonunit, hwz₃⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₃not h₃
  have hz₃lt : v z₃ < 1 := by
    rw [hz₃]
    exact (A.mem_nonunits_iff.mpr hz₃nonunit)
  have hx₃0 : x₃ ≠ 0 := fun hx ↦ hx₃not (hx ▸ A.zero_mem)
  have hz₃0 : z₃ ≠ 0 := by
    rw [hz₃]
    exact div_ne_zero (neg_ne_zero.mpr hx₃0) hy₃
  have hneg : WeierstrassCurve.Affine.negY W x₃ y₃ ≠ 0 := by
    intro hzero
    have hyneg : WeierstrassCurve.Affine.negY W x₃ y₃ ∈ A := hzero ▸ A.zero_mem
    exact hx₃not (nos_x_mem_of_y_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hyneg
      ((WeierstrassCurve.Affine.equation_neg x₃ y₃).mpr h₃))
  have hform := nos_neg_z_formula W hy₃ hneg
  rw [← hz₃] at hwz₃
  obtain ⟨_, hnegerr, _⟩ := nos_neg_parameter W A ha₁ ha₃ hz₃lt hz₃0 hwz₃
  rw [hform, ← hz₃]
  rw [show -z₃ / (1 - W.a₁ * z₃ - W.a₃ * (-1 / y₃)) - z₁ - z₂ =
      (-z₃ / (1 - W.a₁ * z₃ - W.a₃ * (-1 / y₃)) + z₃) -
        (z₁ + z₂ + z₃) by ring]
  exact v.map_sub_lt (hnegerr.trans_le hz₃le) (hsum.trans_lt hs₂s)

private lemma nos_secant_add {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x₁ x₂ y₁ y₂ : K}
    {s : A.ValueGroup} (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂)
    (hx₁ : x₁ ∉ A) (hx₂ : x₂ ∉ A) (hx : x₁ ≠ x₂) (hs0 : 0 < s)
    (hz₁val : A.valuation (-x₁ / y₁) = s) (hz₂val : A.valuation (-x₂ / y₂) ≤ s) :
    let l := WeierstrassCurve.Affine.slope W x₁ x₂ y₁ y₂
    let x₃ := WeierstrassCurve.Affine.addX W x₁ x₂ l
    let y₃ := WeierstrassCurve.Affine.negAddY W x₁ x₂ y₁ l
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - (-x₁ / y₁) - (-x₂ / y₂)) < s := by
  let v := A.valuation
  let z₁ := -x₁ / y₁
  let z₂ := -x₂ / y₂
  let w₁ := -1 / y₁
  let w₂ := -1 / y₂
  let l := WeierstrassCurve.Affine.slope W x₁ x₂ y₁ y₂
  let c := y₁ - l * x₁
  let a := -l / c
  let b := -1 / c
  let x₃ := WeierstrassCurve.Affine.addX W x₁ x₂ l
  let y₃ := WeierstrassCurve.Affine.negAddY W x₁ x₂ y₁ l
  let z₃ := -x₃ / y₃
  dsimp only
  change x₃ ∉ A ∧ v (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - z₁ - z₂) < s
  obtain ⟨hy₁, hz₁nonunit, hw₁⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₁ h₁
  obtain ⟨hy₂, _, hw₂⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₂ h₂
  have hs : s < 1 := by
    rw [← hz₁val]
    exact A.mem_nonunits_iff.mpr hz₁nonunit
  have hl : l = (y₁ - y₂) / (x₁ - x₂) := by
    exact WeierstrassCurve.Affine.slope_of_X_ne hx
  have hy₁line : y₁ = l * x₁ + c := by simp only [c]; ring
  have hy₂line : y₂ = l * x₂ + c := by
    simp only [c]
    rw [hl]
    field_simp [sub_ne_zero.mpr hx]
    ring
  have hx₃line : x₃ = nosLineQ₂ W l - x₁ - x₂ := by
    simp only [x₃, WeierstrassCurve.Affine.addX, nosLineQ₂]
  have hy₃line : y₃ = l * x₃ + c := by
    simp only [y₃, WeierstrassCurve.Affine.negAddY, x₃, c]
    ring
  have hlocal₁ := nos_local_equation W h₁ hy₁
  have hlocal₂ := nos_local_equation W h₂ hy₂
  change nosLocalEquation W z₁ w₁ at hlocal₁
  change nosLocalEquation W z₂ w₂ at hlocal₂
  have hz₁lt : v z₁ < 1 := by rw [hz₁val]; exact hs
  have hz₂le : v z₂ ≤ v z₁ := by rw [hz₁val]; exact hz₂val
  have hUval := nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz₁lt hz₂le hw₁ hw₂
  have hU0 : nosChordU W z₁ w₁ w₂ ≠ 0 := by
    apply v.ne_zero_iff.mp
    change v (nosChordU W z₁ w₁ w₂) ≠ 0
    rw [hUval]
    exact one_ne_zero
  have hzneq := nos_chord_z_ne W hx hy₁ hy₂ rfl rfl rfl rfl hlocal₁ hlocal₂ hU0
  have hc0 := nos_line_intercept_ne hy₁ hy₂ hy₁line hy₂line hzneq
  have hw₁line : w₁ = a * z₁ + b := nos_transformed_line hy₁ hc0 hy₁line
  have hw₂line : w₂ = a * z₂ + b := nos_transformed_line hy₂ hc0 hy₂line
  obtain ⟨haeq, hbeq⟩ := nos_line_slope hzneq hw₁line hw₂line
  have habound : v a ≤ s ^ 2 := by
    rw [haeq]
    have hbound := nos_chord_slope_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hz₁lt hz₂le hw₁ hw₂
      hlocal₁ hlocal₂ hzneq
    change v ((w₂ - w₁) / (z₂ - z₁)) ≤ v z₁ ^ 2 at hbound
    rw [hz₁val] at hbound
    exact hbound
  have hbbound : v b ≤ s ^ 3 := by
    rw [hbeq]
    have hw₁s : v w₁ = s ^ 3 := by
      change v (-1 / y₁) = s ^ 3
      rw [hw₁, hz₁val]
    apply nos_line_intercept_bound A hz₁val hw₁s
    · exact habound
  have hr₁ := nos_line_root W h₁ hy₁line
  have hr₂ := nos_line_root W h₂ hy₂line
  obtain ⟨hs₂, hs₃⟩ := nos_secant_symmetric W hr₁ hr₂ hx
  have hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃ := by rw [hx₃line]; ring
  have hs₂' : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
    simpa only [hx₃line] using hs₂
  have hs₃' : nosLineQ₀ W c = x₁ * x₂ * x₃ := by
    simpa only [hx₃line] using hs₃
  obtain ⟨hC₃, _⟩ := nos_line_coefficients_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs habound hbbound
  have hC₃0 : nosLineC₃ W a ≠ 0 := by
    apply v.ne_zero_iff.mp
    change v (nosLineC₃ W a) ≠ 0
    rw [hC₃]
    exact one_ne_zero
  have hlead := nos_transformed_leading W hs₁ hs₂' hs₃' hy₁line hy₂line hy₃line hc0
  change nosLineC₃ W a = y₁ * y₂ * y₃ / c ^ 3 at hlead
  have hy₃ : y₃ ≠ 0 := by
    intro hyzero
    rw [hyzero, mul_zero, zero_div] at hlead
    exact hC₃0 hlead
  have hvieta := nos_secant_vieta W h₁ h₂ hx hy₁line hy₂line hy₃line hx₃line
    hy₁ hy₂ hy₃ hc0
  change nosLineC₃ W a * (z₁ + z₂ + z₃) + nosLineC₂ W a b = 0 at hvieta
  have hsum := nos_vieta_sum_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs habound hbbound hvieta
  have h₃ := WeierstrassCurve.Affine.equation_negAdd h₁ h₂ (fun h ↦ hx h.1)
  have hw₃line : -1 / y₃ = a * z₃ + b := nos_transformed_line hy₃ hc0 hy₃line
  exact nos_finish_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₃ hy₃ rfl hw₃line hs0 hs
    hz₁val hz₂val habound hbbound hsum

private lemma nos_tangent_add {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x y : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h : WeierstrassCurve.Affine.Equation W x y) (hx : x ∉ A)
    (hyneg : y ≠ WeierstrassCurve.Affine.negY W x y) (hs0 : 0 < s)
    (hzval : A.valuation (-x / y) = s) :
    let l := WeierstrassCurve.Affine.slope W x x y y
    let x₃ := WeierstrassCurve.Affine.addX W x x l
    let y₃ := WeierstrassCurve.Affine.negAddY W x x y l
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - (-x / y) - (-x / y)) < s := by
  let v := A.valuation
  let z := -x / y
  let w := -1 / y
  let l := WeierstrassCurve.Affine.slope W x x y y
  let c := y - l * x
  let a := -l / c
  let b := -1 / c
  let x₃ := WeierstrassCurve.Affine.addX W x x l
  let y₃ := WeierstrassCurve.Affine.negAddY W x x y l
  let z₃ := -x₃ / y₃
  dsimp only
  change x₃ ∉ A ∧ v (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - z - z) < s
  obtain ⟨hy, hznonunit, hw⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx h
  have hs : s < 1 := by
    rw [← hzval]
    exact A.mem_nonunits_iff.mpr hznonunit
  have hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hzero
    apply hyneg
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hzero
  have hl : l = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃) := by
    change WeierstrassCurve.Affine.slope W x x y y = _
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg]
    congr 1
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have hyline : y = l * x + c := by simp only [c]; ring
  have hx₃line : x₃ = nosLineQ₂ W l - 2 * x := by
    simp only [x₃, WeierstrassCurve.Affine.addX, nosLineQ₂]
    ring
  have hy₃line : y₃ = l * x₃ + c := by
    simp only [y₃, WeierstrassCurve.Affine.negAddY, x₃, c]
    ring
  have hlmul : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hl]
    exact div_mul_cancel₀ _ hden
  have hderiv := nos_tangent_derivative_of_mul W rfl hlmul
  have hlocal := nos_local_equation W h hy
  change nosLocalEquation W z w at hlocal
  have hzlt : v z < 1 := by rw [hzval]; exact hs
  have hUval := nos_tangent_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hzlt hw
  have hU0 : nosChordU W z w w ≠ 0 := by
    apply v.ne_zero_iff.mp
    change v (nosChordU W z w w) ≠ 0
    rw [hUval]
    exact one_ne_zero
  obtain ⟨hc0, haeq, hbeq⟩ := nos_tangent_transform W h hy hden rfl rfl hl rfl hU0
  have habound : v a ≤ s ^ 2 := by
    change v (-l / c) ≤ s ^ 2
    rw [haeq]
    have hbound := nos_tangent_slope_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hzlt hw
    change v (nosChordV W z z w / nosChordU W z w w) ≤ v z ^ 2 at hbound
    rw [hzval] at hbound
    exact hbound
  have hbbound : v b ≤ s ^ 3 := by
    change v (-1 / c) ≤ s ^ 3
    rw [hbeq]
    have hws : v w = s ^ 3 := by
      change v (-1 / y) = s ^ 3
      rw [hw, hzval]
    have habound' : v (nosChordV W z z w / nosChordU W z w w) ≤ s ^ 2 := by
      rw [← haeq]
      exact habound
    exact nos_line_intercept_bound A hzval hws habound'
  have hroot := nos_line_root W h hyline
  obtain ⟨hs₂, hs₃⟩ := nos_tangent_symmetric W hroot hderiv
  have hs₁ : nosLineQ₂ W l = x + x + x₃ := by rw [hx₃line]; ring
  have hs₂' : nosLineQ₁ W l c = -(x * x + x * x₃ + x * x₃) := by
    simpa only [hx₃line] using hs₂
  have hs₃' : nosLineQ₀ W c = x * x * x₃ := by
    simpa only [hx₃line] using hs₃
  obtain ⟨hC₃, _⟩ := nos_line_coefficients_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs habound hbbound
  have hC₃0 : nosLineC₃ W a ≠ 0 := by
    apply v.ne_zero_iff.mp
    change v (nosLineC₃ W a) ≠ 0
    rw [hC₃]
    exact one_ne_zero
  have hlead := nos_transformed_leading W hs₁ hs₂' hs₃' hyline hyline hy₃line hc0
  change nosLineC₃ W a = y * y * y₃ / c ^ 3 at hlead
  have hy₃ : y₃ ≠ 0 := by
    intro hyzero
    rw [hyzero, mul_zero, zero_div] at hlead
    exact hC₃0 hlead
  have hvieta := nos_tangent_vieta W h hyline hy₃line hx₃line hderiv hy hy₃ hc0
  change nosLineC₃ W a * (z + z + z₃) + nosLineC₂ W a b = 0 at hvieta
  have hsum := nos_vieta_sum_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs habound hbbound hvieta
  have h₃ := WeierstrassCurve.Affine.equation_negAdd h h (fun hxy ↦ hyneg hxy.2)
  have hw₃line : -1 / y₃ = a * z₃ + b := nos_transformed_line hy₃ hc0 hy₃line
  exact nos_finish_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₃ hy₃ rfl hw₃line hs0 hs
    hzval hzval.le habound hbbound hsum

private def nosNear {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) : WeierstrassCurve.Affine.Point W → Prop
  | .zero => True
  | .some x _ _ => x ∉ A

private def nosZ {K : Type*} [Field K] (W : WeierstrassCurve K) :
    WeierstrassCurve.Affine.Point W → K
  | .zero => 0
  | .some x y _ => -x / y

private lemma nos_neg_coordinate {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (h : WeierstrassCurve.Affine.Equation W x y) :
    A.valuation (-x / WeierstrassCurve.Affine.negY W x y + -x / y) <
      A.valuation (-x / y) := by
  obtain ⟨hy, hznonunit, hw⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx h
  have hzlt : A.valuation (-x / y) < 1 := A.mem_nonunits_iff.mpr hznonunit
  have hx0 : x ≠ 0 := fun hzero ↦ hx (hzero ▸ A.zero_mem)
  have hz0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy
  have hneg : WeierstrassCurve.Affine.negY W x y ≠ 0 := by
    intro hzero
    have hyneg : WeierstrassCurve.Affine.negY W x y ∈ A := hzero ▸ A.zero_mem
    exact hx (nos_x_mem_of_y_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hyneg
      ((WeierstrassCurve.Affine.equation_neg x y).mpr h))
  have hform := nos_neg_z_formula W hy hneg
  obtain ⟨_, herr, _⟩ := nos_neg_parameter W A ha₁ ha₃ hzlt hz0 hw
  rw [hform]
  exact herr

private lemma nos_add_parameter {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {P Q : WeierstrassCurve.Affine.Point W} {s : A.ValueGroup}
    (hP : nosNear W A P) (hQ : nosNear W A Q) (hs0 : 0 < s)
    (hzP : A.valuation (nosZ W P) = s) (hzQ : A.valuation (nosZ W Q) ≤ s) :
    nosNear W A (P + Q) ∧
      A.valuation (nosZ W (P + Q) - nosZ W P - nosZ W Q) < s := by
  let v := A.valuation
  cases P with
  | zero =>
      exfalso
      have hz : (0 : A.ValueGroup) = s := by simpa only [nosZ, Valuation.map_zero] using hzP
      exact (ne_of_gt hs0) hz.symm
  | some x₁ y₁ hp₁ =>
    change x₁ ∉ A at hP
    change v (-x₁ / y₁) = s at hzP
    cases Q with
    | zero =>
        constructor
        · exact hP
        · change v ((-x₁ / y₁) - (-x₁ / y₁) - 0) < s
          simpa only [sub_self, zero_sub, Valuation.map_zero] using hs0
    | some x₂ y₂ hp₂ =>
      change x₂ ∉ A at hQ
      change v (-x₂ / y₂) ≤ s at hzQ
      have h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁ := hp₁.1
      have h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂ := hp₂.1
      by_cases hver : x₁ = x₂ ∧ y₁ = WeierstrassCurve.Affine.negY W x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hver.1 hver.2]
        constructor
        · trivial
        · have herr := nos_neg_coordinate W A ha₁ ha₂ ha₃ ha₄ ha₆ hQ h₂
          have herrs := herr.trans_le hzQ
          change v (0 - (-x₁ / y₁) - (-x₂ / y₂)) < s
          rw [hver.1, hver.2]
          rw [show 0 - (-x₂ / WeierstrassCurve.Affine.negY W x₂ y₂) - (-x₂ / y₂) =
            -((-x₂ / WeierstrassCurve.Affine.negY W x₂ y₂) + -x₂ / y₂) by ring,
            v.map_neg]
          exact herrs
      · by_cases hx : x₁ = x₂
        · have hyne : y₁ ≠ WeierstrassCurve.Affine.negY W x₂ y₂ := fun hy ↦ hver ⟨hx, hy⟩
          have hyeq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hyne
          subst x₂
          subst y₂
          have hadd := nos_tangent_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₁ hP hyne hs0 hzP
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
          simpa only [nosNear, nosZ, WeierstrassCurve.Affine.addY] using hadd
        · have hadd := nos_secant_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₁ h₂ hP hQ hx hs0 hzP hzQ
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
          simpa only [nosNear, nosZ, WeierstrassCurve.Affine.addY] using hadd

private lemma nos_nsmul_parameter {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {P : WeierstrassCurve.Affine.Point W} {s : A.ValueGroup}
    (hP : nosNear W A P) (hs0 : 0 < s) (hzP : A.valuation (nosZ W P) = s) :
    ∀ m : ℕ, nosNear W A (m • P) ∧
      A.valuation (nosZ W (m • P) - (m : K) * nosZ W P) < s ∧
      A.valuation (nosZ W (m • P)) ≤ s := by
  let v := A.valuation
  intro m
  induction m with
  | zero =>
      constructor
      · trivial
      constructor
      · simpa only [zero_nsmul, nosZ, Nat.cast_zero, zero_mul, sub_zero,
          Valuation.map_zero] using hs0
      · simpa only [zero_nsmul, nosZ, Valuation.map_zero] using hs0.le
  | succ m ih =>
      obtain ⟨hnear, herr, hzle⟩ := ih
      obtain ⟨haddnear, hadderr⟩ :=
        nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hnear hs0 hzP hzle
      have htotal : v (nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P) < s := by
        rw [show nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P =
          (nosZ W (P + m • P) - nosZ W P - nosZ W (m • P)) +
            (nosZ W (m • P) - (m : K) * nosZ W P) by
          rw [Nat.cast_add, Nat.cast_one]
          ring]
        exact v.map_add_lt hadderr herr
      have hnat : v ((m + 1 : ℕ) : K) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr (natCast_mem A (m + 1))
      have hcoeff : v (((m + 1 : ℕ) : K) * nosZ W P) ≤ s := by
        simp only [v, Valuation.map_mul]
        rw [hzP]
        exact mul_le_of_le_one_left zero_le' hnat
      have hnextle : v (nosZ W (P + m • P)) ≤ s := by
        rw [show nosZ W (P + m • P) =
          (nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P) +
            ((m + 1 : ℕ) : K) * nosZ W P by ring]
        exact (v.map_add _ _).trans (max_le htotal.le hcoeff)
      rw [succ_nsmul, add_comm]
      exact ⟨haddnear, htotal, hnextle⟩

private lemma nos_no_torsion {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (n : ℕ)
    (hn : ∃ u : A, (u : K) = (n : K) ∧ IsUnit u)
    {P : WeierstrassCurve.Affine.Point W} (hP : nosNear W A P)
    (htors : n • P = 0) : P = 0 := by
  let v := A.valuation
  obtain ⟨u, hu, huunit⟩ := hn
  have hnval : v (n : K) = 1 := by
    rw [← hu]
    exact (A.valuation_eq_one_iff u).mp huunit
  cases P with
  | zero => rfl
  | some x y hp =>
      have hPnear : nosNear W A (.some x y hp) := hP
      change x ∉ A at hP
      have h := hp.1
      obtain ⟨hy, _, _⟩ :=
        nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hP h
      let z : K := -x / y
      let s : A.ValueGroup := v z
      have hz0 : z ≠ 0 := by
        apply div_ne_zero
        · exact neg_ne_zero.mpr fun hx ↦ hP (hx ▸ A.zero_mem)
        · exact hy
      have hs0 : 0 < s := by
        change 0 < v z
        exact (v.ne_zero_iff.mpr hz0).bot_lt
      have hzP : v (nosZ W (.some x y hp)) = s := rfl
      obtain ⟨_, herr, _⟩ :=
        nos_nsmul_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hPnear hs0 hzP n
      rw [htors] at herr
      change v (0 - (n : K) * z) < s at herr
      rw [zero_sub, v.map_neg, v.map_mul, hnval, one_mul] at herr
      exact (lt_irrefl s herr).elim

private def nosIntegralCurve {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) : WeierstrassCurve A :=
  ⟨⟨W.a₁, ha₁⟩, ⟨W.a₂, ha₂⟩, ⟨W.a₃, ha₃⟩, ⟨W.a₄, ha₄⟩, ⟨W.a₆, ha₆⟩⟩

private lemma nos_integral_curve_map {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) :
    (nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆).map A.subtype = W := by
  ext <;> rfl

private lemma nos_partial_unit {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d) {x y : K}
    (hx : x ∈ A) (hy : y ∈ A) (h : WeierstrassCurve.Affine.Equation W x y) :
    (∃ t : A, (t : K) = W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ∧ IsUnit t) ∨
      ∃ t : A, (t : K) = 2 * y + W.a₁ * x + W.a₃ ∧ IsUnit t := by
  let WA := nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆
  let xA : A := ⟨x, hx⟩
  let yA : A := ⟨y, hy⟩
  let fX : A := WA.a₁ * yA - (3 * xA ^ 2 + 2 * WA.a₂ * xA + WA.a₄)
  let fY : A := 2 * yA + WA.a₁ * xA + WA.a₃
  have hmap : WA.map A.subtype = W :=
    nos_integral_curve_map W A ha₁ ha₂ ha₃ ha₄ ha₆
  have heqA : WeierstrassCurve.Affine.Equation WA xA yA := by
    rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
    apply Subtype.ext
    exact h
  have hΔcoe : ((WA.Δ : A) : K) = W.Δ := by
    calc
      ((WA.Δ : A) : K) = (WA.map A.subtype).Δ := (WA.map_Δ A.subtype).symm
      _ = W.Δ := congrArg WeierstrassCurve.Δ hmap
  obtain ⟨d, hd, hdunit⟩ := hΔ
  have hdWA : d = WA.Δ := Subtype.ext (hd.trans hΔcoe.symm)
  have hWAunit : IsUnit WA.Δ := by
    rw [← hdWA]
    exact hdunit
  let Wred := WA.map (IsLocalRing.residue A)
  have hredΔ : Wred.Δ ≠ 0 := by
    change (WA.map (IsLocalRing.residue A)).Δ ≠ 0
    rw [WA.map_Δ]
    exact (hWAunit.map (IsLocalRing.residue A)).ne_zero
  have heqred : WeierstrassCurve.Affine.Equation Wred
      (IsLocalRing.residue A xA) (IsLocalRing.residue A yA) :=
    heqA.map (IsLocalRing.residue A)
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (W := Wred) hredΔ).mp heqred
  rcases ((WeierstrassCurve.Affine.nonsingular_iff' (W := Wred) _ _).mp hns).2 with hX | hY
  · left
    refine ⟨fX, ?_, (IsLocalRing.residue_ne_zero_iff_isUnit fX).mp ?_⟩
    · rfl
    · simpa only [fX, Wred, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₄, map_sub, map_add, map_mul, map_pow, map_ofNat] using hX
  · right
    refine ⟨fY, ?_, (IsLocalRing.residue_ne_zero_iff_isUnit fY).mp ?_⟩
    · rfl
    · simpa only [fY, Wred, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        map_add, map_mul, map_ofNat] using hY

private lemma nos_secant_alternative {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂) :
    (y₂ - y₁) * (-(y₂ + y₁ + W.a₁ * x₂ + W.a₃)) =
      (x₂ - x₁) * (W.a₁ * y₁ -
        (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄)) := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x₁ y₁] at h₁
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x₂ y₂] at h₂
  linear_combination h₁ - h₂

private lemma nos_addX_nonintegral {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x₁ x₂ l : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hl : 1 < A.valuation l) : WeierstrassCurve.Affine.addX W x₁ x₂ l ∉ A := by
  let v := A.valuation
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have ha₂v : v W.a₂ ≤ 1 := (A.valuation_le_one_iff W.a₂).mpr ha₂
  have hx₁v : v x₁ ≤ 1 := (A.valuation_le_one_iff x₁).mpr hx₁
  have hx₂v : v x₂ ≤ 1 := (A.valuation_le_one_iff x₂).mpr hx₂
  have hl0 : 0 < v l := zero_lt_one.trans hl
  have hll : v l < (v l) ^ 2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right hl0 hl
  have ha₁l : v (W.a₁ * l) < (v l) ^ 2 := by
    rw [v.map_mul]
    exact (mul_le_mul_of_nonneg_right ha₁v zero_le').trans_lt (by simpa using hll)
  have hone : (1 : A.ValueGroup) < (v l) ^ 2 := by
    exact hl.trans hll
  have hrest : v (W.a₁ * l - W.a₂ - x₁ - x₂) < (v l) ^ 2 :=
    v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ha₁l (ha₂v.trans_lt hone))
      (hx₁v.trans_lt hone)) (hx₂v.trans_lt hone)
  have hval : v (WeierstrassCurve.Affine.addX W x₁ x₂ l) = (v l) ^ 2 := by
    change v (l ^ 2 + W.a₁ * l - W.a₂ - x₁ - x₂) = (v l) ^ 2
    rw [show l ^ 2 + W.a₁ * l - W.a₂ - x₁ - x₂ =
      l ^ 2 + (W.a₁ * l - W.a₂ - x₁ - x₂) by ring]
    rw [v.map_add_eq_of_lt_left]
    · rw [v.map_pow]
    · rwa [v.map_pow]
  rw [← A.valuation_le_one_iff]
  rw [hval]
  exact (not_le_of_gt hone)

private lemma nos_secant_slope {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x₁ y₁ x₂ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂)
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hx : x₁ ≠ x₂) (hxc : A.valuation (x₂ - x₁) < 1)
    (hyc : A.valuation (y₂ - y₁) < 1) :
    1 < A.valuation
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) := by
  let v := A.valuation
  let N := -(y₂ + y₁ + W.a₁ * x₂ + W.a₃)
  let M := W.a₁ * y₁ -
    (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄)
  let fX := W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)
  let fY := 2 * y₁ + W.a₁ * x₁ + W.a₃
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have hdx0 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hslope : WeierstrassCurve.Affine.slope W x₁ x₂ y₁
      (WeierstrassCurve.Affine.negY W x₂ y₂) = N / (x₂ - x₁) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [N, WeierstrassCurve.Affine.negY]
    field_simp [hdx0, sub_ne_zero.mpr hx]
    ring
  rcases nos_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hx₁ hy₁ h₁ with hXu | hYu
  · obtain ⟨t, ht, htunit⟩ := hXu
    have hfX : v fX = 1 := by
      change v (W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    have hfactor : x₂ + 2 * x₁ + W.a₂ ∈ A :=
      A.toSubring.add_mem
        (A.toSubring.add_mem hx₂ (A.toSubring.mul_mem (natCast_mem A 2) hx₁)) ha₂
    have hfactorv : v (x₂ + 2 * x₁ + W.a₂) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr hfactor
    have hMerr : v (M - fX) < 1 := by
      rw [show M - fX = -(x₂ - x₁) * (x₂ + 2 * x₁ + W.a₂) by
        simp only [M, fX]
        ring,
        v.map_mul, v.map_neg]
      exact mul_lt_one_of_lt_of_le hxc hfactorv
    have hM : v M = 1 := by
      calc
        v M = v fX := v.map_eq_of_sub_lt (by rwa [hfX])
        _ = 1 := hfX
    have hM0 : M ≠ 0 := by
      apply v.ne_zero_iff.mp
      rw [hM]
      exact one_ne_zero
    have halt := nos_secant_alternative W h₁ h₂
    change (y₂ - y₁) * N = (x₂ - x₁) * M at halt
    have hdy0 : y₂ - y₁ ≠ 0 := by
      intro hdy
      rw [hdy, zero_mul] at halt
      exact (mul_ne_zero hdx0 hM0) halt.symm
    have hratio : N / (x₂ - x₁) = M / (y₂ - y₁) := by
      apply (div_eq_div_iff hdx0 hdy0).mpr
      rw [mul_comm N, halt, mul_comm]
    rw [hslope, hratio, v.map_div, hM]
    exact (one_lt_div₀ (v.pos_iff.mpr hdy0)).mpr hyc
  · obtain ⟨t, ht, htunit⟩ := hYu
    have hfY : v fY = 1 := by
      change v (2 * y₁ + W.a₁ * x₁ + W.a₃) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    have ha₁dx : v (W.a₁ * (x₂ - x₁)) < 1 := by
      rw [v.map_mul]
      exact mul_lt_of_le_one_of_lt ha₁v hxc
    have hNerr : v (N - (-fY)) < 1 := by
      rw [show N - (-fY) = -(y₂ - y₁) - W.a₁ * (x₂ - x₁) by
        simp only [N, fY]
        ring]
      exact v.map_sub_lt ((v.map_neg _).trans_lt hyc) ha₁dx
    have hN : v N = 1 := by
      calc
        v N = v (-fY) := v.map_eq_of_sub_lt (by
          rw [v.map_neg, hfY]
          exact hNerr)
        _ = 1 := by rw [v.map_neg, hfY]
    rw [hslope, v.map_div, hN]
    exact (one_lt_div₀ (v.pos_iff.mpr hdx0)).mpr hxc

private lemma nos_tangent_slope {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x y₁ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x y₂)
    (hx : x ∈ A) (hy₁ : y₁ ∈ A) (hyne : y₁ ≠ y₂)
    (hyc : A.valuation (y₂ - y₁) < 1) :
    1 < A.valuation (WeierstrassCurve.Affine.slope W x x y₁ y₁) := by
  let v := A.valuation
  let fX := W.a₁ * y₁ - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  let fY := 2 * y₁ + W.a₁ * x + W.a₃
  have hrel : y₁ = WeierstrassCurve.Affine.negY W x y₂ := by
    by_contra hrel
    exact hyne (WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hrel)
  have hrel' : WeierstrassCurve.Affine.negY W x y₁ = y₂ := by
    rw [hrel, WeierstrassCurve.Affine.negY_negY]
  have hyself : y₁ ≠ WeierstrassCurve.Affine.negY W x y₁ := by
    rwa [hrel']
  have hdeneq : fY = y₁ - WeierstrassCurve.Affine.negY W x y₁ := by
    simp only [fY, WeierstrassCurve.Affine.negY]
    ring
  have hden : v fY < 1 := by
    rw [hdeneq, hrel', v.map_sub_swap]
    exact hyc
  have hden0 : fY ≠ 0 := by
    rw [hdeneq, hrel']
    exact sub_ne_zero.mpr hyne
  rcases nos_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hx hy₁ h₁ with hXu | hYu
  · obtain ⟨t, ht, htunit⟩ := hXu
    have hfX : v fX = 1 := by
      change v (W.a₁ * y₁ - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hyself,
      WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY]
    change 1 < v (-fX / fY)
    rw [v.map_div, v.map_neg, hfX]
    exact (one_lt_div₀ (v.pos_iff.mpr hden0)).mpr hden
  · obtain ⟨t, ht, htunit⟩ := hYu
    have hfY : v fY = 1 := by
      change v (2 * y₁ + W.a₁ * x + W.a₃) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    rw [hfY] at hden
    exact (lt_irrefl 1 hden).elim

private lemma nos_congruent_sub_near {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x₁ y₁ x₂ y₂ : K} {hp₁ : WeierstrassCurve.Affine.Nonsingular W x₁ y₁}
    {hp₂ : WeierstrassCurve.Affine.Nonsingular W x₂ y₂}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ A)
    (hxc : A.valuation (x₂ - x₁) < 1) (hyc : A.valuation (y₂ - y₁) < 1) :
    nosNear W A
      (WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ -
        WeierstrassCurve.Affine.Point.some x₂ y₂ hp₂) := by
  by_cases hsame : x₁ = x₂ ∧ y₁ = y₂
  · obtain ⟨rfl, rfl⟩ := hsame
    simp only [sub_self]
    trivial
  by_cases hx : x₁ = x₂
  · subst x₂
    have hyne : y₁ ≠ y₂ := fun hy ↦ hsame ⟨rfl, hy⟩
    have hrel : y₁ = WeierstrassCurve.Affine.negY W x₁ y₂ := by
      by_contra hrel
      exact hyne (WeierstrassCurve.Affine.Y_eq_of_Y_ne hp₁.1 hp₂.1 rfl hrel)
    have hrel' : WeierstrassCurve.Affine.negY W x₁ y₁ = y₂ := by
      rw [hrel, WeierstrassCurve.Affine.negY_negY]
    have hyself : y₁ ≠ WeierstrassCurve.Affine.negY W x₁ y₁ := by
      rwa [hrel']
    have hneg : -WeierstrassCurve.Affine.Point.some x₁ y₂ hp₂ =
        WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
      exact hrel.symm
    rw [sub_eq_add_neg, hneg,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyself]
    change WeierstrassCurve.Affine.addX W x₁ x₁
      (WeierstrassCurve.Affine.slope W x₁ x₁ y₁ y₁) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₁
    exact nos_tangent_slope W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hp₁.1 hp₂.1
      hx₁ hy₁ hyne hyc
  · rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    change WeierstrassCurve.Affine.addX W x₁ x₂
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₂
    exact nos_secant_slope W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hp₁.1 hp₂.1
      hx₁ hy₁ hx₂ hx hxc hyc

private lemma nos_inertia_congruent {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : ValuationSubring K) {σ : A.decompositionSubgroup k}
    (hσ : σ ∈ A.inertiaSubgroup k) {a : K} (ha : a ∈ A) :
    (σ : K ≃ₐ[k] K) a ∈ A ∧ A.valuation ((σ : K ≃ₐ[k] K) a - a) < 1 := by
  let aA : A := ⟨a, ha⟩
  let bA : A := σ • aA
  have hb : (bA : K) = (σ : K ≃ₐ[k] K) a := rfl
  have htriv : ∀ z : IsLocalRing.ResidueField A, σ • z = z := by
    intro z
    change MulSemiringAction.toRingAut (A.decompositionSubgroup k)
      (IsLocalRing.ResidueField A) σ = 1 at hσ
    have hz := DFunLike.congr_fun hσ z
    change σ • z = (1 : RingAut (IsLocalRing.ResidueField A)) z at hz
    simpa only [RingAut.one_apply] using hz
  have hres : IsLocalRing.residue A bA = IsLocalRing.residue A aA := by
    rw [show bA = σ • aA from rfl, IsLocalRing.ResidueField.residue_smul, htriv]
  have hmax : bA - aA ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [map_sub, hres, sub_self]
  constructor
  · rw [← hb]
    exact bA.2
  · rw [← hb]
    exact A.mem_nonunits_iff.mp (A.coe_mem_nonunits_iff.mpr hmax)

/-- The easy direction of the **Néron–Ogg–Shafarevich criterion**: if `E`
over `Frac R` has good reduction at the discrete valuation ring `R`, then every
element of the inertia subgroup fixes every `n`-torsion point of `E` over the
separable closure, where `n` is nonzero in the residue field.

Note: upstream states torsion membership via `AddSubgroup.torsionBy`, which is
absent from Mathlib; here it is unfolded to the membership condition
`(n : ℤ) • P = 0`, which is definitionally the same condition.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
GTM 106, Springer, Theorem VII.7.1.

Proves `Wanted` entry `good_reduction_torsion_unramified`.

Proof: We use Silverman's elementary valuation filtration at the origin in `(z, w)` coordinates,
together with reduction to the nonsingular residue curve; see *The Arithmetic of Elliptic Curves*,
IV.1, VII.3, and VII.7.
-/
theorem good_reduction_torsion_unramified (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (k : Type*) [Field k] [Algebra R k] [IsFractionRing R k]
    (E : WeierstrassCurve k) [E.IsElliptic] [E.HasGoodReduction R]
    (n : ℕ) [NeZero (n : IsLocalRing.ResidueField R)]
    (ksep : Type*) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [DecidableEq ksep]
    (𝒪 : ValuationSubring ksep)
    (h𝒪 : (𝒪.comap (algebraMap k ksep)).toSubring = (algebraMap R k).range) :
    ∀ σ ∈ 𝒪.inertiaSubgroup k, ∀ P : (E.baseChange ksep).toAffine.Point,
      (n : ℤ) • P = 0 →
      WeierstrassCurve.Affine.Point.map (σ : ksep ≃ₐ[k] ksep).toAlgHom P = P := by
  intro σ hσ P htors
  let W : WeierstrassCurve ksep := E.baseChange ksep
  let _ : W.IsElliptic :=
    ⟨by
      simpa only [W, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_Δ] using E.isUnit_Δ.map (algebraMap k ksep)⟩
  have hcoeff : W.a₁ ∈ 𝒪 ∧ W.a₂ ∈ 𝒪 ∧ W.a₃ ∈ 𝒪 ∧ W.a₄ ∈ 𝒪 ∧
      W.a₆ ∈ 𝒪 ∧ W.Δ ∈ 𝒪 := by
    simpa only [W, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, WeierstrassCurve.map_Δ] using
      nos_coefficients_mem E 𝒪 h𝒪
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆, _⟩ := hcoeff
  have hΔ : ∃ d : 𝒪, (d : ksep) = W.Δ ∧ IsUnit d := by
    simpa only [W, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ] using nos_discriminant_unit E 𝒪 h𝒪
  have hn := nos_nat_unit n 𝒪 h𝒪
  have hnP : n • P = 0 := by
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using htors
  cases P with
  | zero => rfl
  | some x y hp =>
      by_cases hx : x ∈ 𝒪
      · have hy := nos_y_mem_of_x_mem W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ hx hp.1
        obtain ⟨hσx, hxc'⟩ := nos_inertia_congruent 𝒪 hσ hx
        obtain ⟨hσy, hyc'⟩ := nos_inertia_congruent 𝒪 hσ hy
        let f := (σ : ksep ≃ₐ[k] ksep).toAlgHom
        let Q := WeierstrassCurve.Affine.Point.map f
          (WeierstrassCurve.Affine.Point.some x y hp)
        have hxc : 𝒪.valuation (x - f x) < 1 :=
          (𝒪.valuation.map_sub_swap x (f x)).trans_lt hxc'
        have hyc : 𝒪.valuation (y - f y) < 1 :=
          (𝒪.valuation.map_sub_swap y (f y)).trans_lt hyc'
        have hnear : nosNear W 𝒪
            (Q - WeierstrassCurve.Affine.Point.some x y hp) := by
          change nosNear W 𝒪
            (WeierstrassCurve.Affine.Point.map f
              (WeierstrassCurve.Affine.Point.some x y hp) -
              WeierstrassCurve.Affine.Point.some x y hp)
          rw [WeierstrassCurve.Affine.Point.map_some]
          exact nos_congruent_sub_near W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ hΔ
            hσx hσy hx hy hxc hyc
        have hnQ : n • Q = 0 := by
          change n • WeierstrassCurve.Affine.Point.map f
            (WeierstrassCurve.Affine.Point.some x y hp) = 0
          rw [← map_nsmul, hnP, map_zero]
        have hnD : n • (Q - WeierstrassCurve.Affine.Point.some x y hp) = 0 := by
          rw [nsmul_sub, hnQ, hnP, sub_self]
        have hD := nos_no_torsion W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ n hn hnear hnD
        exact sub_eq_zero.mp hD
      · have hnear : nosNear W 𝒪 (WeierstrassCurve.Affine.Point.some x y hp) := hx
        have hP := nos_no_torsion W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ n hn hnear hnP
        rw [hP, WeierstrassCurve.Affine.Point.map_zero]

end

end NT0187NOSPort

/- Variable-change point isomorphism: Michael Stoll, 2026, Apache-2.0.
Copied inline from the verified Greenberg solution. -/
namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### Transformation of the group-law formulae under a change of variables

Throughout, the change of variables carries a point `(x, y)` of `C • W` to the point
`(u²x + r, u³y + u²sx + t)` of `W`. -/

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

/-- The image of a pair of points under the change of variables satisfies the `y₁ = -y₂`
degeneracy condition (`WeierstrassCurve.Affine.negY`) only if the original pair does. -/
lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

/-- A point `(x, y)` lies on `C • W` if and only if `(u²x + r, u³y + u²sx + t)` lies on `W`: the
change of variables scales the Weierstrass polynomial by `u⁶`. -/
lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-! ### The induced isomorphism of point groups -/

namespace Point

variable [W.IsElliptic]

/-- The underlying map `(C • W).Point → W.Point` of the change of variables, sending `0` to `0` and
`(x, y)` to `(u²x + r, u³y + u²sx + t)`. -/
def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

/-- The group homomorphism `(C • W).Point →+ W.Point` induced by the admissible change of variables
`(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

/-- The group isomorphism `(C • W).Point ≃+ W.Point` induced by the admissible change of
variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)`, with inverse coming from `C⁻¹`. -/
def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

namespace NT0187
open LeanNTBench.EllipticCurve ValuativeRel
section Transport
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K F : Type*} [Field K] [Field F] [Algebra R K] [IsFractionRing R K]
    [Algebra K F]
noncomputable local instance : DecidableEq F := Classical.decEq _
private instance minimal_isElliptic (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.minimal R).IsElliptic := by
  change (((E.exists_isMinimal R).choose • E).IsElliptic)
  infer_instance

private noncomputable def minimalGeomEquiv (E : WeierstrassCurve K) [E.IsElliptic] :
    GeometricPoints (Kbar := F)
      (E.minimal R) ≃+
    GeometricPoints (Kbar := F) E := by
  let C := (E.exists_isMinimal R).choose
  have hc : (E.minimal R).baseChange F =
      (C.baseChange F) • E.baseChange F := by
    change (C • E).baseChange F = _
    exact (WeierstrassCurve.map_variableChange E (algebraMap K F) C).symm
  exact (WeierstrassCurve.Affine.Point.equivOfEq hc).trans
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (E.baseChange F).toAffine (C.baseChange F))

private theorem minimalGeomEquiv_galois (E : WeierstrassCurve K) [E.IsElliptic]
    (σ : F ≃ₐ[K] F)
    (P : GeometricPoints (Kbar := F)
      (E.minimal R)) :
    minimalGeomEquiv R E
      (galoisPointMap (E.minimal R) σ P) =
      galoisPointMap E σ (minimalGeomEquiv R E P) := by
  cases P with
  | zero => simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
  | some x y h =>
    simp only [minimalGeomEquiv, AddEquiv.trans_apply,
      galoisPointMap, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.equivOfEq_some,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    have hfix (a : K) : σ (algebraMap K F a) =
        algebraMap K F a := σ.commutes a
    let C := (E.exists_isMinimal R).choose
    have hu : σ ((algebraMap K F (C.u : K))) = (algebraMap K F (C.u : K)) := hfix _
    have hr : σ ((algebraMap K F C.r)) = (algebraMap K F C.r) := hfix _
    have hs : σ ((algebraMap K F C.s)) = (algebraMap K F C.s) := hfix _
    have ht : σ ((algebraMap K F C.t)) = (algebraMap K F C.t) := hfix _
    have hu' : σ (((C.baseChange F).u : F)) =
        ((C.baseChange F).u : F) := by
      simpa only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.map_u, Units.coe_map] using hu
    have hr' : σ ((C.baseChange F).r) =
        (C.baseChange F).r := by
      simpa only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.map_r] using hr
    have hs' : σ ((C.baseChange F).s) =
        (C.baseChange F).s := by
      simpa only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.map_s] using hs
    have ht' : σ ((C.baseChange F).t) =
        (C.baseChange F).t := by
      simpa only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.map_t] using ht
    dsimp only [C] at hu' hr' hs' ht'
    apply WeierstrassCurve.Affine.Point.some_eq_some
    · simp only [map_add, map_mul, map_pow]
      change (((C.baseChange F).u : F) ^ 2 * σ x +
        (C.baseChange F).r) =
        (σ (((C.baseChange F).u : F))) ^ 2 * σ x +
          σ ((C.baseChange F).r)
      rw [hu', hr']
    · simp only [map_add, map_mul, map_pow]
      change (((C.baseChange F).u : F) ^ 3 * σ y +
        ((C.baseChange F).u : F) ^ 2 *
          (C.baseChange F).s * σ x +
          (C.baseChange F).t) =
        (σ (((C.baseChange F).u : F))) ^ 3 * σ y +
          (σ (((C.baseChange F).u : F))) ^ 2 *
            σ ((C.baseChange F).s) * σ x +
            σ ((C.baseChange F).t)
      rw [hu', hs', ht']


end Transport

section Easy
variable {K Kbar : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (O : ValuationSubring Kbar)
    (hO : (O.comap (algebraMap K Kbar)).toSubring = (algebraMap 𝒪[K] K).range)

lemma residue_natCast_ne_zero (m : ℕ) (hm : 1 ≤ m)
    (hc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) :
    (m : 𝓀[K]) ≠ 0 := by
  intro hz
  have hd : ringChar 𝓀[K] ∣ m := (ringChar.spec 𝓀[K] m).mp hz
  rcases hc with hc | hc
  · rw [hc, zero_dvd_iff] at hd
    omega
  · have : ringChar 𝓀[K] = 1 := Nat.eq_one_of_dvd_coprimes hc hd (dvd_refl _)
    exact CharP.ringChar_ne_one this

include hO in
/-- Good reduction of the canonical minimal equation fixes every admissible
geometric torsion point for the repaired NT0187 statement. -/
theorem good_implies_torsion
    (hg : WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K])) :
    ∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      IsInertiaTrivialOnTorsion (Kbar := Kbar) W O m := by
  classical
  letI : IsAlgClosure K Kbar := ⟨inferInstance, inferInstance⟩
  letI : IsSepClosure K Kbar := inferInstance
  letI : (W.minimal 𝒪[K]).IsElliptic := minimal_isElliptic 𝒪[K] W
  letI : WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]) := hg
  intro m hm hc σ hσ P hP
  letI : NeZero (m : 𝓀[K]) := ⟨residue_natCast_ne_zero m hm hc⟩
  let e := minimalGeomEquiv (F := Kbar) 𝒪[K] W
  change m • P = 0 at hP
  have hQnat : m • e.symm P = 0 := by
    apply e.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    exact hP
  have hQ : (m : ℤ) • e.symm P = 0 := by simpa using hQnat
  have heq := NT0187NOSPort.good_reduction_torsion_unramified
    𝒪[K] K (W.minimal 𝒪[K]) m Kbar O hO σ hσ (e.symm P) hQ
  have heqnat : galoisPointMap (W.minimal 𝒪[K]) σ (e.symm P) = e.symm P := heq
  have hh := minimalGeomEquiv_galois 𝒪[K] W (σ : Kbar ≃ₐ[K] Kbar) (e.symm P)
  change e (galoisPointMap (W.minimal 𝒪[K]) σ (e.symm P)) =
    galoisPointMap W σ (e (e.symm P)) at hh
  rw [heqnat] at hh
  simpa only [AddEquiv.apply_symm_apply] using hh.symm
end Easy
end NT0187

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace NT0187
open LeanNTBench.EllipticCurve

/-- A divisible point group admits compatible division sequences through any
point of a finite prime-power torsion group. -/
theorem compatible_sequence_through {A : Type*} [AddCommGroup A]
    (l : ℕ) (hs : Function.Surjective (fun P : A => l • P))
    (n : ℕ) (P : A) (hP : (l ^ n) • P = 0) :
    ∃ T : ℕ → A, (∀ k, (l ^ k) • T k = 0) ∧
      (∀ k, l • T (k + 1) = T k) ∧ T n = P := by
  classical
  let d : A → A := fun Q => (hs Q).choose
  have hd (Q : A) : l • d Q = Q := (hs Q).choose_spec
  let Q : ℕ → A := fun k => d^[k] P
  have hstep (k : ℕ) : l • Q (k + 1) = Q k := by
    change l • (d^[k + 1] P) = d^[k] P
    rw [Function.iterate_succ_apply']
    exact hd _
  have hmul (k : ℕ) : (l ^ k) • Q k = P := by
    induction k with
    | zero => simp [Q]
    | succ k hk =>
      rw [pow_succ, mul_smul, hstep, hk]
  refine ⟨fun k => (l ^ n) • Q k, ?_, ?_, hmul n⟩
  · intro k
    rw [smul_comm, hmul, hP]
  · intro k
    rw [smul_comm, hstep]

section Galois
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (W : WeierstrassCurve K) [W.IsElliptic] (O : ValuationSubring F)

noncomputable local instance : DecidableEq F := Classical.decEq _

lemma torsion_implies_tate (l : ℕ)
    (h : ∀ n, IsInertiaTrivialOnTorsion (Kbar := F) W O (l ^ n)) :
    IsInertiaTrivialOnTate (Kbar := F) W O l := by
  intro σ hσ T
  apply Subtype.ext
  funext n
  exact h n σ hσ (T.1 n) (T.2.1 n)

lemma tate_implies_torsion (l : ℕ)
    (hs : Function.Surjective (fun P : GeometricPoints (Kbar := F) W => l • P))
    (h : IsInertiaTrivialOnTate (Kbar := F) W O l) :
    ∀ n, IsInertiaTrivialOnTorsion (Kbar := F) W O (l ^ n) := by
  intro n σ hσ P hP
  obtain ⟨T, hT, hcompat, hTP⟩ := compatible_sequence_through l hs n P hP
  have hh := congrArg (fun T : TateModule (Kbar := F) W l => T.1 n)
    (h σ hσ ⟨T, hT, hcompat⟩)
  change galoisPointMap W σ (T n) = T n at hh
  simpa only [hTP] using hh

end Galois

section Arithmetic
variable (p : ℕ)
lemma exists_admissible_prime (N : ℕ) :
    ∃ l, N ≤ l ∧ l.Prime ∧ p ≠ l ∧ (p = 0 ∨ Nat.Coprime l p) := by
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (max N (p + 1))
  have hN : N ≤ l := (le_max_left _ _).trans hl
  have hpl : p < l := (Nat.lt_succ_self p).trans_le ((le_max_right _ _).trans hl)
  refine ⟨l, hN, hp, hpl.ne, ?_⟩
  by_cases hzero : p = 0
  · exact Or.inl hzero
  · right
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hzero) hpl)
end Arithmetic

section Conditions
open ValuativeRel
variable {K F : Type*} [Field K] [ValuativeRel K]
    [Field F] [Algebra K F] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (W : WeierstrassCurve K) [W.IsElliptic] (O : ValuationSubring F)

noncomputable local instance : DecidableEq F := Classical.decEq _

/-- Current condition (2) implies condition (4). -/
theorem all_torsion_implies_all_tate
    (h : ∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      IsInertiaTrivialOnTorsion (Kbar := F) W O m) :
    ∀ l : ℕ, l.Prime → ringChar 𝓀[K] ≠ l →
      IsInertiaTrivialOnTate (Kbar := F) W O l := by
  intro l hl hpl
  apply torsion_implies_tate W O l
  intro n
  apply h (l ^ n) (Nat.one_le_pow _ _ hl.one_le)
  by_cases hp : ringChar 𝓀[K] = 0
  · exact Or.inl hp
  · right
    have hc : Nat.Coprime l (ringChar 𝓀[K]) := hl.coprime_iff_not_dvd.mpr (by
      intro hd
      have hprime := (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right hp
      exact hpl ((Nat.prime_dvd_prime_iff_eq hl hprime).mp hd).symm)
    exact hc.pow_left n

/-- Current condition (4) implies condition (3). -/
theorem all_tate_implies_exists_tate
    (h : ∀ l : ℕ, l.Prime → ringChar 𝓀[K] ≠ l →
      IsInertiaTrivialOnTate (Kbar := F) W O l) :
    ∃ l : ℕ, l.Prime ∧ ringChar 𝓀[K] ≠ l ∧
      IsInertiaTrivialOnTate (Kbar := F) W O l := by
  obtain ⟨l, _, hl, hpl, _⟩ := exists_admissible_prime (ringChar 𝓀[K]) 0
  exact ⟨l, hl, hpl, h l hl hpl⟩

/-- Current condition (2) implies condition (5). -/
theorem all_torsion_implies_unbounded_torsion
    (h : ∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      IsInertiaTrivialOnTorsion (Kbar := F) W O m) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar := F) W O m := by
  intro N
  obtain ⟨l, hN, hl, _, hc⟩ := exists_admissible_prime (ringChar 𝓀[K]) N
  exact ⟨l, hN, hl.one_le, hc, h l hl.one_le hc⟩

/-- The Tate-to-unbounded direction needs only divisibility of geometric points. -/
theorem exists_tate_implies_unbounded_torsion_of_surjective
    (hs : ∀ l : ℕ, l.Prime → Function.Surjective
      (fun P : GeometricPoints (Kbar := F) W => l • P))
    (h : ∃ l : ℕ, l.Prime ∧ ringChar 𝓀[K] ≠ l ∧
      IsInertiaTrivialOnTate (Kbar := F) W O l) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar := F) W O m := by
  obtain ⟨l, hl, hpl, ht⟩ := h
  intro N
  refine ⟨l ^ N, ?_, Nat.one_le_pow _ _ hl.one_le, ?_,
    tate_implies_torsion W O l (hs l hl) ht N⟩
  · exact (Nat.lt_pow_self hl.one_lt).le
  · by_cases hp : ringChar 𝓀[K] = 0
    · exact Or.inl hp
    · right
      have hc : Nat.Coprime l (ringChar 𝓀[K]) := hl.coprime_iff_not_dvd.mpr (by
        intro hd
        have hprime := (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right hp
        exact hpl ((Nat.prime_dvd_prime_iff_eq hl hprime).mp hd).symm)
      exact hc.pow_left N
end Conditions
end NT0187

set_option autoImplicit true
set_option linter.unusedSectionVars false
namespace NT0187
open LeanNTBench.EllipticCurve ValuativeRel

section Geometry
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [Field F] [Algebra K F] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (O : ValuationSubring F)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- The actual subgroup of geometric m-torsion fixed by every inertia element,
represented as a subtype of geometric m-torsion. -/
def InertiaFixedTorsion (m : ℕ) :=
  {P : torsionBy (Kbar := F) W m //
    ∀ σ ∈ O.inertiaSubgroup K, galoisPointMap W σ P.1 = P.1}

/-- The geometric estimate still needed for the converse: bad reduction gives
a linear bound on inertia-fixed prime-to-characteristic torsion. The proof is supplied below by
NT0187CuspFixedBound.bad_reduction_bound. -/
def BadReductionBound : Prop :=
  ¬ WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]) →
  ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
    (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
    Nat.card (InertiaFixedTorsion W O m) ≤ C * m

lemma admissible_cast_ne_zero (m : ℕ) (hm : 1 ≤ m)
    (hc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) :
    (m : F) ≠ 0 := by
  intro hz
  have hK : (m : K) = 0 := (algebraMap K F).injective (by simpa using hz)
  have hR : (m : 𝒪[K]) = 0 := Subtype.ext hK
  have hres : (m : 𝓀[K]) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (IsLocalRing.residue 𝒪[K]) hR
  exact residue_natCast_ne_zero m hm hc hres

lemma torsion_card (m : ℕ) (hm : 1 ≤ m)
    (hc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) :
    Nat.card (torsionBy (Kbar := F) W m) = m ^ 2 := by
  letI : NeZero (m : F) := ⟨admissible_cast_ne_zero (K := K) (F := F) m hm hc⟩
  exact NT0187Division.card_torsionBy (W.baseChange F) m

lemma fixed_torsion_card_of_trivial (m : ℕ)
    (h : IsInertiaTrivialOnTorsion (Kbar := F) W O m) :
    Nat.card (InertiaFixedTorsion W O m) = Nat.card (torsionBy (Kbar := F) W m) := by
  let e : InertiaFixedTorsion W O m ≃ torsionBy (Kbar := F) W m :=
    { toFun := Subtype.val
      invFun := fun P => ⟨P, fun σ hσ => h σ hσ P.1 P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Condition (3) implies (5), now with multiplication-surjectivity discharged. -/
theorem exists_tate_implies_unbounded_torsion
    (h : ∃ l : ℕ, l.Prime ∧ ringChar 𝓀[K] ≠ l ∧
      IsInertiaTrivialOnTate (Kbar := F) W O l) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar := F) W O m := by
  apply exists_tate_implies_unbounded_torsion_of_surjective W O
    (fun l hl => NT0187Division.nsmul_surjective (W.baseChange F) l hl.pos) h

/-- The precise geometric estimate above suffices for the only outstanding
arrow in the five-condition cycle. -/
theorem unbounded_torsion_implies_good_of_bound
    (hb : BadReductionBound W O)
    (h : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar := F) W O m) :
    WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]) := by
  by_contra hbad
  obtain ⟨C, hC⟩ := hb hbad
  obtain ⟨m, hmC, hm, hc, ht⟩ := h (C + 1)
  have hbound := hC m hm hc
  rw [fixed_torsion_card_of_trivial W O m ht, torsion_card W m hm hc] at hbound
  have hlt : C * m < m * m :=
    Nat.mul_lt_mul_of_pos_right (by omega : C < m) (by omega : 0 < m)
  exact (not_lt_of_ge (show m * m ≤ C * m by simpa only [pow_two] using hbound)) hlt
end Geometry
end NT0187

namespace GTM106Arith_Ch7_P201.GTM106.NumberTheoryBenchmark.Ch7
open ValuativeRel LeanNTBench.EllipticCurve
/-- Conditional assembly for the repaired authority. This reusable helper takes
the bad-reduction bound explicitly. The bound and exact benchmark theorem
are established at the end of this file. -/
theorem thm_7_1_of_bad_reduction_bound
    (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (O : ValuationSubring Kbar)
    (hO : (O.comap (algebraMap K Kbar)).toSubring =
      (algebraMap 𝒪[K] K).range)
    (hbound : NT0187.BadReductionBound W O) :
    List.TFAE
      [ WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]),
        (∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W O m),
        (∃ l : ℕ, l.Prime ∧ ringChar 𝓀[K] ≠ l ∧
          IsInertiaTrivialOnTate (Kbar := Kbar) W O l),
        (∀ l : ℕ, l.Prime → ringChar 𝓀[K] ≠ l →
          IsInertiaTrivialOnTate (Kbar := Kbar) W O l),
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W O m) ] := by
  tfae_have 1 → 2 := NT0187.good_implies_torsion W O hO
  tfae_have 2 → 4 := NT0187.all_torsion_implies_all_tate W O
  tfae_have 4 → 3 := NT0187.all_tate_implies_exists_tate W O
  tfae_have 3 → 5 := NT0187.exists_tate_implies_unbounded_torsion W O
  tfae_have 5 → 1 := NT0187.unbounded_torsion_implies_good_of_bound W O hbound
  tfae_finish
end GTM106Arith_Ch7_P201.GTM106.NumberTheoryBenchmark.Ch7


namespace NT0187Counting
set_option linter.unusedSectionVars false
variable {G : Type*} [AddCommGroup G]

def Killed (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x | m • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change m • x = 0 at hx
    change m • y = 0 at hy
    change m • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change m • x = 0 at hx
    change m • -x = 0
    rw [smul_neg, hx, neg_zero]

/-- Restrict the component map to m-torsion. -/
def componentOnKilled (H : AddSubgroup G) (m : ℕ) : Killed G m →+ G ⧸ H :=
  (QuotientAddGroup.mk' H).comp (Killed G m).subtype

/-- The kernel on torsion consists precisely of the torsion in the identity subgroup. -/
def kernelEquiv (H : AddSubgroup G) (m : ℕ) :
    (componentOnKilled H m).ker ≃ Killed H m where
  toFun x := ⟨⟨x.1.1, by
    have hx := x.2
    change QuotientAddGroup.mk' H x.1.1 = 0 at hx
    exact (QuotientAddGroup.eq_zero_iff _).mp hx⟩, by
      apply Subtype.ext
      exact x.1.2⟩
  invFun x := ⟨⟨x.1.1, by
    have hx := congrArg (fun y : H => (y : G)) x.2
    exact hx⟩, by
      change QuotientAddGroup.mk' H x.1.1 = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite component quotient multiplies the torsion bound of the identity subgroup. -/
theorem card_killed_le_component_mul (H : AddSubgroup G) [Finite (G ⧸ H)]
    (m : ℕ) (B : ℕ) (hB : Nat.card (Killed H m) ≤ B) :
    Nat.card (Killed G m) ≤ Nat.card (G ⧸ H) * B := by
  let f := componentOnKilled H m
  calc
    Nat.card (Killed G m) = Nat.card ((Killed G m) ⧸ f.ker) * Nat.card f.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    _ = Nat.card f.range * Nat.card (Killed H m) := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
        Nat.card_congr (kernelEquiv H m)]
    _ ≤ Nat.card (G ⧸ H) * B := Nat.mul_le_mul
      (Nat.card_le_card_of_injective (Subtype.val : f.range → G ⧸ H) Subtype.val_injective) hB

/-- Injectivity of specialization on torsion follows from the formal kernel
having no m-torsion. -/
def killedReduction (H : AddSubgroup G) {B : Type*} [AddCommGroup B]
    (r : H →+ B) (m : ℕ) : Killed H m → Killed B m :=
  fun P => ⟨r P.1, by
    change m • r P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩

lemma killedReduction_injective (H : AddSubgroup G) {B : Type*} [AddCommGroup B]
    (r : H →+ B) (m : ℕ)
    (hformal : ∀ P : H, r P = 0 → m • P = 0 → P = 0) :
    Function.Injective (killedReduction H r m) := by
  intro P Q heq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hformal (P.1 - Q.1)
  · have hh := congrArg (fun x : Killed B m => (x : B)) heq
    rw [map_sub]
    exact sub_eq_zero.mpr hh
  · rw [smul_sub, P.2, Q.2, sub_self]

/-- The group-theoretic part of the NOS converse, with every geometric input explicit. -/
theorem fixed_torsion_linear_bound (H : AddSubgroup G) [Finite (G ⧸ H)]
    {B : Type*} [AddCommGroup B] (r : H →+ B)
    (m : ℕ) [Finite (Killed B m)]
    (hformal : ∀ P : H, r P = 0 → m • P = 0 → P = 0)
    (hidentity : Nat.card (Killed B m) ≤ m) :
    Nat.card (Killed G m) ≤ Nat.card (G ⧸ H) * m := by
  apply card_killed_le_component_mul H m m
  exact (Nat.card_le_card_of_injective (killedReduction H r m)
    (killedReduction_injective H r m hformal)).trans hidentity

/-- The additive identity component of a cuspidal cubic has only trivial
prime-to-characteristic torsion. -/
theorem additive_field_killed (F : Type*) [Field F] (m : ℕ) (hm : (m : F) ≠ 0) :
    Finite (Killed F m) ∧ Nat.card (Killed F m) = 1 := by
  have hz (P : Killed F m) : (P : F) = 0 := by
    have hmul : (m : F) * (P : F) = 0 := by
      have hP : m • (P : F) = 0 := P.2
      simpa only [nsmul_eq_mul] using hP
    exact (mul_eq_zero.mp hmul).resolve_left hm
  let e : Killed F m ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ => 0
      left_inv := fun P => Subtype.ext (hz P).symm
      right_inv := fun _ => rfl }
  haveI : Finite (Killed F m) := Finite.of_injective e e.injective
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr e]
  simp

/-- The split multiplicative identity component of a nodal cubic has at most
m elements killed by m, without assuming an algebraically closed residue field. -/
theorem multiplicative_field_killed (F : Type*) [Field F] (m : ℕ) (hm : 0 < m) :
    Finite (Killed (Additive Fˣ) m) ∧ Nat.card (Killed (Additive Fˣ) m) ≤ m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e : Killed (Additive Fˣ) m ≃ rootsOfUnity m F :=
    { toFun := fun P => ⟨P.1.toMul, by
        change P.1.toMul ^ m = 1
        exact congrArg Additive.toMul P.2⟩
      invFun := fun P => ⟨Additive.ofMul P.1, by
        change m • Additive.ofMul P.1 = 0
        apply Additive.toMul.injective
        exact P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Finite (Killed (Additive Fˣ) m) := Finite.of_injective e e.injective
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact card_rootsOfUnity F m

end NT0187Counting

namespace NT0187Reduction
open LeanNTBench.EllipticCurve NT0187Counting ValuativeRel
set_option autoImplicit true
set_option linter.unusedSectionVars false

section Fixed
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (W : WeierstrassCurve K) [W.IsElliptic] (O : ValuationSubring F)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- Actual inertia-fixed geometric points, with their inherited group law. -/
def fixedPoints : AddSubgroup (GeometricPoints (Kbar := F) W) where
  carrier := {P | ∀ σ ∈ O.inertiaSubgroup K, galoisPointMap W σ P = P}
  zero_mem' := by intro σ hσ; exact map_zero _
  add_mem' := by
    intro P Q hP hQ σ hσ
    rw [map_add, hP σ hσ, hQ σ hσ]
  neg_mem' := by
    intro P hP σ hσ
    rw [map_neg, hP σ hσ]

/-- Exchange the two subtype conditions: being inertia-fixed and killed by m. -/
def fixedTorsionEquiv (m : ℕ) :
    NT0187.InertiaFixedTorsion W O m ≃ Killed (fixedPoints W O) m where
  toFun P := ⟨⟨P.1.1, P.2⟩, by
    apply Subtype.ext
    exact P.1.2⟩
  invFun P := ⟨⟨P.1.1, by
    have hP := congrArg (fun x : fixedPoints W O => (x : GeometricPoints (Kbar := F) W)) P.2
    exact hP⟩, P.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Fixed

section LinearBound
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [Field F] [Algebra K F] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (O : ValuationSubring F)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- The desired torsion bound follows from the finite component quotient and
the linear torsion bound on the identity subgroup. Both hypotheses remain
explicit; this lemma does not assert existence of the geometric subgroup. -/
theorem bound_of_finite_components
    (H : AddSubgroup (fixedPoints W O)) [Finite (fixedPoints W O ⧸ H)]
    (hH : ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (Killed H m) ≤ m) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion W O m) ≤ C * m := by
  refine ⟨Nat.card (fixedPoints W O ⧸ H), ?_⟩
  intro m hm hc
  rw [Nat.card_congr (fixedTorsionEquiv W O m)]
  exact card_killed_le_component_mul H m m (hH m hm hc)

/-- A specialization map with a torsion-free formal kernel supplies the
identity-subgroup bound. For a bad special cubic the additive/multiplicative
counting lemmas above provide `hid`; existence and correctness of specialization
on actual inertia-fixed points are still geometric obligations. -/
theorem bound_of_specialization
    (H : AddSubgroup (fixedPoints W O)) [Finite (fixedPoints W O ⧸ H)]
    {B : Type*} [AddCommGroup B] (r : H →+ B)
    (hf : ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) → Finite (Killed B m))
    (hk : ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      ∀ P : H, r P = 0 → m • P = 0 → P = 0)
    (hid : ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (Killed B m) ≤ m) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion W O m) ≤ C * m := by
  apply bound_of_finite_components W O H
  intro m hm hc
  letI : Finite (Killed B m) := hf m hm hc
  exact (Nat.card_le_card_of_injective (killedReduction H r m)
    (killedReduction_injective H r m (hk m hm hc))).trans (hid m hm hc)
end LinearBound
end NT0187Reduction


namespace NT0187Descent
open LeanNTBench.EllipticCurve
open WeierstrassCurve.Affine
set_option linter.unusedSectionVars false

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _

/-- The actual fixed field of the inertia subgroup, viewed inside the closure. -/
noncomputable def inertiaField (O : ValuationSubring F) : IntermediateField K F :=
  IntermediateField.fixedField ((O.inertiaSubgroup K).map (O.decompositionSubgroup K).subtype)

lemma mem_inertiaField (O : ValuationSubring F) (x : F) :
    x ∈ inertiaField (K := K) O ↔ ∀ σ ∈ O.inertiaSubgroup K, (σ : F ≃ₐ[K] F) x = x := by
  simp only [inertiaField, IntermediateField.mem_fixedField_iff, Subgroup.mem_map,
    forall_exists_index, and_imp]
  constructor
  · intro h σ hσ
    exact h _ σ hσ rfl
  · intro h σ τ hτ heq
    subst σ
    exact h τ hτ

variable (W : WeierstrassCurve K) (O : ValuationSubring F)

/-- Inertia-fixed points as an actual subgroup of the geometric points. -/
def fixedPoints : AddSubgroup (GeometricPoints (Kbar := F) W) where
  carrier := {P | ∀ σ ∈ O.inertiaSubgroup K, galoisPointMap W σ P = P}
  zero_mem' := by intro σ hσ; exact map_zero _
  add_mem' := by intro P Q hP hQ σ hσ; rw [map_add, hP σ hσ, hQ σ hσ]
  neg_mem' := by intro P hP σ hσ; rw [map_neg, hP σ hσ]

lemma pointMap_mem_fixed (P : GeometricPoints (Kbar := inertiaField (K := K) O) W) :
    Point.map (inertiaField (K := K) O).val P ∈ fixedPoints W O := by
  intro σ hσ
  cases P with
  | zero => simp only [← Point.zero_def, map_zero]
  | some x y h =>
    simp only [galoisPointMap, Point.map_some, Point.some.injEq]
    exact ⟨(mem_inertiaField (K := K) O x.1).mp x.2 σ hσ,
      (mem_inertiaField (K := K) O y.1).mp y.2 σ hσ⟩

/-- Base change from the inertia fixed field, with codomain restricted to
inertia-fixed geometric points. -/
noncomputable def fromInertiaField :
    GeometricPoints (Kbar := inertiaField (K := K) O) W →+ fixedPoints W O :=
  (Point.map (inertiaField (K := K) O).val).codRestrict (fixedPoints W O) (pointMap_mem_fixed W O)

lemma fromInertiaField_injective : Function.Injective (fromInertiaField W O) := by
  intro P Q h
  apply Point.map_injective (W' := W) (f := (inertiaField (K := K) O).val)
  exact congrArg Subtype.val h

lemma fromInertiaField_surjective : Function.Surjective (fromInertiaField W O) := by
  intro P
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero =>
    refine ⟨0, ?_⟩
    apply Subtype.ext
    exact map_zero _
  | some x y h =>
    have hfix (σ : O.decompositionSubgroup K) (hσ : σ ∈ O.inertiaSubgroup K) :
        (σ : F ≃ₐ[K] F) x = x ∧ (σ : F ≃ₐ[K] F) y = y := by
      have hh := hP σ hσ
      simpa only [galoisPointMap, Point.map_some, Point.some.injEq] using hh
    let xL : inertiaField (K := K) O := ⟨x, (mem_inertiaField (K := K) O x).mpr (fun σ hσ => (hfix σ hσ).1)⟩
    let yL : inertiaField (K := K) O := ⟨y, (mem_inertiaField (K := K) O y).mpr (fun σ hσ => (hfix σ hσ).2)⟩
    have hL : (W.baseChange (inertiaField (K := K) O)).toAffine.Nonsingular xL yL := by
      apply (W.toAffine.baseChange_nonsingular (f := (inertiaField (K := K) O).val)
        (x := xL) (y := yL) (inertiaField (K := K) O).val.injective).mp
      exact h
    refine ⟨Point.some xL yL hL, ?_⟩
    apply Subtype.ext
    rfl

/-- Geometric inertia invariants are exactly rational points over the
actual inertia fixed field. This uses coordinate descent, not an assumed
identification with the maximal unramified extension. -/
noncomputable def inertiaFieldPointEquiv :
    GeometricPoints (Kbar := inertiaField (K := K) O) W ≃+ fixedPoints W O :=
  AddEquiv.ofBijective (fromInertiaField W O)
    ⟨fromInertiaField_injective W O, fromInertiaField_surjective W O⟩

/-- Every inertia-fixed torsion point descends with its torsion relation. -/
theorem exists_inertiaField_torsion (m : ℕ)
    (P : GeometricPoints (Kbar := F) W) (hm : m • P = 0)
    (hP : P ∈ fixedPoints W O) :
    ∃ Q : GeometricPoints (Kbar := inertiaField (K := K) O) W,
      Point.map (inertiaField (K := K) O).val Q = P ∧ m • Q = 0 := by
  obtain ⟨Q, hQ⟩ := fromInertiaField_surjective W O ⟨P, hP⟩
  have hval : Point.map (inertiaField (K := K) O).val Q = P := congrArg Subtype.val hQ
  refine ⟨Q, hval, ?_⟩
  apply Point.map_injective (W' := W) (f := (inertiaField (K := K) O).val)
  simpa only [map_nsmul, map_zero, hval] using hm

end NT0187Descent

namespace NT0187Counting
variable {G : Type*} [AddCommGroup G]

/-- A uniform multiple landing in H suffices; no finite component quotient is needed. -/
def multipleOnKilled (H : AddSubgroup G) (e m : ℕ)
    (he : ∀ P : G, e • P ∈ H) : Killed G m →+ Killed H m where
  toFun P := ⟨⟨e • P.1, he P.1⟩, by
    apply Subtype.ext
    change m • (e • P.1) = 0
    rw [smul_comm, P.2, smul_zero]⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; exact smul_zero e
  map_add' P Q := by apply Subtype.ext; apply Subtype.ext; exact smul_add e P.1 Q.1

theorem card_killed_le_multiple_mul (H : AddSubgroup G) (e m : ℕ)
    (he : ∀ P : G, e • P ∈ H)
    [Finite (Killed G e)] [Finite (Killed H m)] :
    Nat.card (Killed G m) ≤ Nat.card (Killed G e) * Nat.card (Killed H m) := by
  let f := multipleOnKilled H e m he
  let i : f.ker → Killed G e := fun P => ⟨P.1.1, by
    have hh := congrArg (fun Q : Killed H m => (Q.1 : G)) P.2
    exact hh⟩
  have hi : Function.Injective i := by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact (show (P.1.1 : G) = Q.1.1 from congrArg (fun x : Killed G e => (x : G)) h)
  calc
    Nat.card (Killed G m) = Nat.card ((Killed G m) ⧸ f.ker) * Nat.card f.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    _ = Nat.card f.range * Nat.card f.ker := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    _ ≤ Nat.card (Killed H m) * Nat.card (Killed G e) := Nat.mul_le_mul
      (Nat.card_le_card_of_injective (Subtype.val : f.range → Killed H m)
        Subtype.val_injective)
      (Nat.card_le_card_of_injective i hi)
    _ = _ := Nat.mul_comm _ _

theorem card_killed_le_gcd_multiple_mul (H : AddSubgroup G) (e m : ℕ)
    (he : ∀ P : G, e • P ∈ H)
    [Finite (Killed G (e.gcd m))] [Finite (Killed H m)] :
    Nat.card (Killed G m) ≤ Nat.card (Killed G (e.gcd m)) * Nat.card (Killed H m) := by
  let f := multipleOnKilled H e m he
  let i : f.ker → Killed G (e.gcd m) := fun P => ⟨P.1.1, by
    have hh := congrArg (fun Q : Killed H m => (Q.1 : G)) P.2
    exact gcd_nsmul_eq_zero.mpr ⟨hh, P.1.2⟩⟩
  have hi : Function.Injective i := by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact (show (P.1.1 : G) = Q.1.1 from congrArg (fun x : Killed G (e.gcd m) => (x : G)) h)
  calc
    Nat.card (Killed G m) = Nat.card ((Killed G m) ⧸ f.ker) * Nat.card f.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    _ = Nat.card f.range * Nat.card f.ker := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    _ ≤ Nat.card (Killed H m) * Nat.card (Killed G (e.gcd m)) := Nat.mul_le_mul
      (Nat.card_le_card_of_injective (Subtype.val : f.range → Killed H m)
        Subtype.val_injective)
      (Nat.card_le_card_of_injective i hi)
    _ = _ := Nat.mul_comm _ _

end NT0187Counting

namespace NT0187Reduction
open LeanNTBench.EllipticCurve NT0187Counting ValuativeRel
section LinearBound
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [Field F] [Algebra K F] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (O : ValuationSubring F)
noncomputable local instance : DecidableEq F := Classical.decEq _


lemma fixed_killed_finite_bound (m : ℕ) (hm : 1 ≤ m)
    (hc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) :
    Finite (Killed (fixedPoints W O) m) ∧
    Nat.card (Killed (fixedPoints W O) m) ≤ m ^ 2 := by
  have hcard := NT0187.torsion_card (F := F) W m hm hc
  haveI : Finite (torsionBy (Kbar := F) W m) :=
    (Nat.card_pos_iff.mp (by rw [hcard]; positivity)).2
  let i : Killed (fixedPoints W O) m → torsionBy (Kbar := F) W m :=
    fun P => ⟨P.1.1, congrArg (fun Q : fixedPoints W O => Q.1) P.2⟩
  have hi : Function.Injective i := by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Q : torsionBy (Kbar := F) W m => Q.1) h
  haveI := Finite.of_injective i hi
  exact ⟨inferInstance, hcard ▸ Nat.card_le_card_of_injective i hi⟩

theorem bound_of_uniform_multiple
    (H : AddSubgroup (fixedPoints W O)) (e : ℕ) (he : 0 < e)
    (hmul : ∀ P : fixedPoints W O, e • P ∈ H)
    (hH : ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (Killed H m) ≤ m) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion W O m) ≤ C * m := by
  refine ⟨e ^ 2, ?_⟩
  intro m hm hc
  have hd : 1 ≤ e.gcd m := Nat.gcd_pos_of_pos_left m he
  have hdc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime (e.gcd m) (ringChar 𝓀[K]) := by
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (hc.of_dvd_left (Nat.gcd_dvd_right e m))
  obtain ⟨hf, hb⟩ := fixed_killed_finite_bound W O (e.gcd m) hd hdc
  letI := hf
  haveI : Finite (Killed (fixedPoints W O) m) := (fixed_killed_finite_bound W O m hm hc).1
  let j : Killed H m → Killed (fixedPoints W O) m :=
    fun P => ⟨P.1.1, congrArg (fun Q : H => Q.1) P.2⟩
  have hj : Function.Injective j := by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Q : Killed (fixedPoints W O) m => Q.1) h
  haveI := Finite.of_injective j hj
  rw [Nat.card_congr (fixedTorsionEquiv W O m)]
  exact (card_killed_le_gcd_multiple_mul H e m hmul).trans
    (Nat.mul_le_mul (hb.trans (Nat.pow_le_pow_left (Nat.gcd_le_left m he) 2)) (hH m hm hc))
end LinearBound
end NT0187Reduction


namespace NT0187Characteristic
open ValuativeRel

lemma charZero_of_perfect_dvr (K : Type*) [Field K] [ValuativeRel K]
    [PerfectField K] [IsDiscreteValuationRing 𝒪[K]] : CharZero K := by
  apply (CharP.ringChar_zero_iff_CharZero (R := K)).mp
  by_contra hp
  have hprime : (ringChar K).Prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp
  letI : Fact (ringChar K).Prime := ⟨hprime⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨x, hx⟩ := (PerfectRing.bijective_frobenius (R := K) (p := ringChar K)).2 (π : K)
  change x ^ ringChar K = (π : K) at hx
  have hxint : IsIntegral 𝒪[K] x := by
    apply IsIntegral.of_pow (n := ringChar K) hprime.pos
    rw [hx]
    exact isIntegral_algebraMap
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := 𝒪[K]) (K := K)).mp hxint
  have hyπ : y ^ ringChar K = π := by
    apply Subtype.ext
    change (y : K) ^ ringChar K = (π : K)
    change (y : K) = x at hy
    rw [hy]
    exact hx
  exact not_irreducible_pow hprime.ne_one (hyπ ▸ hπ)

end NT0187Characteristic


namespace NT0187Cusp
open WeierstrassCurve.Affine
variable {F : Type*} [Field F]
noncomputable local instance : DecidableEq F := Classical.decEq _
def curve (F : Type*) [Field F] : WeierstrassCurve F := ⟨0,0,0,0,0⟩

lemma nonsingular_iff (x y : F) :
    (curve F).toAffine.Nonsingular x y ↔ y^2=x^3 ∧ x≠0 := by
  simp only [WeierstrassCurve.Affine.nonsingular_iff',
    WeierstrassCurve.Affine.equation_iff, curve, WeierstrassCurve.toAffine,
    zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_ne_zero]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    intro hx
    have hy : y=0 := by simpa [hx] using he
    simp [hx,hy] at h
  · rintro ⟨he,hx⟩
    refine ⟨he, ?_⟩
    by_contra! h
    have hh : x^3=0 := by linear_combination x*h.1 - y*h.2 + 2*he
    exact hx (pow_eq_zero hh)

lemma param_nonsingular (t : F) (ht : t≠0) :
    (curve F).toAffine.Nonsingular (t⁻¹^2) (t⁻¹^3) := by
  rw [nonsingular_iff]
  exact ⟨by ring, pow_ne_zero _ (inv_ne_zero ht)⟩

noncomputable def point (t : F) : (curve F).toAffine.Point :=
  if ht : t=0 then 0 else .some _ _ (param_nonsingular t ht)

def parameter : (curve F).toAffine.Point → F
  | .zero => 0
  | .some x y _ => x/y

lemma parameter_point (t : F) : parameter (point t) = t := by
  by_cases ht : t=0
  · subst t; simp [point,parameter]
  · simp only [point, dif_neg ht,parameter]
    field_simp
    <;> ring

lemma point_parameter (P : (curve F).toAffine.Point) : point (parameter P) = P := by
  cases P with
  | zero => simp [point,parameter, ← Point.zero_def]
  | some x y h =>
    obtain ⟨he,hx⟩ := (nonsingular_iff x y).mp h
    have hy : y≠0 := by intro hy; rw [hy] at he; exact hx (by simpa using he.symm)
    have ht : x/y≠0 := div_ne_zero hx hy
    simp only [parameter,point,dif_neg ht,Point.some.injEq]
    constructor
    · field_simp
      linear_combination he
    · field_simp
      linear_combination he

noncomputable def pointEquiv : F ≃ (curve F).toAffine.Point where
  toFun := point
  invFun := parameter
  left_inv := parameter_point
  right_inv := point_parameter

lemma point_zero : point (0 : F) = 0 := by simp [point]

lemma point_neg (t : F) : point (-t) = -point t := by
  by_cases ht : t=0
  · subst t; simp [point_zero]
  · simp only [point, dif_neg ht, dif_neg (neg_ne_zero.mpr ht)]
    rw [Point.neg_some]
    rw [Point.some.injEq]
    simp [negY,curve,WeierstrassCurve.toAffine]
    rw [← inv_pow]
    ring

lemma point_add (t u : F) : point (t+u) = point t + point u := by
  by_cases ht : t=0
  · subst t; simp [point_zero]
  by_cases hu : u=0
  · subst u; simp [point_zero]
  by_cases hs : t+u=0
  · have hu' : u = -t := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hs)
    rw [hu', point_neg, add_neg_cancel, point_zero, add_neg_cancel]
  have hxy : ¬(t⁻¹^2 = u⁻¹^2 ∧ t⁻¹^3 = (curve F).toAffine.negY (u⁻¹^2) (u⁻¹^3)) := by
    intro h
    have hp : point t = -point u := by
      simp only [point, dif_neg ht, dif_neg hu, Point.neg_some, Point.some.injEq]
      exact h
    have htu := congrArg parameter (hp.trans (point_neg u).symm)
    rw [parameter_point,parameter_point] at htu
    exact hs (by rw [htu]; exact neg_add_cancel u)
  simp only [point, dif_neg ht, dif_neg hu, dif_neg hs, Point.add_some hxy, Point.some.injEq]
  have hsl : (curve F).toAffine.slope (t⁻¹^2) (u⁻¹^2) (t⁻¹^3) (u⁻¹^3) =
      (t^2+t*u+u^2)/(t*u*(t+u)) := by
    have hd : t*u*(t+u)≠0 := mul_ne_zero (mul_ne_zero ht hu) hs
    by_cases he : t⁻¹^2 = u⁻¹^2
    · have he' : t=u := by
        have htu : t^2=u^2 := by simpa only [inv_pow, inv_inv] using congrArg Inv.inv he
        rcases (sq_eq_sq_iff_eq_or_eq_neg).mp htu with h | h
        · exact h
        · exact False.elim (hs (by rw [h]; exact neg_add_cancel u))
      subst u
      have hn : t⁻¹^3 ≠ (curve F).toAffine.negY (t⁻¹^2) (t⁻¹^3) :=
        fun h => hxy ⟨rfl,h⟩
      rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hn]
      apply (div_eq_div_iff (sub_ne_zero.mpr hn) hd).mpr
      simp only [curve,WeierstrassCurve.toAffine,negY,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
      field_simp
      <;> ring
    · rw [WeierstrassCurve.Affine.slope, if_neg he]
      apply (div_eq_div_iff (sub_ne_zero.mpr he) hd).mpr
      field_simp
      <;> ring
  simp only [addX, addY, negAddY]
  rw [hsl]
  simp only [negY, curve, WeierstrassCurve.toAffine,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  constructor <;> field_simp [ht,hu,hs] <;> ring

noncomputable def pointAddEquiv : F ≃+ (curve F).toAffine.Point :=
  { pointEquiv with map_add' := point_add }

theorem torsion_eq_zero (m : ℕ) (hm : (m : F) ≠ 0)
    (P : (curve F).toAffine.Point) (hP : m • P = 0) : P = 0 := by
  apply (pointAddEquiv (F := F)).symm.injective
  rw [map_zero]
  have h : m • (pointAddEquiv (F := F)).symm P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hm

theorem card_torsion (m : ℕ) (hm : (m : F) ≠ 0) :
    Nat.card {P : (curve F).toAffine.Point // m • P = 0} = 1 := by
  letI : Unique {P : (curve F).toAffine.Point // m • P = 0} :=
    { default := ⟨0, by simp⟩
      uniq := fun P => Subtype.ext (torsion_eq_zero m hm P.1 P.2) }
  exact Nat.card_unique

end NT0187Cusp


namespace NT0187Node
open WeierstrassCurve.Affine
variable {F : Type*} [Field F]
noncomputable local instance : DecidableEq F := Classical.decEq _
def curve (F : Type*) [Field F] : WeierstrassCurve F := ⟨1,0,0,0,0⟩
def X (t : F) := t/(t-1)^2
def Y (t : F) := t/(t-1)^3
lemma nonsingular_iff (x y : F) :
    (curve F).toAffine.Nonsingular x y ↔ y^2+x*y=x^3 ∧ x≠0 := by
  simp only [WeierstrassCurve.Affine.nonsingular_iff',
    WeierstrassCurve.Affine.equation_iff,curve,WeierstrassCurve.toAffine,
    one_mul,zero_mul,mul_zero,zero_add,add_zero]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro hx
    have hy : y=0 := by simpa [hx] using he
    simp [hx,hy] at h
  · rintro ⟨he,hx⟩
    refine ⟨he,?_⟩
    by_contra! h
    have hh : x^3=0 := by linear_combination 2*he - y*h.2 - x*h.1
    exact hx (pow_eq_zero hh)

lemma param_nonsingular (t : F) (ht : t≠0) (h1 : t≠1) :
    (curve F).toAffine.Nonsingular (X t) (Y t) := by
  rw [nonsingular_iff]
  constructor
  · dsimp [X,Y]; field_simp; ring
  · exact div_ne_zero ht (pow_ne_zero _ (sub_ne_zero.mpr h1))

noncomputable def point (t : F) (ht : t≠0) : (curve F).toAffine.Point :=
  if h1 : t=1 then 0 else .some _ _ (param_nonsingular t ht h1)

def parameter : (curve F).toAffine.Point → F
  | .zero => 1
  | .some x y _ => (y+x)/y

lemma parameter_point (t : F) (ht : t≠0) : parameter (point t ht) = t := by
  by_cases h1 : t=1
  · subst t; simp [point,parameter]
  · simp only [point,dif_neg h1,parameter]
    dsimp [X,Y]
    field_simp [sub_ne_zero.mpr h1]
    <;> ring

lemma parameter_ne_zero (P : (curve F).toAffine.Point) : parameter P ≠0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    obtain ⟨he,hx⟩ := (nonsingular_iff x y).mp h
    have hy : y≠0 := by intro hy; rw [hy] at he; exact hx (by simpa using he.symm)
    apply div_ne_zero _ hy
    intro h
    have hh : x^3=0 := by linear_combination y*h - he
    exact hx (pow_eq_zero hh)

lemma point_parameter (P : (curve F).toAffine.Point) :
    point (parameter P) (parameter_ne_zero P) = P := by
  cases P with
  | zero => simp [point,parameter, ← Point.zero_def]
  | some x y h =>
    obtain ⟨he,hx⟩ := (nonsingular_iff x y).mp h
    have hy : y≠0 := by intro hy; rw [hy] at he; exact hx (by simpa using he.symm)
    have h1 : (y+x)/y ≠1 := by
      intro hh
      have hh' := (div_eq_one_iff_eq hy).mp hh
      exact hx (by linear_combination hh')
    have ht : (y+x)/y-1=x/y := by field_simp; ring
    simp only [parameter,point,dif_neg h1,Point.some.injEq,X,Y,ht]
    constructor <;> field_simp <;> linear_combination he

noncomputable def pointEquiv : Fˣ ≃ (curve F).toAffine.Point where
  toFun t := point t t.ne_zero
  invFun P := Units.mk0 (parameter P) (parameter_ne_zero P)
  left_inv t := by apply Units.ext; exact parameter_point (t : F) t.ne_zero
  right_inv := point_parameter

lemma point_one : point (1 : F) one_ne_zero = 0 := by simp [point]

lemma point_inv (t : F) (ht : t≠0) : point t⁻¹ (inv_ne_zero ht) = -point t ht := by
  by_cases h1 : t=1
  · subst t; simp [point]
  have h1' : t⁻¹≠1 := by intro h; exact h1 (by simpa using congrArg Inv.inv h)
  simp only [point,dif_neg h1,dif_neg h1',Point.neg_some,Point.some.injEq]
  simp only [negY,curve,WeierstrassCurve.toAffine,one_mul,sub_zero]
  dsimp [X,Y]
  have hinv : t⁻¹-1=-(t-1)/t := by field_simp; ring
  rw [hinv]
  constructor <;> field_simp [ht,sub_ne_zero.mpr h1] <;> ring

lemma point_mul (t u : F) (ht : t≠0) (hu : u≠0) :
    point (t*u) (mul_ne_zero ht hu) = point t ht + point u hu := by
  by_cases h1 : t=1
  · subst t; simp [point]
  by_cases h2 : u=1
  · subst u; simp [point]
  by_cases hp : t*u=1
  · have hu' : u=t⁻¹ := by apply (mul_left_cancel₀ ht); simpa [hp,ht]
    subst u
    rw [point_inv t ht,add_neg_cancel]
    simp [point,ht]
  have hxy : ¬(X t=X u ∧ Y t=(curve F).toAffine.negY (X u) (Y u)) := by
    intro h
    have hh : point t ht = -point u hu := by
      simp only [point,dif_neg h1,dif_neg h2,Point.neg_some,Point.some.injEq]
      exact h
    have he := congrArg parameter (hh.trans (point_inv u hu).symm)
    rw [parameter_point,parameter_point] at he
    exact hp (by rw [he]; exact inv_mul_cancel₀ hu)
  simp only [point,dif_neg h1,dif_neg h2,dif_neg hp,Point.add_some hxy,Point.some.injEq]
  have hsl : (curve F).toAffine.slope (X t) (X u) (Y t) (Y u) =
      (t*u*(t+u-3)+1)/((t-1)*(u-1)*(t*u-1)) := by
    have hd : (t-1)*(u-1)*(t*u-1)≠0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr hp)
    by_cases he : X t=X u
    · have hh : (u-t)*(t*u-1)=0 := by
        have hcross := (div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr h1))
          (pow_ne_zero 2 (sub_ne_zero.mpr h2))).mp he
        linear_combination hcross
      have he' : u=t := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hp))
      subst u
      have hn : Y t≠(curve F).toAffine.negY (X t) (Y t) := fun h => hxy ⟨rfl,h⟩
      rw [WeierstrassCurve.Affine.slope,if_pos rfl,if_neg hn]
      apply (div_eq_div_iff (sub_ne_zero.mpr hn) hd).mpr
      simp only [negY,curve,WeierstrassCurve.toAffine,one_mul,zero_mul,mul_zero,add_zero,sub_zero]
      dsimp [X,Y]
      field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2]
      <;> ring
    · rw [WeierstrassCurve.Affine.slope,if_neg he]
      apply (div_eq_div_iff (sub_ne_zero.mpr he) hd).mpr
      dsimp [X,Y]
      field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2]
      <;> ring
  simp only [addX,addY,negAddY]
  rw [hsl]
  simp only [negY,curve,WeierstrassCurve.toAffine,one_mul,zero_mul,mul_zero,add_zero,sub_zero]
  dsimp [X,Y]
  constructor <;> field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2,sub_ne_zero.mpr hp] <;> ring

noncomputable def pointAddEquiv : Additive Fˣ ≃+ (curve F).toAffine.Point where
  toEquiv := (Additive.toMul : Additive Fˣ ≃ Fˣ).trans pointEquiv
  map_add' t u := point_mul (t.toMul : F) (u.toMul : F) t.toMul.ne_zero u.toMul.ne_zero

noncomputable def torsionEquiv (m : ℕ) :
    {P : (curve F).toAffine.Point // m • P = 0} ≃ rootsOfUnity m F where
  toFun P := ⟨(pointAddEquiv (F := F)).symm P.1 |>.toMul, by
    have hh := congrArg (pointAddEquiv (F := F)).symm P.2
    rw [map_nsmul,map_zero] at hh
    exact congrArg Additive.toMul hh⟩
  invFun z := ⟨pointAddEquiv (Additive.ofMul z.1), by
    rw [←map_nsmul]
    have hz : m • Additive.ofMul z.1 = 0 := by
      apply Additive.toMul.injective
      exact z.2
    rw [hz,map_zero]⟩
  left_inv P := by apply Subtype.ext; exact (pointAddEquiv (F := F)).apply_symm_apply P.1
  right_inv z := by
    apply Subtype.ext
    exact congrArg Additive.toMul ((pointAddEquiv (F := F)).symm_apply_apply (Additive.ofMul z.1))

theorem card_torsion (m : ℕ) (hm : 0 < m) :
    Finite {P : (curve F).toAffine.Point // m • P = 0} ∧
    Nat.card {P : (curve F).toAffine.Point // m • P = 0} ≤ m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  haveI := Finite.of_injective (torsionEquiv (F := F) m) (torsionEquiv (F := F) m).injective
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_congr (torsionEquiv (F := F) m),Nat.card_eq_fintype_card]
  exact card_rootsOfUnity F m

end NT0187Node


/- Variable-change group formulas adapted from Michael Stoll, 2026, Apache-2.0,
   copied from the verified Greenberg solution. Nonsingularity covariance and
   removal of the ellipticity assumption are new NT0187 proofs. -/
namespace NT0187GeneralChange
open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### Transformation of the group-law formulae under a change of variables

Throughout, the change of variables carries a point `(x, y)` of `C • W` to the point
`(u²x + r, u³y + u²sx + t)` of `W`. -/

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

/-- The image of a pair of points under the change of variables satisfies the `y₁ = -y₂`
degeneracy condition (`WeierstrassCurve.Affine.negY`) only if the original pair does. -/
lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

/-- A point `(x, y)` lies on `C • W` if and only if `(u²x + r, u³y + u²sx + t)` lies on `W`: the
change of variables scales the Weierstrass polynomial by `u⁶`. -/
lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-! ### The induced isomorphism of point groups -/

lemma variableChange_nonsingular (x y : F) :
    W.toAffine.Nonsingular ((C.u : F)^2*x+C.r)
      ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t) ↔
    (C • W).toAffine.Nonsingular x y := by
  let dx := (C • W).a₁*y-(3*x^2+2*(C • W).a₂*x+(C • W).a₄)
  let dy := 2*y+(C • W).a₁*x+(C • W).a₃
  have hy : 2*((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)+
      W.a₁*((C.u : F)^2*x+C.r)+W.a₃ = (C.u : F)^3*dy := by
    dsimp [dy]
    simp only [variableChange_a₁,variableChange_a₃,Units.val_inv_eq_inv_val]
    field
  have hx : W.a₁*((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)-
      (3*((C.u : F)^2*x+C.r)^2+2*W.a₂*((C.u : F)^2*x+C.r)+W.a₄) =
      (C.u : F)^4*dx-C.s*(C.u : F)^3*dy := by
    dsimp [dx,dy]
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,Units.val_inv_eq_inv_val]
    field
  rw [nonsingular_iff',nonsingular_iff',variableChange_equation W C x y]
  change _ ∧ (_≠0 ∨ _≠0) ↔ _ ∧ (dx≠0 ∨ dy≠0)
  rw [hx,hy]
  have hu := C.u.ne_zero
  constructor
  · rintro ⟨he,hd⟩
    refine ⟨he,?_⟩
    by_contra! hz
    simp [hz.1,hz.2] at hd
  · rintro ⟨he,hd⟩
    refine ⟨he,?_⟩
    by_contra! hz
    have hdy : dy=0 := (mul_eq_zero.mp hz.2).resolve_left (pow_ne_zero 3 hu)
    rw [hdy,mul_zero,sub_zero] at hz
    have hdx : dx=0 := (mul_eq_zero.mp hz.1).resolve_left (pow_ne_zero 4 hu)
    exact hd.elim (fun h=>h hdx) (fun h=>h hdy)

namespace Point
open WeierstrassCurve.Affine.Point

/-- The underlying map `(C • W).Point → W.Point` of the change of variables, sending `0` to `0` and
`(x, y)` to `(u²x + r, u³y + u²sx + t)`. -/
def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ((variableChange_nonsingular W C x y).mpr h)

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

/-- The group homomorphism `(C • W).Point →+ W.Point` induced by the admissible change of variables
`(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := h₁.1
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := h₂.1
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

/-- The group isomorphism `(C • W).Point ≃+ W.Point` induced by the admissible change of
variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)`, with inverse coming from `C⁻¹`. -/
def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl

end Point

end NT0187GeneralChange

namespace NT0187Singular
open WeierstrassCurve Polynomial
variable {F : Type*} [Field F]

lemma translate_singular (W : WeierstrassCurve F) (x y : F)
    (he : W.toAffine.Equation x y) (hs : ¬ W.toAffine.Nonsingular x y) :
    let V := (VariableChange.mk 1 x 0 y • W)
    V.a₃=0 ∧ V.a₄=0 ∧ V.a₆=0 := by
  have hd : ¬(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)≠0 ∨ 2*y+W.a₁*x+W.a₃≠0) := by
    intro h
    exact hs ((Affine.nonsingular_iff' ..).mpr ⟨he,h⟩)
  push_neg at hd
  rw [Affine.equation_iff] at he
  dsimp only
  simp only [variableChange_a₃,variableChange_a₄,variableChange_a₆,
    inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,sub_zero]
  refine ⟨?_,?_,?_⟩
  · linear_combination hd.2
  · linear_combination -hd.1
  · linear_combination -he

lemma tangent_root [IsAlgClosed F] (a b : F) : ∃ s : F, s^2+a*s-b=0 := by
  let f : F[X] := X^2+C a*X-C b
  have hf : f.degree = 2 := by
    dsimp [f]
    compute_degree!
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root f (by rw [hf]; decide)
  refine ⟨s,?_⟩
  simpa [f,Polynomial.IsRoot] using hs

lemma normal_form_at_origin [IsAlgClosed F] (W : WeierstrassCurve F)
    (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆=0) :
    ∃ C : VariableChange F,
      C • W = ⟨0,0,0,0,0⟩ ∨ C • W = ⟨1,0,0,0,0⟩ := by
  obtain ⟨s,hs⟩ := tangent_root W.a₁ W.a₂
  let T : VariableChange F := ⟨1,0,s,0⟩
  let V := T • W
  have hV2 : V.a₂=0 := by
    dsimp [V,T]
    rw [variableChange_a₂]
    simp only [inv_one,Units.val_one,one_pow,one_mul,mul_zero,add_zero]
    linear_combination -hs
  have hV3 : V.a₃=0 := by simp [V,T,variableChange_a₃,h3]
  have hV4 : V.a₄=0 := by simp [V,T,variableChange_a₄,h3,h4]
  have hV6 : V.a₆=0 := by simp [V,T,variableChange_a₆,h6]
  by_cases ha : V.a₁=0
  · refine ⟨T,Or.inl ?_⟩
    change V = _
    ext <;> assumption
  · let U : VariableChange F := ⟨Units.mk0 V.a₁ ha,0,0,0⟩
    refine ⟨U*T,Or.inr ?_⟩
    rw [mul_smul]
    change U • V = _
    ext <;> simp [U,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,hV2,hV3,hV4,hV6,ha]

lemma normal_form_of_singular_point [IsAlgClosed F] (W : WeierstrassCurve F)
    (x y : F) (he : W.toAffine.Equation x y) (hs : ¬ W.toAffine.Nonsingular x y) :
    ∃ C : VariableChange F,
      C • W = ⟨0,0,0,0,0⟩ ∨ C • W = ⟨1,0,0,0,0⟩ := by
  let T : VariableChange F := ⟨1,x,0,y⟩
  obtain ⟨h3,h4,h6⟩ := translate_singular W x y he hs
  obtain ⟨C,hC⟩ := normal_form_at_origin (T • W) h3 h4 h6
  exact ⟨C*T,by simpa only [mul_smul] using hC⟩

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve.Affine NT0187Counting
variable {F : Type*} [Field F] [IsAlgClosed F]
noncomputable local instance : DecidableEq F := Classical.decEq _

lemma group_classification (W : WeierstrassCurve F) (x y : F)
    (he : W.toAffine.Equation x y) (hs : ¬ W.toAffine.Nonsingular x y) :
    Nonempty (W.toAffine.Point ≃+ F) ∨ Nonempty (W.toAffine.Point ≃+ Additive Fˣ) := by
  obtain ⟨C,hC|hC⟩ := normal_form_of_singular_point W x y he hs
  · change C • W = NT0187Cusp.curve F at hC
    exact Or.inl ⟨((NT0187GeneralChange.Point.equivVariableChange W C).symm.trans
      (NT0187GeneralChange.Point.equivOfEq hC)).trans NT0187Cusp.pointAddEquiv.symm⟩
  · change C • W = NT0187Node.curve F at hC
    exact Or.inr ⟨((NT0187GeneralChange.Point.equivVariableChange W C).symm.trans
      (NT0187GeneralChange.Point.equivOfEq hC)).trans NT0187Node.pointAddEquiv.symm⟩

def killedEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) : Killed A m ≃ Killed B m where
  toFun P := ⟨e P.1, by change m • e P.1 = 0; rw [←map_nsmul,P.2,map_zero]⟩
  invFun P := ⟨e.symm P.1, by change m • e.symm P.1 = 0; rw [←map_nsmul,P.2,map_zero]⟩
  left_inv P := Subtype.ext (e.symm_apply_apply P.1)
  right_inv P := Subtype.ext (e.apply_symm_apply P.1)

lemma torsion_bound_of_singular_point (W : WeierstrassCurve F) (x y : F)
    (he : W.toAffine.Equation x y) (hs : ¬ W.toAffine.Nonsingular x y)
    (m : ℕ) (hm : 0 < m) (hcast : (m : F) ≠ 0) :
    Finite (Killed W.toAffine.Point m) ∧ Nat.card (Killed W.toAffine.Point m) ≤ m := by
  rcases group_classification W x y he hs with h | h
  · obtain ⟨e⟩ := h
    obtain ⟨hf,hc⟩ := additive_field_killed F m hcast
    letI := hf
    let q := killedEquiv e m
    haveI := Finite.of_injective q q.injective
    refine ⟨inferInstance,?_⟩
    rw [Nat.card_congr q,hc]
    exact hm
  · obtain ⟨e⟩ := h
    obtain ⟨hf,hc⟩ := multiplicative_field_killed F m hm
    letI := hf
    let q := killedEquiv e m
    haveI := Finite.of_injective q q.injective
    exact ⟨inferInstance,(Nat.card_congr q).trans_le hc⟩

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve Polynomial
variable {F : Type*} [Field F] [IsAlgClosed F]

lemma cubic_repeated_root (P : Cubic F) (ha : P.a ≠ 0) (hd : P.discr=0) :
    ∃ x : F, P.a*x^3+P.b*x^2+P.c*x+P.d=0 ∧ 3*P.a*x^2+2*P.b*x+P.c=0 := by
  obtain ⟨x,y,z,hxyz⟩ := (Cubic.splits_iff_roots_eq_three (φ:=RingHom.id F) ha).mp
    (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots ha hxyz
  have hc := Cubic.c_eq_three_roots ha hxyz
  have he := Cubic.d_eq_three_roots ha hxyz
  simp only [RingHom.id_apply] at hb hc he
  have hn : ¬(x≠y ∧ x≠z ∧ y≠z) := by
    rw [←Cubic.discr_ne_zero_iff_roots_ne ha hxyz,hd]
    simp
  push_neg at hn
  rcases eq_or_ne x y with hxy|hxy
  · subst y
    exact ⟨x,by rw [hb,hc,he]; ring,by rw [hb,hc]; ring⟩
  rcases eq_or_ne x z with hxz|hxz
  · subst z
    exact ⟨x,by rw [hb,hc,he]; ring,by rw [hb,hc]; ring⟩
  have hyz := hn hxy hxz
  subst z
  exact ⟨y,by rw [hb,hc,he]; ring,by rw [hb,hc]; ring⟩

lemma exists_singular_of_two_ne_zero (W : WeierstrassCurve F)
    (h2 : (2:F)≠0) (hd : W.Δ=0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  let P : Cubic F := ⟨4,W.b₂,2*W.b₄,W.b₆⟩
  have ha : P.a≠0 := by dsimp [P]; simpa only [show (4:F)=2*2 by ring] using mul_ne_zero h2 h2
  have hp : P.discr=0 := by
    have hid : P.discr=16*W.Δ := by
      dsimp [P,Cubic.discr,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [hid,hd,mul_zero]
  obtain ⟨x,hx,hdx⟩ := cubic_repeated_root P ha hp
  dsimp [P,b₂,b₄,b₆] at hx hdx
  let y := -(W.a₁*x+W.a₃)/2
  have hy : 2*y+W.a₁*x+W.a₃=0 := by dsimp [y]; field_simp; ring
  have he : W.toAffine.Equation x y := by
    rw [Affine.equation_iff]
    dsimp [y]
    field_simp
    linear_combination -hx
  refine ⟨x,y,he,?_⟩
  rw [Affine.nonsingular_iff']
  intro hn
  have hx' : W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)=0 := by
    apply (mul_left_cancel₀ (mul_ne_zero h2 h2))
    change (2*2)*(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄))=(2*2)*0
    linear_combination 2*W.a₁*hy-hdx
  exact hn.2.elim (fun h => h hx') (fun h => h hy)

lemma square_root (a : F) : ∃ x : F, x^2=a := by
  let f : F[X] := X^2-C a
  have hf : f.degree=2 := by dsimp [f]; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (by rw [hf]; decide)
  refine ⟨x,?_⟩
  simpa [f,Polynomial.IsRoot,sub_eq_zero] using hx

lemma exists_singular_of_char_two [CharP F 2] (W : WeierstrassCurve F)
    (hd : W.Δ=0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  have h2 : (2:F)=0 := CharP.cast_eq_zero F 2
  have h3 : (3:F)=1 := by linear_combination h2
  rw [WeierstrassCurve.Δ_of_char_two,WeierstrassCurve.b₈_of_char_two] at hd
  by_cases ha : W.a₁=0
  · have ha3 : W.a₃=0 := by simpa [ha] using hd
    obtain ⟨x,hx⟩ := square_root W.a₄
    obtain ⟨y,hy⟩ := square_root (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
    refine ⟨x,y,?_,?_⟩
    · rw [Affine.equation_iff]
      simpa [ha,ha3] using hy
    · rw [Affine.nonsingular_iff']
      intro hn
      have hh : W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)=0 := by
        rw [ha,h3,hx]
        linear_combination -(W.a₂*x+W.a₄)*h2
      exact hn.2.elim (fun h => h hh) (fun h => h (by simp [h2,ha,ha3]))
  · let x := W.a₃/W.a₁
    let y := (x^2+W.a₄)/W.a₁
    have hx : W.a₁*x=W.a₃ := by dsimp [x]; field_simp
    have hy : W.a₁*y=x^2+W.a₄ := by dsimp [y]; field_simp
    have he : W.toAffine.Equation x y := by
      rw [Affine.equation_iff]
      apply (mul_left_cancel₀ (pow_ne_zero 6 ha))
      dsimp [x,y]
      field_simp
      linear_combination hd +
        (W.a₁^2*W.a₄*W.a₃^2-W.a₃^2*W.a₁^4*W.a₂-W.a₁^6*W.a₆)*h2
    refine ⟨x,y,he,?_⟩
    rw [Affine.nonsingular_iff']
    simp [h2,h3,hy,hx,show W.a₃+W.a₃=0 by linear_combination W.a₃*h2]

lemma exists_singular_of_discriminant_zero (W : WeierstrassCurve F) (hd : W.Δ=0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  by_cases h2 : (2:F)=0
  · letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
    exact exists_singular_of_char_two W hd
  · exact exists_singular_of_two_ne_zero W h2 hd

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve Affine NT0187Counting
variable {F : Type*} [Field F]
noncomputable local instance : DecidableEq F := Classical.decEq _

lemma torsion_bound_of_discriminant_zero [IsAlgClosed F] (W : WeierstrassCurve F)
    (hd : W.Δ=0) (m : ℕ) (hm : 0 < m) (hcast : (m : F) ≠ 0) :
    Finite (Killed W.toAffine.Point m) ∧ Nat.card (Killed W.toAffine.Point m) ≤ m := by
  obtain ⟨x,y,he,hs⟩ := exists_singular_of_discriminant_zero W hd
  exact torsion_bound_of_singular_point W x y he hs m hm hcast

lemma torsion_bound_over_any_field (W : WeierstrassCurve F)
    (hd : W.Δ=0) (m : ℕ) (hm : 0 < m) (hcast : (m : F) ≠ 0) :
    Finite (Killed W.toAffine.Point m) ∧ Nat.card (Killed W.toAffine.Point m) ≤ m := by
  classical
  let L := AlgebraicClosure F
  let V := W.baseChange L
  have hdV : V.Δ=0 := by
    rw [WeierstrassCurve.map_Δ,hd,map_zero]
  have hcastL : (m : L) ≠ 0 := by
    rw [←map_natCast (algebraMap F L)]
    exact (_root_.map_ne_zero _).mpr hcast
  obtain ⟨hf,hcard⟩ := torsion_bound_of_discriminant_zero V hdV m hm hcastL
  letI := hf
  have hself : W.baseChange F = W := by
    ext <;> rfl
  let e := NT0187GeneralChange.Point.equivOfEq hself.symm
  let r : W.toAffine.Point →+ V.toAffine.Point :=
    (Point.baseChange (W' := W) F L).comp e.toAddMonoidHom
  have hr : Function.Injective r := (Point.map_injective _).comp e.injective
  let q : Killed W.toAffine.Point m → Killed V.toAffine.Point m :=
    fun P => ⟨r P.1,by change m • r P.1=0; rw [←map_nsmul,P.2,map_zero]⟩
  have hq : Function.Injective q := by
    intro P Q he
    exact Subtype.ext (hr (congrArg Subtype.val he))
  haveI := Finite.of_injective q hq
  exact ⟨inferInstance,(Nat.card_le_card_of_injective q hq).trans hcard⟩

end NT0187Singular

namespace NT0187Singular
open NT0187Counting
variable {F : Type*} [Field F]
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- Once actual specialization and its formal-kernel property are constructed,
zero discriminant alone supplies the identity-subgroup torsion bound. -/
lemma specialization_torsion_bound {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (W : WeierstrassCurve F) (hd : W.Δ = 0)
    (r : H →+ W.toAffine.Point) (m : ℕ) (hm : 0 < m) (hcast : (m : F) ≠ 0)
    (hk : ∀ P : H, r P = 0 → m • P = 0 → P = 0) :
    Finite (Killed H m) ∧ Nat.card (Killed H m) ≤ m := by
  obtain ⟨hf,hc⟩ := torsion_bound_over_any_field W hd m hm hcast
  letI := hf
  have hi := killedReduction_injective H r m hk
  haveI := Finite.of_injective (killedReduction H r m) hi
  exact ⟨inferInstance,(Nat.card_le_card_of_injective (killedReduction H r m) hi).trans hc⟩

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve
variable {F : Type*} [Field F]

lemma singular_at_origin_unique (W : WeierstrassCurve F)
    (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆=0)
    (x y : F) (he : W.toAffine.Equation x y) (hs : ¬W.toAffine.Nonsingular x y) :
    x=0 ∧ y=0 := by
  have hh : ¬(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)≠0 ∨ 2*y+W.a₁*x+W.a₃≠0) := by
    intro h
    exact hs ((Affine.nonsingular_iff' ..).mpr ⟨he,h⟩)
  push Not at hh
  rw [Affine.equation_iff] at he
  have hx3 : x^3=0 := by
    simp only [h3,h4,h6] at he hh
    linear_combination -x*hh.1-y*hh.2+2*he
  have hx : x=0 := eq_zero_of_pow_eq_zero hx3
  refine ⟨hx,?_⟩
  have hy2 : y^2=0 := by simpa [hx,h3,h6] using he
  exact eq_zero_of_pow_eq_zero hy2

lemma singular_point_unique (W : WeierstrassCurve F) (x y x' y' : F)
    (he : W.toAffine.Equation x y) (hs : ¬W.toAffine.Nonsingular x y)
    (he' : W.toAffine.Equation x' y') (hs' : ¬W.toAffine.Nonsingular x' y') :
    x'=x ∧ y'=y := by
  let C : VariableChange F := ⟨1,x,0,y⟩
  obtain ⟨h3,h4,h6⟩ := translate_singular W x y he hs
  have hcoords : ((C.u:F)^2*(x'-x)+C.r)=x' ∧
      ((C.u:F)^3*(y'-y)+(C.u:F)^2*C.s*(x'-x)+C.t)=y' := by simp [C]
  have ht : (C • W).toAffine.Equation (x'-x) (y'-y) := by
    apply (NT0187GeneralChange.variableChange_equation W C ..).mp
    simpa only [hcoords.1,hcoords.2] using he'
  have hn : ¬(C • W).toAffine.Nonsingular (x'-x) (y'-y) := by
    rw [←NT0187GeneralChange.variableChange_nonsingular]
    simpa only [hcoords.1,hcoords.2] using hs'
  obtain ⟨hx,hy⟩ := singular_at_origin_unique (C • W) h3 h4 h6 _ _ ht hn
  exact ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hy⟩

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsAlgClosed L] [Algebra.IsAlgebraic F L] [PerfectField F]

lemma singular_point_descends (W : WeierstrassCurve F) (x y : L)
    (he : (W.baseChange L).toAffine.Equation x y)
    (hs : ¬(W.baseChange L).toAffine.Nonsingular x y) :
    ∃ a b : F, algebraMap F L a=x ∧ algebraMap F L b=y := by
  letI : IsAlgClosure F L := (isAlgClosure_iff F L).mpr ⟨inferInstance,inferInstance⟩
  letI : IsGalois F L := ⟨⟩
  have hfix (σ : L ≃ₐ[F] L) : σ x=x ∧ σ y=y := by
    have he' := he.map σ.toRingHom
    change ((W.baseChange L).map σ.toRingHom).toAffine.Equation (σ x) (σ y) at he' 
    have hs' : ¬((W.baseChange L).map σ.toRingHom).toAffine.Nonsingular (σ x) (σ y) := by
      exact fun hn => hs ((Affine.map_nonsingular (W := (W.baseChange L).toAffine)
        (f := σ.toRingHom) x y σ.injective).mp hn)
    have hmap : (W.baseChange L).map σ.toRingHom=W.baseChange L :=
      W.map_baseChange σ.toAlgHom
    rw [hmap] at he' hs'
    exact singular_point_unique (W.baseChange L) x y (σ x) (σ y) he hs he' hs'
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun σ => (hfix σ).1)
  obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun σ => (hfix σ).2)
  exact ⟨a,b,ha,hb⟩

lemma exists_singular_over_perfect_field (W : WeierstrassCurve F) (hd : W.Δ=0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  let L := AlgebraicClosure F
  have hdL : (W.baseChange L).Δ=0 := by rw [WeierstrassCurve.map_Δ,hd,map_zero]
  obtain ⟨x,y,he,hs⟩ := exists_singular_of_discriminant_zero (W.baseChange L) hdL
  obtain ⟨a,b,ha,hb⟩ := singular_point_descends W x y he hs
  refine ⟨a,b,?_,?_⟩
  · apply (Affine.map_equation (W := W.toAffine) (f := algebraMap F L) a b
      (algebraMap F L).injective).mp
    simpa only [ha,hb] using he
  · intro hn
    apply hs
    rw [←ha,←hb]
    exact (Affine.map_nonsingular (W := W.toAffine) (f := algebraMap F L) a b
      (algebraMap F L).injective).mpr hn

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] [PerfectField 𝓀[K]]

lemma bad_reduction_discriminant (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W]
    (hb : ¬HasGoodReduction 𝒪[K] W) : (W.reduction 𝒪[K]).Δ=0 := by
  by_contra hd
  apply hb
  apply (hasGoodReduction_iff_isElliptic_reduction 𝒪[K]).mpr
  exact (W.reduction 𝒪[K]).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)

lemma bad_reduction_has_unique_singular_point (W : WeierstrassCurve K)
    [IsMinimal 𝒪[K] W] (hb : ¬HasGoodReduction 𝒪[K] W) :
    ∃! xy : 𝓀[K] × 𝓀[K], (W.reduction 𝒪[K]).toAffine.Equation xy.1 xy.2 ∧
      ¬(W.reduction 𝒪[K]).toAffine.Nonsingular xy.1 xy.2 := by
  obtain ⟨x,y,he,hs⟩ := exists_singular_over_perfect_field
    (W.reduction 𝒪[K]) (bad_reduction_discriminant W hb)
  refine ⟨(x,y),⟨he,hs⟩,?_⟩
  rintro ⟨a,b⟩ ⟨he',hs'⟩
  obtain ⟨rfl,rfl⟩ := singular_point_unique (W.reduction 𝒪[K]) x y a b he hs he' hs'
  rfl

end NT0187Singular

namespace NT0187Singular
open WeierstrassCurve

lemma exists_translation_with_singular_coefficients
    {R F : Type*} [CommRing R] [Field F] [PerfectField F]
    (f : R →+* F) (hf : Function.Surjective f) (W : WeierstrassCurve R)
    (hd : (W.map f).Δ=0) :
    ∃ r t : R, let V := VariableChange.mk 1 r 0 t • W
      f V.a₃=0 ∧ f V.a₄=0 ∧ f V.a₆=0 := by
  obtain ⟨x,y,he,hs⟩ := exists_singular_over_perfect_field (W.map f) hd
  obtain ⟨r,hr⟩ := hf x
  obtain ⟨t,ht⟩ := hf y
  obtain ⟨h3,h4,h6⟩ := translate_singular (W.map f) x y he hs
  refine ⟨r,t,?_⟩
  dsimp only
  simpa [variableChange_a₃,variableChange_a₄,variableChange_a₆,
    WeierstrassCurve.map,hr,ht,map_ofNat] using And.intro h3 (And.intro h4 h6)

open ValuativeRel
lemma bad_reduction_integral_translation {K : Type*} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W]
    (hb : ¬HasGoodReduction 𝒪[K] W) :
    ∃ r t : 𝒪[K], let V := VariableChange.mk 1 r 0 t • W.integralModel 𝒪[K]
      V.a₃ ∈ IsLocalRing.maximalIdeal 𝒪[K] ∧
      V.a₄ ∈ IsLocalRing.maximalIdeal 𝒪[K] ∧
      V.a₆ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  have hd := bad_reduction_discriminant W hb
  obtain ⟨r,t,h3,h4,h6⟩ := exists_translation_with_singular_coefficients
    (IsLocalRing.residue 𝒪[K]) (IsLocalRing.residue_surjective) (W.integralModel 𝒪[K]) hd
  exact ⟨r,t,(IsLocalRing.residue_eq_zero_iff _).mp h3,
    (IsLocalRing.residue_eq_zero_iff _).mp h4,(IsLocalRing.residue_eq_zero_iff _).mp h6⟩

end NT0187Singular

namespace NT0187Component
open WeierstrassCurve
variable {R : Type*} [CommRing R]

/-- Any affine point whose two coordinates are in I forces a₆ into I²,
provided a₃ and a₄ already lie in I. -/
lemma constant_mem_square_of_coordinates_mem (I : Ideal R) (W : WeierstrassCurve R)
    (h3 : W.a₃ ∈ I) (h4 : W.a₄ ∈ I) (x y : R)
    (hx : x ∈ I) (hy : y ∈ I) (he : W.toAffine.Equation x y) :
    W.a₆ ∈ I^2 := by
  have hx2 : x^2 ∈ I^2 := Ideal.pow_mem_pow hx 2
  have hy2 : y^2 ∈ I^2 := Ideal.pow_mem_pow hy 2
  have hxy : x*y ∈ I^2 := by simpa [pow_two] using Ideal.mul_mem_mul hx hy
  have h3y : W.a₃*y ∈ I^2 := by simpa [pow_two] using Ideal.mul_mem_mul h3 hy
  have h4x : W.a₄*x ∈ I^2 := by simpa [pow_two] using Ideal.mul_mem_mul h4 hx
  have hx3 : x^3 ∈ I^2 := by
    simpa [pow_succ,mul_comm] using (I^2).mul_mem_left x hx2
  have ha1 : W.a₁*x*y ∈ I^2 := by
    simpa [mul_assoc] using (I^2).mul_mem_left W.a₁ hxy
  have ha2 : W.a₂*x^2 ∈ I^2 := (I^2).mul_mem_left W.a₂ hx2
  have heq : W.a₆=y^2+W.a₁*x*y+W.a₃*y-x^3-W.a₂*x^2-W.a₄*x := by
    rw [Affine.equation_iff] at he
    linear_combination -he
  rw [heq]
  exact (I^2).sub_mem ((I^2).sub_mem ((I^2).sub_mem
    ((I^2).add_mem ((I^2).add_mem hy2 ha1) h3y) hx3) ha2) h4x

lemma no_point_above_singular_origin (I : Ideal R) (W : WeierstrassCurve R)
    (h3 : W.a₃ ∈ I) (h4 : W.a₄ ∈ I) (h6 : W.a₆ ∉ I^2)
    (x y : R) (he : W.toAffine.Equation x y) : x ∉ I ∨ y ∉ I := by
  by_contra! hh
  exact h6 (constant_mem_square_of_coordinates_mem I W h3 h4 x y hh.1 hh.2 he)

end NT0187Component

namespace NT0187Component
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The first component branch needs neither short form nor invertibility of 2 or 3. -/
lemma nonsingular_reduction_of_constant_not_mem_square (W : WeierstrassCurve R)
    (h3 : W.a₃ ∈ maximalIdeal R) (h4 : W.a₄ ∈ maximalIdeal R)
    (h6 : W.a₆ ∈ maximalIdeal R) (h6sq : W.a₆ ∉ (maximalIdeal R)^2)
    (x y : R) (he : W.toAffine.Equation x y) :
    (W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) := by
  by_contra hn
  have h3' : (W.map (residue R)).a₃=0 := (residue_eq_zero_iff _).mpr h3
  have h4' : (W.map (residue R)).a₄=0 := (residue_eq_zero_iff _).mpr h4
  have h6' : (W.map (residue R)).a₆=0 := (residue_eq_zero_iff _).mpr h6
  have heb : (W.map (residue R)).toAffine.Equation (residue R x) (residue R y) :=
    he.map (residue R)
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique
    (W.map (residue R)) h3' h4' h6' _ _ heb hn
  have hx' : x ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hx
  have hy' : y ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hy
  exact h6sq (constant_mem_square_of_coordinates_mem _ W h3 h4 x y hx' hy' he)

end NT0187Component

/- Finite inertia-field rank formulas adapted from Xavier Roblot's 2026
Mathlib NumberTheory/RamificationInertia/HilbertTheory.lean, Apache-2.0.
Replace finite residue quotients by the precise separability hypothesis. -/
namespace NT0187Ramification
open Ideal MulAction
attribute [local instance] Ideal.Quotient.field
variable (A K L : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Field K] [Field L] [Algebra K L] [Algebra A B]
    {p : Ideal A} (P : Ideal B) [p.IsMaximal] [P.IsMaximal] [P.LiesOver p]
    [FiniteDimensional K L] [MulSemiringAction Gal(L/K) B]
    [IsGaloisGroup Gal(L/K) A B] [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.Finite A B] [Module.IsTorsionFree A B]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (E : Type*) [Field E] [Algebra E L] [IsInertiaField K L P E]

include K P in
lemma inertiaField_rank_left (hp : p≠⊥) :
    Module.finrank E L=p.ramificationIdxIn B := by
  rw [←IsGaloisGroup.card_eq_finrank (inertia Gal(L/K) P) E L,
    card_inertia_eq_ramificationIdxIn p hp]

include P in
lemma inertiaField_rank_right [IsGalois K L] [Algebra K E] [IsScalarTower K E L]
    (hp : p≠⊥) : Module.finrank K E=(p.primesOver B).ncard*p.inertiaDegIn B := by
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  refine mul_left_injective₀ (b := Module.finrank E L) Module.finrank_pos.ne' ?_
  dsimp only
  rw [Module.finrank_mul_finrank, inertiaField_rank_left A K L P E hp, mul_assoc,
    mul_comm (p.inertiaDegIn B),
    ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn hp B Gal(L/K),
    IsGaloisGroup.card_eq_finrank Gal(L/K) K L]

include K P in
omit [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] in
lemma inertiaField_rank_left_of_perfect_residue [PerfectField (A ⧸ p)]
    (hp : p ≠ ⊥) : Module.finrank E L = p.ramificationIdxIn B :=
  inertiaField_rank_left A K L P E hp

end NT0187Ramification

namespace NT0187ComponentTwo
open WeierstrassCurve IsLocalRing Polynomial
variable {R : Type*} [CommRing R]

lemma tangent_numerator_not_mem_square (I : Ideal R) (W : WeierstrassCurve R)
    (h1 : W.a₁∈I) (h2 : W.a₂∈I) (h4 : W.a₄∉I^2)
    (x y : R) (hx : x∈I) (hy : y∈I) :
    3*x^2+2*W.a₂*x+W.a₄-W.a₁*y ∉ I^2 := by
  intro hn
  have hxx : 3*x^2∈I^2 := (I^2).mul_mem_left 3 (Ideal.pow_mem_pow hx 2)
  have hax : 2*W.a₂*x∈I^2 := by
    have hh : W.a₂*x∈I^2 := by simpa [pow_two] using Ideal.mul_mem_mul h2 hx
    simpa [mul_assoc] using (I^2).mul_mem_left 2 hh
  have hay : W.a₁*y∈I^2 := by simpa [pow_two] using Ideal.mul_mem_mul h1 hy
  apply h4
  have he : W.a₄=(3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)+W.a₁*y-3*x^2-2*W.a₂*x := by ring
  rw [he]
  exact (I^2).sub_mem ((I^2).sub_mem ((I^2).add_mem hn hay) hxx) hax

variable [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An integral root of a quadratic with both lower coefficients in m lies in m. -/
lemma slope_mem_maximal_of_double_x_mem (a b c : R) (ha : a∈maximalIdeal R)
    (hb : b∈maximalIdeal R) (hc : c∈maximalIdeal R) (s : K)
    (hs : s^2+algebraMap R K a*s-algebraMap R K b=algebraMap R K c) :
    ∃ t : R, algebraMap R K t=s ∧ t∈maximalIdeal R := by
  let p : R[X] := X^2+C a*X-C (b+c)
  have hp : p.Monic := by
    simpa [p,sub_eq_add_neg] using (Polynomial.isMonicOfDegree_add_add_two a (-(b+c))).monic
  have hroot : aeval s p=0 := by
    simp [p]
    linear_combination hs
  have hint : IsIntegral R s := ⟨p,hp,hroot⟩
  obtain ⟨t,ht⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=R) (K:=K)).mp hint
  refine ⟨t,ht,?_⟩
  have he : t^2+a*t-b=c := by
    apply (IsFractionRing.injective R K)
    simpa only [map_add,map_sub,map_mul,map_pow,ht] using hs
  have her := congrArg (residue R) he
  have ha0 : residue R a=0 := (residue_eq_zero_iff _).mpr ha
  have hb0 : residue R b=0 := (residue_eq_zero_iff _).mpr hb
  have hc0 : residue R c=0 := (residue_eq_zero_iff _).mpr hc
  have ht2 : (residue R t)^2=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,ha0,hb0,hc0,zero_mul,add_zero,sub_zero] using her
  exact (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero ht2)

noncomputable local instance : DecidableEq K := Classical.decEq _

lemma no_double_x_in_maximal (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∉(maximalIdeal R)^2)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hd : 2*y+W.a₁*x+W.a₃≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let D := 2*y+W.a₁*x+W.a₃
  let s : K := algebraMap R K N/algebraMap R K D
  have hD : D∈maximalIdeal R := (maximalIdeal R).add_mem
    ((maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_left 2 hy)
      ((maximalIdeal R).mul_mem_left W.a₁ hx)) h3
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        map_add,map_sub,map_mul,map_pow,map_ofNat]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y+W.a₁*x+W.a₃)=0
      simp only [map_add,map_mul,map_ofNat]
      dsimp [Affine.negY,WeierstrassCurve.map] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K (W.a₂+2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂] at he
    simp only [map_add,map_mul,map_ofNat]
    linear_combination -he
  obtain ⟨t,ht,hmt⟩ := slope_mem_maximal_of_double_x_mem W.a₁ (W.a₂+2*x) z h1
    ((maximalIdeal R).add_mem h2 ((maximalIdeal R).mul_mem_left 2 hx)) hz s hs
  have hNt : D*t=N := by
    apply (IsFractionRing.injective R K)
    rw [map_mul,ht]
    dsimp [s]
    field_simp
  have hn : N∈(maximalIdeal R)^2 := by
    rw [←hNt,pow_two]
    exact Ideal.mul_mem_mul hD hmt
  exact tangent_numerator_not_mem_square _ W h1 h2 h4 x y hx hy hn

end NT0187ComponentTwo

namespace NT0187ComponentTwo
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- In the order-one a₄ branch, any integral affine double of a point above
its singular origin has nonsingular reduction, in every residue characteristic. -/
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h4sq : W.a₄∉(maximalIdeal R)^2) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w := by
    apply (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp
    exact hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr h3) ((residue_eq_zero_iff _).mpr h4)
    ((residue_eq_zero_iff _).mpr h6) _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y+W.a₁*x+W.a₃≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_add,map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_double_x_in_maximal W h1 h2 h3 h4sq x y hx hy hd ⟨z,hzm,hcoord.symm⟩

end NT0187ComponentTwo

/- Minimality comparison adapted from Vasily Ilin, 2026, Apache-2.0,
MazurTorsion/EllipticCurve/MinimalModelScaling.lean. Integral-model transport
and the translated bad-reduction equivalence are new NT0187 proofs. -/
namespace NT0187Minimal
open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDiscreteValuationRing
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

lemma minimal_of_integral_change_same_discriminant_valuation
    (W : WeierstrassCurve K) [IsMinimal R W] (C : VariableChange K)
    (hC : WeierstrassCurve.IsIntegral R (C • W))
    (hd : valuation K (maximalIdeal R) (C • W).Δ=valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R (C • W) := by
  letI := hC
  have hbase : valuation_Δ_aux R (C • W)=valuation_Δ_aux R W := by
    apply Subtype.ext
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using hd
  refine ⟨⟨by simpa only [one_smul] using hC,?_⟩⟩
  intro D hD hleD
  have hDC : WeierstrassCurve.IsIntegral R ((D*C) • W) := by rwa [mul_smul]
  have hleW : valuation_Δ_aux R W ≤ valuation_Δ_aux R ((D*C) • W) := by
    rw [←hbase]
    simpa only [one_smul,mul_smul] using hleD
  have hge := WeierstrassCurve.IsMinimal.val_Δ_maximal.2 hDC (by
    simpa only [one_smul] using hleW)
  have hge' : valuation_Δ_aux R ((D*C) • W) ≤ valuation_Δ_aux R W := by
    simpa only [one_smul] using hge
  rw [←hbase] at hge'
  simpa only [one_smul,mul_smul] using hge'

lemma integral_variable_change (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]
    (C : VariableChange R) : WeierstrassCurve.IsIntegral R (C.map (algebraMap R K) • W) := by
  refine ⟨⟨C • W.integralModel R,?_⟩⟩
  change C.map (algebraMap R K) • W=(C • W.integralModel R).map (algebraMap R K)
  rw [←WeierstrassCurve.map_variableChange]
  exact congrArg (fun V => C.map (algebraMap R K) • V) (baseChange_integralModel_eq R W).symm

lemma integral_translation_isMinimal (W : WeierstrassCurve K) [IsMinimal R W]
    (r s t : R) : IsMinimal R ((VariableChange.mk 1 r s t).map (algebraMap R K) • W) := by
  apply minimal_of_integral_change_same_discriminant_valuation W _ (integral_variable_change W _)
  simp [WeierstrassCurve.variableChange_Δ,VariableChange.map]

lemma integralModel_of_integral_change (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange R) [IsMinimal R (C.map (algebraMap R K) • W)] :
    (C.map (algebraMap R K) • W).integralModel R=C • W.integralModel R := by
  apply (WeierstrassCurve.map_injective (IsFractionRing.injective R K))
  change ((C.map (algebraMap R K) • W).integralModel R).map (algebraMap R K)=
    (C • W.integralModel R).map (algebraMap R K)
  rw [←WeierstrassCurve.map_variableChange]
  exact (baseChange_integralModel_eq R _).trans
    (congrArg (fun V => C.map (algebraMap R K) • V) (baseChange_integralModel_eq R W).symm)

lemma translated_reduction (W : WeierstrassCurve K) [IsMinimal R W]
    (r s t : R) :
    let C := VariableChange.mk 1 r s t
    letI := integral_translation_isMinimal W r s t
    (C.map (algebraMap R K) • W).reduction R = C.map (residue R) • W.reduction R := by
  letI := integral_translation_isMinimal W r s t
  dsimp only
  rw [WeierstrassCurve.reduction,integralModel_of_integral_change]
  exact (WeierstrassCurve.map_variableChange ..).symm

lemma translation_good_reduction_iff (W : WeierstrassCurve K) [IsMinimal R W]
    (r s t : R) :
    HasGoodReduction R ((VariableChange.mk 1 r s t).map (algebraMap R K) • W) ↔
      HasGoodReduction R W := by
  letI := integral_translation_isMinimal W r s t
  constructor
  · intro h
    refine { goodReduction := ?_ }
    simpa [WeierstrassCurve.variableChange_Δ,VariableChange.map] using h.goodReduction
  · intro h
    refine { goodReduction := ?_ }
    simpa [WeierstrassCurve.variableChange_Δ,VariableChange.map] using h.goodReduction

end NT0187Minimal

namespace NT0187Minimal
open WeierstrassCurve ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] [PerfectField 𝓀[K]]

lemma exists_bad_minimal_normalization (W : WeierstrassCurve K)
    [IsMinimal 𝒪[K] W] (hb : ¬HasGoodReduction 𝒪[K] W) :
    ∃ r t : 𝒪[K], let C := (VariableChange.mk 1 r 0 t).map (algebraMap 𝒪[K] K)
      IsMinimal 𝒪[K] (C • W) ∧ ¬HasGoodReduction 𝒪[K] (C • W) ∧
      letI := integral_translation_isMinimal W r 0 t
      let V := (C • W).integralModel 𝒪[K]
      V.a₃∈IsLocalRing.maximalIdeal 𝒪[K] ∧
      V.a₄∈IsLocalRing.maximalIdeal 𝒪[K] ∧
      V.a₆∈IsLocalRing.maximalIdeal 𝒪[K] := by
  obtain ⟨r,t,hh⟩ := NT0187Singular.bad_reduction_integral_translation W hb
  refine ⟨r,t,integral_translation_isMinimal W r 0 t,?_,?_⟩
  · exact fun h => hb ((translation_good_reduction_iff W r 0 t).mp h)
  · letI := integral_translation_isMinimal W r 0 t
    dsimp only
    rw [integralModel_of_integral_change]
    exact hh

noncomputable local instance : DecidableEq 𝓀[K] := Classical.decEq _

noncomputable def translation_reduced_point_equiv (W : WeierstrassCurve K)
    [IsMinimal 𝒪[K] W] (r s t : 𝒪[K]) :
    letI := integral_translation_isMinimal W r s t
    (((VariableChange.mk 1 r s t).map (algebraMap 𝒪[K] K) • W).reduction 𝒪[K]).toAffine.Point ≃+
      (W.reduction 𝒪[K]).toAffine.Point := by
  letI := integral_translation_isMinimal W r s t
  exact (NT0187GeneralChange.Point.equivOfEq (translated_reduction W r s t)).trans
    (NT0187GeneralChange.Point.equivVariableChange (W.reduction 𝒪[K])
      ((VariableChange.mk 1 r s t).map (IsLocalRing.residue 𝒪[K])))

end NT0187Minimal

namespace NT0187CuspNormalization
open WeierstrassCurve
variable {F : Type*} [Field F] [PerfectField F]

lemma repeated_tangent_root (a b : F) (hd : a^2+4*b=0) :
    ∃ s : F, 2*s+a=0 ∧ b-s*a-s^2=0 := by
  by_cases h2 : (2:F)=0
  · letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
    have ha : a=0 := by
      have hh : a^2=0 := by linear_combination hd-2*b*h2
      exact eq_zero_of_pow_eq_zero hh
    obtain ⟨s,hs⟩ := (PerfectRing.bijective_frobenius (R:=F) (p:=2)).2 b
    change s^2=b at hs
    exact ⟨s,by simp [h2,ha],by rw [ha,hs]; ring⟩
  · refine ⟨-a/2,?_,?_⟩
    · field_simp; ring
    · field_simp
      linear_combination hd

lemma cusp_normal_form_at_origin (W : WeierstrassCurve F)
    (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆=0) (hc : W.c₄=0) :
    ∃ s : F, VariableChange.mk 1 0 s 0 • W=⟨0,0,0,0,0⟩ := by
  have hb : W.a₁^2+4*W.a₂=0 := by
    have hh : (W.a₁^2+4*W.a₂)^2=0 := by
      simpa [WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,h3,h4] using hc
    exact eq_zero_of_pow_eq_zero hh
  obtain ⟨s,hs1,hs2⟩ := repeated_tangent_root W.a₁ W.a₂ hb
  refine ⟨s,?_⟩
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,Units.val_one,inv_one,one_pow,one_mul,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,h3,h4,h6,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)]
  · linear_combination hs1
  · linear_combination hs2

end NT0187CuspNormalization

namespace NT0187CuspNormalization
open WeierstrassCurve

lemma exists_integral_cusp_normalization {R F : Type*} [CommRing R] [Field F]
    [PerfectField F] (f : R →+* F) (hf : Function.Surjective f)
    (W : WeierstrassCurve R) (hd : (W.map f).Δ=0) (hc : (W.map f).c₄=0) :
    ∃ C : VariableChange R, C.u=1 ∧ (C • W).map f=⟨0,0,0,0,0⟩ := by
  obtain ⟨x,y,he,hs⟩ := NT0187Singular.exists_singular_over_perfect_field (W.map f) hd
  obtain ⟨r,hr⟩ := hf x
  obtain ⟨t,ht⟩ := hf y
  let T : VariableChange R := ⟨1,r,0,t⟩
  have hT : (T • W).map f=VariableChange.mk 1 x 0 y • W.map f := by
    rw [←WeierstrassCurve.map_variableChange]
    congr 1
    ext <;> simp [T,VariableChange.map,hr,ht]
  obtain ⟨h3,h4,h6⟩ := NT0187Singular.translate_singular (W.map f) x y he hs
  have hcT : ((T • W).map f).c₄=0 := by
    rw [hT,WeierstrassCurve.variableChange_c₄]
    simpa using hc
  obtain ⟨s,hs⟩ := cusp_normal_form_at_origin ((T • W).map f)
    (hT.symm ▸ h3) (hT.symm ▸ h4) (hT.symm ▸ h6) hcT
  obtain ⟨sR,hsR⟩ := hf s
  let U : VariableChange R := ⟨1,0,sR,0⟩
  refine ⟨U*T,by simp [U,T,VariableChange.mul_def],?_⟩
  rw [mul_smul,←WeierstrassCurve.map_variableChange]
  have hU : U.map f=VariableChange.mk 1 0 s 0 := by
    ext <;> simp [U,VariableChange.map,hsR]
  rw [hU]
  exact hs

end NT0187CuspNormalization

namespace NT0187Minimal
open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

lemma integral_change_u_one_isMinimal (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange R) (hu : C.u=1) : IsMinimal R (C.map (algebraMap R K) • W) := by
  apply minimal_of_integral_change_same_discriminant_valuation W _ (integral_variable_change W C)
  simp [WeierstrassCurve.variableChange_Δ,VariableChange.map,hu]

lemma additive_reduction_c4_zero (W : WeierstrassCurve K) [hW : HasAdditiveReduction R W] :
    (W.reduction R).c₄=0 := by
  rw [WeierstrassCurve.reduction,WeierstrassCurve.map_c₄,residue_eq_zero_iff]
  apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal R) _).mp
  change valuation K (IsDiscreteValuationRing.maximalIdeal R)
    (algebraMap R K (W.integralModel R).c₄) < 1
  rw [integralModel_c₄_eq R W]
  exact hW.additiveReduction

lemma exists_additive_minimal_cusp_normalization [PerfectField (ResidueField R)]
    (W : WeierstrassCurve K) [hW : HasAdditiveReduction R W] :
    ∃ (C : VariableChange R) (hu : C.u=1), IsMinimal R (C.map (algebraMap R K) • W) ∧
      letI := integral_change_u_one_isMinimal W C hu
      (C.map (algebraMap R K) • W).reduction R=⟨0,0,0,0,0⟩ := by
  have hd : (W.reduction R).Δ=0 := by
    by_contra hn
    have hg : HasGoodReduction R W := (hasGoodReduction_iff_isElliptic_reduction R).mpr
      ((W.reduction R).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hn))
    exact hW.badReduction.ne hg.goodReduction
  obtain ⟨C,hu,hC⟩ := NT0187CuspNormalization.exists_integral_cusp_normalization
    (residue R) residue_surjective (W.integralModel R) hd (additive_reduction_c4_zero W)
  refine ⟨C,hu,integral_change_u_one_isMinimal W C hu,?_⟩
  letI := integral_change_u_one_isMinimal W C hu
  rw [WeierstrassCurve.reduction,integralModel_of_integral_change]
  exact hC

end NT0187Minimal


/- Coordinate integrality over an integrally closed domain and its fraction field.
The monic-polynomial argument generalizes the valuation-subring calculation
already in NT0187NOSPort (Greenberg/Stoll attribution retained above). -/
namespace NT0187CoordinateReduction
open WeierstrassCurve IsLocalRing Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]

lemma integral_y_of_integral_x (W : WeierstrassCurve R) (x : R) (y : K)
    (he : (W.map (algebraMap R K)).toAffine.Equation (algebraMap R K x) y) :
    ∃ z : R, algebraMap R K z=y := by
  let p : R[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have hp : p.Monic := by dsimp [p]; monicity!
  have hr : aeval y p=0 := by
    rw [Affine.equation_iff] at he
    simp [p]
    simp only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆] at he
    linear_combination he
  exact (IsIntegrallyClosed.isIntegral_iff (R:=R) (K:=K)).mp ⟨p,hp,hr⟩

lemma integral_x_of_integral_y (W : WeierstrassCurve R) (x : K) (y : R)
    (he : (W.map (algebraMap R K)).toAffine.Equation x (algebraMap R K y)) :
    ∃ z : R, algebraMap R K z=x := by
  let p : R[X] := X^3+C W.a₂*X^2+C (W.a₄-W.a₁*y)*X+C (W.a₆-y^2-W.a₃*y)
  have hp : p.Monic := by dsimp [p]; monicity!
  have hr : aeval x p=0 := by
    rw [Affine.equation_iff] at he
    simp [p]
    simp only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆] at he
    linear_combination -he
  exact (IsIntegrallyClosed.isIntegral_iff (R:=R) (K:=K)).mp ⟨p,hp,hr⟩

variable [IsLocalRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- Integral affine representatives must reduce nonsingularly. Points without
integral affine coordinates, as well as infinity, are in the reduction domain. -/
def HasNonsingularReduction (W : WeierstrassCurve R) :
    (W.map (algebraMap R K)).toAffine.Point → Prop
  | .zero => True
  | .some x y _ => ∀ z w : R, algebraMap R K z=x → algebraMap R K w=y →
      (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w)

/-- The coordinate reduction function on the actual nonsingular-reduction domain.
This definition does not assert additivity. -/
noncomputable def reduction (W : WeierstrassCurve R)
    (P : {P : (W.map (algebraMap R K)).toAffine.Point // HasNonsingularReduction W P}) :
    (W.map (residue R)).toAffine.Point := by
  classical
  rcases P with ⟨_ | ⟨x,y,h⟩,hred⟩
  · exact 0
  · by_cases hi : ∃ z : R, algebraMap R K z=x
    · let z := Classical.choose hi
      have hz : algebraMap R K z=x := Classical.choose_spec hi
      have hy := integral_y_of_integral_x W z y (hz.symm ▸ h.1)
      let w := Classical.choose hy
      have hw : algebraMap R K w=y := Classical.choose_spec hy
      exact .some _ _ (hred z w hz hw)
    · exact 0

lemma integral_representatives (W : WeierstrassCurve R) (x y : K)
    (he : (W.map (algebraMap R K)).toAffine.Equation x y) :
    (∃ z : R, algebraMap R K z=x) ↔ (∃ w : R, algebraMap R K w=y) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact integral_y_of_integral_x W z y he
  · rintro ⟨w,rfl⟩
    exact integral_x_of_integral_y W x w he


lemma reduction_some (W : WeierstrassCurve R) (z w : R)
    (h : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (hr : HasNonsingularReduction W (.some _ _ h)) :
    reduction W ⟨.some _ _ h,hr⟩ = .some _ _ (hr z w rfl rfl) := by
  unfold reduction
  dsimp only
  split
  · rename_i hi
    rw [Affine.Point.some.injEq]
    constructor
    · congr 1
      exact (IsFractionRing.injective R K) (Classical.choose_spec hi)
    · congr 1
      apply (IsFractionRing.injective R K)
      exact Classical.choose_spec (integral_y_of_integral_x W (Classical.choose hi)
        (algebraMap R K w) ((Classical.choose_spec hi).symm ▸ h.1))
  · rename_i hi
    exact (hi ⟨z,rfl⟩).elim


lemma reduction_some_eq_zero_iff (W : WeierstrassCurve R) (x y : K)
    (h : (W.map (algebraMap R K)).toAffine.Nonsingular x y)
    (hr : HasNonsingularReduction W (.some x y h)) :
    reduction W ⟨.some x y h,hr⟩=0 ↔ ¬∃ z : R, algebraMap R K z=x := by
  constructor
  · intro he hi
    obtain ⟨z,hz⟩ := hi
    obtain ⟨w,hw⟩ := integral_y_of_integral_x W z y (hz.symm ▸ h.1)
    subst x
    subst y
    rw [reduction_some] at he
    exact Affine.Point.some_ne_zero _ he
  · intro hi
    unfold reduction
    dsimp only
    rw [dif_neg hi]

lemma reduction_zero (W : WeierstrassCurve R) :
    reduction (K:=K) W ⟨0,show HasNonsingularReduction (K:=K) W 0 from trivial⟩=0 := rfl

lemma hasNonsingularReduction_neg (W : WeierstrassCurve R)
    (P : (W.map (algebraMap R K)).toAffine.Point) (hr : HasNonsingularReduction W P) :
    HasNonsingularReduction W (-P) := by
  cases P with
  | zero => trivial
  | some x y h =>
    rw [Affine.Point.neg_some]
    intro z w hz hw
    let v := W.toAffine.negY z w
    have hv : algebraMap R K v=y := by
      dsimp only [v]
      rw [←Affine.map_negY,hz,hw,Affine.negY_negY]
    have hh := hr z v hz hv
    apply (Affine.nonsingular_neg _ _).mp
    simpa only [v,←Affine.map_negY,Affine.negY_negY] using hh


lemma reduction_neg (W : WeierstrassCurve R)
    (P : (W.map (algebraMap R K)).toAffine.Point) (hr : HasNonsingularReduction W P) :
    reduction W ⟨-P,hasNonsingularReduction_neg W P hr⟩ = -reduction W ⟨P,hr⟩ := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hi : ∃ z : R, algebraMap R K z=x
    · obtain ⟨z,rfl⟩ := hi
      obtain ⟨w,rfl⟩ := integral_y_of_integral_x W z y h.1
      have hn : -(Affine.Point.some _ _ h) =
          Affine.Point.some (algebraMap R K z) (algebraMap R K (W.toAffine.negY z w))
            (by rw [←Affine.map_negY]; exact (Affine.nonsingular_neg _ _).mpr h) := by
        simp only [Affine.Point.neg_some,Affine.Point.some.injEq,true_and]
        exact Affine.map_negY (algebraMap R K) z w
      rw [show reduction W ⟨.some _ _ h,hr⟩ = _ from reduction_some W z w h hr]
      simp only [hn]
      simp only [reduction_some,Affine.Point.neg_some,Affine.Point.some.injEq,
        true_and,Affine.map_negY]
    · have hzero := (reduction_some_eq_zero_iff W x y h hr).mpr hi
      rw [hzero,neg_zero]
      apply (reduction_some_eq_zero_iff W x _ _ _).mpr hi

end NT0187CoordinateReduction


namespace NT0187CoordinateReduction
open WeierstrassCurve IsLocalRing Affine
variable {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- The first coefficient branch places EVERY fraction-field point in the
actual coordinate-reduction domain, including points without integral coordinates. -/
lemma all_points_reduce_nonsingular_of_constant_not_mem_square (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R) (h6sq : W.a₆∉(maximalIdeal R)^2)
    (P : (W.map (algebraMap R K)).toAffine.Point) : HasNonsingularReduction W P := by
  cases P with
  | zero => trivial
  | some x y h =>
    intro z w hz hw
    apply NT0187Component.nonsingular_reduction_of_constant_not_mem_square
      W h3 h4 h6 h6sq z w
    apply (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp
    simpa only [hz,hw] using h.1

/-- In the order-one a₄ branch the double of an integral point above the
singular origin always belongs to the coordinate-reduction domain.
There is no integrality hypothesis on the double. -/
lemma double_above_origin_reduces_nonsingular (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h4sq : W.a₄∉(maximalIdeal R)^2) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187ComponentTwo.doubled_integral_point_nonsingular W h1 h2 h3 h4 h4sq h6
      x y hx hy hP z w hQ' he'

end NT0187CoordinateReduction


namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- The actual coordinate reduction function has no torsion of residue-invertible
order in its zero fiber, for ANY integral Weierstrass equation with elliptic generic
fiber. No good-reduction hypothesis is used. Additivity is a separate assertion. -/
lemma coordinate_reduction_kernel_torsion_free (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (n : ℕ) (hn : IsUnit (n : A))
    (P : {P : (W.map (algebraMap A K)).toAffine.Point // HasNonsingularReduction W P})
    (hred : reduction W P=0) (htors : n • P.val=0) : P.val=0 := by
  have hnear : nosNear (W.map (algebraMap A K)) A P.val := by
    rcases P with ⟨_ | ⟨x,y,h⟩,hr⟩
    · trivial
    · change x∉A
      intro hx
      exact (reduction_some_eq_zero_iff W x y h hr).mp hred ⟨⟨x,hx⟩,rfl⟩
  exact nos_no_torsion (W.map (algebraMap A K)) A
    W.a₁.property W.a₂.property W.a₃.property W.a₄.property W.a₆.property n
    ⟨(n:A),by simp,hn⟩ hnear htors

lemma coordinate_reduction_kernel_torsion_free_of_residue_nonzero
    (W : WeierstrassCurve A) [(W.map (algebraMap A K)).IsElliptic]
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField A)≠0)
    (P : {P : (W.map (algebraMap A K)).toAffine.Point // HasNonsingularReduction W P})
    (hred : reduction W P=0) (htors : n • P.val=0) : P.val=0 := by
  apply coordinate_reduction_kernel_torsion_free A W n _ P hred htors
  apply (IsLocalRing.residue_ne_zero_iff_isUnit (n:A)).mp
  simpa only [map_natCast] using hn

end NT0187NOSPort


namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction IsLocalRing
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma formal_near_neg (W : WeierstrassCurve K)
    {P : W.toAffine.Point} (hP : nosNear W A P) : nosNear W A (-P) := by
  cases P with
  | zero => trivial
  | some x y h => simpa only [Affine.Point.neg_some,nosNear] using hP

lemma formal_near_add (W : WeierstrassCurve K) [W.IsElliptic]
    (ha₁ : W.a₁∈A) (ha₂ : W.a₂∈A) (ha₃ : W.a₃∈A)
    (ha₄ : W.a₄∈A) (ha₆ : W.a₆∈A)
    {P Q : W.toAffine.Point} (hP : nosNear W A P) (hQ : nosNear W A Q) :
    nosNear W A (P+Q) := by
  by_cases hp : P=0
  · simpa only [hp,zero_add] using hQ
  by_cases hq : Q=0
  · simpa only [hq,add_zero] using hP
  have hpos : ∀ T : W.toAffine.Point, nosNear W A T → T≠0 →
      0<A.valuation (nosZ W T) := by
    intro T ht hne
    cases T with
    | zero => exact (hne rfl).elim
    | some x y h =>
      obtain ⟨hy,_,_⟩ := nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ ht h.1
      apply A.valuation.pos_iff.mpr
      exact div_ne_zero (neg_ne_zero.mpr (fun hx => ht (hx ▸ A.zero_mem))) hy
  by_cases hle : A.valuation (nosZ W Q)≤A.valuation (nosZ W P)
  · exact (nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hQ (hpos P hP hp) rfl hle).1
  · rw [add_comm]
    exact (nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hQ hP (hpos Q hQ hq) rfl
      (le_of_not_ge hle)).1

/-- The ACTUAL formal kernel, with subgroup closure supplied by the formal
parameter estimates, without good reduction or discrete-value assumptions. -/
def formalKernel (W : WeierstrassCurve A) [(W.map (algebraMap A K)).IsElliptic] :
    AddSubgroup (W.map (algebraMap A K)).toAffine.Point where
  carrier := nosNear (W.map (algebraMap A K)) A
  zero_mem' := trivial
  add_mem' := formal_near_add A _ W.a₁.property W.a₂.property W.a₃.property W.a₄.property W.a₆.property
  neg_mem' := formal_near_neg A _

lemma formalKernel_torsion_free (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (n : ℕ) (hn : IsUnit (n:A))
    {P : (W.map (algebraMap A K)).toAffine.Point} (hP : P∈formalKernel A W)
    (ht : n • P=0) : P=0 :=
  nos_no_torsion _ A W.a₁.property W.a₂.property W.a₃.property W.a₄.property W.a₆.property
    n ⟨(n:A),by simp,hn⟩ hP ht

lemma partial_unit_of_nonsingular_reduction (W : WeierstrassCurve A) (x y : A)
    (h : (W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y)) :
    (∃t:A, (t:K)=(W.map (algebraMap A K)).a₁*(y:K)-
      (3*(x:K)^2+2*(W.map (algebraMap A K)).a₂*(x:K)+(W.map (algebraMap A K)).a₄) ∧ IsUnit t) ∨
    ∃t:A, (t:K)=2*(y:K)+(W.map (algebraMap A K)).a₁*(x:K)+
      (W.map (algebraMap A K)).a₃ ∧ IsUnit t := by
  rcases ((Affine.nonsingular_iff' ..).mp h).2 with hx | hy
  · left
    refine ⟨W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄),by rfl,?_⟩
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₄] using hx
  · right
    refine ⟨2*y+W.a₁*x+W.a₃,by rfl,?_⟩
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,map_mul,map_ofNat,WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃] using hy

end NT0187NOSPort


/- The secant/tangent congruence calculation below adapts the already inlined
Greenberg/Stoll NOS proof: the local unit derivative is obtained from the
nonsingular point itself, rather than from good reduction of the entire curve. -/
namespace NT0187NOSPort
lemma secant_slope_of_partial_unit {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {x₁ y₁ x₂ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂)
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hx : x₁ ≠ x₂) (hxc : A.valuation (x₂ - x₁) < 1)
    (hyc : A.valuation (y₂ - y₁) < 1)
    (hunit : (∃ t : A, (t:K)=W.a₁*y₁-(3*x₁^2+2*W.a₂*x₁+W.a₄) ∧ IsUnit t) ∨
      ∃ t : A, (t:K)=2*y₁+W.a₁*x₁+W.a₃ ∧ IsUnit t) :
    1 < A.valuation
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) := by
  let v := A.valuation
  let N := -(y₂ + y₁ + W.a₁ * x₂ + W.a₃)
  let M := W.a₁ * y₁ -
    (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄)
  let fX := W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)
  let fY := 2 * y₁ + W.a₁ * x₁ + W.a₃
  have ha₁v : v W.a₁ ≤ 1 := (A.valuation_le_one_iff W.a₁).mpr ha₁
  have hdx0 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hslope : WeierstrassCurve.Affine.slope W x₁ x₂ y₁
      (WeierstrassCurve.Affine.negY W x₂ y₂) = N / (x₂ - x₁) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [N, WeierstrassCurve.Affine.negY]
    field_simp [hdx0, sub_ne_zero.mpr hx]
    ring
  rcases hunit with hXu | hYu
  · obtain ⟨t, ht, htunit⟩ := hXu
    have hfX : v fX = 1 := by
      change v (W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    have hfactor : x₂ + 2 * x₁ + W.a₂ ∈ A :=
      A.toSubring.add_mem
        (A.toSubring.add_mem hx₂ (A.toSubring.mul_mem (natCast_mem A 2) hx₁)) ha₂
    have hfactorv : v (x₂ + 2 * x₁ + W.a₂) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr hfactor
    have hMerr : v (M - fX) < 1 := by
      rw [show M - fX = -(x₂ - x₁) * (x₂ + 2 * x₁ + W.a₂) by
        simp only [M, fX]
        ring,
        v.map_mul, v.map_neg]
      exact mul_lt_one_of_lt_of_le hxc hfactorv
    have hM : v M = 1 := by
      calc
        v M = v fX := v.map_eq_of_sub_lt (by rwa [hfX])
        _ = 1 := hfX
    have hM0 : M ≠ 0 := by
      apply v.ne_zero_iff.mp
      rw [hM]
      exact one_ne_zero
    have halt := nos_secant_alternative W h₁ h₂
    change (y₂ - y₁) * N = (x₂ - x₁) * M at halt
    have hdy0 : y₂ - y₁ ≠ 0 := by
      intro hdy
      rw [hdy, zero_mul] at halt
      exact (mul_ne_zero hdx0 hM0) halt.symm
    have hratio : N / (x₂ - x₁) = M / (y₂ - y₁) := by
      apply (div_eq_div_iff hdx0 hdy0).mpr
      rw [mul_comm N, halt, mul_comm]
    rw [hslope, hratio, v.map_div, hM]
    exact (one_lt_div₀ (v.pos_iff.mpr hdy0)).mpr hyc
  · obtain ⟨t, ht, htunit⟩ := hYu
    have hfY : v fY = 1 := by
      change v (2 * y₁ + W.a₁ * x₁ + W.a₃) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    have ha₁dx : v (W.a₁ * (x₂ - x₁)) < 1 := by
      rw [v.map_mul]
      exact mul_lt_of_le_one_of_lt ha₁v hxc
    have hNerr : v (N - (-fY)) < 1 := by
      rw [show N - (-fY) = -(y₂ - y₁) - W.a₁ * (x₂ - x₁) by
        simp only [N, fY]
        ring]
      exact v.map_sub_lt ((v.map_neg _).trans_lt hyc) ha₁dx
    have hN : v N = 1 := by
      calc
        v N = v (-fY) := v.map_eq_of_sub_lt (by
          rw [v.map_neg, hfY]
          exact hNerr)
        _ = 1 := by rw [v.map_neg, hfY]
    rw [hslope, v.map_div, hN]
    exact (one_lt_div₀ (v.pos_iff.mpr hdx0)).mpr hxc

lemma tangent_slope_of_partial_unit {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {x y₁ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x y₂)
    (hx : x ∈ A) (hy₁ : y₁ ∈ A) (hyne : y₁ ≠ y₂)
    (hyc : A.valuation (y₂ - y₁) < 1)
    (hunit : (∃ t : A, (t:K)=W.a₁*y₁-(3*x^2+2*W.a₂*x+W.a₄) ∧ IsUnit t) ∨
      ∃ t : A, (t:K)=2*y₁+W.a₁*x+W.a₃ ∧ IsUnit t) :
    1 < A.valuation (WeierstrassCurve.Affine.slope W x x y₁ y₁) := by
  let v := A.valuation
  let fX := W.a₁ * y₁ - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  let fY := 2 * y₁ + W.a₁ * x + W.a₃
  have hrel : y₁ = WeierstrassCurve.Affine.negY W x y₂ := by
    by_contra hrel
    exact hyne (WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hrel)
  have hrel' : WeierstrassCurve.Affine.negY W x y₁ = y₂ := by
    rw [hrel, WeierstrassCurve.Affine.negY_negY]
  have hyself : y₁ ≠ WeierstrassCurve.Affine.negY W x y₁ := by
    rwa [hrel']
  have hdeneq : fY = y₁ - WeierstrassCurve.Affine.negY W x y₁ := by
    simp only [fY, WeierstrassCurve.Affine.negY]
    ring
  have hden : v fY < 1 := by
    rw [hdeneq, hrel', v.map_sub_swap]
    exact hyc
  have hden0 : fY ≠ 0 := by
    rw [hdeneq, hrel']
    exact sub_ne_zero.mpr hyne
  rcases hunit with hXu | hYu
  · obtain ⟨t, ht, htunit⟩ := hXu
    have hfX : v fX = 1 := by
      change v (W.a₁ * y₁ - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hyself,
      WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY]
    change 1 < v (-fX / fY)
    rw [v.map_div, v.map_neg, hfX]
    exact (one_lt_div₀ (v.pos_iff.mpr hden0)).mpr hden
  · obtain ⟨t, ht, htunit⟩ := hYu
    have hfY : v fY = 1 := by
      change v (2 * y₁ + W.a₁ * x + W.a₃) = 1
      rw [← ht]
      exact (A.valuation_eq_one_iff t).mp htunit
    rw [hfY] at hden
    exact (lt_irrefl 1 hden).elim

lemma congruent_sub_near_of_partial_unit {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {x₁ y₁ x₂ y₂ : K} {hp₁ : WeierstrassCurve.Affine.Nonsingular W x₁ y₁}
    {hp₂ : WeierstrassCurve.Affine.Nonsingular W x₂ y₂}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ A)
    (hxc : A.valuation (x₂ - x₁) < 1) (hyc : A.valuation (y₂ - y₁) < 1)
    (hunit : (∃ t : A, (t:K)=W.a₁*y₁-(3*x₁^2+2*W.a₂*x₁+W.a₄) ∧ IsUnit t) ∨
      ∃ t : A, (t:K)=2*y₁+W.a₁*x₁+W.a₃ ∧ IsUnit t) :
    nosNear W A
      (WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ -
        WeierstrassCurve.Affine.Point.some x₂ y₂ hp₂) := by
  by_cases hsame : x₁ = x₂ ∧ y₁ = y₂
  · obtain ⟨rfl, rfl⟩ := hsame
    simp only [sub_self]
    trivial
  by_cases hx : x₁ = x₂
  · subst x₂
    have hyne : y₁ ≠ y₂ := fun hy ↦ hsame ⟨rfl, hy⟩
    have hrel : y₁ = WeierstrassCurve.Affine.negY W x₁ y₂ := by
      by_contra hrel
      exact hyne (WeierstrassCurve.Affine.Y_eq_of_Y_ne hp₁.1 hp₂.1 rfl hrel)
    have hrel' : WeierstrassCurve.Affine.negY W x₁ y₁ = y₂ := by
      rw [hrel, WeierstrassCurve.Affine.negY_negY]
    have hyself : y₁ ≠ WeierstrassCurve.Affine.negY W x₁ y₁ := by
      rwa [hrel']
    have hneg : -WeierstrassCurve.Affine.Point.some x₁ y₂ hp₂ =
        WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
      exact hrel.symm
    rw [sub_eq_add_neg, hneg,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyself]
    change WeierstrassCurve.Affine.addX W x₁ x₁
      (WeierstrassCurve.Affine.slope W x₁ x₁ y₁ y₁) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₁
    exact tangent_slope_of_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hp₁.1 hp₂.1
      hx₁ hy₁ hyne hyc hunit
  · rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    change WeierstrassCurve.Affine.addX W x₁ x₂
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₂
    exact secant_slope_of_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hp₁.1 hp₂.1
      hx₁ hy₁ hx₂ hx hxc hyc hunit


end NT0187NOSPort


namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction IsLocalRing
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma coordinate_reduction_zero_iff_formalKernel (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (P : {P : (W.map (algebraMap A K)).toAffine.Point // HasNonsingularReduction W P}) :
    reduction W P=0 ↔ P.val∈formalKernel A W := by
  rcases P with ⟨_ | ⟨x,y,h⟩,hr⟩
  · constructor <;> intro hh
    · trivial
    · rfl
  · rw [reduction_some_eq_zero_iff]
    change (¬∃ z:A, (z:K)=x) ↔ x∉A
    constructor
    · intro hh hx
      exact hh ⟨⟨x,hx⟩,rfl⟩
    · rintro hh ⟨z,hz⟩
      exact hh (hz ▸ z.property)

/-- Equal values of the ACTUAL coordinate reduction function differ by the
ACTUAL formal subgroup. This does not assume additivity of reduction. -/
lemma coordinate_reduction_sub_mem_formalKernel_of_eq (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (P Q : {P : (W.map (algebraMap A K)).toAffine.Point // HasNonsingularReduction W P})
    (he : reduction W P=reduction W Q) : P.val-Q.val∈formalKernel A W := by
  by_cases hz : reduction W P=0
  · exact (formalKernel A W).sub_mem
      ((coordinate_reduction_zero_iff_formalKernel A W P).mp hz)
      ((coordinate_reduction_zero_iff_formalKernel A W Q).mp (he.symm.trans hz))
  rcases P with ⟨_ | ⟨x₁,y₁,h₁⟩,hr₁⟩
  · exact (hz rfl).elim
  rcases Q with ⟨_ | ⟨x₂,y₂,h₂⟩,hr₂⟩
  · exact (hz he).elim
  have hx₁ : ∃z:A, (z:K)=x₁ := by
    by_contra hi
    exact hz ((reduction_some_eq_zero_iff W x₁ y₁ h₁ hr₁).mpr hi)
  have hx₂ : ∃z:A, (z:K)=x₂ := by
    by_contra hi
    exact hz (he.trans ((reduction_some_eq_zero_iff W x₂ y₂ h₂ hr₂).mpr hi))
  obtain ⟨z₁,rfl⟩ := hx₁
  obtain ⟨w₁,rfl⟩ := integral_y_of_integral_x W z₁ y₁ h₁.1
  obtain ⟨z₂,rfl⟩ := hx₂
  obtain ⟨w₂,rfl⟩ := integral_y_of_integral_x W z₂ y₂ h₂.1
  have hcoordEq := (reduction_some W z₁ w₁ h₁ hr₁).symm.trans
    (he.trans (reduction_some W z₂ w₂ h₂ hr₂))
  have hc := Affine.Point.some.inj hcoordEq
  have hxc : A.valuation ((z₂:K)-(z₁:K))<1 := by
    have hm : z₂-z₁∈maximalIdeal A := by
      rw [←residue_eq_zero_iff,map_sub,hc.1,sub_self]
    exact A.mem_nonunits_iff.mp (A.coe_mem_nonunits_iff.mpr hm)
  have hyc : A.valuation ((w₂:K)-(w₁:K))<1 := by
    have hm : w₂-w₁∈maximalIdeal A := by
      rw [←residue_eq_zero_iff,map_sub,hc.2,sub_self]
    exact A.mem_nonunits_iff.mp (A.coe_mem_nonunits_iff.mpr hm)
  exact congruent_sub_near_of_partial_unit (W.map (algebraMap A K)) A
    W.a₁.property W.a₂.property W.a₃.property W.a₄.property W.a₆.property
    z₁.property w₁.property z₂.property w₂.property hxc hyc
    (partial_unit_of_nonsingular_reduction A W z₁ w₁ (hr₁ z₁ w₁ rfl rfl))

/-- Injectivity of actual coordinate reduction on residue-invertible torsion,
including singular special fibers; additivity of reduction is not an input. -/
lemma coordinate_reduction_injective_on_torsion (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (n : ℕ) (hn : IsUnit (n:A)) :
    Set.InjOn (fun P : {P : (W.map (algebraMap A K)).toAffine.Point //
      HasNonsingularReduction W P} => reduction W P) {P | n • P.val=0} := by
  intro P hP Q hQ he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply formalKernel_torsion_free A W n hn (coordinate_reduction_sub_mem_formalKernel_of_eq A W P Q he)
  rw [nsmul_sub,hP,hQ,sub_self]

end NT0187NOSPort

namespace NT0187IntegralSlope
open WeierstrassCurve IsLocalRing
variable {R K : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
noncomputable local instance : DecidableEq (ResidueField R) := Classical.decEq _

lemma quotient_of_unit (a d : R) (hd : IsUnit d) :
    ∃l:R, algebraMap R K l=algebraMap R K a/algebraMap R K d ∧
      residue R l=residue R a/residue R d := by
  obtain ⟨u,rfl⟩ := hd
  refine ⟨a*(↑u⁻¹:R),?_,?_⟩ <;> simp only [map_mul,map_units_inv,div_eq_mul_inv]

lemma secant_identity (W : WeierstrassCurve R) (x₁ y₁ x₂ y₂ : R)
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) :
    (y₁-y₂)*(y₂+y₁+W.a₁*x₂+W.a₃)=
      (x₁-x₂)*(x₂^2+x₂*x₁+x₁^2+W.a₂*(x₂+x₁)+W.a₄-W.a₁*y₁) := by
  rw [Affine.equation_iff] at h₁ h₂
  linear_combination h₁-h₂

/-- The chord/tangent slope is integral and specializes correctly whenever the
reduced source points are not opposite. Valid for singular special fibers. -/
lemma exists_integral_slope (W : WeierstrassCurve R) (x₁ y₁ x₂ y₂ : R)
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hne : ¬(residue R x₁=residue R x₂ ∧ residue R y₁=
      (W.map (residue R)).toAffine.negY (residue R x₂) (residue R y₂))) :
    ∃l:R, algebraMap R K l=(W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x₁) (algebraMap R K x₂) (algebraMap R K y₁) (algebraMap R K y₂) ∧
      residue R l=(W.map (residue R)).toAffine.slope
        (residue R x₁) (residue R x₂) (residue R y₁) (residue R y₂) := by
  by_cases hx : residue R x₁=residue R x₂
  · have hy : residue R y₁≠(W.map (residue R)).toAffine.negY (residue R x₂) (residue R y₂) :=
      fun hh => hne ⟨hx,hh⟩
    have hyy : residue R y₁=residue R y₂ :=
      Affine.Y_eq_of_Y_ne (h₁.map (residue R)) (h₂.map (residue R)) hx hy
    let N := y₂+y₁+W.a₁*x₂+W.a₃
    let M := x₂^2+x₂*x₁+x₁^2+W.a₂*(x₂+x₁)+W.a₄-W.a₁*y₁
    have hN : IsUnit N := by
      apply (residue_ne_zero_iff_isUnit N).mp
      intro hh
      apply hy
      simp only [N,map_add,map_mul] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      linear_combination hh
    obtain ⟨l,hlK,hlR⟩ := quotient_of_unit (K:=K) M N hN
    refine ⟨l,hlK.trans ?_,hlR.trans ?_⟩
    · have hyK : algebraMap R K y₁≠(W.map (algebraMap R K)).toAffine.negY
          (algebraMap R K x₂) (algebraMap R K y₂) := by
        intro he
        have heR : y₁=W.toAffine.negY x₂ y₂ := (IsFractionRing.injective R K)
          (he.trans (Affine.map_negY (algebraMap R K) x₂ y₂))
        apply hy
        exact (congrArg (residue R) heR).trans (Affine.map_negY (residue R) x₂ y₂).symm
      by_cases hxK : algebraMap R K x₁=algebraMap R K x₂
      · have hyyK := Affine.Y_eq_of_Y_ne (h₁.map (algebraMap R K))
          (h₂.map (algebraMap R K)) hxK hyK
        rw [Affine.slope_of_Y_ne hxK hyK]
        simp only [M,N,map_sub,map_add,map_mul,map_pow,WeierstrassCurve.map_a₁,
          WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY]
        rw [←hxK,←hyyK]
        congr 1 <;> ring
      · rw [Affine.slope_of_X_ne hxK]
        apply (div_eq_div_iff (hN.map (algebraMap R K)).ne_zero (sub_ne_zero.mpr hxK)).mpr
        have he := congrArg (algebraMap R K) (secant_identity W x₁ y₁ x₂ y₂ h₁ h₂)
        change algebraMap R K M*(algebraMap R K x₁-algebraMap R K x₂)=
          (algebraMap R K y₁-algebraMap R K y₂)*algebraMap R K N
        simpa only [M,N,map_sub,map_mul,mul_comm] using he.symm
    · rw [Affine.slope_of_Y_ne hx hy]
      simp only [M,N,map_sub,map_add,map_mul,map_pow,WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY]
      rw [←hx,←hyy]
      congr 1 <;> ring
  · have hd : IsUnit (x₁-x₂) := (residue_ne_zero_iff_isUnit _).mp (by
      simpa only [map_sub] using sub_ne_zero.mpr hx)
    obtain ⟨l,hlK,hlR⟩ := quotient_of_unit (K:=K) (y₁-y₂) (x₁-x₂) hd
    have hxK : algebraMap R K x₁≠algebraMap R K x₂ := by
      intro hh
      exact hx (congrArg (residue R) ((IsFractionRing.injective R K) hh))
    refine ⟨l,?_,?_⟩
    · simpa only [map_sub,Affine.slope_of_X_ne hxK] using hlK
    · simpa only [map_sub,Affine.slope_of_X_ne hx] using hlR

end NT0187IntegralSlope

namespace NT0187IntegralSlope
open WeierstrassCurve IsLocalRing Affine
variable {R K : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
noncomputable local instance : DecidableEq (ResidueField R) := Classical.decEq _

lemma sum_integral_of_reduced_ne_neg (W : WeierstrassCurve R) (x₁ y₁ x₂ y₂ : R)
    (h₁ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₁) (algebraMap R K y₁))
    (h₂ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₂) (algebraMap R K y₂))
    (hne : ¬(residue R x₁=residue R x₂ ∧ residue R y₁=
      (W.map (residue R)).toAffine.negY (residue R x₂) (residue R y₂))) :
    ∃x y:R, ∃h : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y),
      Point.some _ _ h₁+Point.some _ _ h₂=Point.some _ _ h ∧
      residue R x=(W.map (residue R)).toAffine.addX (residue R x₁) (residue R x₂)
        ((W.map (residue R)).toAffine.slope (residue R x₁) (residue R x₂) (residue R y₁) (residue R y₂)) ∧
      residue R y=(W.map (residue R)).toAffine.addY (residue R x₁) (residue R x₂) (residue R y₁)
        ((W.map (residue R)).toAffine.slope (residue R x₁) (residue R x₂) (residue R y₁) (residue R y₂)) := by
  have he₁ := (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x₁ y₁
    (IsFractionRing.injective R K)).mp h₁.1
  have he₂ := (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x₂ y₂
    (IsFractionRing.injective R K)).mp h₂.1
  obtain ⟨l,hlK,hlR⟩ := exists_integral_slope (K:=K) W x₁ y₁ x₂ y₂ he₁ he₂ hne
  have hlocal : ¬(algebraMap R K x₁=algebraMap R K x₂ ∧ algebraMap R K y₁=
      (W.map (algebraMap R K)).toAffine.negY (algebraMap R K x₂) (algebraMap R K y₂)) := by
    rintro ⟨hx,hy⟩
    apply hne
    refine ⟨congrArg (residue R) ((IsFractionRing.injective R K) hx),?_⟩
    have hyR : y₁=W.toAffine.negY x₂ y₂ := (IsFractionRing.injective R K)
      (hy.trans (Affine.map_negY (algebraMap R K) x₂ y₂))
    exact (congrArg (residue R) hyR).trans (Affine.map_negY (residue R) x₂ y₂).symm
  let xSum := W.toAffine.addX x₁ x₂ l
  let ySum := W.toAffine.addY x₁ x₂ y₁ l
  have hX : algebraMap R K xSum=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x₁) (algebraMap R K x₂)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x₁) (algebraMap R K x₂) (algebraMap R K y₁) (algebraMap R K y₂)) := by
    dsimp only [xSum]
    rw [←Affine.map_addX,hlK]
  have hY : algebraMap R K ySum=(W.map (algebraMap R K)).toAffine.addY
      (algebraMap R K x₁) (algebraMap R K x₂) (algebraMap R K y₁)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x₁) (algebraMap R K x₂) (algebraMap R K y₁) (algebraMap R K y₂)) := by
    dsimp only [ySum]
    rw [←Affine.map_addY,hlK]
  have h : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K xSum) (algebraMap R K ySum) := by
    rw [hX,hY]
    exact Affine.nonsingular_add h₁ h₂ hlocal
  refine ⟨xSum,ySum,h,?_,?_,?_⟩
  · rw [Point.add_some hlocal]
    simp only [Point.some.injEq,hX,hY,and_self]
  · dsimp only [xSum]
    rw [←Affine.map_addX,hlR]
  · dsimp only [ySum]
    rw [←Affine.map_addY,hlR]

end NT0187IntegralSlope

/- Additivity architecture adapted from Michael Stoll and Vasily Ilin,
MazurTorsion/EllipticCurve/NonsingularReductionAdditive.lean (2026, Apache-2.0).
The proof here works over arbitrary valuation subrings rather than adic
completions; integral slopes, actual domain transport and formal-parameter
subgroup closure are proved inline above. -/
namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction IsLocalRing Affine
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _
noncomputable local instance : DecidableEq (ResidueField A) := Classical.decEq _

lemma formalKernel_le_reduction_domain (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    {P : (W.map (algebraMap A K)).toAffine.Point} (hP : P∈formalKernel A W) :
    HasNonsingularReduction W P := by
  cases P with
  | zero => trivial
  | some x y h =>
    intro z w hz hw
    exact (hP (hz ▸ z.property)).elim

lemma integral_rep_of_not_formalKernel (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    {P : (W.map (algebraMap A K)).toAffine.Point} (hP : P∉formalKernel A W) :
    ∃x y:A, ∃h : (W.map (algebraMap A K)).toAffine.Nonsingular
      (algebraMap A K x) (algebraMap A K y), P=Point.some _ _ h := by
  cases P with
  | zero => exact (hP (formalKernel A W).zero_mem).elim
  | some x y h =>
    have hx : x∈A := by
      by_contra hx
      exact hP hx
    obtain ⟨w,hw⟩ := integral_y_of_integral_x W (⟨x,hx⟩:A) y h.1
    have h' : (W.map (algebraMap A K)).toAffine.Nonsingular
        (algebraMap A K (⟨x,hx⟩:A)) (algebraMap A K w) := hw.symm ▸ h
    refine ⟨⟨x,hx⟩,w,h',?_⟩
    simp only [Point.some.injEq]
    exact ⟨rfl,hw.symm⟩

lemma reduction_domain_some (W : WeierstrassCurve A) (x y : A)
    (h : (W.map (algebraMap A K)).toAffine.Nonsingular (algebraMap A K x) (algebraMap A K y))
    (hr : (W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y)) :
    HasNonsingularReduction W (Point.some _ _ h) := by
  intro z w hz hw
  have hz' := (IsFractionRing.injective A K) hz
  have hw' := (IsFractionRing.injective A K) hw
  simpa only [hz',hw'] using hr

lemma reduction_of_integral_rep (W : WeierstrassCurve A)
    (P : (W.map (algebraMap A K)).toAffine.Point) (hr : HasNonsingularReduction W P)
    (x y : A) (h : (W.map (algebraMap A K)).toAffine.Nonsingular (algebraMap A K x) (algebraMap A K y))
    (he : P=Point.some _ _ h) :
    ∃hs : (W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y),
      reduction W ⟨P,hr⟩=Point.some _ _ hs := by
  subst P
  exact ⟨hr x y rfl rfl,reduction_some W x y h hr⟩

/-- Translation by the actual formal subgroup preserves coordinate reduction.
The proof uses integral slopes and the subgroup property, and does not assume
additivity of the reduction function. -/
lemma coordinate_reduction_add_formal_left (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (P Q : (W.map (algebraMap A K)).toAffine.Point)
    (hP : P∈formalKernel A W) (hQ : HasNonsingularReduction W Q) :
    ∃hPQ : HasNonsingularReduction W (P+Q),
      reduction W ⟨P+Q,hPQ⟩=reduction W ⟨Q,hQ⟩ := by
  by_cases hQ₀ : Q∈formalKernel A W
  · have hPQ := formalKernel_le_reduction_domain A W ((formalKernel A W).add_mem hP hQ₀)
    refine ⟨hPQ,?_⟩
    exact ((coordinate_reduction_zero_iff_formalKernel A W ⟨P+Q,hPQ⟩).mpr
      ((formalKernel A W).add_mem hP hQ₀)).trans
      ((coordinate_reduction_zero_iff_formalKernel A W ⟨Q,hQ⟩).mpr hQ₀).symm
  let S := P+Q
  have hS₀ : S∉formalKernel A W := by
    intro hh
    apply hQ₀
    have hm := (formalKernel A W).sub_mem hh hP
    simpa only [S,add_sub_cancel_left] using hm
  obtain ⟨x₀,y₀,h₀,heQ⟩ := integral_rep_of_not_formalKernel A W hQ₀
  obtain ⟨x,y,h,heS⟩ := integral_rep_of_not_formalKernel A W hS₀
  have hdiff : Point.some _ _ h-Point.some _ _ h₀=P := by
    rw [←heS,←heQ]
    dsimp only [S]
    abel
  have hc : residue A x=residue A x₀ ∧ residue A y=residue A y₀ := by
    by_contra hne
    have hn : (W.map (algebraMap A K)).toAffine.Nonsingular
        (algebraMap A K x₀) (algebraMap A K (W.toAffine.negY x₀ y₀)) := by
      rw [←Affine.map_negY]
      exact (Affine.nonsingular_neg _ _).mpr h₀
    have hneg : -Point.some _ _ h₀=Point.some _ _ hn := by
      simp only [Point.neg_some,Point.some.injEq,true_and]
      exact Affine.map_negY (algebraMap A K) x₀ y₀
    have hne' : ¬(residue A x=residue A x₀ ∧ residue A y=
        (W.map (residue A)).toAffine.negY (residue A x₀) (residue A (W.toAffine.negY x₀ y₀))) := by
      simpa only [←Affine.map_negY,Affine.negY_negY] using hne
    obtain ⟨a,b,hab,heAB,_,_⟩ := NT0187IntegralSlope.sum_integral_of_reduced_ne_neg
      W x y x₀ (W.toAffine.negY x₀ y₀) h hn hne'
    have heABP : Point.some _ _ hab=P := heAB.symm.trans (by
      rw [←hneg,←sub_eq_add_neg,hdiff])
    have hAB := heABP.symm ▸ hP
    change algebraMap A K a∉A at hAB
    exact hAB a.property
  obtain ⟨hr₀,hrQ⟩ := reduction_of_integral_rep A W Q hQ x₀ y₀ h₀ heQ
  have hrS : (W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) := by
    simpa only [hc.1,hc.2] using hr₀
  have hSred : HasNonsingularReduction W S := by
    rw [heS]
    exact reduction_domain_some A W x y h hrS
  obtain ⟨hrS',hrSval⟩ := reduction_of_integral_rep A W S hSred x y h heS
  refine ⟨hSred,hrSval.trans (?_ : Point.some _ _ hrS'=_)⟩
  apply Eq.trans _ hrQ.symm
  simp only [Point.some.injEq]
  exact hc

end NT0187NOSPort

namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction IsLocalRing Affine
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _
noncomputable local instance : DecidableEq (ResidueField A) := Classical.decEq _

lemma coordinate_reduction_add_integral_ne_neg (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (x₁ y₁ x₂ y₂ : A)
    (h₁ : (W.map (algebraMap A K)).toAffine.Nonsingular (algebraMap A K x₁) (algebraMap A K y₁))
    (h₂ : (W.map (algebraMap A K)).toAffine.Nonsingular (algebraMap A K x₂) (algebraMap A K y₂))
    (hr₁ : HasNonsingularReduction W (Point.some _ _ h₁))
    (hr₂ : HasNonsingularReduction W (Point.some _ _ h₂))
    (hne : ¬(residue A x₁=residue A x₂ ∧ residue A y₁=
      (W.map (residue A)).toAffine.negY (residue A x₂) (residue A y₂))) :
    ∃hPQ : HasNonsingularReduction W (Point.some _ _ h₁+Point.some _ _ h₂),
      reduction W ⟨Point.some _ _ h₁+Point.some _ _ h₂,hPQ⟩=
        reduction W ⟨Point.some _ _ h₁,hr₁⟩+reduction W ⟨Point.some _ _ h₂,hr₂⟩ := by
  obtain ⟨x,y,h,he,hx,hy⟩ := NT0187IntegralSlope.sum_integral_of_reduced_ne_neg
    W x₁ y₁ x₂ y₂ h₁ h₂ hne
  have hr : (W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) := by
    rw [hx,hy]
    exact Affine.nonsingular_add (hr₁ x₁ y₁ rfl rfl) (hr₂ x₂ y₂ rfl rfl) hne
  have hPQ : HasNonsingularReduction W (Point.some _ _ h₁+Point.some _ _ h₂) := by
    rw [he]
    exact reduction_domain_some A W x y h hr
  obtain ⟨hr',hred⟩ := reduction_of_integral_rep A W _ hPQ x y h he
  refine ⟨hPQ,hred.trans ?_⟩
  rw [reduction_some W x₁ y₁ h₁ hr₁,reduction_some W x₂ y₂ h₂ hr₂,Point.add_some hne]
  simp only [Point.some.injEq]
  exact ⟨hx,hy⟩

/-- Actual coordinate reduction is additive on its canonical domain, including
bad reduction and all residue characteristics. -/
lemma coordinate_reduction_add (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (P Q : (W.map (algebraMap A K)).toAffine.Point)
    (hP : HasNonsingularReduction W P) (hQ : HasNonsingularReduction W Q) :
    ∃hPQ : HasNonsingularReduction W (P+Q),
      reduction W ⟨P+Q,hPQ⟩=reduction W ⟨P,hP⟩+reduction W ⟨Q,hQ⟩ := by
  by_cases hP₀ : P∈formalKernel A W
  · obtain ⟨hPQ,he⟩ := coordinate_reduction_add_formal_left A W P Q hP₀ hQ
    refine ⟨hPQ,?_⟩
    rw [(coordinate_reduction_zero_iff_formalKernel A W ⟨P,hP⟩).mpr hP₀,zero_add]
    exact he
  by_cases hQ₀ : Q∈formalKernel A W
  · obtain ⟨hQP,he⟩ := coordinate_reduction_add_formal_left A W Q P hQ₀ hP
    have hPQ : HasNonsingularReduction W (P+Q) := (add_comm Q P) ▸ hQP
    refine ⟨hPQ,?_⟩
    rw [(coordinate_reduction_zero_iff_formalKernel A W ⟨Q,hQ⟩).mpr hQ₀,add_zero]
    simpa only [add_comm Q P] using he
  by_cases hop : reduction W ⟨P,hP⟩= -reduction W ⟨Q,hQ⟩
  · have hnQ := hasNonsingularReduction_neg W Q hQ
    have he : reduction W ⟨P,hP⟩=reduction W ⟨-Q,hnQ⟩ :=
      hop.trans (reduction_neg W Q hQ).symm
    have hsum : P+Q∈formalKernel A W := by
      simpa only [sub_neg_eq_add] using
        coordinate_reduction_sub_mem_formalKernel_of_eq A W ⟨P,hP⟩ ⟨-Q,hnQ⟩ he
    have hPQ := formalKernel_le_reduction_domain A W hsum
    refine ⟨hPQ,?_⟩
    rw [(coordinate_reduction_zero_iff_formalKernel A W ⟨P+Q,hPQ⟩).mpr hsum,
      hop,neg_add_cancel]
  · obtain ⟨x₁,y₁,h₁,heP⟩ := integral_rep_of_not_formalKernel A W hP₀
    obtain ⟨x₂,y₂,h₂,heQ⟩ := integral_rep_of_not_formalKernel A W hQ₀
    subst P
    subst Q
    have hne : ¬(residue A x₁=residue A x₂ ∧ residue A y₁=
        (W.map (residue A)).toAffine.negY (residue A x₂) (residue A y₂)) := by
      intro hh
      apply hop
      rw [reduction_some W x₁ y₁ h₁ hP,reduction_some W x₂ y₂ h₂ hQ,Point.neg_some,
        Point.some.injEq]
      exact hh
    exact coordinate_reduction_add_integral_ne_neg A W x₁ y₁ x₂ y₂ h₁ h₂ hP hQ hne

/-- The actual nonsingular-reduction subgroup, with no extra additivity premise. -/
def nonsingularReductionSubgroup (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] :
    AddSubgroup (W.map (algebraMap A K)).toAffine.Point where
  carrier := HasNonsingularReduction W
  zero_mem' := trivial
  add_mem' := fun hP hQ => (coordinate_reduction_add A W _ _ hP hQ).choose
  neg_mem' := fun hP => hasNonsingularReduction_neg W _ hP

noncomputable def nonsingularReductionHom (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] :
    nonsingularReductionSubgroup A W →+ (W.map (residue A)).toAffine.Point where
  toFun P := reduction W ⟨P.val,P.property⟩
  map_zero' := rfl
  map_add' P Q := (coordinate_reduction_add A W P.val Q.val P.property Q.property).choose_spec

lemma nonsingularReductionHom_kernel (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (P : nonsingularReductionSubgroup A W) :
    P∈(nonsingularReductionHom A W).ker ↔ P.val∈formalKernel A W :=
  coordinate_reduction_zero_iff_formalKernel A W ⟨P.val,P.property⟩

end NT0187NOSPort

namespace NT0187NOSPort
open WeierstrassCurve NT0187CoordinateReduction IsLocalRing Affine
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- The actual nonsingular-reduction subgroup of a singular integral model has
at most m points killed by m, whenever m is positive and nonzero in the residue
field. All specialization and formal-kernel hypotheses are now discharged. -/
lemma nonsingularReduction_torsion_bound (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic] (hd : (W.map (residue A)).Δ=0)
    (m : ℕ) (hm : 0 < m) (hcast : (m : ResidueField A) ≠ 0) :
    Finite (NT0187Counting.Killed (nonsingularReductionSubgroup A W) m) ∧
      Nat.card (NT0187Counting.Killed (nonsingularReductionSubgroup A W) m) ≤ m := by
  apply NT0187Singular.specialization_torsion_bound (nonsingularReductionSubgroup A W)
    (W.map (residue A)) hd (nonsingularReductionHom A W) m hm hcast
  intro P hred ht
  apply Subtype.ext
  apply coordinate_reduction_kernel_torsion_free_of_residue_nonzero A W m hcast
    ⟨P.val,P.property⟩ hred
  have hh := congrArg Subtype.val ht
  exact hh

/-- GLOBAL multiplier two in the order-one a4 branch, for EVERY generic-fiber
point. This is no longer restricted to integral starting points or doubles. -/
lemma all_doubles_mem_nonsingularReductionSubgroup (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal A) (h2 : W.a₂∈maximalIdeal A)
    (h3 : W.a₃∈maximalIdeal A) (h4 : W.a₄∈maximalIdeal A)
    (h4sq : W.a₄∉(maximalIdeal A)^2) (h6 : W.a₆∈maximalIdeal A)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 2
  have hnotformal : P∉formalKernel A W := fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y (IsFractionRing.injective A K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    ((residue_eq_zero_iff _).mpr h3) ((residue_eq_zero_iff _).mpr h4)
    ((residue_eq_zero_iff _).mpr h6) _ _ (heq.map (residue A)) hns
  exact NT0187CoordinateReduction.double_above_origin_reduces_nonsingular
    W h1 h2 h3 h4 h4sq h6 x y ((residue_eq_zero_iff _).mp hx) ((residue_eq_zero_iff _).mp hy) h

end NT0187NOSPort

/-! Transport of the actual nonsingular reduction map to the canonical minimal
model and the benchmark's original inertia-fixed geometric points. -/
namespace NT0187InertiaModel
open WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
section General
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K F : Type*} [Field K] [Field F] [Algebra R K] [IsFractionRing R K]
    [Algebra K F] (O : ValuationSubring F)
    (hO : (O.comap (algebraMap K F)).toSubring = (algebraMap R K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- The base integral equation, with its coefficients embedded in the given
valuation ring above the base. -/
noncomputable def modelAbove (E : WeierstrassCurve K) [E.IsIntegral R] :
    WeierstrassCurve O :=
  (E.integralModel R).map (NT0187NOSPort.nosToValuationSubring O hO)

lemma modelAbove_generic (E : WeierstrassCurve K) [E.IsIntegral R] :
    (modelAbove R O hO E).map (algebraMap O F) = E.baseChange F := by
  rw [modelAbove, WeierstrassCurve.map_map]
  change (E.integralModel R).map ((algebraMap K F).comp (algebraMap R K)) = _
  rw [← WeierstrassCurve.map_map]
  exact congrArg (fun V : WeierstrassCurve K => V.map (algebraMap K F))
    (E.baseChange_integralModel_eq R)

noncomputable def modelAboveEquiv (E : WeierstrassCurve K) [E.IsIntegral R]
    [E.IsElliptic] :
    GeometricPoints (Kbar := F) E ≃+
      ((modelAbove R O hO E).map (algebraMap O F)).toAffine.Point :=
  (Affine.Point.equivOfEq (modelAbove_generic R O hO E)).symm

instance modelAbove_generic_elliptic (E : WeierstrassCurve K) [E.IsIntegral R]
    [E.IsElliptic] : ((modelAbove R O hO E).map (algebraMap O F)).IsElliptic := by
  rw [modelAbove_generic]
  infer_instance

/-- Coefficients from the base retain exactly their unit/nonunit status under
hO. This uses the specified restriction of O, rather than an assumption about
residue-field extensions. -/
lemma coefficient_isUnit_iff (r : R) :
    IsUnit (NT0187NOSPort.nosToValuationSubring O hO r) ↔ IsUnit r := by
  constructor
  · intro hu
    obtain ⟨u, hu⟩ := hu
    have hval : (u : F) = algebraMap K F (algebraMap R K r) :=
      congrArg (fun t : O => (t : F)) hu
    have hmul : (u : F) * ((↑(u⁻¹) : O) : F) = 1 := by
      exact_mod_cast u.val_inv
    have hr : algebraMap R K r ≠ 0 := by
      intro hz
      rw [hval, hz, map_zero, zero_mul] at hmul
      exact zero_ne_one hmul
    have hinv : algebraMap K F ((algebraMap R K r)⁻¹) ∈ O := by
      have hh : algebraMap K F ((algebraMap R K r)⁻¹) = ((↑(u⁻¹) : O) : F) := by
        rw [map_inv₀, ← hval]
        exact inv_eq_of_mul_eq_one_right hmul
      rw [hh]
      exact (u⁻¹).val.property
    have hbase : (algebraMap R K r)⁻¹ ∈ (algebraMap R K).range := by
      rw [← hO]
      exact hinv
    obtain ⟨s, hs⟩ := hbase
    have hrs : r * s = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, hs, mul_inv_cancel₀ hr, map_one]
    exact IsUnit.of_mul_eq_one s hrs
  · exact fun hr => hr.map (NT0187NOSPort.nosToValuationSubring O hO)

lemma coefficient_residue_zero_iff (r : R) :
    residue O (NT0187NOSPort.nosToValuationSubring O hO r) = 0 ↔
      residue R r = 0 := by
  rw [residue_eq_zero_iff, residue_eq_zero_iff,
    mem_maximalIdeal, mem_maximalIdeal]
  change ¬IsUnit _ ↔ ¬IsUnit _
  exact not_congr (coefficient_isUnit_iff R O hO r)

lemma modelAbove_singular (E : WeierstrassCurve K) [IsMinimal R E]
    (hb : ¬HasGoodReduction R E) :
    ((modelAbove R O hO E).map (residue O)).Δ = 0 := by
  have hb' : ¬(E.reduction R).IsElliptic := fun hh =>
    hb ((hasGoodReduction_iff_isElliptic_reduction R).mpr hh)
  have hd : (E.reduction R).Δ = 0 := by
    by_contra hn
    exact hb' ((E.reduction R).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hn))
  rw [modelAbove, map_Δ, map_Δ]
  exact (coefficient_residue_zero_iff R O hO (E.integralModel R).Δ).mpr hd

include hO in
lemma natCast_residue_nonzero (m : ℕ) (hm : (m : ResidueField R) ≠ 0) :
    (m : ResidueField O) ≠ 0 := by
  have hunit : IsUnit (m : R) := notMem_maximalIdeal.mp (by
    intro h
    exact hm (by simpa using (residue_eq_zero_iff (m : R)).mpr h))
  have hu : IsUnit (m : O) := by
    simpa using hunit.map (NT0187NOSPort.nosToValuationSubring O hO)
  have hu' := hu.map (residue O)
  simpa using hu'.ne_zero

noncomputable def minimalModel (W : WeierstrassCurve K) [W.IsElliptic] :
    WeierstrassCurve O := modelAbove R O hO (W.minimal R)

instance minimalModel_generic_elliptic (W : WeierstrassCurve K) [W.IsElliptic] :
    ((minimalModel R O hO W).map (algebraMap O F)).IsElliptic :=
  modelAbove_generic_elliptic R O hO (W.minimal R)

noncomputable def minimalModelEquiv (W : WeierstrassCurve K) [W.IsElliptic] :
    GeometricPoints (Kbar := F) W ≃+
      ((minimalModel R O hO W).map (algebraMap O F)).toAffine.Point :=
  (NT0187.minimalGeomEquiv R W).symm.trans
    (modelAboveEquiv R O hO (W.minimal R))

variable [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable def fixedToModel : NT0187Reduction.fixedPoints W O →+
    ((minimalModel R O hO W).map (algebraMap O F)).toAffine.Point :=
  (minimalModelEquiv R O hO W).toAddMonoidHom.comp
    (NT0187Reduction.fixedPoints W O).subtype

lemma fixedToModel_injective : Function.Injective (fixedToModel R O hO W) :=
  (minimalModelEquiv R O hO W).injective.comp Subtype.val_injective

/-- The ACTUAL inertia-fixed points that reduce nonsingularly on the canonical
base minimal equation. Membership is determined by their coordinates. -/
noncomputable def identitySubgroup : AddSubgroup (NT0187Reduction.fixedPoints W O) :=
  (NT0187NOSPort.nonsingularReductionSubgroup O (minimalModel R O hO W)).comap
    (fixedToModel R O hO W)

noncomputable def identityEmbedding : identitySubgroup R O hO W →+
    NT0187NOSPort.nonsingularReductionSubgroup O (minimalModel R O hO W) where
  toFun P := ⟨fixedToModel R O hO W P.val,P.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

lemma identityEmbedding_injective : Function.Injective (identityEmbedding R O hO W) := by
  intro P Q he
  apply Subtype.ext
  apply fixedToModel_injective R O hO W
  exact congrArg Subtype.val he

/-- Actual coordinate specialization of the actual inertia-fixed identity
subgroup. No additive-specialization hypothesis is assumed. -/
noncomputable def specialization : identitySubgroup R O hO W →+
    ((minimalModel R O hO W).map (residue O)).toAffine.Point :=
  (NT0187NOSPort.nonsingularReductionHom O (minimalModel R O hO W)).comp
    (identityEmbedding R O hO W)

lemma identity_torsion_bound
    (hb : ¬HasGoodReduction R (W.minimal R))
    (m : ℕ) (hm : 0 < m) (hcast : (m : ResidueField R) ≠ 0) :
    Finite (NT0187Counting.Killed (identitySubgroup R O hO W) m) ∧
      Nat.card (NT0187Counting.Killed (identitySubgroup R O hO W) m) ≤ m := by
  obtain ⟨hf,hbnd⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound O
    (minimalModel R O hO W) (modelAbove_singular R O hO (W.minimal R) hb)
    m hm (natCast_residue_nonzero R O hO m hcast)
  letI := hf
  let j : NT0187Counting.Killed (identitySubgroup R O hO W) m →
      NT0187Counting.Killed
        (NT0187NOSPort.nonsingularReductionSubgroup O (minimalModel R O hO W)) m :=
    fun P => ⟨identityEmbedding R O hO W P.val, by
      change m • identityEmbedding R O hO W P.val = 0
      rw [← map_nsmul, P.property, map_zero]⟩
  have hj : Function.Injective j := by
    intro P Q he
    apply Subtype.ext
    apply identityEmbedding_injective R O hO W
    exact congrArg Subtype.val he
  exact ⟨Finite.of_injective j hj, (Nat.card_le_card_of_injective j hj).trans hbnd⟩
end General

end NT0187InertiaModel

namespace NT0187InertiaModel
open LeanNTBench.EllipticCurve ValuativeRel
section ExactBase
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [Field F] [Algebra K F] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (O : ValuationSubring F)
    (hO : (O.comap (algebraMap K F)).toSubring = (algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _

/-- The actual subgroup on the authority's exact base has at most m points
killed by any repaired-admissible positive m. No component bound is assumed. -/
lemma identity_torsion_bound_admissible
    (hb : ¬WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]))
    (m : ℕ) (hm : 1 ≤ m)
    (hc : ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) :
    Finite (NT0187Counting.Killed (identitySubgroup 𝒪[K] O hO W) m) ∧
      Nat.card (NT0187Counting.Killed (identitySubgroup 𝒪[K] O hO W) m) ≤ m :=
  identity_torsion_bound 𝒪[K] O hO W hb m (by omega)
    (NT0187.residue_natCast_ne_zero m hm hc)

/-- All local geometric inputs are discharged. A uniform multiplier into this
EXPLICIT subgroup is the remaining component-theoretic input. This lemma does
not assert existence of that multiplier. -/
theorem bad_reduction_bound_of_component_multiplier
    (hmul : ¬WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]) →
      ∃ e : ℕ, 0 < e ∧ ∀ P : NT0187Reduction.fixedPoints W O,
        e • P ∈ identitySubgroup 𝒪[K] O hO W) : NT0187.BadReductionBound W O := by
  intro hb
  obtain ⟨e,he,hm⟩ := hmul hb
  apply NT0187Reduction.bound_of_uniform_multiple W O
    (identitySubgroup 𝒪[K] O hO W) e he hm
  intro m hm hc
  exact (identity_torsion_bound_admissible W O hO hb m hm hc).2

end ExactBase
end NT0187InertiaModel

/-
The depth-two short-equation branch follows the marked tangent/secant argument
of Vasily Ilin, 2026, Apache-2.0 (MazurTorsion/TateTypeIVComponent.lean).
The proof below replaces adic-completion valuation calculations by ideal
arithmetic over a general DVR, and does not assume residue characteristic !=3.
-/
namespace NT0187ComponentThree
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma divide_order_one (y n : R) (hy : y∈maximalIdeal R)
    (hy2 : y∉(maximalIdeal R)^2) (hn : n∈(maximalIdeal R)^2) :
    ∃ t : R, t∈maximalIdeal R ∧ y*t=n := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπm : π∈maximalIdeal R := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hy)
  have hau : IsUnit a := notMem_maximalIdeal.mp (by
    intro ham
    apply hy2
    rw [ha,pow_two]
    exact Ideal.mul_mem_mul hπm ham)
  obtain ⟨u,hu⟩ := hau
  have hn' : n∈Ideal.span ({π^2} : Set R) := by
    simpa only [hπ.maximalIdeal_eq,Ideal.span_singleton_pow] using hn
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn'
  refine ⟨π*b*↑(u⁻¹), (maximalIdeal R).mul_mem_right _
    ((maximalIdeal R).mul_mem_right b hπm), ?_⟩
  rw [ha,←hu,hb]
  calc
    (π*↑u)*(π*b*↑(u⁻¹)) = π^2*b*(↑u*↑(u⁻¹)) := by ring
    _ = _ := by simp

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma y_not_mem_square (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈(maximalIdeal R)^2) (h6 : W.a₆∉(maximalIdeal R)^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : y∉(maximalIdeal R)^2 := by
  intro hy2
  apply h6
  have heq : y^2=x^3+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] using he
  have hym : y^2∈(maximalIdeal R)^3 := by
    simpa only [pow_succ,pow_one,pow_zero,one_mul] using Ideal.mul_mem_mul hy2 hy
  have hxm : x^3∈(maximalIdeal R)^3 := Ideal.pow_mem_pow hx 3
  have h4x : W.a₄*x∈(maximalIdeal R)^3 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h4 hx
  have hh : W.a₆=y^2-x^3-W.a₄*x := by linear_combination -heq
  rw [hh]
  exact (maximalIdeal R^3).sub_mem ((maximalIdeal R^3).sub_mem hym hxm) h4x

lemma tangent_mem_maximal (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h4 : W.a₄∈(maximalIdeal R)^2)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hy2 : y∉(maximalIdeal R)^2) :
    ∃ l : R, l∈maximalIdeal R ∧
      algebraMap R K l=(W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have hn : 3*x^2+W.a₄∈(maximalIdeal R)^2 :=
    (maximalIdeal R^2).add_mem ((maximalIdeal R^2).mul_mem_left 3 (Ideal.pow_mem_pow hx 2)) h4
  obtain ⟨t,ht,het⟩ := divide_order_one y (3*x^2+W.a₄) hy hy2 hn
  obtain ⟨u,hu⟩ := h2
  let l : R := t*↑(u⁻¹)
  have hyne : y≠0 := by intro hz; exact hy2 (hz ▸ (maximalIdeal R^2).zero_mem)
  have hyK : algebraMap R K y≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hyne
  have h2R : IsUnit (2 : R) := hu ▸ u.isUnit
  have h2map : IsUnit (algebraMap R K (2 : R)) := h2R.map (algebraMap R K)
  have h2K : (2 : K)≠0 := by
    simpa only [map_ofNat] using h2map.ne_zero
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,
      map_zero,zero_mul,sub_zero,neg_inj]
    intro hh
    have hz : (2 : K)*algebraMap R K y=0 := by linear_combination hh
    exact hyK ((mul_eq_zero.mp hz).resolve_left h2K)
  refine ⟨l,(maximalIdeal R).mul_mem_right _ ht,?_⟩
  rw [Affine.slope_of_Y_ne rfl hnonvert]
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
    W.a₃_of_isShortNF,Affine.negY,map_zero,zero_mul,zero_add,add_zero,sub_zero]
  have hEq : (2*y)*l=3*x^2+W.a₄ := by
    dsimp [l]
    rw [←hu]
    calc
      (↑u*y)*(t*↑(u⁻¹)) = (↑u*↑(u⁻¹))*(y*t) := by ring
      _ = _ := by simp only [Units.mul_inv,one_mul,het]
  have hm := congrArg (algebraMap R K) hEq
  simp only [map_mul,map_add,map_pow,map_ofNat] at hm
  have hden : algebraMap R K y - -algebraMap R K y ≠ 0 := by
    intro hz
    apply mul_ne_zero h2K hyK
    linear_combination hz
  apply (eq_div_iff hden).mpr
  linear_combination hm
end NT0187ComponentThree

namespace NT0187ComponentThree
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma tripled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h4 : W.a₄∈(maximalIdeal R)^2)
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉(maximalIdeal R)^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    [(W.map (algebraMap R K)).IsElliptic]
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 3 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp hP.1
  have hy2 := y_not_mem_square W h4 h6c x y hx hy heq
  obtain ⟨l,hl,hls⟩ := tangent_mem_maximal (K:=K) W h2 h4 x y hx hy hy2
  let xD := l^2-2*x
  let yD := l*(x-xD)-y
  have hxD : xD∈maximalIdeal R := (maximalIdeal R).sub_mem
    (by simpa only [pow_two] using (maximalIdeal R).mul_mem_left l hl)
    ((maximalIdeal R).mul_mem_left 2 hx)
  have hcorr : yD+y∈(maximalIdeal R)^2 := by
    have hh := Ideal.mul_mem_mul hl ((maximalIdeal R).sub_mem hx hxD)
    simpa only [yD,sub_add_cancel,pow_two] using hh
  have h2y : 2*y∉(maximalIdeal R)^2 := by
    intro hh
    obtain ⟨u,hu⟩ := h2
    apply hy2
    have hm := (maximalIdeal R^2).mul_mem_left (↑(u⁻¹)) hh
    have hid : ↑(u⁻¹)*(2*y)=y := by rw [←hu]; simp [←mul_assoc]
    rwa [hid] at hm
  have hdy : yD-y∉(maximalIdeal R)^2 := by
    intro hh
    apply h2y
    have hm := (maximalIdeal R^2).sub_mem hcorr hh
    have hid : (yD+y)-(yD-y)=2*y := by ring
    rwa [hid] at hm
  have hdyne : algebraMap R K yD≠algebraMap R K y := by
    intro hh
    have hyD : yD=y := (IsFractionRing.injective R K) hh
    exact hdy (by rw [hyD,sub_self]; exact (maximalIdeal R^2).zero_mem)
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    apply h2y
    have hh' : 2*y=0 := by
      apply IsFractionRing.injective R K
      simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,
        map_zero,zero_mul,sub_zero] at hh
      simp only [map_mul,map_ofNat,map_zero]
      linear_combination hh
    rw [hh']
    exact (maximalIdeal R^2).zero_mem
  have hX : algebraMap R K xD=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x) (algebraMap R K x)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [xD,map_sub,map_pow,map_mul,map_ofNat,←hls,Affine.addX,map_a₁,map_a₂,
      W.a₁_of_isShortNF,W.a₂_of_isShortNF,map_zero,zero_mul,add_zero,sub_zero]
    ring
  have hY : algebraMap R K yD=(W.map (algebraMap R K)).toAffine.addY
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [yD,map_sub,map_mul,hX,hls,Affine.addY,Affine.negAddY,Affine.negY,
      map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,map_zero,zero_mul,sub_zero]
    ring
  have hD : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K xD) (algebraMap R K yD) := by
    rw [hX,hY]
    exact Affine.nonsingular_add hP hP (fun hh => hnonvert hh.2)
  have heD : 2 • (Point.some _ _ hP) = Point.some _ _ hD := by
    rw [two_nsmul,Point.add_of_Y_ne hnonvert,Point.some.injEq]
    exact ⟨hX.symm,hY.symm⟩
  have he3 : Point.some _ _ hP + Point.some _ _ hD = Point.some _ _ hQ := by
    rw [←heD]
    simpa only [show (3 : ℕ)=1+2 from rfl,add_nsmul,one_nsmul] using he
  have hxx : algebraMap R K x≠algebraMap R K xD := by
    intro hh
    rcases (W.map (algebraMap R K)).toAffine.Y_eq_of_X_eq hP.1 hD.1 hh with hh'|hh'
    · exact hdyne hh'.symm
    · rw [Point.add_of_Y_eq hh hh'] at he3
      exact Point.some_ne_zero hQ he3.symm
  have hesum := he3
  rw [Point.add_of_X_ne hxx] at hesum
  have hecoord := (Point.some.inj hesum).1
  have heqQ : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2≠0)) h4
  obtain ⟨hz,_⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heqQ.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  let s := (W.map (algebraMap R K)).toAffine.slope
    (algebraMap R K x) (algebraMap R K xD) (algebraMap R K y) (algebraMap R K yD)
  have hs : s^2+algebraMap R K (0 : R)*s-algebraMap R K (x+xD)=algebraMap R K z := by
    simp only [Affine.addX,map_a₁,map_a₂,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      map_zero,zero_mul,add_zero,sub_zero] at hecoord
    simp only [map_zero,zero_mul,add_zero,map_add]
    dsimp only [s]
    linear_combination hecoord
  obtain ⟨t,ht,htm⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    (0 : R) (x+xD) z (maximalIdeal R).zero_mem
    ((maximalIdeal R).add_mem hx hxD) hzm s hs
  have hsec : s*(algebraMap R K x-algebraMap R K xD)=
      algebraMap R K y-algebraMap R K yD := by
    dsimp only [s]
    rw [Affine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hrt : t*(x-xD)=y-yD := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_sub,ht] using hsec
  apply hdy
  have hm := Ideal.mul_mem_mul htm ((maximalIdeal R).sub_mem hx hxD)
  have hh : yD-y=-(t*(x-xD)) := by linear_combination hrt
  rw [hh,pow_two]
  exact (maximalIdeal R*maximalIdeal R).neg_mem hm

end NT0187ComponentThree

namespace NT0187CoordinateReduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- No integrality assumption on the triple is needed: nonintegral points
already reduce to infinity; integral representatives use the proved formula. -/
lemma triple_above_origin_reduces_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h2 : IsUnit (2 : R)) (h4 : W.a₄∈(maximalIdeal R)^2)
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉(maximalIdeal R)^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (3 • Point.some _ _ hP) := by
  cases he : 3 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 3 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187ComponentThree.tripled_integral_point_nonsingular
      W h2 h4 h6 h6c x y hx hy hP z w hQ' he'

end NT0187CoordinateReduction

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- GLOBAL multiplier 3 in the depth-two short-equation branch over a DVR.
Every generic-fiber point is covered. Only 2, not 3, must be a residue unit. -/
lemma all_triples_mem_nonsingularReductionSubgroup (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (h2 : IsUnit (2 : A)) (h4 : W.a₄∈(maximalIdeal A)^2)
    (h6 : W.a₆∈maximalIdeal A) (h6c : W.a₆∉(maximalIdeal A)^3)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    3 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 3
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 2≠0)) h4
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue A)) hns
  exact triple_above_origin_reduces_nonsingular W h2 h4 h6 h6c x y
    ((residue_eq_zero_iff _).mp hx) ((residue_eq_zero_iff _).mp hy) h

end NT0187NOSPort

/-! The benchmark's complete valuation topology gives actual maximal-ideal
adic completeness. No finite residue field or local compactness is used. -/
namespace NT0187Adic
open ValuativeRel IsLocalRing Topology
variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]

lemma base_isAdic : IsAdic (maximalIdeal 𝒪[K]) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπnz : (π : K)≠0 := by
    intro hz
    exact hπ.ne_zero (Subtype.ext hz)
  have hπv : valuation K (π : K)≠0 := (_root_.map_ne_zero _).mpr hπnz
  have hπlt : valuation K (π : K)<1 :=
    (Valuation.integer.integers (valuation K)).valuation_irreducible_lt_one hπ
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : (valuation K).restrict ((π : K)^n)≠0 := by
      apply (Valuation.restrict_eq_zero_iff (valuation K)).not.mpr
      rw [map_pow]
      exact pow_ne_zero n hπv
    have hopen := ((valuation K).isOpen_closedBall hn).preimage
      (continuous_subtype_val : Continuous (fun x : 𝒪[K] => (x : K)))
    convert hopen using 1
    ext x
    rw [hπ.maximalIdeal_pow_eq_setOf_le_v_coe_pow (valuation K) n]
    change valuation K (x : K)≤valuation K (π : K)^n ↔
      (valuation K).restrict (x : K)≤(valuation K).restrict ((π : K)^n)
    rw [Valuation.restrict_le_iff,map_pow]
  · intro s hs
    obtain ⟨t,ht,hts⟩ :=
      (mem_nhds_subtype (𝒪[K] : Set K) (0 : 𝒪[K]) s).mp hs
    obtain ⟨γ,_,hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp ht
    obtain ⟨r,hr⟩ := valuation_surjective (min (γ : ValueGroupWithZero K) 1)
    have hrpos : 0 < valuation K r := by
      rw [hr]
      exact lt_min (zero_lt_iff.mpr γ.ne_zero) zero_lt_one
    have hrle : valuation K r≤1 := hr ▸ min_le_right _ _
    let a : 𝒪[K] := ⟨(π : K)*r,by
      change valuation K ((π : K)*r)≤1
      rw [map_mul]
      exact mul_le_one' π.property hrle⟩
    have ha_lt : valuation K (a : K)<(γ : ValueGroupWithZero K) := by
      change valuation K ((π : K)*r)<_
      rw [map_mul]
      calc
        valuation K (π : K)*valuation K r < 1*valuation K r :=
          mul_lt_mul_of_pos_right hπlt hrpos
        _ ≤ _ := by rw [one_mul,hr]; exact min_le_left _ _
    have ha_nz : a≠0 := by
      intro hz
      have hval : valuation K (a : K)≠0 := by
        change valuation K ((π : K)*r)≠0
        rw [map_mul]
        exact mul_ne_zero hπv hrpos.ne'
      exact hval (by rw [hz]; exact map_zero _)
    have hJ : Ideal.span ({a} : Set 𝒪[K])≠⊥ := by
      exact mt Ideal.span_singleton_eq_bot.mp ha_nz
    obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hπ
    refine ⟨n,fun x hx => hts (hγ ?_)⟩
    have hx' : x∈Ideal.span ({a} : Set 𝒪[K]) := by
      rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,←hn] at hx
      exact hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hx'
    change valuation K (x : K)<(γ : ValueGroupWithZero K)
    apply lt_of_le_of_lt _ ha_lt
    rw [hb]
    change valuation K ((a : K)*(b : K))≤valuation K (a : K)
    rw [map_mul]
    exact mul_le_of_le_one_right' b.property

/-- Complete and separated for the ACTUAL maximal-ideal-adic filtration. -/
lemma base_isAdicComplete : IsAdicComplete (maximalIdeal 𝒪[K]) 𝒪[K] := by
  letI : IsUniformAddGroup 𝒪[K] := (valuation K).integer.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace 𝒪[K] := (valuation K).isClosed_integer.completeSpace_coe
  exact (base_isAdic K).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩

lemma base_henselian : HenselianRing 𝒪[K] (maximalIdeal 𝒪[K]) := by
  letI := base_isAdicComplete K
  infer_instance

end NT0187Adic
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


/- Proof-only helpers copied inline from ConcreteDVFHenselian,
ConcreteDVFHenselianFinite, ConcreteDVFAdicPower and ConcreteDVFIntegralClosure. -/
namespace NT0187FiniteClosure
noncomputable section
universe u v
/-- The idempotent polynomial `X^2 - X` is monic in every nontrivial
coefficient ring. -/
theorem idempotentPolynomial_monic
    {R : Type*} [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic := by
  exact Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]
    norm_num)

/-- A quotient idempotent is an approximate root of `X^2 - X`. -/
theorem idempotentPolynomial_eval_mem_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change
    Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0) = 0
  simpa [pow_two] using sub_eq_zero.mpr ha0.eq

/-- At a quotient idempotent, the derivative of `X^2 - X` is a unit in the
quotient. -/
theorem idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    IsUnit
      (Ideal.Quotient.mk I
        ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0)) := by
  rw [isUnit_iff_exists]
  refine
    ⟨Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0),
      ?_, ?_⟩
  · simp [pow_two]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring
  · simp [pow_two]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring

/-- Idempotents lift along a surjective ring map whose kernel is a Henselian
ideal.

This is the `X^2 - X` simple-root form of Hensel's lemma.  At an idempotent,
the derivative `2X - 1` is a unit because its square is `1`. -/
theorem exists_idempotent_lift_of_surjective_henselianRing_ker
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f)
    [HenselianRing R (RingHom.ker f)]
    (e : S) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ f e' = e := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
      have hS : Subsingleton S := by
        constructor
        intro x y
        rcases hf x with ⟨a, rfl⟩
        rcases hf y with ⟨b, rfl⟩
        exact congrArg f (Subsingleton.elim a b)
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr hR =>
      let : Nontrivial R := hR
      rcases hf e with ⟨a0, ha0⟩
      let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.X
      have hpmonic : p.Monic := by
        dsimp [p]
        exact idempotentPolynomial_monic
      have ha0_quotient :
          IsIdempotentElem
            (Ideal.Quotient.mk (RingHom.ker f) a0) := by
        rw [IsIdempotentElem]
        rw [← map_mul, Ideal.Quotient.eq]
        rw [RingHom.mem_ker]
        simp [ha0, he.eq]
      have hroot : p.eval a0 ∈ RingHom.ker f := by
        simpa [p] using
          idempotentPolynomial_eval_mem_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      have hsimple :
          IsUnit
            (Ideal.Quotient.mk (RingHom.ker f) (p.derivative.eval a0)) := by
        simpa [p] using
          idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      rcases HenselianRing.is_henselian p hpmonic a0 hroot hsimple with
        ⟨a, haroot, hacongr⟩
      refine ⟨a, ?_, ?_⟩
      · change a * a = a
        exact sub_eq_zero.mp (by simpa [p, pow_two] using haroot)
      · have hsub : f (a - a0) = 0 := RingHom.mem_ker.mp hacongr
        rw [map_sub, ha0, sub_eq_zero] at hsub
        exact hsub

section AdicTransport
variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Adic completeness is preserved by a linear equivalence of modules over the
same base ring and with respect to the same ideal. -/
theorem isAdicComplete_of_linearEquiv
    (I : Ideal R) (e : M ≃ₗ[R] N) [IsAdicComplete I M] :
    IsAdicComplete I N := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  constructor
  · intro x y hxy
    have hpre :
        e.symm x = e.symm y := by
      apply (AdicCompletion.of_bijective I M).1
      apply (AdicCompletion.congr I e).injective
      simpa [AdicCompletion.congr_apply, AdicCompletion.map_of] using hxy
    exact e.symm.injective hpre
  · intro y
    obtain ⟨m, hm⟩ :=
      (AdicCompletion.of_bijective I M).2
        ((AdicCompletion.congr I e).symm y)
    refine ⟨e m, ?_⟩
    calc
      AdicCompletion.of I N (e m) =
          AdicCompletion.congr I e (AdicCompletion.of I M m) := by
        simp [AdicCompletion.congr_apply, AdicCompletion.map_of]
      _ = AdicCompletion.congr I e
          ((AdicCompletion.congr I e).symm y) := by
        rw [hm]
      _ = y := (AdicCompletion.congr I e).apply_symm_apply y

/-- Membership in a power of the extended ideal is the same as membership in
the corresponding base-adic submodule after restricting scalars. -/
theorem mem_map_algebraMap_pow_iff_mem_pow_smul_top
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ (I.map (algebraMap R S)) ^ n ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

/-- The same scalar-restriction comparison as a submodule-membership statement. -/
theorem mem_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S) ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  simpa only [smul_eq_mul, Ideal.mul_top] using
    (mem_map_algebraMap_pow_iff_mem_pow_smul_top
      (R := R) (S := S) I n (x := x))

/-- Congruence modulo powers of an extended ideal is unchanged after
restricting scalars to the base ring. -/
theorem smodEq_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    {x y : S} (n : ℕ) :
    x ≡ y [SMOD ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S)] ↔
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule R S)] := by
  rw [SModEq.sub_mem, SModEq.sub_mem]
  exact mem_map_algebraMap_pow_smul_top_iff (I := I) n

/-- Restricting scalars along an algebra map does not change precompleteness
for the ideal generated by the base ideal. -/
theorem isPrecomplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsPrecomplete (I.map (algebraMap R S)) S ↔ IsPrecomplete I S := by
  constructor
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfS :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n
            [SMOD ((I.map (algebraMap R S)) ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mpr (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfS
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mp (hL n)
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfR :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mp (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfR
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mpr (hL n)

/-- Restricting scalars along an algebra map does not change adic
completeness for the ideal generated by the base ideal. -/
theorem isAdicComplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsAdicComplete (I.map (algebraMap R S)) S ↔ IsAdicComplete I S := by
  constructor
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mp h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mp h.toIsPrecomplete }
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mpr h.toIsPrecomplete }


end AdicTransport

theorem linearEquiv_comap_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R M) := by
  rw [Submodule.comap_equiv_eq_map_symm]
  rw [Submodule.map_smul'']
  rw [Submodule.map_top]
  simp

/-- Mapping an adic power submodule along a linear equivalence gives the
corresponding adic power submodule on the target. -/
theorem linearEquiv_map_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R N) := by
  rw [Submodule.map_smul'']
  rw [Submodule.map_top]
  simp

/-- Adic Hausdorffness is preserved by linear equivalence of modules. -/
theorem isHausdorff_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsHausdorff I M] : IsHausdorff I N := by
  refine ⟨fun y hy => ?_⟩
  have hsymm : e.symm y = 0 := by
    apply IsHausdorff.haus (I := I) (M := M) (show IsHausdorff I M from inferInstance)
    intro n
    have hy' : e.symm y ≡ e.symm 0
        [SMOD ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] := by
      have hy0 : e (e.symm y) ≡ e (e.symm 0)
          [SMOD (I ^ n • ⊤ : Submodule R N)] := by
        simpa using hy n
      exact SModEq.comap (I ^ n • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hy0
    simpa [linearEquiv_comap_pow_smul_top (I := I) e n] using hy'
  exact e.symm.injective (by simpa using hsymm)

/-- Adic precompleteness is preserved by linear equivalence of modules. -/
theorem isPrecomplete_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsPrecomplete I M] : IsPrecomplete I N := by
  refine ⟨fun f hf => ?_⟩
  have hcf :
      ∀ {m n : ℕ}, m ≤ n →
        e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    have hfn : e (e.symm (f m)) ≡ e (e.symm (f n))
        [SMOD (I ^ m • ⊤ : Submodule R N)] := by
      simpa using hf hmn
    have hcomap : e.symm (f m) ≡ e.symm (f n)
        [SMOD ((I ^ m • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] :=
      SModEq.comap (I ^ m • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hfn
    simpa [linearEquiv_comap_pow_smul_top (I := I) e m] using hcomap
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (show IsPrecomplete I M from inferInstance) hcf
  refine ⟨e L, fun n => ?_⟩
  have hmap : e (e.symm (f n)) ≡ e L
      [SMOD ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N))] :=
    SModEq.map (hL n) (e : M →ₗ[R] N)
  simpa [linearEquiv_map_pow_smul_top (I := I) e n] using hmap

/-- Hausdorffness for an ideal is invariant under a linear equivalence. -/
theorem isHausdorff_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsHausdorff I N ↔ IsHausdorff I M := by
  constructor
  · intro h
    let : IsHausdorff I N := h
    exact isHausdorff_of_linearEquiv I e.symm
  · intro h
    let : IsHausdorff I M := h
    exact isHausdorff_of_linearEquiv I e

/-- Precompleteness for an ideal is invariant under a linear equivalence. -/
theorem isPrecomplete_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsPrecomplete I N ↔ IsPrecomplete I M := by
  constructor
  · intro h
    let : IsPrecomplete I N := h
    exact isPrecomplete_of_linearEquiv I e.symm
  · intro h
    let : IsPrecomplete I M := h
    exact isPrecomplete_of_linearEquiv I e

/-- Same-universe finite modules over a Noetherian adically complete ring are
adically complete. -/
theorem isAdicComplete_of_moduleFinite_sameUniverse
    {R M : Type u} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  let e : M ≃ₗ[R] AdicCompletion I M :=
    (TensorProduct.lid R M).symm.trans
      ((TensorProduct.congr (AdicCompletion.ofLinearEquiv I R)
        (LinearEquiv.refl R M)).trans
        ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R))
  have heq : (e : M →ₗ[R] AdicCompletion I M) = AdicCompletion.of I M := by
    ext x n
    simp [e]
    exact one_smul (R ⧸ (I ^ n • ⊤ : Ideal R))
      (Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R M)) x)
  have hebij : Function.Bijective (e : M → AdicCompletion I M) := e.bijective
  rw [← heq]
  exact hebij

/-- A finite module over a Noetherian adically complete ring is adically complete.

This is a universe-polymorphic wrapper around mathlib's tensor-product
finite-module completion theorem. -/
theorem isAdicComplete_of_moduleFinite
    {R : Type u} {M : Type v} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  let : Small.{u} M := Module.Finite.small R M
  let : Module.Finite R (Shrink.{u} M) :=
    Module.Finite.of_surjective
      ((Shrink.linearEquiv R M).symm : M →ₗ[R] Shrink.{u} M)
      (Shrink.linearEquiv R M).symm.surjective
  have : IsAdicComplete I (Shrink.{u} M) :=
    isAdicComplete_of_moduleFinite_sameUniverse (I := I)
  exact NT0187FiniteClosure.isAdicComplete_of_linearEquiv
    (I := I) (Shrink.linearEquiv R M)

/-- A finite algebra over a Noetherian `I`-adically complete base is Henselian
along the ideal generated by `I`. -/
theorem henselianRing_map_algebraMap_of_moduleFinite_of_isAdicComplete
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [IsNoetherianRing R] [Module.Finite R S]
    [IsAdicComplete I R] :
    HenselianRing S (I.map (algebraMap R S)) := by
  have hRS : IsAdicComplete I S :=
    isAdicComplete_of_moduleFinite (I := I) (M := S)
  have hmap : IsAdicComplete (I.map (algebraMap R S)) S :=
    (isAdicComplete_map_algebraMap_iff (I := I) (S := S)).2 hRS
  let : IsAdicComplete (I.map (algebraMap R S)) S := hmap
  infer_instance

/-- An Artinian ring whose idempotents are all trivial has at most one prime.

This is the topological/idempotent bridge used in the Henselian frontier:
in an Artinian ring, `Spec` is discrete, so a hypothetical singleton clopen
separating two primes is represented by an idempotent. -/
theorem primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial
    {A : Type u} [CommRing A] [IsArtinianRing A]
    (hidempotent : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Subsingleton (PrimeSpectrum A) := by
  constructor
  intro P Q
  by_contra hPQ
  have hclopen : IsClopen ({P} : Set (PrimeSpectrum A)) :=
    isClopen_discrete {P}
  rcases PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hclopen with
    ⟨e, heidem, heopen⟩
  rcases hidempotent e heidem with rfl | rfl
  · have hPmem :
        P ∈ (PrimeSpectrum.basicOpen (0 : A) : Set (PrimeSpectrum A)) := by
      rw [← heopen]
      exact Set.mem_singleton P
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hPmem (Ideal.zero_mem _)
  · have hQmem : Q ∈ ({P} : Set (PrimeSpectrum A)) := by
      rw [heopen]
      simp
    exact hPQ hQmem.symm

/-- Over a local base ring, the canonical map from an algebra to the fiber over
the maximal ideal is surjective. -/
theorem maximalIdeal_fiber_includeRight_surjective
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] :
    Function.Surjective
      (Algebra.TensorProduct.includeRight :
        S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) := by
  intro x
  rcases Ideal.Fiber.exists_smul_eq_one_tmul
      (p := IsLocalRing.maximalIdeal R) (S := S) x with
    ⟨r, hr, s, hs⟩
  have hrunit : IsUnit r := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
    exact Classical.not_not.mp hr
  rcases hrunit with ⟨u, rfl⟩
  refine ⟨(↑u⁻¹ : R) • s, ?_⟩
  have hs' := congrArg (fun y =>
      (↑u⁻¹ : R) • y) hs
  simpa [Algebra.TensorProduct.includeRight_apply, smul_smul,
    Units.inv_mul, one_smul] using hs'.symm

/-- Over a local base ring, the kernel of the canonical map from an algebra to
the fiber over the maximal ideal is the ideal generated by the maximal ideal of
the base.

This is the Ideal.Fiber form of the residue-field tensor kernel calculation:
S -> (maximalIdeal R).Fiber S has kernel maximalIdeal R * S. -/
theorem maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] :
    RingHom.ker ((Algebra.TensorProduct.includeRight :
      S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) :
        S →+* (IsLocalRing.maximalIdeal R).Fiber S) =
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let e : (IsLocalRing.maximalIdeal R).Fiber S ≃ₐ[R] S ⧸ I :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField
        (IsLocalRing.maximalIdeal R))) .refl).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
      (IsLocalRing.maximalIdeal R)).symm.restrictScalars _)
  have he_apply (s : S) :
      e ((Algebra.TensorProduct.includeRight :
        S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s) =
        Ideal.Quotient.mk I s := by
    simpa [e, I, Algebra.TensorProduct.includeRight_apply] using
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul
        (B := S) (I := IsLocalRing.maximalIdeal R) s (1 : R))
  ext s
  constructor
  · intro hs
    have hq :
        e ((Algebra.TensorProduct.includeRight :
          S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s) = 0 := by
      simpa using congrArg e hs
    rw [he_apply s] at hq
    simpa [I, Ideal.Quotient.eq_zero_iff_mem] using hq
  · intro hs
    change (Algebra.TensorProduct.includeRight :
      S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s = 0
    apply e.injective
    rw [he_apply s, map_zero]
    simpa [I, Ideal.Quotient.eq_zero_iff_mem] using hs


end
end NT0187FiniteClosure

namespace NT0187FiniteClosure
noncomputable section
variable (R K L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

include K in
lemma closure_faithful : FaithfulSMul R (integralClosure R L) := by
  apply (faithfulSMul_iff_algebraMap_injective R (integralClosure R L)).mpr
  intro x y he
  apply IsFractionRing.injective R K
  apply (algebraMap K L).injective
  have hh := congrArg (fun z : integralClosure R L => (z : L)) he
  change algebraMap R L x=algebraMap R L y at hh
  simpa only [IsScalarTower.algebraMap_apply R K L] using hh

variable {R K L}
lemma integralClosure_henselianRing_of_finite_separable
    [Algebra.IsSeparable K L] :
    HenselianRing (integralClosure R L)
      ((IsLocalRing.maximalIdeal R).map (algebraMap R (integralClosure R L))) := by
  letI : Module.Finite R (integralClosure R L) :=
    IsIntegralClosure.finite R K L (integralClosure R L)
  exact henselianRing_map_algebraMap_of_moduleFinite_of_isAdicComplete

theorem integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
    [Algebra.IsSeparable K L] :
    Subsingleton
      (PrimeSpectrum
        ((IsLocalRing.maximalIdeal R).Fiber (integralClosure R L))) := by
  let B := integralClosure R L
  let : IsNoetherianRing R :=
    inferInstance
  let : IsFractionRing R K :=
    inferInstance
  let : IsIntegrallyClosed R :=
    inferInstance
  let : Module.Finite R B :=
    IsIntegralClosure.finite R K L B
  let : Algebra.QuasiFinite R B := by
    infer_instance
  let : IsArtinianRing ((IsLocalRing.maximalIdeal R).Fiber B) := by
    infer_instance
  refine primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial ?_
  intro e he
  let : HenselianRing B
      ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
    integralClosure_henselianRing_of_finite_separable (R := R) (K := K) (L := L)
  let : HenselianRing B
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          B →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber B) :
          B →+* (IsLocalRing.maximalIdeal R).Fiber B)) := by
    rw [maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
      (R := R) (S := B)]
    infer_instance
  let φ : B →+* (IsLocalRing.maximalIdeal R).Fiber B :=
    (Algebra.TensorProduct.includeRight :
      B →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber B)
  have hsurj : Function.Surjective φ := by
    simpa [φ] using
      (maximalIdeal_fiber_includeRight_surjective
        (R := R) (S := B))
  rcases exists_idempotent_lift_of_surjective_henselianRing_ker
      φ hsurj e he with
    ⟨b, hbidem, hbmap⟩
  let : IsDomain B := by
    change IsDomain (integralClosure R L)
    infer_instance
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hbidem with rfl | rfl
  · left
    rw [← hbmap]
    simp [φ]
  · right
    rw [← hbmap]
    exact (Algebra.TensorProduct.includeRight :
      B →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber B).map_one

/-- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is local.

This is the record-free localness form of the Henselian finite-extension
frontier.  It uses the residue-fiber singleton theorem above and integral
lies-over, without assuming a chosen target
valuation ring. -/
theorem integralClosure_isLocalRing_of_finite_separable
    [Algebra.IsSeparable K L] :
    IsLocalRing (integralClosure R L) := by
  let B := integralClosure R L
  let : Algebra.IsIntegral R B := by
    change Algebra.IsIntegral R
      (integralClosure R L)
    infer_instance
  let : FaithfulSMul R B :=
    closure_faithful R K L
  have hNonempty :
      Nonempty (Ideal.primesOver (IsLocalRing.maximalIdeal R) B) := by
    rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral
        (S := B) (IsLocalRing.maximalIdeal R) with
      ⟨P, hPmax, hPover⟩
    exact ⟨⟨P, hPmax.isPrime, hPover⟩⟩
  let : Subsingleton (PrimeSpectrum ((IsLocalRing.maximalIdeal R).Fiber B)) :=
    integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
      (R := R) (K := K) (L := L)
  have hPrimeSub :
      Subsingleton (Ideal.primesOver (IsLocalRing.maximalIdeal R) B) := by
    constructor
    intro P Q
    let e := PrimeSpectrum.primesOverOrderIsoFiber
      R B (IsLocalRing.maximalIdeal R)
    exact e.injective (Subsingleton.elim (e P) (e Q))
  rcases hNonempty with ⟨P⟩
  have hPrimesSingleton :
      Ideal.primesOver (IsLocalRing.maximalIdeal R) B = {P.1} := by
    let : Subsingleton (Ideal.primesOver (IsLocalRing.maximalIdeal R) B) := hPrimeSub
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨P.2, ?_⟩
    intro Q hQ
    exact congrArg Subtype.val
      (Subsingleton.elim
        (⟨Q, hQ⟩ : Ideal.primesOver (IsLocalRing.maximalIdeal R) B) P)
  have hPmem : P.1 ∈ Ideal.primesOver (IsLocalRing.maximalIdeal R) B := P.2
  let : Nonempty (MaximalSpectrum B) :=
    ⟨⟨P.1, Ideal.isMaximal_of_mem_primesOver hPmem⟩⟩
  have hMaxSub : Subsingleton (MaximalSpectrum B) := by
    constructor
    intro M N
    apply MaximalSpectrum.ext
    have hMcomap :
        (M.asIdeal.comap (algebraMap R B)) =
          (IsLocalRing.maximalIdeal R) :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := R) M.asIdeal)
    have hNcomap :
        (N.asIdeal.comap (algebraMap R B)) =
          (IsLocalRing.maximalIdeal R) :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := R) N.asIdeal)
    have hMmem :
        M.asIdeal ∈ Ideal.primesOver (IsLocalRing.maximalIdeal R) B :=
      ⟨M.isMaximal.isPrime, ⟨hMcomap.symm⟩⟩
    have hNmem :
        N.asIdeal ∈ Ideal.primesOver (IsLocalRing.maximalIdeal R) B :=
      ⟨N.isMaximal.isPrime, ⟨hNcomap.symm⟩⟩
    have hMeq : M.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hMmem
    have hNeq : N.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hNmem
    exact hMeq.trans hNeq.symm
  exact IsLocalRing.of_singleton_maximalSpectrum


end
end NT0187FiniteClosure

/- The local integral-closure DVR argument is adapted from Naganori
Yamaguchi's 2026 Apache-2.0 ConcreteDVFFiniteIntegralClosure.lean. -/
namespace NT0187FiniteClosure
open ValuativeRel
noncomputable section
variable {R K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

include K in
lemma closure_not_isField : ¬IsField (integralClosure R L) := by
  letI := closure_faithful R K L
  intro hfield
  have hR : IsField R := isField_of_isIntegral_of_isField
    (R:=R) (S:=integralClosure R L)
    (FaithfulSMul.algebraMap_injective R (integralClosure R L)) hfield
  exact IsDiscreteValuationRing.not_isField R hR

include K in
lemma closure_isDiscreteValuationRing : IsDiscreteValuationRing (integralClosure R L) := by
  letI := integralClosure_isLocalRing_of_finite_separable (R:=R) (K:=K) (L:=L)
  letI : IsDedekindDomain (integralClosure R L) := integralClosure.isDedekindDomain R K L
  letI : IsNoetherianRing (integralClosure R L) :=
    integralClosure.isNoetherianRing (A:=R) (K:=K) L
  exact ((IsDiscreteValuationRing.TFAE (integralClosure R L)
    (closure_not_isField (R:=R) (K:=K) (L:=L))).out 2 0).mp
      (show IsDedekindDomain (integralClosure R L) from inferInstance)

/-- The ACTUAL integral closure in every finite separable extension of the
benchmark's field is a DVR, without finite-residue assumptions. -/
lemma exact_base_closure_isDiscreteValuationRing
    (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (integralClosure 𝒪[K] L) := by
  letI := NT0187Adic.base_isAdicComplete K
  exact closure_isDiscreteValuationRing (R:=𝒪[K]) (K:=K) (L:=L)

end
end NT0187FiniteClosure

namespace NT0187FiniteClosure
open IsLocalRing
noncomputable section
variable {R K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAdicComplete (maximalIdeal R) R]

/-- The chosen valuation above the base in a finite extension is precisely
its actual integral closure. This does not assume uniqueness of extension. -/
lemma finite_valuationSubring_eq_integralClosure (O : ValuationSubring L)
    (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap R K).range) :
    O.toSubring=(integralClosure R L).toSubring := by
  let C := integralClosure R L
  letI : IsDiscreteValuationRing C := closure_isDiscreteValuationRing (R:=R) (K:=K) (L:=L)
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hC : ∀ z : L, z∈C.toSubring ∨ z⁻¹∈C.toSubring := by
    intro z
    rcases ValuationRing.isInteger_or_isInteger (R:=C) (K:=L) z with hz|hz
    · obtain ⟨a,ha⟩ := hz
      exact Or.inl (ha ▸ a.property)
    · obtain ⟨a,ha⟩ := hz
      exact Or.inr (ha ▸ a.property)
  let A : ValuationSubring L := ValuationSubring.ofSubring C.toSubring hC
  letI : IsDiscreteValuationRing A := by change IsDiscreteValuationRing C; infer_instance
  let f : R →+* O := ((algebraMap K L).comp (algebraMap R K)).codRestrict O.toSubring
    (fun r => by
      change algebraMap K L (algebraMap R K r)∈O
      rw [←ValuationSubring.mem_comap]
      change algebraMap R K r∈(O.comap (algebraMap K L)).toSubring
      rw [hO]
      exact ⟨r,rfl⟩)
  letI : Algebra R O := f.toAlgebra
  letI : IsScalarTower R O L := IsScalarTower.of_algebraMap_eq' (by
    ext r
    change algebraMap R L r=algebraMap K L (algebraMap R K r)
    exact IsScalarTower.algebraMap_apply R K L r)
  have hle : A≤O := by
    intro x hx
    have hi : IsIntegral R x := hx
    have hiO : IsIntegral O x := hi.tower_top
    obtain ⟨a,ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=O) (K:=L)).mp hiO
    exact ha ▸ a.property
  have hproper : O≠⊤ := by
    intro htop
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπK : algebraMap R K π≠0 := by
      simpa only [map_zero] using (IsFractionRing.injective R K).ne hπ.ne_zero
    have hinv : (algebraMap R K π)⁻¹∈(algebraMap R K).range := by
      rw [←hO,htop]
      trivial
    obtain ⟨s,hs⟩ := hinv
    apply hπ.not_isUnit
    apply IsUnit.of_mul_eq_one s
    apply IsFractionRing.injective R K
    rw [map_mul,hs,mul_inv_cancel₀ hπK,map_one]
  have heq : A=O := A.eq_of_le_of_ne_top hle hproper
  exact (congrArg ValuationSubring.toSubring heq).symm

/-- Every chosen valuation above the benchmark's base in a finite separable
extension has an ACTUAL discrete valuation ring. -/
lemma finite_valuationSubring_isDiscreteValuationRing (O : ValuationSubring L)
    (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap R K).range) :
    IsDiscreteValuationRing O := by
  have heq := finite_valuationSubring_eq_integralClosure O hO
  have he : O≃+*integralClosure R L :=
    RingEquiv.subringCongr heq
  letI := closure_isDiscreteValuationRing (R:=R) (K:=K) (L:=L)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing he.symm

end
end NT0187FiniteClosure

namespace NT0187FiniteClosure
open ValuativeRel
open scoped Pointwise
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [Field F] [Algebra K F]
    (O : ValuationSubring F)
    (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)

include hO in
lemma finite_subfield_valuation_eq_integralClosure
    (E : IntermediateField K F) [FiniteDimensional K E] :
    (O.comap (algebraMap E F)).toSubring=(integralClosure 𝒪[K] E).toSubring := by
  letI := NT0187Adic.base_isAdicComplete K
  apply finite_valuationSubring_eq_integralClosure (R:=𝒪[K]) (K:=K) (L:=E)
  calc
    ((O.comap (algebraMap E F)).comap (algebraMap K E)).toSubring =
        (O.comap (algebraMap K F)).toSubring := by
      ext x
      change algebraMap E F (algebraMap K E x)∈O ↔ algebraMap K F x∈O
      rw [←IsScalarTower.algebraMap_apply K E F]
    _ = _ := hO

include hO in
lemma finite_subfield_valuation_isDiscreteValuationRing
    (E : IntermediateField K F) [FiniteDimensional K E] :
    IsDiscreteValuationRing (O.comap (algebraMap E F)) := by
  letI := exact_base_closure_isDiscreteValuationRing K E
  have he := RingEquiv.subringCongr (finite_subfield_valuation_eq_integralClosure O hO E)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing he.symm

include hO in
lemma integral_mem_of_restriction {x : F} (hx : IsIntegral 𝒪[K] x) : x∈O := by
  let f : 𝒪[K] →+* O := ((algebraMap K F).comp (algebraMap 𝒪[K] K)).codRestrict O.toSubring
    (fun r => by
      change algebraMap K F (algebraMap 𝒪[K] K r)∈O
      rw [←ValuationSubring.mem_comap]
      change algebraMap 𝒪[K] K r∈(O.comap (algebraMap K F)).toSubring
      rw [hO]
      exact ⟨r,rfl⟩)
  letI : Algebra 𝒪[K] O := f.toAlgebra
  letI : IsScalarTower 𝒪[K] O F := IsScalarTower.of_algebraMap_eq' (by
    ext r
    change algebraMap 𝒪[K] F r=algebraMap K F (algebraMap 𝒪[K] K r)
    exact IsScalarTower.algebraMap_apply 𝒪[K] K F r)
  have hxO : IsIntegral O x := hx.tower_top
  obtain ⟨a,ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=O) (K:=F)).mp hxO
  exact ha ▸ a.property

include hO in
/-- Over the exact complete base, the selected valuation ring in ANY algebraic
extension is the actual integral closure of the base valuation ring. -/
lemma algebraic_valuationSubring_eq_integralClosure [Algebra.IsAlgebraic K F] :
    O.toSubring=(integralClosure 𝒪[K] F).toSubring := by
  ext x
  constructor
  · intro hx
    let E : IntermediateField K F := IntermediateField.adjoin K {x}
    letI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R:=K) x)
    let xE : E := ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩
    have hiE : IsIntegral 𝒪[K] xE := by
      change xE∈(integralClosure 𝒪[K] E).toSubring
      rw [←finite_subfield_valuation_eq_integralClosure O hO E]
      exact hx
    exact hiE.map (E.val.restrictScalars 𝒪[K])
  · exact integral_mem_of_restriction O hO

include hO in
/-- Completeness forces every base automorphism of the algebraic extension
to preserve the selected valuation: the ACTUAL decomposition group is all. -/
lemma decompositionSubgroup_eq_top [Algebra.IsAlgebraic K F] :
    O.decompositionSubgroup K=⊤ := by
  ext σ
  simp only [Subgroup.mem_top,iff_true]
  change σ • O=O
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ⁻¹ x∈O.toSubring ↔ x∈O.toSubring
  rw [algebraic_valuationSubring_eq_integralClosure O hO]
  change IsIntegral 𝒪[K] (σ⁻¹ x) ↔ IsIntegral 𝒪[K] x
  constructor
  · intro hx
    simpa using hx.map (σ.toAlgHom.restrictScalars 𝒪[K])
  · intro hx
    exact hx.map (σ.symm.toAlgHom.restrictScalars 𝒪[K])

end
end NT0187FiniteClosure

namespace NT0187InertiaBridge
open IsLocalRing
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma inertiaSubgroup_eq_ideal_inertia (O : ValuationSubring L) :
    O.inertiaSubgroup K = (maximalIdeal O).inertia (O.decompositionSubgroup K) := by
  ext σ
  change (MulSemiringAction.toRingAut (O.decompositionSubgroup K)
    (ResidueField O) σ = 1) ↔ ∀ x : O, σ • x-x ∈ maximalIdeal O
  constructor
  · intro h x
    rw [←residue_eq_zero_iff, map_sub, ResidueField.residue_smul]
    exact sub_eq_zero.mpr (congrArg (fun f : RingAut (ResidueField O) => f (residue O x)) h)
  · intro h
    apply RingEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    exact sub_eq_zero.mp (by
      simpa only [map_sub, ResidueField.residue_smul] using (residue_eq_zero_iff (σ • x-x)).mpr (h x))

/-- The actual decomposition group, when full, has the original field action. -/
def decompositionEquiv (O : ValuationSubring L) (hD : O.decompositionSubgroup K=⊤) :
    O.decompositionSubgroup K ≃* Gal(L/K) where
  toFun := Subtype.val
  invFun σ := ⟨σ,by rw [hD]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section Finite
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [Algebra R L] [IsFractionRing R K] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [Algebra R O] [IsScalarTower R K L]
  [IsScalarTower R O L] [Module.Finite R O] [IsDiscreteValuationRing O]
  [IsLocalHom (algebraMap R O)] [PerfectField (R ⧸ maximalIdeal R)]

/-- Finite Hilbert theory computes the order of the valuation-defined inertia
subgroup, for the actual chosen valuation and its actual maximal ideal. -/
lemma card_inertia_eq_ramificationIdx (hD : O.decompositionSubgroup K=⊤) :
    Nat.card (O.inertiaSubgroup K) =
      Ideal.ramificationIdx (maximalIdeal R) (maximalIdeal O) := by
  let G := O.decompositionSubgroup K
  letI : IsGaloisGroup G K L := IsGaloisGroup.of_mulEquiv (decompositionEquiv O hD)
    (fun _ _ => rfl)
  letI : SMulDistribClass G O L := ⟨fun σ x y => by
    change (σ : L ≃ₐ[K] L) ((x : L)*y) =
      ((σ : L ≃ₐ[K] L) x)*(σ : L ≃ₐ[K] L) y
    exact map_mul _ _ _⟩
  letI : IsGaloisGroup G R O := IsGaloisGroup.of_isFractionRing G R O K L
  letI : FaithfulSMul R O := FaithfulSMul.of_field_isFractionRing R O K L
  letI : Module.Finite (R ⧸ maximalIdeal R) (O ⧸ maximalIdeal O) :=
    IsLocalRing.ResidueField.finite_of_module_finite
  letI : Algebra.IsSeparable (R ⧸ maximalIdeal R) (O ⧸ maximalIdeal O) := inferInstance
  have hm : maximalIdeal R≠⊥ := IsDiscreteValuationRing.not_a_field R
  rw [inertiaSubgroup_eq_ideal_inertia]
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G:=G) (maximalIdeal R) hm]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx (maximalIdeal R) (maximalIdeal O) G

end Finite

end
end NT0187InertiaBridge

/-! Ramification index one in a finite inertia fixed field. The proof uses
Hilbert's cardinal formula twice and multiplicativity of ramification indices;
it does not assume that either residue field is finite. -/
namespace NT0187FiniteInertiaTower
open IsLocalRing Ideal
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {R C B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra R C] [Algebra C B] [Algebra R B] [IsScalarTower R C B]
  [IsLocalHom (algebraMap R C)] [IsLocalHom (algebraMap C B)]
  [Module.Finite R B] [Module.Finite C B]
  [Module.IsTorsionFree R C] [Module.IsTorsionFree C B] [Module.IsTorsionFree R B]
  [PerfectField (R ⧸ maximalIdeal R)] [PerfectField (C ⧸ maximalIdeal C)]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G R B]
  [IsGaloisGroup ((maximalIdeal B).inertia G) C B]

include G B in
lemma ramificationIdx_eq_one :
    ramificationIdx (maximalIdeal R) (maximalIdeal C)=1 := by
  letI : Module.Finite (R ⧸ maximalIdeal R) (B ⧸ maximalIdeal B) :=
    IsLocalRing.ResidueField.finite_of_module_finite
  letI : Module.Finite (C ⧸ maximalIdeal C) (B ⧸ maximalIdeal B) :=
    IsLocalRing.ResidueField.finite_of_module_finite
  let H := (maximalIdeal B).inertia G
  have hinertia : (maximalIdeal B).inertia H=⊤ := by
    ext σ
    exact iff_true_intro σ.property
  have hR : Nat.card H=ramificationIdx (maximalIdeal R) (maximalIdeal B) := by
    rw [card_inertia_eq_ramificationIdxIn (G:=G) (maximalIdeal R)
      (IsDiscreteValuationRing.not_a_field R)]
    exact ramificationIdxIn_eq_ramificationIdx (maximalIdeal R) (maximalIdeal B) G
  have hC : Nat.card H=ramificationIdx (maximalIdeal C) (maximalIdeal B) := by
    have hc := card_inertia_eq_ramificationIdxIn (G:=H) (maximalIdeal C)
      (IsDiscreteValuationRing.not_a_field C) (maximalIdeal B)
    rw [hinertia] at hc
    rw [Nat.card_congr (Subgroup.topEquiv.toEquiv)] at hc
    exact hc.trans (ramificationIdxIn_eq_ramificationIdx
      (maximalIdeal C) (maximalIdeal B) H)
  have ht := ramificationIdx_algebra_tower' (maximalIdeal R) (maximalIdeal C) (maximalIdeal B)
  rw [←hR,←hC] at ht
  have hn : Nat.card H≠0 := Nat.card_pos.ne'
  exact (Nat.mul_right_cancel (Nat.pos_of_ne_zero hn) (by simpa using ht.symm :
    ramificationIdx (maximalIdeal R) (maximalIdeal C)*Nat.card H = 1*Nat.card H))

end
end NT0187FiniteInertiaTower

namespace NT0187InertiaBridge
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def finiteInertiaField (O : ValuationSubring L) : IntermediateField K L :=
  FixedPoints.intermediateField (O.inertiaSubgroup K)

lemma mem_finiteInertiaField (O : ValuationSubring L) (x : L) :
    x∈finiteInertiaField (K:=K) O ↔
      ∀ σ∈O.inertiaSubgroup K, (σ : L≃ₐ[K]L) x=x := by
  constructor
  · intro h σ hσ
    exact h ⟨σ,hσ⟩
  · intro h σ
    exact h σ.val σ.property

lemma isGaloisGroup_inertia_fixedField [FiniteDimensional K L] [IsGalois K L]
    (O : ValuationSubring L) (hD : O.decompositionSubgroup K=⊤) :
    IsGaloisGroup (O.inertiaSubgroup K) (finiteInertiaField (K:=K) O) L := by
  letI : IsGaloisGroup (O.decompositionSubgroup K) K L :=
    IsGaloisGroup.of_mulEquiv (decompositionEquiv O hD) (fun _ _ => rfl)
  exact IsGaloisGroup.subgroup (O.decompositionSubgroup K) K L (O.inertiaSubgroup K)

end
end NT0187InertiaBridge

namespace NT0187ChosenInertia
open ValuativeRel IsLocalRing
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {K L : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L)
  (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap 𝒪[K] K).range)

def baseHom : 𝒪[K] →+* O :=
  ((algebraMap K L).comp (algebraMap 𝒪[K] K)).codRestrict O.toSubring (fun r => by
    change algebraMap K L (algebraMap 𝒪[K] K r)∈O
    rw [←ValuationSubring.mem_comap]
    change algebraMap 𝒪[K] K r∈(O.comap (algebraMap K L)).toSubring
    rw [hO]
    exact ⟨r,rfl⟩)

/-- The valuation-defined finite inertia group has order equal to the ACTUAL
ramification index of the selected finite-extension valuation ring. -/
lemma card_inertia_eq_ramificationIdx :
    letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
    Nat.card (O.inertiaSubgroup K)=
      Ideal.ramificationIdx (maximalIdeal 𝒪[K]) (maximalIdeal O) := by
  letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
  letI : IsScalarTower 𝒪[K] O L := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact IsScalarTower.algebraMap_apply 𝒪[K] K L r)
  letI := NT0187Adic.base_isAdicComplete K
  letI : IsDiscreteValuationRing O :=
    NT0187FiniteClosure.finite_valuationSubring_isDiscreteValuationRing (R:=𝒪[K]) (K:=K) O hO
  have heq := NT0187FiniteClosure.finite_valuationSubring_eq_integralClosure
    (R:=𝒪[K]) (K:=K) O hO
  let e : O≃ₐ[𝒪[K]]integralClosure 𝒪[K] L :=
    { RingEquiv.subringCongr heq with commutes' := fun _ => rfl }
  letI : Module.Finite 𝒪[K] (integralClosure 𝒪[K] L) :=
    IsIntegralClosure.finite 𝒪[K] K L (integralClosure 𝒪[K] L)
  letI : PerfectField (𝒪[K] ⧸ maximalIdeal 𝒪[K]) := inferInstanceAs (PerfectField 𝓀[K])
  letI : Module.Finite 𝒪[K] O := Module.Finite.equiv e.symm.toLinearEquiv
  letI : FaithfulSMul 𝒪[K] O := FaithfulSMul.of_field_isFractionRing 𝒪[K] O K L
  letI : IsLocalHom (algebraMap 𝒪[K] O) := inferInstance
  exact NT0187InertiaBridge.card_inertia_eq_ramificationIdx 𝒪[K] O
    (NT0187FiniteClosure.decompositionSubgroup_eq_top O hO)

end
end NT0187ChosenInertia

namespace NT0187ChosenInertia
open ValuativeRel IsLocalRing
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {K L : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field L] [Algebra K L]
  [FiniteDimensional K L] (O : ValuationSubring L)
  (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap 𝒪[K] K).range)

include hO in
lemma restriction_condition (E : IntermediateField K L) :
    ((O.comap E.val).comap (algebraMap K E)).toSubring=
      (algebraMap 𝒪[K] K).range := by
  calc
    _ = (O.comap (algebraMap K L)).toSubring := by
      ext x
      change algebraMap K L x∈O ↔ algebraMap K L x∈O
      rfl
    _ = _ := hO

lemma moduleFinite :
    letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
    Module.Finite 𝒪[K] O := by
  letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
  letI := NT0187Adic.base_isAdicComplete K
  have heq := NT0187FiniteClosure.finite_valuationSubring_eq_integralClosure
    (R:=𝒪[K]) (K:=K) O hO
  let e : O≃ₐ[𝒪[K]]integralClosure 𝒪[K] L :=
    { RingEquiv.subringCongr heq with commutes' := fun _ => rfl }
  letI : Module.Finite 𝒪[K] (integralClosure 𝒪[K] L) :=
    IsIntegralClosure.finite 𝒪[K] K L (integralClosure 𝒪[K] L)
  exact Module.Finite.equiv e.symm.toLinearEquiv


end
end NT0187ChosenInertia

namespace NT0187ChosenInertia
open ValuativeRel IsLocalRing
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {K L : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field L] [Algebra K L]
  [FiniteDimensional K L] (O : ValuationSubring L)
  (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap 𝒪[K] K).range)

set_option maxHeartbeats 800000 in
/-- The ACTUAL valuation ring on the finite inertia fixed field is unramified
in the sense of having ramification index one over the original base DVR. -/
lemma intermediate_ramificationIdx_eq_one [IsGalois K L]
    (E : IntermediateField K L) [IsGaloisGroup (O.inertiaSubgroup K) E L] :
    let V := O.comap E.val.toRingHom
    letI : Algebra 𝒪[K] V :=
      (baseHom (K:=K) (L:=E) V (restriction_condition (K:=K) O hO E)).toAlgebra
    Ideal.ramificationIdx (maximalIdeal 𝒪[K]) (maximalIdeal V)=1 := by
  let V := O.comap E.val.toRingHom
  have hV := restriction_condition (K:=K) O hO E
  letI : Algebra 𝒪[K] V := (baseHom (K:=K) (L:=E) V hV).toAlgebra
  letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
  let f : V →+* O := (E.val.toRingHom.comp (algebraMap V E)).codRestrict O.toSubring
    (fun x => x.property)
  letI : Algebra V O := f.toAlgebra
  letI : Algebra V L := (E.val.toRingHom.comp (algebraMap V E)).toAlgebra
  letI : IsScalarTower V E L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower V O L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower 𝒪[K] O L := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact IsScalarTower.algebraMap_apply 𝒪[K] K L r)
  letI : IsScalarTower 𝒪[K] V E := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro r
    exact IsScalarTower.algebraMap_apply 𝒪[K] K E r)
  letI : IsScalarTower 𝒪[K] V O := IsScalarTower.of_algebraMap_eq' (by ext r; rfl)
  letI : Module.Finite 𝒪[K] O := moduleFinite O hO
  letI : Module.Finite 𝒪[K] V := moduleFinite (K:=K) V hV
  letI : Module.Finite V O := Module.Finite.of_restrictScalars_finite 𝒪[K] V O
  letI : FaithfulSMul 𝒪[K] O := FaithfulSMul.of_field_isFractionRing 𝒪[K] O K L
  letI : FaithfulSMul 𝒪[K] V := FaithfulSMul.of_field_isFractionRing 𝒪[K] V K E
  letI : FaithfulSMul V O := FaithfulSMul.of_field_isFractionRing V O E L
  letI : IsLocalHom (algebraMap 𝒪[K] V) := inferInstance
  letI : IsLocalHom (algebraMap V O) := inferInstance
  letI := NT0187Adic.base_isAdicComplete K
  letI : IsDiscreteValuationRing O :=
    NT0187FiniteClosure.finite_valuationSubring_isDiscreteValuationRing (R:=𝒪[K]) (K:=K) O hO
  letI : IsDiscreteValuationRing V :=
    NT0187FiniteClosure.finite_subfield_valuation_isDiscreteValuationRing O hO E
  letI : PerfectField (𝒪[K] ⧸ maximalIdeal 𝒪[K]) := inferInstanceAs (PerfectField 𝓀[K])
  letI : Algebra (𝒪[K] ⧸ maximalIdeal 𝒪[K]) (V ⧸ maximalIdeal V) :=
    Ideal.Quotient.algebraOfLiesOver (maximalIdeal V) (maximalIdeal 𝒪[K])
  letI : Module (𝒪[K] ⧸ maximalIdeal 𝒪[K]) (V ⧸ maximalIdeal V) := Algebra.toModule
  letI : Module.Finite (𝒪[K] ⧸ maximalIdeal 𝒪[K]) (V ⧸ maximalIdeal V) :=
    IsLocalRing.ResidueField.finite_of_module_finite
  letI : PerfectField (V ⧸ maximalIdeal V) :=
    Algebra.IsAlgebraic.perfectField (K:=𝒪[K] ⧸ maximalIdeal 𝒪[K])
      (L:=V ⧸ maximalIdeal V)
  let G := O.decompositionSubgroup K
  have hD := NT0187FiniteClosure.decompositionSubgroup_eq_top O hO
  letI : IsGaloisGroup G K L := IsGaloisGroup.of_mulEquiv
    (NT0187InertiaBridge.decompositionEquiv O hD) (fun _ _ => rfl)
  letI : SMulDistribClass G O L := ⟨fun σ x y => by
    change (σ : L ≃ₐ[K] L) ((x : L)*y) =
      ((σ : L ≃ₐ[K] L) x)*(σ : L ≃ₐ[K] L) y
    exact map_mul _ _ _⟩
  letI : IsGaloisGroup G 𝒪[K] O := IsGaloisGroup.of_isFractionRing G 𝒪[K] O K L
  let H := O.inertiaSubgroup K
  letI : IsGaloisGroup H E L := inferInstance
  letI : SMulDistribClass H O L := ⟨fun σ x y => by
    change ((σ : G) : L ≃ₐ[K] L) ((x : L)*y) =
      (((σ : G) : L ≃ₐ[K] L) x)*((σ : G) : L ≃ₐ[K] L) y
    exact map_mul _ _ _⟩
  letI : IsGaloisGroup H V O := IsGaloisGroup.of_isFractionRing H V O E L
  have hH : H=(maximalIdeal O).inertia G :=
    NT0187InertiaBridge.inertiaSubgroup_eq_ideal_inertia O
  have hGI : IsGaloisGroup ((maximalIdeal O).inertia G) V O :=
    IsGaloisGroup.of_mulEquiv (MulEquiv.subgroupCongr hH).symm (fun _ _ => rfl)
  letI := hGI
  exact NT0187FiniteInertiaTower.ramificationIdx_eq_one (R:=𝒪[K]) (C:=V) (B:=O) G


/-- Specialization to the actual finite inertia fixed field. -/
lemma inertiaField_ramificationIdx_eq_one [IsGalois K L] :
    let E := NT0187InertiaBridge.finiteInertiaField (K:=K) O
    let V := O.comap E.val.toRingHom
    letI : Algebra 𝒪[K] V :=
      (baseHom (K:=K) (L:=E) V (restriction_condition (K:=K) O hO E)).toAlgebra
    Ideal.ramificationIdx (maximalIdeal 𝒪[K]) (maximalIdeal V)=1 := by
  let E := NT0187InertiaBridge.finiteInertiaField (K:=K) O
  letI : IsGaloisGroup (O.inertiaSubgroup K) E L :=
    NT0187InertiaBridge.isGaloisGroup_inertia_fixedField O
      (NT0187FiniteClosure.decompositionSubgroup_eq_top O hO)
  exact intermediate_ramificationIdx_eq_one O hO E

end
end NT0187ChosenInertia

namespace NT0187UnramifiedUniformizer
open IsLocalRing Ideal
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Ramification index one preserves an actual base uniformizer. -/
lemma map_irreducible (he : ramificationIdx (maximalIdeal R) (maximalIdeal S)=1)
    {π : R} (hπ : Irreducible π) : Irreducible (algebraMap R S π) := by
  have hle : (maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S :=
    map_le_iff_le_comap.mpr (Ideal.LiesOver.over (P:=maximalIdeal S) (p:=maximalIdeal R)).le
  have hns : ¬(maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S^2 := by
    rw [←ramificationIdx_ne_one_iff hle,he]
    simp
  obtain ⟨ϖ,hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hx : algebraMap R S π∈maximalIdeal S :=
    _root_.map_nonunit (algebraMap R S) π hπ.not_isUnit
  rw [hϖ.maximalIdeal_eq,mem_span_singleton] at hx
  obtain ⟨a,ha⟩ := hx
  have hau : IsUnit a := by
    by_contra hn
    apply hns
    rw [hπ.maximalIdeal_eq,map_span]
    apply span_le.mpr
    rintro _ ⟨r,rfl,rfl⟩
    rw [ha,pow_two]
    exact Ideal.mul_mem_mul hϖ.not_isUnit hn
  rw [ha]
  exact (irreducible_mul_isUnit hau).mpr hϖ

end NT0187UnramifiedUniformizer

namespace NT0187ChosenInertia
open ValuativeRel IsLocalRing
noncomputable section
variable {K L : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field L] [Algebra K L]
  [FiniteDimensional K L] (O : ValuationSubring L)
  (hO : (O.comap (algebraMap K L)).toSubring=(algebraMap 𝒪[K] K).range)

lemma baseHom_isLocalHom :
    letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
    IsLocalHom (algebraMap 𝒪[K] O) := by
  letI : Algebra 𝒪[K] O := (baseHom O hO).toAlgebra
  letI : IsScalarTower 𝒪[K] O L := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact IsScalarTower.algebraMap_apply 𝒪[K] K L r)
  letI : Module.Finite 𝒪[K] O := moduleFinite O hO
  letI : FaithfulSMul 𝒪[K] O := FaithfulSMul.of_field_isFractionRing 𝒪[K] O K L
  infer_instance

/-- Every actual base uniformizer remains irreducible in the selected
valuation ring of the finite inertia fixed field. -/
lemma inertiaField_map_irreducible [IsGalois K L] {π : 𝒪[K]} (hπ : Irreducible π) :
    let E := NT0187InertiaBridge.finiteInertiaField (K:=K) O
    let V := O.comap E.val.toRingHom
    Irreducible (baseHom (K:=K) (L:=E) V (restriction_condition (K:=K) O hO E) π) := by
  let E := NT0187InertiaBridge.finiteInertiaField (K:=K) O
  let V := O.comap E.val.toRingHom
  have hV := restriction_condition (K:=K) O hO E
  letI : Algebra 𝒪[K] V := (baseHom (K:=K) (L:=E) V hV).toAlgebra
  letI : IsDiscreteValuationRing V :=
    NT0187FiniteClosure.finite_subfield_valuation_isDiscreteValuationRing O hO E
  letI : IsLocalHom (algebraMap 𝒪[K] V) := baseHom_isLocalHom (K:=K) V hV
  exact NT0187UnramifiedUniformizer.map_irreducible (inertiaField_ramificationIdx_eq_one O hO) hπ

end
end NT0187ChosenInertia

namespace NT0187InertiaBridge
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The subgroup-action presentation is exactly the fixed field of the
inertia subgroup's image in the original automorphism group. -/
lemma finiteInertiaField_eq_fixedField (O : ValuationSubring L) :
    finiteInertiaField (K:=K) O = IntermediateField.fixedField
      ((O.inertiaSubgroup K).map (O.decompositionSubgroup K).subtype) := by
  ext x
  rw [mem_finiteInertiaField]
  simp only [IntermediateField.mem_fixedField_iff, Subgroup.mem_map,
    forall_exists_index, and_imp]
  constructor
  · intro h σ τ hτ heq
    subst σ
    exact h τ hτ
  · intro h σ hσ
    exact h _ σ hσ rfl

end
end NT0187InertiaBridge


/- Comap local-map proof adapted from Naganori Yamaguchi (2026),
Common/LocalClassField/ResidueAlgebraicallyClosed.lean, Apache-2.0. -/
namespace NT0187ResidueLift
open IsLocalRing
open scoped Pointwise Topology
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def comapMap (A : ValuationSubring L) :
    A.comap (algebraMap K L) →+* A where
  toFun x := ⟨algebraMap K L x, x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Pullback along a field embedding gives a local map of valuation rings. -/
theorem comapMap_isLocalHom (A : ValuationSubring L) :
    IsLocalHom (comapMap (K := K) A) := by
  constructor
  intro x hx
  obtain ⟨u, hu⟩ := hx
  have hx0 : (x : K) ≠ 0 := by
    intro hzero
    have hmapZero : comapMap (K := K) A x = 0 := by
      apply Subtype.ext
      simp [comapMap, hzero]
    exact Units.ne_zero u (hu.trans hmapZero)
  let xinv : A.comap (algebraMap K L) :=
    ⟨(x : K)⁻¹, by
      change algebraMap K L ((x : K)⁻¹) ∈ A
      rw [map_inv₀]
      have hu' : algebraMap K L (x : K) = ((u : A) : L) := by
        have h := congrArg Subtype.val hu
        exact h.symm
      rw [hu']
      have hinv : (((u : A) : L))⁻¹ = (((u⁻¹ : Aˣ) : A) : L) := by
        have hprod :
            ((u : A) : L) * (((u⁻¹ : Aˣ) : A) : L) = 1 := by
          have hprodA : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.val_inv
          exact congrArg A.subtype hprodA
        exact (eq_inv_of_mul_eq_one_right hprod).symm
      rw [hinv]
      exact (u⁻¹ : Aˣ).val.property⟩
  let xu : (A.comap (algebraMap K L))ˣ :=
    { val := x
      inv := xinv
      val_inv := by apply Subtype.ext; simp [xinv, hx0]
      inv_val := by apply Subtype.ext; simp [xinv, hx0] }
  exact ⟨xu, rfl⟩


variable (O : ValuationSubring L)
local notation "R" => O.comap (algebraMap K L)
local notation "D" => O.decompositionSubgroup K

lemma invariant [IsGalois K L] (hD : D=⊤) :
    letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
    Algebra.IsInvariant R O D := by
  letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
  constructor
  intro x hx
  have hfix : ∀ σ : Gal(L/K), σ (x:L)=(x:L) := by
    intro σ
    have hσ : σ∈D := by rw [hD]; trivial
    exact congrArg Subtype.val (hx ⟨σ,hσ⟩)
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x:L)).mpr hfix
  refine ⟨⟨y,?_⟩,?_⟩
  · change algebraMap K L y∈O
    rw [hy]
    exact x.property
  · apply Subtype.ext
    exact hy

lemma commutes :
    letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
    SMulCommClass D R O := by
  letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
  constructor
  intro σ r x
  apply Subtype.ext
  change (σ:L≃ₐ[K]L) (algebraMap K L r*(x:L))=
    algebraMap K L r*(σ:L≃ₐ[K]L) (x:L)
  rw [map_mul,AlgEquiv.commutes]

lemma action_locallyConstant
    [IsGalois K L] (A : _root_.ValuationSubring L) (a : A) :
    IsLocallyConstant (fun g : A.decompositionSubgroup K => g • a) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro sigma
  let E : IntermediateField K L := IntermediateField.adjoin K {(a : L)}
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (a : L))
  let U : Set (A.decompositionSubgroup K) :=
    ((↑) : A.decompositionSubgroup K → (L ≃ₐ[K] L)) ⁻¹'
      (((sigma : L ≃ₐ[K] L)) • (E.fixingSubgroup : Set (L ≃ₐ[K] L)))
  refine ⟨U, E.fixingSubgroup_isOpen.smul
      (sigma : L ≃ₐ[K] L) |>.preimage continuous_subtype_val, ?_, ?_⟩
  · exact ⟨1, E.fixingSubgroup.one_mem, by simp⟩
  · intro tau htau
    rcases htau with ⟨g, hg, heq⟩
    have hga : g (a : L) = (a : L) :=
      (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (a : L)
        (IntermediateField.subset_adjoin (F := K) (S := {(a : L)}) (by simp))
    apply Subtype.ext
    change (((tau : A.decompositionSubgroup K) : L ≃ₐ[K] L) (a : L)) =
      (((sigma : A.decompositionSubgroup K) : L ≃ₐ[K] L) (a : L))
    rw [← heq]
    simp [AlgEquiv.mul_apply, hga]

lemma action_continuousSMul
    [IsGalois K L] (A : _root_.ValuationSubring L) :
    letI : TopologicalSpace A := ⊥
    ContinuousSMul (A.decompositionSubgroup K) A := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  constructor
  rw [continuous_prod_of_discrete_right]
  intro a
  exact (action_locallyConstant (K := K) A a).continuous


lemma residue_lift [IsGalois K L] (hD : D=⊤) :
    letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
    letI : IsLocalHom (algebraMap R O) := comapMap_isLocalHom O
    ∀ ρ : ResidueField O ≃ₐ[ResidueField R] ResidueField O,
      ∃ σ : D, ∀ x : O, residue O (σ • x)=ρ (residue O x) := by
  letI : Algebra R O := (comapMap (K:=K) O).toAlgebra
  letI : IsLocalHom (algebraMap R O) := comapMap_isLocalHom O
  letI : SMulCommClass D R O := commutes O
  letI : Algebra.IsInvariant R O D := invariant O hD
  letI : TopologicalSpace O := ⊥
  letI : DiscreteTopology O := ⟨rfl⟩
  letI : ContinuousSMul D O := action_continuousSMul O
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (by
    rw [hD]
    exact isCompact_univ)
  intro ρ
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G:=D) (maximalIdeal R) (maximalIdeal O) ρ
  refine ⟨σ.val,?_⟩
  intro x
  exact DFunLike.congr_fun hσ (residue O x)

end
end NT0187ResidueLift

namespace NT0187InertiaRestriction
open IsLocalRing
open scoped Pointwise
noncomputable section
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsGalois K F] (O : ValuationSubring F)

lemma decomposition_over_intermediate_eq_top
    (hD : O.decompositionSubgroup K=⊤) (E : IntermediateField K F) :
    O.decompositionSubgroup E=⊤ := by
  apply top_unique
  intro σ _
  have hs : σ.restrictScalars K∈O.decompositionSubgroup K := by rw [hD]; trivial
  exact hs

/-- Every finite-level inertia automorphism lifts to absolute inertia. The
ordinary field lift is corrected by an E-automorphism with the same action on
THE WHOLE residue field; no finiteness of the residue field is assumed. -/
lemma lift_inertia (hD : O.decompositionSubgroup K=⊤)
    (E : IntermediateField K F) [Normal K E] [IsGalois E F]
    (τ : (O.comap E.val.toRingHom).decompositionSubgroup K)
    (hτ : τ∈(O.comap E.val.toRingHom).inertiaSubgroup K) :
    ∃ σ : O.decompositionSubgroup K, σ∈O.inertiaSubgroup K ∧
      ∀ x : E, (σ:F≃ₐ[K]F) (x:F)=((τ:E≃ₐ[K]E) x:F) := by
  let V := O.comap E.val.toRingHom
  letI : Algebra V O := (NT0187ResidueLift.comapMap (K:=E) O).toAlgebra
  letI : IsLocalHom (algebraMap V O) := NT0187ResidueLift.comapMap_isLocalHom O
  let s : Gal(F/K) := (τ:E≃ₐ[K]E).liftNormal F
  let sd : O.decompositionSubgroup K := ⟨s,by rw [hD]; trivial⟩
  let ρ : RingAut (ResidueField O) :=
    MulSemiringAction.toRingAut (O.decompositionSubgroup K) (ResidueField O) sd
  have hρ : ∀ a : ResidueField V,
      ρ (algebraMap (ResidueField V) (ResidueField O) a)=
        algebraMap (ResidueField V) (ResidueField O) a := by
    intro a
    obtain ⟨a,rfl⟩ := residue_surjective a
    have ht : residue V (τ • a)=residue V a :=
      congrArg (fun f : RingAut (ResidueField V) => f (residue V a)) hτ
    have he : sd • (algebraMap V O a)=algebraMap V O (τ • a) := by
      apply Subtype.ext
      exact AlgEquiv.liftNormal_commutes (τ:E≃ₐ[K]E) F (a:E)
    change residue O (sd • (algebraMap V O a))=residue O (algebraMap V O a)
    rw [he]
    exact congrArg (algebraMap (ResidueField V) (ResidueField O)) ht
  let ρE : ResidueField O≃ₐ[ResidueField V]ResidueField O :=
    { ρ with commutes' := hρ }
  have hDE := decomposition_over_intermediate_eq_top O hD E
  obtain ⟨d,hd⟩ := NT0187ResidueLift.residue_lift (K:=E) O hDE ρE
  let g : Gal(F/K) := (d:F≃ₐ[E]F).symm.restrictScalars K*s
  let gd : O.decompositionSubgroup K := ⟨g,by rw [hD]; trivial⟩
  refine ⟨gd,?_,?_⟩
  · change MulSemiringAction.toRingAut (O.decompositionSubgroup K)
      (ResidueField O) gd=1
    apply RingEquiv.ext
    intro a
    obtain ⟨a,rfl⟩ := residue_surjective a
    change residue O (gd • a)=residue O a
    apply ρ.injective
    have he : d • (gd • a)=sd • a := by
      apply Subtype.ext
      change (d:F≃ₐ[E]F) (g (a:F))=s (a:F)
      simp [g,AlgEquiv.mul_apply]
    have hh := hd (gd • a)
    rw [he] at hh
    exact hh.symm
  · intro x
    change (d:F≃ₐ[E]F).symm (s (algebraMap E F x))=
      algebraMap E F ((τ:E≃ₐ[K]E) x)
    rw [show s (algebraMap E F x)=algebraMap E F ((τ:E≃ₐ[K]E) x) from
      AlgEquiv.liftNormal_commutes (τ:E≃ₐ[K]E) F x]
    exact (d:F≃ₐ[E]F).symm.commutes ((τ:E≃ₐ[K]E) x)


lemma finite_fixed (hD : O.decompositionSubgroup K=⊤)
    (E : IntermediateField K F) [Normal K E] [IsGalois E F] (x : E)
    (hx : ∀ σ∈O.inertiaSubgroup K, (σ:F≃ₐ[K]F) (x:F)=(x:F)) :
    ∀ τ∈(O.comap E.val.toRingHom).inertiaSubgroup K,
      (τ:E≃ₐ[K]E) x=x := by
  intro τ hτ
  obtain ⟨σ,hσ,hs⟩ := lift_inertia O hD E τ hτ
  apply Subtype.ext
  exact (hs x).symm.trans (hx σ hσ)


end
end NT0187InertiaRestriction

namespace NT0187InertiaExhaustion
open ValuativeRel IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)

include hO in
lemma restriction_condition (E : IntermediateField K F) :
    ((O.comap E.val.toRingHom).comap (algebraMap K E)).toSubring=
      (algebraMap 𝒪[K] K).range := by
  calc
    _ = (O.comap (algebraMap K F)).toSubring := by
      ext x
      change algebraMap K F x∈O ↔ algebraMap K F x∈O
      rfl
    _ = _ := hO

include hO in
/-- Absolute inertia restricts into the actual inertia group at every finite
Galois intermediate field. -/
lemma restrict_inertia (E : IntermediateField K F) [FiniteDimensional K E] [Normal K E]
    (σ : O.decompositionSubgroup K) (hσ : σ∈O.inertiaSubgroup K) :
    ∃ τ : (O.comap E.val.toRingHom).decompositionSubgroup K,
      τ∈(O.comap E.val.toRingHom).inertiaSubgroup K ∧
      (τ:E≃ₐ[K]E)=(σ:F≃ₐ[K]F).restrictNormal E := by
  let V := O.comap E.val.toRingHom
  let τ : V.decompositionSubgroup K :=
    ⟨(σ:F≃ₐ[K]F).restrictNormal E,by
      rw [NT0187FiniteClosure.decompositionSubgroup_eq_top V (restriction_condition O hO E)]
      trivial⟩
  refine ⟨τ,?_,rfl⟩
  let f := NT0187ResidueLift.comapMap (K:=E) O
  letI : IsLocalHom f := NT0187ResidueLift.comapMap_isLocalHom O
  let φ := ResidueField.map f
  change MulSemiringAction.toRingAut (V.decompositionSubgroup K) (ResidueField V) τ=1
  apply RingEquiv.ext
  intro a
  obtain ⟨a,rfl⟩ := residue_surjective a
  change residue V (τ • a)=residue V a
  apply φ.injective
  change residue O (f (τ • a))=residue O (f a)
  have he : f (τ • a)=σ • f a := by
    apply Subtype.ext
    exact (σ:F≃ₐ[K]F).restrictNormal_commutes E (a:E)
  rw [he]
  exact congrArg (fun e : RingAut (ResidueField O) => e (residue O (f a))) hσ

include hO in
lemma finite_fixed_iff (E : IntermediateField K F) [FiniteDimensional K E] [Normal K E]
    (x : E) :
    x∈NT0187InertiaBridge.finiteInertiaField (K:=K) (O.comap E.val.toRingHom) ↔
      (x:F)∈NT0187InertiaBridge.finiteInertiaField (K:=K) O := by
  rw [NT0187InertiaBridge.mem_finiteInertiaField,NT0187InertiaBridge.mem_finiteInertiaField]
  constructor
  · intro hx σ hσ
    obtain ⟨τ,hτ,he⟩ := restrict_inertia O hO E σ hσ
    have h := congrArg (algebraMap E F) (hx τ hτ)
    rw [he] at h
    exact ((σ:F≃ₐ[K]F).restrictNormal_commutes E x).symm.trans h
  · intro hx
    exact NT0187InertiaRestriction.finite_fixed O
      (NT0187FiniteClosure.decompositionSubgroup_eq_top O hO) E x hx

include hO in
/-- Every finite set of inertia-fixed elements already lies in the inertia
fixed field of a single finite Galois subextension. -/
lemma finite_exhaustion (s : Finset (NT0187InertiaBridge.finiteInertiaField (K:=K) O)) :
    ∃ E : FiniteGaloisIntermediateField K F,
      ∀ x∈s, ∃ y : NT0187InertiaBridge.finiteInertiaField (K:=K)
          (O.comap E.toIntermediateField.val.toRingHom), ((y:E):F)=(x:F) := by
  classical
  let T : Finset F := s.image (fun x : NT0187InertiaBridge.finiteInertiaField (K:=K) O => (x:F))
  let E := FiniteGaloisIntermediateField.adjoin K (T:Set F)
  refine ⟨E,?_⟩
  intro x hx
  have hxE : (x:F)∈E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K (T:Set F) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  let xE : E := ⟨(x:F),hxE⟩
  have hxi : xE∈NT0187InertiaBridge.finiteInertiaField (K:=K)
      (O.comap E.toIntermediateField.val.toRingHom) :=
    (finite_fixed_iff O hO E.toIntermediateField xE).mpr x.property
  exact ⟨⟨xE,hxi⟩,rfl⟩

end
end NT0187InertiaExhaustion

namespace NT0187DVRUnion
noncomputable section
lemma of_finite_cover {A : Type*} [CommRing A] [IsDomain A]
    {I : Type*} (S : I → Type*) [∀ i, CommRing (S i)] [∀ i, IsDomain (S i)]
    [∀ i, IsDiscreteValuationRing (S i)] (g : ∀ i, S i →+* A)
    (hg : ∀ i, Function.Injective (g i)) (p : A) (q : ∀ i, S i)
    (hq : ∀ i, Irreducible (q i)) (hp : ∀ i, g i (q i)=p)
    (cover : ∀ s : Finset A, ∃ i, ∀ x∈s, ∃ y, g i y=x) :
    Irreducible p ∧ IsDiscreteValuationRing A := by
  classical
  have hnu : ¬IsUnit p := by
    intro hu
    obtain ⟨z,hz⟩ := hu.exists_right_inv
    obtain ⟨i,hi⟩ := cover {z}
    obtain ⟨y,hy⟩ := hi z (by simp)
    have he : q i*y=1 := hg i (by rw [map_mul,hp,hy,hz,map_one])
    exact (hq i).not_isUnit (IsUnit.of_mul_eq_one y he)
  have hirr : Irreducible p := by
    refine ⟨hnu,?_⟩
    intro a b hab
    obtain ⟨i,hi⟩ := cover {a,b}
    obtain ⟨a',ha'⟩ := hi a (by simp)
    obtain ⟨b',hb'⟩ := hi b (by simp)
    have he : q i=a'*b' := hg i (by rw [hp,map_mul,ha',hb']; exact hab)
    rcases (hq i).isUnit_or_isUnit he with ha | hb
    · exact Or.inl (ha' ▸ ha.map (g i))
    · exact Or.inr (hb' ▸ hb.map (g i))
  refine ⟨hirr,IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ?_⟩
  refine ⟨p,hirr,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover {x}
  obtain ⟨y,hy⟩ := hi x (by simp)
  have hy0 : y≠0 := by intro h; apply hx; rw [←hy,h,map_zero]
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 (hq i)
  refine ⟨n,?_⟩
  simpa only [map_pow,hp,hy] using (Associated.map (g i) hn).symm
end
end NT0187DVRUnion

namespace NT0187AbsoluteDVR
open ValuativeRel IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)

abbrev fixedField := NT0187InertiaBridge.finiteInertiaField (K:=K) O
abbrev fixedRing := O.comap (fixedField (K:=K) O).val.toRingHom
abbrev finiteField (E : FiniteGaloisIntermediateField K F) :=
  NT0187InertiaBridge.finiteInertiaField (K:=K) (O.comap E.toIntermediateField.val.toRingHom)
abbrev finiteRing (E : FiniteGaloisIntermediateField K F) :=
  (O.comap E.toIntermediateField.val.toRingHom).comap (finiteField (K:=K) O E).val.toRingHom

include hO in
lemma finiteRing_dvr (E : FiniteGaloisIntermediateField K F) :
    IsDiscreteValuationRing (finiteRing (K:=K) O E) := by
  exact NT0187FiniteClosure.finite_subfield_valuation_isDiscreteValuationRing
    (O.comap E.toIntermediateField.val.toRingHom)
    (NT0187InertiaExhaustion.restriction_condition O hO E.toIntermediateField)
    (finiteField (K:=K) O E)

def embed (E : FiniteGaloisIntermediateField K F) : finiteRing (K:=K) O E →+* fixedRing (K:=K) O where
  toFun x := ⟨⟨((x:finiteField (K:=K) O E):E),
    (NT0187InertiaExhaustion.finite_fixed_iff O hO E.toIntermediateField _).mp
      (x:finiteField (K:=K) O E).property⟩,x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma embed_injective (E : FiniteGaloisIntermediateField K F) :
    Function.Injective (embed O hO E) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : fixedRing (K:=K) O => (((z:fixedField (K:=K) O):F))) h

include hO in
lemma ring_cover (s : Finset (fixedRing (K:=K) O)) :
    ∃ E : FiniteGaloisIntermediateField K F,
      ∀ x∈s, ∃ y : finiteRing (K:=K) O E, embed O hO E y=x := by
  classical
  obtain ⟨E,hE⟩ := NT0187InertiaExhaustion.finite_exhaustion O hO
    (s.image (fun x : fixedRing (K:=K) O => (x:fixedField (K:=K) O)))
  refine ⟨E,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hE (x:fixedField (K:=K) O) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  have hyO : y∈finiteRing (K:=K) O E := by
    change ((y:E):F)∈O
    rw [hy]
    exact x.property
  refine ⟨⟨y,hyO⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hy

include hO in
lemma embed_baseHom (E : FiniteGaloisIntermediateField K F) (π : 𝒪[K]) :
    embed O hO E
      (NT0187ChosenInertia.baseHom (finiteRing (K:=K) O E)
        (NT0187InertiaExhaustion.restriction_condition
          (O.comap E.toIntermediateField.val.toRingHom)
          (NT0187InertiaExhaustion.restriction_condition O hO E.toIntermediateField)
          (finiteField (K:=K) O E)) π)=
      NT0187ChosenInertia.baseHom (fixedRing (K:=K) O)
        (NT0187InertiaExhaustion.restriction_condition O hO (fixedField (K:=K) O)) π := by
  apply Subtype.ext
  apply Subtype.ext
  change algebraMap (finiteField (K:=K) O E) F (algebraMap K (finiteField (K:=K) O E) (π:K))=
    algebraMap K F (π:K)
  exact (IsScalarTower.algebraMap_apply K (finiteField (K:=K) O E) F (π:K)).symm

include hO in
/-- The selected valuation ring on the full inertia fixed field is a DVR;
every base uniformizer is still a uniformizer there. -/
lemma uniformizer_and_dvr {π : 𝒪[K]} (hπ : Irreducible π) :
    Irreducible (NT0187ChosenInertia.baseHom (fixedRing (K:=K) O)
      (NT0187InertiaExhaustion.restriction_condition O hO (fixedField (K:=K) O)) π) ∧
    IsDiscreteValuationRing (fixedRing (K:=K) O) := by
  letI (E : FiniteGaloisIntermediateField K F) : IsDiscreteValuationRing (finiteRing (K:=K) O E) :=
    finiteRing_dvr O hO E
  let q := fun E : FiniteGaloisIntermediateField K F =>
    NT0187ChosenInertia.baseHom (finiteRing (K:=K) O E)
      (NT0187InertiaExhaustion.restriction_condition
        (O.comap E.toIntermediateField.val.toRingHom)
        (NT0187InertiaExhaustion.restriction_condition O hO E.toIntermediateField)
        (finiteField (K:=K) O E)) π
  apply NT0187DVRUnion.of_finite_cover
    (fun E : FiniteGaloisIntermediateField K F => ↥(finiteRing (K:=K) O E)) (embed O hO)
    (embed_injective O hO) _ q _ (fun E => embed_baseHom O hO E π) (ring_cover O hO)
  intro E
  exact NT0187ChosenInertia.inertiaField_map_irreducible
    (O.comap E.toIntermediateField.val.toRingHom)
    (NT0187InertiaExhaustion.restriction_condition O hO E.toIntermediateField) hπ

include hO in
lemma fixedRing_isDiscreteValuationRing : IsDiscreteValuationRing (fixedRing (K:=K) O) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact (uniformizer_and_dvr O hO hπ).2


end
end NT0187AbsoluteDVR

namespace NT0187CanonicalInertiaDVR
open ValuativeRel
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)

lemma field_eq : NT0187AbsoluteDVR.fixedField (K:=K) O = NT0187Descent.inertiaField (K:=K) O :=
  NT0187InertiaBridge.finiteInertiaField_eq_fixedField O

include hO in
/-- The valuation ring on the canonical inertia field used for point descent is a DVR. -/
lemma isDiscreteValuationRing :
    IsDiscreteValuationRing (O.comap (NT0187Descent.inertiaField (K:=K) O).val.toRingHom) := by
  rw [←field_eq O]
  exact NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
end NT0187CanonicalInertiaDVR

/- Exceptional-cubic branch adapted from Vasily Ilin (2026), Apache-2.0,
MazurTorsion/EllipticCurve/TateStarSimpleRoot.lean and TateShortCoefficientDepth.lean.
This version uses ideal arithmetic over a general DVR and no restriction on
residue characteristic. -/
namespace NT0187StarSimple
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma no_double_x_in_maximal (W : WeierstrassCurve R) [W.IsShortNF]
    (n : ℕ) (x y : R) (hx : x∈maximalIdeal R)
    (hy : 2*y∈(maximalIdeal R)^n)
    (hN : 3*x^2+W.a₄∉(maximalIdeal R)^(n+1)) (hd : 2*y≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  let N := 3*x^2+W.a₄
  let D := 2*y
  let s : K := algebraMap R K N/algebraMap R K D
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,
        map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y)=0
      simp only [map_mul,map_ofNat]
      dsimp [Affine.negY,WeierstrassCurve.map] at heq
      simp only [W.a₁_of_isShortNF,W.a₃_of_isShortNF,map_zero,zero_mul,sub_zero] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K (0:R)*s-algebraMap R K (2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      W.a₁_of_isShortNF,W.a₂_of_isShortNF,map_zero] at he
    simp only [map_zero,map_mul,map_ofNat]
    linear_combination -he
  obtain ⟨t,ht,hmt⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    0 (2*x) z (Ideal.zero_mem _) ((maximalIdeal R).mul_mem_left 2 hx) hz s hs
  have hNt : D*t=N := by
    apply (IsFractionRing.injective R K)
    rw [map_mul,ht]
    dsimp [s]
    field_simp
  apply hN
  change N∈(maximalIdeal R)^(n+1)
  rw [←hNt,pow_succ]
  exact Ideal.mul_mem_mul hy hmt

lemma y_mem_square (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈(maximalIdeal R)^2) (h6 : W.a₆∈(maximalIdeal R)^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : y∈(maximalIdeal R)^2 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hx hy
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4 h6
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨A,hA⟩ := h4
  obtain ⟨B,hB⟩ := h6
  have heq : y^2=x^3+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] using he
  have hfact : π^2*(Y^2-π*(X^3+A*X+B))=0 := by
    rw [hX,hY,hA,hB] at heq
    linear_combination heq
  have hquot := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 2 hπ.ne_zero)
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hY0 : (residue R Y)^2=0 := by
    have hh := congrArg (residue R) hquot
    simpa only [map_sub,map_mul,map_pow,map_add,map_zero,hπ0,zero_mul,sub_zero] using hh
  have hYm : Y∈maximalIdeal R :=
    (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hY0)
  rw [hY,pow_two]
  exact Ideal.mul_mem_mul hπ.not_isUnit hYm

lemma tangent_not_mem_cube (W : WeierstrassCurve R) (π X A : R)
    (hπ : Irreducible π) (x : R) (hx : x=π*X) (h4 : W.a₄=π^2*A)
    (hs : residue R (3*X^2+A)≠0) : 3*x^2+W.a₄∉(maximalIdeal R)^3 := by
  intro hn
  have hd : π^3∣π^2*(3*X^2+A) := by
    rw [←Ideal.mem_span_singleton,←Ideal.span_singleton_pow,←hπ.maximalIdeal_eq]
    convert hn using 1 <;> rw [hx,h4] <;> ring
  have hdiv : π∣3*X^2+A := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)).mp
    simpa only [←pow_succ] using hd
  exact hs ((residue_eq_zero_iff _).mpr (by
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
    exact hdiv))

/-- Nonzero cubic discriminant forces every marked root to be simple,
including in residue characteristics two and three. -/
lemma simple_roots_of_discriminant {k : Type*} [Field k] (a b : k)
    (hd : 4*a^3+27*b^2≠0) (t : k) (ht : t^3+a*t+b=0) : 3*t^2+a≠0 := by
  intro hn
  have ha : a= -3*t^2 := by linear_combination hn
  have hb : b=2*t^3 := by rw [ha] at ht; linear_combination ht
  apply hd
  rw [ha,hb]
  ring

end NT0187StarSimple

namespace NT0187StarSimple
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈(maximalIdeal R)^2)
    (hN : 3*x^2+W.a₄∉(maximalIdeal R)^3)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      simp only [W.a₁_of_isShortNF,W.a₃_of_isShortNF,map_zero,zero_mul,sub_zero]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_double_x_in_maximal W 2 x y hx ((maximalIdeal R^2).mul_mem_left 2 hy)
      hN hd ⟨z,hzm,hcoord.symm⟩

lemma exceptional_root (W : WeierstrassCurve R) [W.IsShortNF]
    (π X A B x y : R) (hπ : Irreducible π)
    (hx : x=π*X) (h4 : W.a₄=π^2*A) (h6 : W.a₆=π^3*B)
    (hy : y∈(maximalIdeal R)^2) (he : W.toAffine.Equation x y) :
    (residue R X)^3+residue R A*residue R X+residue R B=0 := by
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy
  obtain ⟨Y,hY⟩ := hy
  have heq : y^2=x^3+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] using he
  have hfact : π^3*(X^3+A*X+B-π*Y^2)=0 := by
    rw [hx,hY,h4,h6] at heq
    linear_combination -heq
  have hquot := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 3 hπ.ne_zero)
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hh := congrArg (residue R) hquot
  simpa only [map_sub,map_mul,map_pow,map_add,map_zero,hπ0,zero_mul,sub_zero] using hh

end NT0187StarSimple

namespace NT0187CoordinateReduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma double_star_simple_reduces_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈(maximalIdeal R)^2)
    (hN : 3*x^2+W.a₄∉(maximalIdeal R)^3)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187StarSimple.doubled_integral_point_nonsingular
      W h4 h6 x y hx hy hN hP z w hQ' he'

end NT0187CoordinateReduction

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- Global component multiplier two when every root of the exceptional cubic
is simple. It applies in every residue characteristic, including 2 and 3,
whenever the displayed short equation and cubic criterion hold. -/
lemma all_doubles_mem_of_exceptional_cubic_simple (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (π a b : A) (hπ : Irreducible π) (h4 : W.a₄=π^2*a) (h6 : W.a₆=π^3*b)
    (hsimple : ∀ t : ResidueField A, t^3+residue A a*t+residue A b=0 →
      3*t^2+residue A a≠0)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup A W := by
  have h4sq : W.a₄∈maximalIdeal A^2 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h4]
    exact dvd_mul_right _ _
  have h6c : W.a₆∈maximalIdeal A^3 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h6]
    exact dvd_mul_right _ _
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 2
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hy2 := NT0187StarSimple.y_mem_square W h4sq h6c x y hxm hym heq
  obtain ⟨X,hX⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hxm)
  have hroot := NT0187StarSimple.exceptional_root W π X a b x y hπ hX h4 h6 hy2 heq
  have hder : residue A (3*X^2+a)≠0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat] using hsimple _ hroot
  have hN := NT0187StarSimple.tangent_not_mem_cube W π X a hπ x hX h4 hder
  exact double_star_simple_reduces_nonsingular W h4m h6m x y hxm hy2 hN h

/-- A concrete nonzero exceptional-cubic discriminant suffices for the
same global multiplier. No classification of Kodaira symbols is assumed. -/
lemma all_doubles_mem_of_exceptional_discriminant_ne_zero (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (π a b : A) (hπ : Irreducible π) (h4 : W.a₄=π^2*a) (h6 : W.a₆=π^3*b)
    (hd : 4*(residue A a)^3+27*(residue A b)^2≠0)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup A W :=
  all_doubles_mem_of_exceptional_cubic_simple A W π a b hπ h4 h6
    (NT0187StarSimple.simple_roots_of_discriminant _ _ hd) P

end NT0187NOSPort

/- Minimal scaling obstruction adapted from Vasily Ilin (2026), Apache-2.0,
MazurTorsion/EllipticCurve/MinimalModelScaling.lean. -/
namespace NT0187WeightedMinimal
open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero
theorem not_valuation_Δ_lt_of_isMinimal_of_isIntegral_variableChange
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [W.IsMinimal R]
    (C : WeierstrassCurve.VariableChange K)
    [hC : (C • W).IsIntegral R] :
    ¬ valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ <
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ := by
  intro hlt
  have hleAux : WeierstrassCurve.valuation_Δ_aux R W ≤
      WeierstrassCurve.valuation_Δ_aux R (C • W) := by
    change (↑(WeierstrassCurve.valuation_Δ_aux R W) : ℤᵐ⁰) ≤
      ↑(WeierstrassCurve.valuation_Δ_aux R (C • W))
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
    exact hlt.le
  have hleAux' :
      (fun C : WeierstrassCurve.VariableChange K ↦
        WeierstrassCurve.valuation_Δ_aux R (C • W)) 1 ≤
      WeierstrassCurve.valuation_Δ_aux R (C • W) := by
    simpa only [one_smul] using hleAux
  have hgeAux := WeierstrassCurve.IsMinimal.val_Δ_maximal.2 hC hleAux'
  have hgeAux' : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤
      WeierstrassCurve.valuation_Δ_aux R W := by
    simpa only [one_smul] using hgeAux
  have hge : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    have hgeCoe :
        (↑(WeierstrassCurve.valuation_Δ_aux R (C • W)) : ℤᵐ⁰) ≤
          ↑(WeierstrassCurve.valuation_Δ_aux R W) := hgeAux'
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hgeCoe
    exact hgeCoe
  exact (not_le_of_gt hlt) hge

theorem not_isIntegral_variableChange_of_isMinimal_of_valuation_u_lt_one
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [W.IsElliptic] [W.IsMinimal R]
    (C : WeierstrassCurve.VariableChange K)
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) < 1) :
    ¬ WeierstrassCurve.IsIntegral R (C • W) := by
  intro hint
  letI : WeierstrassCurve.IsIntegral R (C • W) := hint
  have huPos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) :=
    (valuation K (IsDiscreteValuationRing.maximalIdeal R)).pos_iff.mpr C.u.ne_zero
  have huInv : 1 < (valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹ :=
    one_lt_inv_iff₀.mpr ⟨huPos, hu⟩
  have huInvPow : 1 < (valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹ ^ 12 :=
    one_lt_pow₀ huInv (by norm_num)
  have hΔPos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ :=
    (valuation K (IsDiscreteValuationRing.maximalIdeal R)).pos_iff.mpr W.Δ'.ne_zero
  have hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ <
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow,
      Units.val_inv_eq_inv_val, map_inv₀]
    exact lt_mul_of_one_lt_left hΔPos huInvPow
  exact not_valuation_Δ_lt_of_isMinimal_of_isIntegral_variableChange C hlt


variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

/-- Weighted coefficient divisibility contradicts minimality in every
characteristic, without completeness or residue-field assumptions. -/
lemma not_minimal_of_weighted_depths (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^4)
    (h6 : W.a₆∈maximalIdeal R^6) : ¬IsMinimal R (W.map (algebraMap R K)) := by
  intro hm
  letI := hm
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπK : algebraMap R K π≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hπ.ne_zero
  let u : Kˣ := Units.mk0 (algebraMap R K π) hπK
  let C : VariableChange K := ⟨u,0,0,0⟩
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u:K)<1 := by
    change valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K π)<1
    rw [valuation_lt_one_iff_mem]
    exact hπ.not_isUnit
  apply not_isIntegral_variableChange_of_isMinimal_of_valuation_u_lt_one
    (W:=W.map (algebraMap R K)) C hu
  have hdiv (a : R) (n : ℕ) (ha : a∈maximalIdeal R^n) :
      ∃ b : R, algebraMap R K b = (u⁻¹:K)^n*algebraMap R K a := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
    obtain ⟨b,hb⟩ := ha
    refine ⟨b,?_⟩
    rw [hb]
    simp [u,map_mul,map_pow,hπK]
  apply WeierstrassCurve.isIntegral_of_exists_lift R
  · obtain ⟨b,hb⟩ := hdiv W.a₁ 1 (by simpa using h1)
    refine ⟨b,?_⟩
    simpa [C,variableChange_def] using hb
  · obtain ⟨b,hb⟩ := hdiv W.a₂ 2 h2
    refine ⟨b,?_⟩
    simpa [C,variableChange_def] using hb
  · obtain ⟨b,hb⟩ := hdiv W.a₃ 3 h3
    refine ⟨b,?_⟩
    simpa [C,variableChange_def] using hb
  · obtain ⟨b,hb⟩ := hdiv W.a₄ 4 h4
    refine ⟨b,?_⟩
    simpa [C,variableChange_def] using hb
  · obtain ⟨b,hb⟩ := hdiv W.a₆ 6 h6
    refine ⟨b,?_⟩
    simpa [C,variableChange_def] using hb

lemma not_minimal_short_of_weighted_depths (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal R^4) (h6 : W.a₆∈maximalIdeal R^6) :
    ¬IsMinimal R (W.map (algebraMap R K)) :=
  not_minimal_of_weighted_depths W
    (by simp only [W.a₁_of_isShortNF]; exact Ideal.zero_mem _)
    (by simp only [W.a₂_of_isShortNF]; exact Ideal.zero_mem _)
    (by simp only [W.a₃_of_isShortNF]; exact Ideal.zero_mem _) h4 h6

end NT0187WeightedMinimal

/- Repeated exceptional-root argument adapted from Vasily Ilin (2026),
Apache-2.0, MazurTorsion/EllipticCurve/TateStarRepeatedRoot.lean.
The present proof extracts an integral slope from an integral double, without
adic completions or a separate valuation case split. -/
namespace NT0187RepeatedRoot
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma integral_double_slope (W : WeierstrassCurve R) [W.IsShortNF]
    (x y z w : R) (hx : x∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    ∃ t : R, t∈maximalIdeal R ∧ z=t^2-2*x := by
  have hneg : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hneg
    rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  rw [two_nsmul,Point.add_of_Y_ne hneg] at he
  have hcoord := (Point.some.inj he).1
  let s := (W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
    (algebraMap R K y) (algebraMap R K y)
  have hs : s^2+algebraMap R K (0:R)*s-algebraMap R K (2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      W.a₁_of_isShortNF,W.a₂_of_isShortNF,map_zero] at hcoord
    simp only [map_zero,map_mul,map_ofNat]
    dsimp [s]
    linear_combination hcoord
  obtain ⟨t,ht,hmt⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    0 (2*x) z (Ideal.zero_mem _) ((maximalIdeal R).mul_mem_left 2 hx) hz s hs
  refine ⟨t,hmt,?_⟩
  apply (IsFractionRing.injective R K)
  rw [map_sub,map_pow,map_mul,map_ofNat,ht]
  simpa only [map_zero,zero_mul,add_zero,map_mul,map_ofNat] using hs.symm

lemma repeated_coefficients {k : Type*} [Field k] (a b t : k)
    (hr : t^3+a*t+b=0) (hd : 3*t^2+a=0) : a= -3*t^2 ∧ b=2*t^3 := by
  constructor
  · linear_combination hd
  · linear_combination hr-t*hd

lemma derivative_at_double_root {k : Type*} [Field k] (a t : k)
    (h3 : (3:k)≠0) (ht : t≠0) (hd : 3*t^2+a=0) :
    3*(-2*t)^2+a≠0 := by
  have ha : a= -3*t^2 := by linear_combination hd
  rw [ha]
  convert mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 ht) using 1 <;> ring

end NT0187RepeatedRoot

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- A marked nonzero repeated exceptional root has component order dividing
four, provided 3 is nonzero in the residue field. No unit assumption on 2. -/
lemma four_mem_of_repeated_exceptional_root (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (π a b X x y : A) (hπ : Irreducible π) (hx : x=π*X)
    (h4 : W.a₄=π^2*a) (h6 : W.a₆=π^3*b)
    (hder : 3*(residue A X)^2+residue A a=0)
    (hX : residue A X≠0) (h3 : (3:ResidueField A)≠0)
    (hP : (W.map (algebraMap A K)).toAffine.Nonsingular
      (algebraMap A K x) (algebraMap A K y)) :
    4 • Point.some _ _ hP∈nonsingularReductionSubgroup A W := by
  let P := Point.some _ _ hP
  by_cases hd : 2 • P∈nonsingularReductionSubgroup A W
  · have hh := (nonsingularReductionSubgroup A W).nsmul_mem hd 2
    simpa only [←mul_nsmul] using hh
  have hnotformal : 2 • P∉formalKernel A W :=
    fun hh => hd (formalKernel_le_reduction_domain A W hh)
  obtain ⟨z,w,hQ,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  have h4sq : W.a₄∈maximalIdeal A^2 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h4]
    exact dvd_mul_right _ _
  have h6c : W.a₆∈maximalIdeal A^3 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h6]
    exact dvd_mul_right _ _
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A z) (residue A w) := by
    intro hh
    exact hd (he ▸ reduction_domain_some A W z w hQ hh)
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) z w
      (IsFractionRing.injective A K)).mp hQ.1
  obtain ⟨hz0,hw0⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hzm := (residue_eq_zero_iff _).mp hz0
  have hwm := (residue_eq_zero_iff _).mp hw0
  have hxm : x∈maximalIdeal A := by
    rw [hx]
    exact (maximalIdeal A).mul_mem_right X hπ.not_isUnit
  obtain ⟨t,ht,hzt⟩ := NT0187RepeatedRoot.integral_double_slope W x y z w hxm hzm hP hQ he
  obtain ⟨T,hT⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ ht)
  let Z := π*T^2-2*X
  have hz : z=π*Z := by rw [hzt,hT,hx]; dsimp [Z]; ring
  have hπ0 : residue A π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hZ : residue A Z= -2*residue A X := by
    simp only [Z,map_sub,map_mul,map_pow,map_ofNat,hπ0,zero_mul,zero_sub]
    ring
  have hNZ : residue A (3*Z^2+a)≠0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hZ] using
      NT0187RepeatedRoot.derivative_at_double_root (residue A a) (residue A X) h3 hX hder
  have hw2 := NT0187StarSimple.y_mem_square W h4sq h6c z w hzm hwm heq
  have hN := NT0187StarSimple.tangent_not_mem_cube W π Z a hπ z hz h4 hNZ
  have hfour : 2 • Point.some _ _ hQ∈nonsingularReductionSubgroup A W :=
    double_star_simple_reduces_nonsingular W h4m h6m z w hzm hw2 hN hQ
  rw [←he] at hfour
  simpa only [←mul_nsmul] using hfour

lemma all_four_mem_of_exceptional_nontriple_cubic (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (π a b : A) (hπ : Irreducible π) (h4 : W.a₄=π^2*a) (h6 : W.a₆=π^3*b)
    (h3 : (3:ResidueField A)≠0)
    (hnt : residue A a≠0 ∨ residue A b≠0)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    4 • P∈nonsingularReductionSubgroup A W := by
  have h4sq : W.a₄∈maximalIdeal A^2 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h4]
    exact dvd_mul_right _ _
  have h6c : W.a₆∈maximalIdeal A^3 := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,h6]
    exact dvd_mul_right _ _
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 4
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hy2 := NT0187StarSimple.y_mem_square W h4sq h6c x y hxm hym heq
  obtain ⟨X,hX⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hxm)
  have hroot := NT0187StarSimple.exceptional_root W π X a b x y hπ hX h4 h6 hy2 heq
  by_cases hder : 3*(residue A X)^2+residue A a=0
  · have hXne : residue A X≠0 := by
      intro hX0
      have ha : residue A a=0 := by simpa only [hX0,zero_pow (by omega : 2≠0),mul_zero,zero_add] using hder
      have hb : residue A b=0 := by simpa only [hX0,zero_pow (by omega : 3≠0),mul_zero,zero_add] using hroot
      exact hnt.elim (fun hh => hh ha) (fun hh => hh hb)
    exact four_mem_of_repeated_exceptional_root A W π a b X x y hπ hX h4 h6 hder hXne h3 h
  · have hder' : residue A (3*X^2+a)≠0 := by
      simpa only [map_add,map_mul,map_pow,map_ofNat] using hder
    have hN := NT0187StarSimple.tangent_not_mem_cube W π X a hπ x hX h4 hder'
    have hd : 2 • Point.some _ _ h∈nonsingularReductionSubgroup A W :=
      double_star_simple_reduces_nonsingular W h4m h6m x y hxm hy2 hN h
    have hh := (nonsingularReductionSubgroup A W).nsmul_mem hd 2
    simpa only [←mul_nsmul] using hh


end NT0187NOSPort

/- Weighted depth-four component calculation adapted from Vasily Ilin2026,
Apache-2.0, TateStarDepthFour.lean, using the NT0187 ideal-arithmetic
tripling argument over an arbitrary DVR. -/
namespace NT0187DepthFour
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma divide_exact_order (n : ℕ) (y d : R) (hy : y∈maximalIdeal R^n)
    (hy' : y∉maximalIdeal R^(n+1)) (hd : d∈maximalIdeal R^(n+1)) :
    ∃ t : R, t∈maximalIdeal R ∧ y*t=d := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy hd
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hd
  have hau : IsUnit a := notMem_maximalIdeal.mp (by
    intro ham
    apply hy'
    rw [ha,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit n) ham)
  obtain ⟨u,hu⟩ := hau
  refine ⟨π*b*↑(u⁻¹),(maximalIdeal R).mul_mem_right _
    ((maximalIdeal R).mul_mem_right b hπ.not_isUnit),?_⟩
  rw [ha,←hu,hb]
  calc
    (π^n*↑u)*(π*b*↑(u⁻¹)) = π^(n+1)*b*(↑u*↑(u⁻¹)) := by ring
    _ = _ := by simp

lemma y_not_mem_cube (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R^3) (h6 : W.a₆∉maximalIdeal R^5)
    (x y : R) (hx : x∈maximalIdeal R^2) (he : W.toAffine.Equation x y) :
    y∉maximalIdeal R^3 := by
  intro hy
  have heq : y^2=x^3+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] using he
  have hy6 : y^2∈maximalIdeal R^6 := by
    convert Ideal.pow_mem_pow hy 2 using 1 <;> norm_num [←pow_mul]
  have hx6 : x^3∈maximalIdeal R^6 := by
    convert Ideal.pow_mem_pow hx 3 using 1 <;> norm_num [←pow_mul]
  have hxy : W.a₄*x∈maximalIdeal R^5 := by
    simpa only [←pow_add] using Ideal.mul_mem_mul h4 hx
  apply h6
  have hh : W.a₆=y^2-x^3-W.a₄*x := by linear_combination -heq
  rw [hh]
  exact (maximalIdeal R^5).sub_mem ((maximalIdeal R^5).sub_mem
    (Ideal.pow_le_pow_right (by omega : 5≤6) hy6)
    (Ideal.pow_le_pow_right (by omega : 5≤6) hx6)) hxy

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma tangent_mem_maximal (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h4 : W.a₄∈(maximalIdeal R)^3)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (hy2 : y∉(maximalIdeal R)^3) :
    ∃ l : R, l∈maximalIdeal R ∧
      algebraMap R K l=(W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have hx4 : x^2∈maximalIdeal R^4 := by
    convert Ideal.pow_mem_pow hx 2 using 1 <;> norm_num [←pow_mul]
  have hn : 3*x^2+W.a₄∈maximalIdeal R^3 :=
    (maximalIdeal R^3).add_mem ((maximalIdeal R^3).mul_mem_left 3
      (Ideal.pow_le_pow_right (by omega : 3≤4) hx4)) h4
  obtain ⟨t,ht,het⟩ := divide_exact_order 2 y (3*x^2+W.a₄) hy hy2 hn
  obtain ⟨u,hu⟩ := h2
  let l : R := t*↑(u⁻¹)
  have hyne : y≠0 := by intro hz; exact hy2 (hz ▸ (maximalIdeal R^3).zero_mem)
  have hyK : algebraMap R K y≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hyne
  have h2R : IsUnit (2 : R) := hu ▸ u.isUnit
  have h2map : IsUnit (algebraMap R K (2 : R)) := h2R.map (algebraMap R K)
  have h2K : (2 : K)≠0 := by
    simpa only [map_ofNat] using h2map.ne_zero
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,
      map_zero,zero_mul,sub_zero,neg_inj]
    intro hh
    have hz : (2 : K)*algebraMap R K y=0 := by linear_combination hh
    exact hyK ((mul_eq_zero.mp hz).resolve_left h2K)
  refine ⟨l,(maximalIdeal R).mul_mem_right _ ht,?_⟩
  rw [Affine.slope_of_Y_ne rfl hnonvert]
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
    W.a₃_of_isShortNF,Affine.negY,map_zero,zero_mul,zero_add,add_zero,sub_zero]
  have hEq : (2*y)*l=3*x^2+W.a₄ := by
    dsimp [l]
    rw [←hu]
    calc
      (↑u*y)*(t*↑(u⁻¹)) = (↑u*↑(u⁻¹))*(y*t) := by ring
      _ = _ := by simp only [Units.mul_inv,one_mul,het]
  have hm := congrArg (algebraMap R K) hEq
  simp only [map_mul,map_add,map_pow,map_ofNat] at hm
  have hden : algebraMap R K y - -algebraMap R K y ≠ 0 := by
    intro hz
    apply mul_ne_zero h2K hyK
    linear_combination hz
  apply (eq_div_iff hden).mpr
  linear_combination hm

lemma tripled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h4 : W.a₄∈(maximalIdeal R)^3)
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉(maximalIdeal R)^5)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    [(W.map (algebraMap R K)).IsElliptic]
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 3 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp hP.1
  have hy2 := y_not_mem_cube W h4 h6c x y hx heq
  obtain ⟨l,hl,hls⟩ := tangent_mem_maximal (K:=K) W h2 h4 x y hx hy hy2
  let xD := l^2-2*x
  let yD := l*(x-xD)-y
  have hxD : xD∈maximalIdeal R^2 := (maximalIdeal R^2).sub_mem
    (Ideal.pow_mem_pow hl 2) ((maximalIdeal R^2).mul_mem_left 2 hx)
  have hcorr : yD+y∈(maximalIdeal R)^3 := by
    have hh := Ideal.mul_mem_mul hl ((maximalIdeal R^2).sub_mem hx hxD)
    simpa only [yD,sub_add_cancel,←pow_succ',pow_one] using hh
  have h2y : 2*y∉(maximalIdeal R)^3 := by
    intro hh
    obtain ⟨u,hu⟩ := h2
    apply hy2
    have hm := (maximalIdeal R^3).mul_mem_left (↑(u⁻¹)) hh
    have hid : ↑(u⁻¹)*(2*y)=y := by rw [←hu]; simp [←mul_assoc]
    rwa [hid] at hm
  have hdy : yD-y∉(maximalIdeal R)^3 := by
    intro hh
    apply h2y
    have hm := (maximalIdeal R^3).sub_mem hcorr hh
    have hid : (yD+y)-(yD-y)=2*y := by ring
    rwa [hid] at hm
  have hdyne : algebraMap R K yD≠algebraMap R K y := by
    intro hh
    have hyD : yD=y := (IsFractionRing.injective R K) hh
    exact hdy (by rw [hyD,sub_self]; exact (maximalIdeal R^3).zero_mem)
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    apply h2y
    have hh' : 2*y=0 := by
      apply IsFractionRing.injective R K
      simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,
        map_zero,zero_mul,sub_zero] at hh
      simp only [map_mul,map_ofNat,map_zero]
      linear_combination hh
    rw [hh']
    exact (maximalIdeal R^3).zero_mem
  have hX : algebraMap R K xD=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x) (algebraMap R K x)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [xD,map_sub,map_pow,map_mul,map_ofNat,←hls,Affine.addX,map_a₁,map_a₂,
      W.a₁_of_isShortNF,W.a₂_of_isShortNF,map_zero,zero_mul,add_zero,sub_zero]
    ring
  have hY : algebraMap R K yD=(W.map (algebraMap R K)).toAffine.addY
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [yD,map_sub,map_mul,hX,hls,Affine.addY,Affine.negAddY,Affine.negY,
      map_a₁,map_a₃,W.a₁_of_isShortNF,W.a₃_of_isShortNF,map_zero,zero_mul,sub_zero]
    ring
  have hD : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K xD) (algebraMap R K yD) := by
    rw [hX,hY]
    exact Affine.nonsingular_add hP hP (fun hh => hnonvert hh.2)
  have heD : 2 • (Point.some _ _ hP) = Point.some _ _ hD := by
    rw [two_nsmul,Point.add_of_Y_ne hnonvert,Point.some.injEq]
    exact ⟨hX.symm,hY.symm⟩
  have he3 : Point.some _ _ hP + Point.some _ _ hD = Point.some _ _ hQ := by
    rw [←heD]
    simpa only [show (3 : ℕ)=1+2 from rfl,add_nsmul,one_nsmul] using he
  have hxx : algebraMap R K x≠algebraMap R K xD := by
    intro hh
    rcases (W.map (algebraMap R K)).toAffine.Y_eq_of_X_eq hP.1 hD.1 hh with hh'|hh'
    · exact hdyne hh'.symm
    · rw [Point.add_of_Y_eq hh hh'] at he3
      exact Point.some_ne_zero hQ he3.symm
  have hesum := he3
  rw [Point.add_of_X_ne hxx] at hesum
  have hecoord := (Point.some.inj hesum).1
  have heqQ : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 3≠0)) h4
  obtain ⟨hz,_⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heqQ.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  let s := (W.map (algebraMap R K)).toAffine.slope
    (algebraMap R K x) (algebraMap R K xD) (algebraMap R K y) (algebraMap R K yD)
  have hs : s^2+algebraMap R K (0 : R)*s-algebraMap R K (x+xD)=algebraMap R K z := by
    simp only [Affine.addX,map_a₁,map_a₂,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      map_zero,zero_mul,add_zero,sub_zero] at hecoord
    simp only [map_zero,zero_mul,add_zero,map_add]
    dsimp only [s]
    linear_combination hecoord
  obtain ⟨t,ht,htm⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    (0 : R) (x+xD) z (maximalIdeal R).zero_mem
    ((Ideal.pow_le_self (by omega : 2≠0)) ((maximalIdeal R^2).add_mem hx hxD)) hzm s hs
  have hsec : s*(algebraMap R K x-algebraMap R K xD)=
      algebraMap R K y-algebraMap R K yD := by
    dsimp only [s]
    rw [Affine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hrt : t*(x-xD)=y-yD := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_sub,ht] using hsec
  apply hdy
  have hm := Ideal.mul_mem_mul htm ((maximalIdeal R^2).sub_mem hx hxD)
  have hh : yD-y=-(t*(x-xD)) := by linear_combination hrt
  rw [hh]
  exact (maximalIdeal R^3).neg_mem (by simpa only [←pow_succ',pow_one] using hm)


end NT0187DepthFour

namespace NT0187DepthFour
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma x_mem_square (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R^3) (h6 : W.a₆∈maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : x∈maximalIdeal R^2 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hxdiv := hx
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hxdiv
  obtain ⟨X,hX⟩ := hxdiv
  have h4div := h4
  have h6div := h6
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4div h6div
  obtain ⟨a,ha⟩ := h4div
  obtain ⟨b,hb⟩ := h6div
  have h4sq := Ideal.pow_le_pow_right (by omega : 2≤3) h4
  have h6c := Ideal.pow_le_pow_right (by omega : 3≤4) h6
  have hy2 := NT0187StarSimple.y_mem_square W h4sq h6c x y hx hy he
  have ha' : W.a₄=π^2*(π*a) := by rw [ha]; ring
  have hb' : W.a₆=π^3*(π*b) := by rw [hb]; ring
  have hroot := NT0187StarSimple.exceptional_root W π X (π*a) (π*b) x y hπ hX ha' hb' hy2 he
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hX3 : (residue R X)^3=0 := by
    simpa only [map_mul,hπ0,zero_mul,mul_zero,add_zero] using hroot
  have hXm : X∈maximalIdeal R :=
    (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hX3)
  rw [hX,pow_two]
  exact Ideal.mul_mem_mul hπ.not_isUnit hXm

end NT0187DepthFour

namespace NT0187CoordinateReduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _

lemma triple_depth_four_reduces_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h2 : IsUnit (2:R)) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉maximalIdeal R^5)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (3 • Point.some _ _ hP) := by
  cases he : 3 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 3 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187DepthFour.tripled_integral_point_nonsingular
      W h2 h4 h6 h6c x y hx hy hP z w hQ' he'

end NT0187CoordinateReduction

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- Global multiplier three in the deeper short-equation branch a4∈m³,
a6∈m⁴\m⁵. Only 2 must be a residue unit; characteristic3 is allowed. -/
lemma all_triples_mem_of_depth_four (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (h2 : IsUnit (2:A)) (h4 : W.a₄∈maximalIdeal A^3)
    (h6 : W.a₆∈maximalIdeal A^4) (h6c : W.a₆∉maximalIdeal A^5)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    3 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 3
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 3≠0)) h4
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 4≠0)) h6
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hx2 := NT0187DepthFour.x_mem_square W h4 h6 x y hxm hym heq
  have hy2 := NT0187StarSimple.y_mem_square W
    (Ideal.pow_le_pow_right (by omega : 2≤3) h4)
    (Ideal.pow_le_pow_right (by omega : 3≤4) h6) x y hxm hym heq
  exact triple_depth_four_reduces_nonsingular W h2 h4 h6m h6c x y hx2 hy2 h

end NT0187NOSPort

namespace NT0187DepthSix
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma lift_square_depth (n : ℕ) (y : R) (hy : y∈maximalIdeal R^n)
    (hy2 : y^2∈maximalIdeal R^(2*n+1)) : y∈maximalIdeal R^(n+1) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy hy2
  obtain ⟨Y,hY⟩ := hy
  have hd : π∣Y^2 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (2*n) hπ.ne_zero)).mp
    rw [hY,mul_pow,←pow_mul,Nat.mul_comm n 2,pow_succ] at hy2
    exact hy2
  have hY0 : (residue R Y)^2=0 := by
    rw [←map_pow]
    exact (residue_eq_zero_iff _).mpr (by
      rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
      exact hd)
  have hYm : Y∈maximalIdeal R :=
    (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hY0)
  rw [hY,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit n) hYm

lemma y_mem_cube (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R^3) (h6 : W.a₆∈maximalIdeal R^5)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (he : W.toAffine.Equation x y) : y∈maximalIdeal R^3 := by
  apply lift_square_depth 2 y hy
  have heq : y^2=x^3+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] using he
  rw [heq]
  have hx6 : x^3∈maximalIdeal R^6 := by
    convert Ideal.pow_mem_pow hx 3 using 1 <;> norm_num [←pow_mul]
  exact (maximalIdeal R^5).add_mem ((maximalIdeal R^5).add_mem
    (Ideal.pow_le_pow_right (by omega : 5≤6) hx6)
    (by simpa only [←pow_add] using Ideal.mul_mem_mul h4 hx)) h6

lemma tangent_not_mem_fourth (W : WeierstrassCurve R)
    (h4 : W.a₄∉maximalIdeal R^4) (x : R) (hx : x∈maximalIdeal R^2) :
    3*x^2+W.a₄∉maximalIdeal R^4 := by
  intro hn
  apply h4
  have hx4 : x^2∈maximalIdeal R^4 := by
    convert Ideal.pow_mem_pow hx 2 using 1 <;> norm_num [←pow_mul]
  have he : W.a₄=(3*x^2+W.a₄)-3*x^2 := by ring
  rw [he]
  exact (maximalIdeal R^4).sub_mem hn ((maximalIdeal R^4).mul_mem_left 3 hx4)

lemma constant_mem_sixth (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R^4) (x y : R)
    (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^3)
    (he : W.toAffine.Equation x y) : W.a₆∈maximalIdeal R^6 := by
  have heq : W.a₆=y^2-x^3-W.a₄*x := by
    have hh := he
    simp only [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,zero_mul,zero_add,add_zero] at hh
    linear_combination -hh
  rw [heq]
  have hy6 : y^2∈maximalIdeal R^6 := by
    convert Ideal.pow_mem_pow hy 2 using 1 <;> norm_num [←pow_mul]
  have hx6 : x^3∈maximalIdeal R^6 := by
    convert Ideal.pow_mem_pow hx 3 using 1 <;> norm_num [←pow_mul]
  exact (maximalIdeal R^6).sub_mem ((maximalIdeal R^6).sub_mem hy6 hx6)
    (by simpa only [←pow_add] using Ideal.mul_mem_mul h4 hx)

end NT0187DepthSix

namespace NT0187DepthSix
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈(maximalIdeal R)^3)
    (hN : 3*x^2+W.a₄∉(maximalIdeal R)^4)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      simp only [W.a₁_of_isShortNF,W.a₃_of_isShortNF,map_zero,zero_mul,sub_zero]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact NT0187StarSimple.no_double_x_in_maximal W 3 x y hx ((maximalIdeal R^3).mul_mem_left 2 hy)
      hN hd ⟨z,hzm,hcoord.symm⟩


end NT0187DepthSix
namespace NT0187CoordinateReduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma double_depth_six_reduces_nonsingular (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈(maximalIdeal R)^3)
    (hN : 3*x^2+W.a₄∉(maximalIdeal R)^4)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187DepthSix.doubled_integral_point_nonsingular
      W h4 h6 x y hx hy hN hP z w hQ' he'


end NT0187CoordinateReduction

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma all_doubles_mem_of_depth_six (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal A^3)
    (h6 : W.a₆∈maximalIdeal A^5) (h4c : W.a₄∉maximalIdeal A^4)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 2
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 3≠0)) h4
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 5≠0)) h6
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hx2 := NT0187DepthFour.x_mem_square W h4 (Ideal.pow_le_pow_right (by omega : 4≤5) h6) x y hxm hym heq
  have hy2 := NT0187StarSimple.y_mem_square W
    (Ideal.pow_le_pow_right (by omega : 2≤3) h4)
    (Ideal.pow_le_pow_right (by omega : 3≤5) h6) x y hxm hym heq
  have hy3 := NT0187DepthSix.y_mem_cube W h4 h6 x y hx2 hy2 heq
  have hN := NT0187DepthSix.tangent_not_mem_fourth W h4c x hx2
  exact double_depth_six_reduces_nonsingular W h4m h6m x y hxm hy3 hN h


lemma all_mem_of_terminal_depth (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal A^4)
    (h6 : W.a₆∈maximalIdeal A^5) (h6c : W.a₆∉maximalIdeal A^6)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact hP
  have hnotformal : P∉formalKernel A W :=
    fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  have h4m : W.a₄∈maximalIdeal A := (Ideal.pow_le_self (by omega : 4≠0)) h4
  have h6m : W.a₆∈maximalIdeal A := (Ideal.pow_le_self (by omega : 5≠0)) h6
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,W.a₃_of_isShortNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hx2 := NT0187DepthFour.x_mem_square W (Ideal.pow_le_pow_right (by omega : 3≤4) h4) (Ideal.pow_le_pow_right (by omega : 4≤5) h6) x y hxm hym heq
  have hy2 := NT0187StarSimple.y_mem_square W
    (Ideal.pow_le_pow_right (by omega : 2≤4) h4)
    (Ideal.pow_le_pow_right (by omega : 3≤5) h6) x y hxm hym heq
  have hy3 := NT0187DepthSix.y_mem_cube W (Ideal.pow_le_pow_right (by omega : 3≤4) h4) h6 x y hx2 hy2 heq
  exact (h6c (NT0187DepthSix.constant_mem_sixth W h4 x y hx2 hy3 heq)).elim

end NT0187NOSPort

namespace NT0187NOSPort
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- All exceptional-cubic branches of a minimal short model have component
exponent dividing twelve when 2 and 3 are residue units. -/
lemma all_twelve_mem_of_star_depths (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    [IsMinimal A (W.map (algebraMap A K))]
    (h2 : IsUnit (2:A)) (h3 : (3:ResidueField A)≠0)
    (h4 : W.a₄∈maximalIdeal A^2) (h6 : W.a₆∈maximalIdeal A^3)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    12 • P∈nonsingularReductionSubgroup A W := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have h4div := h4
  have h6div := h6
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4div h6div
  obtain ⟨a,ha⟩ := h4div
  obtain ⟨b,hb⟩ := h6div
  by_cases hnt : residue A a≠0 ∨ residue A b≠0
  · have hfour := all_four_mem_of_exceptional_nontriple_cubic A W π a b hπ ha hb h3 hnt P
    have hh := (nonsingularReductionSubgroup A W).nsmul_mem hfour 3
    simpa only [←mul_nsmul] using hh
  · push_neg at hnt
    have ham : a∈maximalIdeal A := (residue_eq_zero_iff _).mp hnt.1
    have hbm : b∈maximalIdeal A := (residue_eq_zero_iff _).mp hnt.2
    have h4c : W.a₄∈maximalIdeal A^3 := by
      rw [ha,pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 2) ham
    have h6f : W.a₆∈maximalIdeal A^4 := by
      rw [hb,pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 3) hbm
    by_cases h6five : W.a₆∈maximalIdeal A^5
    · by_cases h4four : W.a₄∈maximalIdeal A^4
      · have h6six : W.a₆∉maximalIdeal A^6 := by
          intro hh
          exact NT0187WeightedMinimal.not_minimal_short_of_weighted_depths (K:=K) W h4four hh inferInstance
        exact (nonsingularReductionSubgroup A W).nsmul_mem
          (all_mem_of_terminal_depth A W h4four h6five h6six P) 12
      · have hd := all_doubles_mem_of_depth_six A W h4c h6five h4four P
        have hh := (nonsingularReductionSubgroup A W).nsmul_mem hd 6
        simpa only [←mul_nsmul] using hh
    · have ht := all_triples_mem_of_depth_four A W h2 h4c h6f h6five P
      have hh := (nonsingularReductionSubgroup A W).nsmul_mem ht 4
      simpa only [←mul_nsmul] using hh

/-- A complete uniform component multiplier for a minimal short equation
whose special fiber is cuspidal. The statement covers every point and does
not require residue finiteness or a Kodaira classification. -/
lemma all_twelve_mem_of_short_cusp (W : WeierstrassCurve A)
    [W.IsShortNF] [(W.map (algebraMap A K)).IsElliptic]
    [IsMinimal A (W.map (algebraMap A K))]
    (h2 : IsUnit (2:A)) (h3 : (3:ResidueField A)≠0)
    (h4 : W.a₄∈maximalIdeal A) (h6 : W.a₆∈maximalIdeal A)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    12 • P∈nonsingularReductionSubgroup A W := by
  by_cases h6sq : W.a₆∈maximalIdeal A^2
  · by_cases h4sq : W.a₄∈maximalIdeal A^2
    · by_cases h6c : W.a₆∈maximalIdeal A^3
      · exact all_twelve_mem_of_star_depths A W h2 h3 h4sq h6c P
      · have ht := all_triples_mem_nonsingularReductionSubgroup A W h2 h4sq h6 h6c P
        have hh := (nonsingularReductionSubgroup A W).nsmul_mem ht 4
        simpa only [←mul_nsmul] using hh
    · have hd := all_doubles_mem_nonsingularReductionSubgroup A W
        (by simpa only [W.a₁_of_isShortNF] using (maximalIdeal A).zero_mem)
        (by simpa only [W.a₂_of_isShortNF] using (maximalIdeal A).zero_mem)
        (by simpa only [W.a₃_of_isShortNF] using (maximalIdeal A).zero_mem) h4 h4sq h6 P
      have hh := (nonsingularReductionSubgroup A W).nsmul_mem hd 6
      simpa only [←mul_nsmul] using hh
  · have hP : P∈nonsingularReductionSubgroup A W :=
      all_points_reduce_nonsingular_of_constant_not_mem_square W
        (by simpa only [W.a₃_of_isShortNF] using (maximalIdeal A).zero_mem) h4 h6 h6sq P
    exact (nonsingularReductionSubgroup A W).nsmul_mem hP 12

end NT0187NOSPort

namespace NT0187TameMinimal
open WeierstrassCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum WithZero
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
lemma heightOne_eq (v : IsDedekindDomain.HeightOneSpectrum R) :
    v = IsDiscreteValuationRing.maximalIdeal R := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot)
lemma lift_of_valuation_le_one (x : K)
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  apply mem_integers_of_valuation_le_one
  intro v
  rw [heightOne_eq v]
  exact hx
lemma lift_of_valuation_lt_one (x : K)
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x < 1) :
    ∃ r : R, r ∈ maximalIdeal R ∧ algebraMap R K r = x := by
  obtain ⟨r,hr⟩ := lift_of_valuation_le_one x hx.le
  refine ⟨r,?_,hr⟩
  rw [←hr, valuation_lt_one_iff_mem] at hx
  exact hx
lemma weighted_invariant_depths (W : WeierstrassCurve R)
    (C : VariableChange K) [(C • W.map (algebraMap R K)).IsIntegral R]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u:K) < 1) :
    W.c₄ ∈ maximalIdeal R ^ 4 ∧ W.c₆ ∈ maximalIdeal R ^ 6 := by
  obtain ⟨u,hu,heu⟩ := lift_of_valuation_lt_one (C.u:K) hu
  let V := integralModel R (C • W.map (algebraMap R K))
  have h4 : W.c₄ = u^4 * V.c₄ := by
    apply IsFractionRing.injective R K
    have h := integralModel_c₄_eq R (C • W.map (algebraMap R K))
    change algebraMap R K V.c₄ = _ at h
    rw [variableChange_c₄, map_c₄] at h
    rw [map_mul,map_pow,heu,h]
    simp
  have h6 : W.c₆ = u^6 * V.c₆ := by
    apply IsFractionRing.injective R K
    have h := integralModel_c₆_eq R (C • W.map (algebraMap R K))
    change algebraMap R K V.c₆ = _ at h
    rw [variableChange_c₆, map_c₆] at h
    rw [map_mul,map_pow,heu,h]
    simp
  constructor
  · rw [h4]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu 4)
  · rw [h6]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu 6)
lemma minimal_of_invariant_depth (W : WeierstrassCurve R)
    (h : W.c₄ ∉ maximalIdeal R ^ 4 ∨ W.c₆ ∉ maximalIdeal R ^ 6) :
    IsMinimal R (W.map (algebraMap R K)) := by
  have hi : IsIntegral R (W.map (algebraMap R K)) := ⟨W,rfl⟩
  letI := hi
  refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
  intro C hC hle
  letI := hC
  have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u:K) := by
    by_contra hn
    obtain ⟨h4,h6⟩ := weighted_invariant_depths W C (lt_of_not_ge hn)
    exact h.elim (fun h => h h4) (fun h => h h6)
  have hv : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (C • W.map (algebraMap R K)).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.map (algebraMap R K)).Δ := by
    rw [variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀]
    apply mul_le_of_le_one_left zero_le'
    apply pow_le_one₀ zero_le'
    exact inv_le_one_of_one_le₀ hu
  change (↑(valuation_Δ_aux R (C • W.map (algebraMap R K))) : ℤᵐ⁰) ≤
    ↑(valuation_Δ_aux R (1 • W.map (algebraMap R K)))
  simpa only [one_smul,valuation_Δ_aux_eq_of_isIntegral] using hv

lemma short_minimal_of_depth (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : W.a₄ ∉ maximalIdeal R ^ 4 ∨ W.a₆ ∉ maximalIdeal R ^ 6) :
    IsMinimal R (W.map (algebraMap R K)) := by
  apply minimal_of_invariant_depth W
  have h48 : IsUnit (-48:R) := by
    convert (h2.pow 4).mul h3 |>.neg using 1 <;> norm_num
  have h864 : IsUnit (-864:R) := by
    convert (h2.pow 5).mul (h3.pow 3) |>.neg using 1 <;> norm_num
  simpa only [W.c₄_of_isShortNF,W.c₆_of_isShortNF,
    Ideal.unit_mul_mem_iff_mem _ h48,Ideal.unit_mul_mem_iff_mem _ h864] using h
end NT0187TameMinimal

namespace NT0187UnramifiedDepth
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
lemma mem_pow_iff (f : R →+* S) {π : R} (hπ : Irreducible π)
    (hfπ : Irreducible (f π)) (x : R) (n : ℕ) :
    f x ∈ maximalIdeal S ^ n ↔ x ∈ maximalIdeal R ^ n := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  rw [map_mul,map_pow,Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map f),
    Ideal.unit_mul_mem_iff_mem _ u.isUnit,
    hπ.maximalIdeal_eq,hfπ.maximalIdeal_eq,
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  rw [_root_.pow_dvd_pow_iff hfπ.ne_zero hfπ.not_isUnit,
    _root_.pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit]
end NT0187UnramifiedDepth

namespace NT0187TameMinimal
open WeierstrassCurve IsLocalRing
variable {R S K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
lemma short_minimal_iff_depth (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    IsMinimal R (W.map (algebraMap R K)) ↔
      W.a₄ ∉ maximalIdeal R^4 ∨ W.a₆ ∉ maximalIdeal R^6 := by
  constructor
  · intro hm
    by_contra hn
    push Not at hn
    exact NT0187WeightedMinimal.not_minimal_short_of_weighted_depths
      (K:=K) W hn.1 hn.2 hm
  · exact short_minimal_of_depth W h2 h3
lemma short_minimal_unramified (W : WeierstrassCurve R) [W.IsShortNF]
    [(W.map (algebraMap R K)).IsElliptic]
    [IsMinimal R (W.map (algebraMap R K))]
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (f : R →+* S) {π : R} (hπ : Irreducible π) (hfπ : Irreducible (f π)) :
    IsMinimal S ((W.map f).map (algebraMap S L)) := by
  letI : (W.map f).IsShortNF := ⟨by simp [W.a₁_of_isShortNF],
    by simp [W.a₂_of_isShortNF], by simp [W.a₃_of_isShortNF]⟩
  apply short_minimal_of_depth (W.map f)
    (by simpa only [map_ofNat] using h2.map f)
    (by simpa only [map_ofNat] using h3.map f)
  have h := (short_minimal_iff_depth (K:=K) W h2 h3).mp inferInstance
  simpa only [map_a₄,map_a₆,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ] using h
end NT0187TameMinimal

/- Unit-scale minimality transport adapted from Vasily Ilin (2026), Apache-2.0,
MazurTorsion/EllipticCurve/MinimalModelScaling.lean. -/
namespace NT0187TameMinimal
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum WithZero
theorem isMinimal_variableChange_of_isIntegral_of_valuation_u_eq_one
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [W.IsMinimal R]
    (C : WeierstrassCurve.VariableChange K)
    (hC : WeierstrassCurve.IsIntegral R (C • W))
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    WeierstrassCurve.IsMinimal R (C • W) := by
  letI : WeierstrassCurve.IsIntegral R (C • W) := hC
  refine ⟨⟨?_, ?_⟩⟩
  · simpa only [one_smul] using hC
  · intro D hD hleD
    have hDC : WeierstrassCurve.IsIntegral R ((D * C) • W) := by
      rwa [mul_smul]
    have hbase : WeierstrassCurve.valuation_Δ_aux R (C • W) =
        WeierstrassCurve.valuation_Δ_aux R W := by
      apply Subtype.ext
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.variableChange_Δ, map_mul, map_pow,
        Units.val_inv_eq_inv_val, map_inv₀, hu]
      simp
    have hleW : WeierstrassCurve.valuation_Δ_aux R W ≤
        WeierstrassCurve.valuation_Δ_aux R ((D * C) • W) := by
      rw [← hbase]
      simpa only [one_smul, mul_smul] using hleD
    have hge := WeierstrassCurve.IsMinimal.val_Δ_maximal.2 hDC (by
      simpa only [one_smul] using hleW)
    have hge' : WeierstrassCurve.valuation_Δ_aux R ((D * C) • W) ≤
        WeierstrassCurve.valuation_Δ_aux R W := by
      simpa only [one_smul] using hge
    rw [← hbase] at hge'
    simpa only [one_smul, mul_smul] using hge'


variable {R S K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
lemma minimal_iff_invariant_depth (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    IsMinimal R (W.map (algebraMap R K)) ↔
      W.c₄ ∉ IsLocalRing.maximalIdeal R^4 ∨ W.c₆ ∉ IsLocalRing.maximalIdeal R^6 := by
  constructor
  · intro hm
    letI := hm
    letI : Invertible (2:R) := h2.invertible
    letI : Invertible (3:R) := h3.invertible
    let C := W.toShortNF
    let V := C • W
    have hu : C.u = 1 := by
      simp [C,WeierstrassCurve.toShortNF,WeierstrassCurve.toCharNeTwoNF,
        VariableChange.mul_def]
    have he : (C.map (algebraMap R K)) • W.map (algebraMap R K) =
        V.map (algebraMap R K) := W.map_variableChange _ C
    have hi : IsIntegral R (V.map (algebraMap R K)) := ⟨V,rfl⟩
    letI : IsMinimal R (V.map (algebraMap R K)) := by
      rw [←he]
      apply isMinimal_variableChange_of_isIntegral_of_valuation_u_eq_one
      · rwa [he]
      · simp [VariableChange.map,hu]
    letI : (V.map (algebraMap R K)).IsElliptic := by
      rw [←he]
      infer_instance
    have hv := (short_minimal_iff_depth (K:=K) V h2 h3).mp inferInstance
    have h48 : IsUnit (-48:R) := by
      convert (h2.pow 4).mul h3 |>.neg using 1 <;> norm_num
    have h864 : IsUnit (-864:R) := by
      convert (h2.pow 5).mul (h3.pow 3) |>.neg using 1 <;> norm_num
    have hc4 : V.c₄ = W.c₄ := by
      change (C • W).c₄ = W.c₄
      rw [variableChange_c₄,hu]
      simp
    have hc6 : V.c₆ = W.c₆ := by
      change (C • W).c₆ = W.c₆
      rw [variableChange_c₆,hu]
      simp
    rw [←hc4,←hc6,V.c₄_of_isShortNF,V.c₆_of_isShortNF,
      Ideal.unit_mul_mem_iff_mem _ h48,Ideal.unit_mul_mem_iff_mem _ h864]
    exact hv
  · exact minimal_of_invariant_depth W
lemma minimal_unramified (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    [IsMinimal R (W.map (algebraMap R K))]
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (f : R →+* S) {π : R} (hπ : Irreducible π) (hfπ : Irreducible (f π)) :
    IsMinimal S ((W.map f).map (algebraMap S L)) := by
  apply minimal_of_invariant_depth (W.map f)
  have h := (minimal_iff_invariant_depth (K:=K) W h2 h3).mp inferInstance
  simpa only [map_c₄,map_c₆,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ] using h
end NT0187TameMinimal

namespace NT0187ActualTameMinimal
open ValuativeRel WeierstrassCurve
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
include hO in
lemma short_minimal_inertia (W : WeierstrassCurve 𝒪[K]) [W.IsShortNF]
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K])) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    IsMinimal A ((W.map f).map (algebraMap A J)) := by
  dsimp only
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact NT0187TameMinimal.short_minimal_unramified (K:=K) W h2 h3 _ hπ
    (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
include hO in
lemma minimal_inertia (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K])) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    IsMinimal A ((W.map f).map (algebraMap A J)) := by
  dsimp only
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact NT0187TameMinimal.minimal_unramified (K:=K) W h2 h3 _ hπ
    (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
end
end NT0187ActualTameMinimal

namespace NT0187ActualTameMinimal
open ValuativeRel WeierstrassCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq (NT0187AbsoluteDVR.fixedField (K:=K) O) := Classical.decEq _
include hO in
lemma generic_elliptic (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic] :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ((W.map f).map (algebraMap A J)).IsElliptic := by
  dsimp only
  have he : (W.map (NT0187ChosenInertia.baseHom (NT0187AbsoluteDVR.fixedRing (K:=K) O)
      (NT0187InertiaExhaustion.restriction_condition O hO (NT0187AbsoluteDVR.fixedField (K:=K) O)))).map
      (algebraMap (NT0187AbsoluteDVR.fixedRing (K:=K) O) (NT0187AbsoluteDVR.fixedField (K:=K) O)) =
      (W.map (algebraMap 𝒪[K] K)).map (algebraMap K (NT0187AbsoluteDVR.fixedField (K:=K) O)) := by
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    rfl
  rw [he]
  infer_instance
include hO in
lemma cusp_twelve_inertia (W : WeierstrassCurve 𝒪[K]) [W.IsShortNF]
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (h4 : W.a₄∈maximalIdeal 𝒪[K]) (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    letI : ((W.map f).map (algebraMap A J)).IsElliptic := generic_elliptic O hO W
    ∀ P : ((W.map f).map (algebraMap A J)).toAffine.Point,
      12 • P∈NT0187NOSPort.nonsingularReductionSubgroup A (W.map f) := by
  dsimp only
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  let f := NT0187ChosenInertia.baseHom A
    (NT0187InertiaExhaustion.restriction_condition O hO J)
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic := generic_elliptic O hO W
  letI := minimal_inertia O hO W h2 h3
  letI : (W.map f).IsShortNF := ⟨by simp,by simp,by simp⟩
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hd (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : f x∈maximalIdeal A := by
    simpa only [pow_one] using
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
  apply NT0187NOSPort.all_twelve_mem_of_short_cusp A (W.map f)
    (by simpa only [map_ofNat] using h2.map f)
  · exact isUnit_iff_ne_zero.mp (by simpa only [map_ofNat] using (h3.map f).map (residue A))
  · exact hd W.a₄ h4
  · exact hd W.a₆ h6
end
end NT0187ActualTameMinimal

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩

def absolutePointEquiv (E : WeierstrassCurve K) [E.IsElliptic] :
    GeometricPoints (Kbar:=NT0187AbsoluteDVR.fixedField (K:=K) O) E ≃+
      NT0187Reduction.fixedPoints E O := by
  rw [NT0187CanonicalInertiaDVR.field_eq O]
  simpa only [NT0187Descent.fixedPoints, NT0187Reduction.fixedPoints] using
    NT0187Descent.inertiaFieldPointEquiv E O

include hO in
lemma integral_generic_eq (W : WeierstrassCurve 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    (W.map f).map (algebraMap A J) =
      (W.map (algebraMap 𝒪[K] K)).baseChange J := by
  dsimp only
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
  rfl

include hO in
def integralFixedEquiv (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic] :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ((W.map f).map (algebraMap A J)).toAffine.Point ≃+
      NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O :=
  (Affine.Point.equivOfEq (integral_generic_eq O hO W)).trans
    (absolutePointEquiv O (W.map (algebraMap 𝒪[K] K)))

end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma short_cusp_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K]) [W.IsShortNF]
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (h4 : W.a₄∈maximalIdeal 𝒪[K]) (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H 12 (by norm_num)
  · intro P
    change q.symm (12 • P)∈HJ
    rw [map_nsmul]
    exact NT0187ActualTameMinimal.cusp_twelve_inertia O hO W h2 h3 h4 h6 (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hd (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ,W.Δ_of_isShortNF]
      simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,hd W.a₄ h4,hd W.a₆ h6]
      ring
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
def fixedVariableChangeEquiv (E : WeierstrassCurve K) [E.IsElliptic]
    (C : VariableChange K) :
    NT0187Reduction.fixedPoints (C • E) O ≃+ NT0187Reduction.fixedPoints E O := by
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have he : (C • E).baseChange J = (C.baseChange J) • E.baseChange J :=
    (E.map_variableChange (algebraMap K J) C).symm
  exact (absolutePointEquiv O (C • E)).symm.trans
    (((Affine.Point.equivOfEq he).trans
      (Affine.Point.equivVariableChange (E.baseChange J).toAffine (C.baseChange J))).trans
      (absolutePointEquiv O E))
lemma fixed_torsion_card_variableChange (E : WeierstrassCurve K) [E.IsElliptic]
    (C : VariableChange K) (m : ℕ) :
    Nat.card (NT0187.InertiaFixedTorsion E O m) =
      Nat.card (NT0187.InertiaFixedTorsion (C • E) O m) := by
  rw [Nat.card_congr (NT0187Reduction.fixedTorsionEquiv E O m),
    Nat.card_congr (NT0187Reduction.fixedTorsionEquiv (C • E) O m)]
  exact (Nat.card_congr (NT0187Singular.killedEquiv (fixedVariableChangeEquiv O E C) m)).symm
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
include hO in
lemma tame_additive_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hbad : W.Δ∈maximalIdeal 𝒪[K]) (hadd : W.c₄∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  letI : Invertible (2:𝒪[K]) := h2.invertible
  letI : Invertible (3:𝒪[K]) := h3.invertible
  let C := W.toShortNF
  let V := C • W
  have hu : C.u = 1 := by
    simp [C,WeierstrassCurve.toShortNF,WeierstrassCurve.toCharNeTwoNF,VariableChange.mul_def]
  have hc4 : V.c₄=W.c₄ := by
    change (C • W).c₄=W.c₄
    rw [variableChange_c₄,hu]
    simp
  have hc6 : V.c₆=W.c₆ := by
    change (C • W).c₆=W.c₆
    rw [variableChange_c₆,hu]
    simp
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by
    rw [←he]
    infer_instance
  letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
    apply NT0187TameMinimal.minimal_of_invariant_depth V
    rw [hc4,hc6]
    exact (NT0187TameMinimal.minimal_iff_invariant_depth (K:=K) W h2 h3).mp inferInstance
  have hc6m : W.c₆∈maximalIdeal 𝒪[K] := by
    apply (residue_eq_zero_iff _).mp
    have hrel := congrArg (residue 𝒪[K]) W.c_relation
    have hd := (residue_eq_zero_iff _).mpr hbad
    have h4 := (residue_eq_zero_iff _).mpr hadd
    simp only [map_mul,map_sub,map_pow,map_ofNat,hd,h4,zero_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero,zero_sub] at hrel
    have hz : residue 𝒪[K] W.c₆ ^ 2=0 := by linear_combination hrel
    exact eq_zero_of_pow_eq_zero hz
  have h48 : IsUnit (-48:𝒪[K]) := by
    convert (h2.pow 4).mul h3 |>.neg using 1 <;> norm_num
  have h864 : IsUnit (-864:𝒪[K]) := by
    convert (h2.pow 5).mul (h3.pow 3) |>.neg using 1 <;> norm_num
  have hv4 : V.a₄∈maximalIdeal 𝒪[K] := by
    rw [←Ideal.unit_mul_mem_iff_mem _ h48,←V.c₄_of_isShortNF,hc4]
    exact hadd
  have hv6 : V.a₆∈maximalIdeal 𝒪[K] := by
    rw [←Ideal.unit_mul_mem_iff_mem _ h864,←V.c₆_of_isShortNF,hc6]
    exact hc6m
  obtain ⟨c,hc⟩ := short_cusp_fixed_torsion_linear O hO V h2 h3 hv4 hv6
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
include hO in
lemma tame_additive_model_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hadd : HasAdditiveReduction 𝒪[K] E) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  letI := hadd.toIsMinimal
  let W := E.integralModel 𝒪[K]
  have he : W.map (algebraMap 𝒪[K] K)=E := E.baseChange_integralModel_eq 𝒪[K]
  letI : (W.map (algebraMap 𝒪[K] K)).IsElliptic := he.symm ▸ inferInstance
  letI : IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K)) := he.symm ▸ inferInstance
  have hd : W.Δ∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.Δ).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).Δ) < 1
    rw [integralModel_Δ_eq]
    exact hadd.badReduction
  have hc : W.c₄∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.c₄).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).c₄) < 1
    rw [integralModel_c₄_eq]
    exact hadd.additiveReduction
  simpa only [he] using tame_additive_fixed_torsion_linear O hO W h2 h3 hd hc

include hO in
lemma tame_additive_minimal_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hadd : HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K])) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  let D := (E.exists_isMinimal 𝒪[K]).choose
  letI : (E.minimal 𝒪[K]).IsElliptic := by
    change (D • E).IsElliptic
    infer_instance
  obtain ⟨c,hc⟩ := tame_additive_model_bound O hO (E.minimal 𝒪[K]) h2 h3 hadd
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O E D m]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_not_tame_additive (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    ¬HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  intro hadd
  obtain ⟨c,hc⟩ := tame_additive_minimal_bound O hO E h2 h3 hadd
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial E O m htriv,
    NT0187.torsion_card E m hm1 hadm] at hb
  nlinarith
include hO in
lemma unbounded_torsion_good_or_multiplicative (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    HasGoodReduction 𝒪[K] (E.minimal 𝒪[K]) ∨
      HasMultiplicativeReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  have hna := unbounded_torsion_not_tame_additive O hO E h2 h3 hu
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R:=𝒪[K]) (W:=E.minimal 𝒪[K]) with hg | hm | ha
  · exact Or.inl hg
  · exact Or.inr hm
  · exact (hna ha).elim
end
end NT0187CuspFixedBound

namespace NT0187NodalAlgebra
open IsLocalRing
lemma derivative_unit {R : Type*} [CommRing R] (a b x : R)
    (hx : x^2+a*x-b=0) (hb : IsUnit (a^2+4*b)) : IsUnit (2*x+a) := by
  have he : (2*x+a)^2=a^2+4*b := by linear_combination 4*hx
  exact (isUnit_pow_iff (by norm_num : (2:ℕ)≠0)).mp (he.symm ▸ hb)
lemma congruent_quadratic_roots_eq {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (a b x y : R) (hx : x^2+a*x-b=0) (hy : y^2+a*y-b=0)
    (hder : IsUnit (2*x+a)) (hcon : y-x∈maximalIdeal R) : y=x := by
  have hf : (y-x)*(y+x+a)=0 := by linear_combination hy-hx
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have he : 2*x+a=-(y-x) := by linear_combination h
    have hd : 2*x+a∈maximalIdeal R := by rw [he]; exact (maximalIdeal R).neg_mem hcon
    exact (hd hder).elim
end NT0187NodalAlgebra
namespace NT0187UnramifiedDepth
open IsDiscreteValuationRing
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
lemma addVal_preserved (f : R →+* S) {π : R} (hπ : Irreducible π)
    (hfπ : Irreducible (f π)) (x : R) : addVal S (f x)=addVal R x := by
  by_cases hx : x=0
  · simp only [hx,map_zero,addVal_zero]
  obtain ⟨n,u,he⟩ := eq_unit_mul_pow_irreducible hx hπ
  rw [he,map_mul,map_pow]
  exact (addVal_def' (u.map f) hfπ n).trans (addVal_def' u hπ n).symm
end NT0187UnramifiedDepth

namespace NT0187NodalRoot
open ValuativeRel IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩

lemma inertia_sub_mem {σ : O.decompositionSubgroup K} (hσ : σ∈O.inertiaSubgroup K) (x : O) :
    σ • x-x∈maximalIdeal O := by
  have ht : ∀ z : ResidueField O, σ • z=z := by
    intro z
    change MulSemiringAction.toRingAut (O.decompositionSubgroup K) (ResidueField O) σ=1 at hσ
    simpa only [RingAut.one_apply] using DFunLike.congr_fun hσ z
  rw [←residue_eq_zero_iff,map_sub,ResidueField.residue_smul,ht,sub_self]

include hO in
lemma tangent_root_inertia (a b : 𝒪[K]) (hb : IsUnit (a^2+4*b)) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ∃ s : A, s^2+f a*s-f b=0 ∧ IsUnit (2*s+f a) := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  let f := NT0187ChosenInertia.baseHom A
    (NT0187InertiaExhaustion.restriction_condition O hO J)
  let g := NT0187ChosenInertia.baseHom O hO
  obtain ⟨s,hs⟩ := NT0187Singular.tangent_root (algebraMap 𝒪[K] F a) (algebraMap 𝒪[K] F b)
  have hint : IsIntegral 𝒪[K] s := by
    let p : Polynomial 𝒪[K] := Polynomial.X^2+Polynomial.C a*Polynomial.X-Polynomial.C b
    refine ⟨p,?_,?_⟩
    · dsimp [p]; monicity!
    · simpa [p] using hs
  have hsO := NT0187FiniteClosure.integral_mem_of_restriction O hO hint
  let x : O := ⟨s,hsO⟩
  have hx : x^2+g a*x-g b=0 := by
    apply Subtype.ext
    change s^2+algebraMap K F (algebraMap 𝒪[K] K a)*s-
      algebraMap K F (algebraMap 𝒪[K] K b)=0
    simpa only [IsScalarTower.algebraMap_apply] using hs
  have hbg : IsUnit ((g a)^2+4*g b) := by
    simpa only [map_add,map_pow,map_mul,map_ofNat] using hb.map g
  have hdx := NT0187NodalAlgebra.derivative_unit (g a) (g b) x hx hbg
  have hfixed : ∀ σ∈O.inertiaSubgroup K, (σ:F≃ₐ[K]F) s=s := by
    intro σ hσ
    have ha : σ • g a=g a := by
      apply Subtype.ext
      exact σ.val.commutes (algebraMap 𝒪[K] K a)
    have hb : σ • g b=g b := by
      apply Subtype.ext
      exact σ.val.commutes (algebraMap 𝒪[K] K b)
    have hy : (σ • x)^2+g a*(σ • x)-g b=0 := by
      simpa only [smul_sub,smul_add,smul_pow',smul_mul',smul_zero,ha,hb] using congrArg (σ • ·) hx
    have he := NT0187NodalAlgebra.congruent_quadratic_roots_eq (g a) (g b) x (σ • x)
      hx hy hdx (inertia_sub_mem O hσ x)
    exact congrArg (fun z : O => (z:F)) he
  have hsJ : s∈J := by
    dsimp only [J]
    rw [NT0187CanonicalInertiaDVR.field_eq O]
    exact (NT0187Descent.mem_inertiaField O s).mpr hfixed
  let sA : A := ⟨⟨s,hsJ⟩,hsO⟩
  have hr : sA^2+f a*sA-f b=0 := by
    apply Subtype.ext
    apply Subtype.ext
    change s^2+algebraMap K F (algebraMap 𝒪[K] K a)*s-
      algebraMap K F (algebraMap 𝒪[K] K b)=0
    simpa only [IsScalarTower.algebraMap_apply] using hs
  refine ⟨sA,hr,?_⟩
  apply NT0187NodalAlgebra.derivative_unit (f a) (f b) sA hr
  simpa only [map_add,map_pow,map_mul,map_ofNat] using hb.map f
end
end NT0187NodalRoot

namespace NT0187MultiplicativeModel
open WeierstrassCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
variable {R S K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
lemma minimal_of_unit_c4 (W : WeierstrassCurve R) (hu : IsUnit W.c₄) :
    IsMinimal R (W.map (algebraMap R K)) := by
  apply NT0187TameMinimal.minimal_of_invariant_depth W
  left
  intro hm
  have h : W.c₄∈maximalIdeal R := by
    simpa only [pow_one] using
      Ideal.pow_le_pow_right (by norm_num : 1≤4) hm
  exact h hu
lemma multiplicative_of_unit_c4 (W : WeierstrassCurve R) (hu : IsUnit W.c₄)
    (hd : W.Δ∈maximalIdeal R) :
    HasMultiplicativeReduction R (W.map (algebraMap R K)) := by
  refine {toIsMinimal := minimal_of_unit_c4 W hu, badReduction := ?_, multiplicativeReduction := ?_}
  · rw [WeierstrassCurve.map_Δ,valuation_lt_one_iff_mem]
    exact hd
  · rw [WeierstrassCurve.map_c₄]
    apply le_antisymm (valuation_le_one _ _)
    apply le_of_not_gt
    rw [valuation_lt_one_iff_mem]
    exact fun h => h hu
lemma multiplicative_unramified (W : WeierstrassCurve R) (hu : IsUnit W.c₄)
    (hd : W.Δ∈maximalIdeal R) (f : R →+* S)
    {π : R} (hπ : Irreducible π) (hfπ : Irreducible (f π)) :
    HasMultiplicativeReduction S ((W.map f).map (algebraMap S L)) := by
  apply multiplicative_of_unit_c4 (W.map f)
  · simpa only [WeierstrassCurve.map_c₄] using hu.map f
  · rw [WeierstrassCurve.map_Δ]
    simpa only [pow_one] using
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.Δ 1).mpr (by simpa using hd)
end NT0187MultiplicativeModel

namespace NT0187NodalAlgebra
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma b2_unit_of_singular_coefficients (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (hc : IsUnit W.c₄) : IsUnit W.b₂ := by
  have h4b : W.b₄∈maximalIdeal R := by
    rw [WeierstrassCurve.b₄]
    exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_left 2 h4)
      ((maximalIdeal R).mul_mem_left W.a₁ h3)
  apply (residue_ne_zero_iff_isUnit _).mp
  intro hb
  have hz : residue R W.c₄=0 := by
    rw [WeierstrassCurve.c₄,map_sub,map_pow,map_mul,hb,(residue_eq_zero_iff _).mpr h4b]
    simp
  exact ((residue_ne_zero_iff_isUnit _).mpr hc) hz
lemma nodal_translation [PerfectField (ResidueField R)] (W : WeierstrassCurve R)
    (hd : W.Δ∈maximalIdeal R) (hc : IsUnit W.c₄) :
    ∃ r t : R, let V := VariableChange.mk 1 r 0 t • W
      V.a₃∈maximalIdeal R ∧ V.a₄∈maximalIdeal R ∧ V.a₆∈maximalIdeal R ∧ IsUnit V.b₂ := by
  obtain ⟨r,t,h3,h4,h6⟩ := NT0187Singular.exists_translation_with_singular_coefficients
    (residue R) residue_surjective W ((residue_eq_zero_iff _).mpr hd)
  have hc' : IsUnit (VariableChange.mk 1 r 0 t • W).c₄ := by
    simpa only [variableChange_c₄,inv_one,Units.val_one,one_pow,one_mul] using hc
  refine ⟨r,t,(residue_eq_zero_iff _).mp h3,(residue_eq_zero_iff _).mp h4,
    (residue_eq_zero_iff _).mp h6,?_⟩
  exact b2_unit_of_singular_coefficients _ ((residue_eq_zero_iff _).mp h3)
    ((residue_eq_zero_iff _).mp h4) hc'
end NT0187NodalAlgebra

namespace NT0187NodalRoot
open ValuativeRel WeierstrassCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma split_nodal_inertia_form (W : WeierstrassCurve 𝒪[K])
    (hb : IsUnit W.b₂) (h3 : W.a₃∈maximalIdeal 𝒪[K])
    (h4 : W.a₄∈maximalIdeal 𝒪[K]) (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ∃ s : A, let V := VariableChange.mk 1 0 s 0 • W.map f
      IsUnit V.a₁ ∧ V.a₂=0 ∧ V.a₃∈maximalIdeal A ∧
      V.a₄∈maximalIdeal A ∧ V.a₆∈maximalIdeal A := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  let f := NT0187ChosenInertia.baseHom A
    (NT0187InertiaExhaustion.restriction_condition O hO J)
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨s,hs,hds⟩ := tangent_root_inertia O hO W.a₁ W.a₂ hb
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hm (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : f x∈maximalIdeal A := by
    simpa only [pow_one] using
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
  refine ⟨s,?_⟩
  dsimp only
  simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,
    zero_add,add_zero,zero_sub,sub_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆]
  norm_num only [zero_pow,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  refine ⟨?_,?_,hm _ h3,?_,hm _ h6⟩
  · simpa only [add_comm] using hds
  · linear_combination -hs
  · exact (maximalIdeal A).sub_mem (hm _ h4) ((maximalIdeal A).mul_mem_left s (hm _ h3))
end
end NT0187NodalRoot

namespace NT0187MultiplicativeModel
open ValuativeRel WeierstrassCurve
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F] [IsGalois K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
include hO in
lemma multiplicative_inertia (W : WeierstrassCurve 𝒪[K])
    (hu : IsUnit W.c₄) (hd : W.Δ∈IsLocalRing.maximalIdeal 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    HasMultiplicativeReduction A ((W.map f).map (algebraMap A J)) := by
  dsimp only
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact multiplicative_unramified W hu hd _ hπ
    (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
include hO in
lemma discriminant_order_inertia (W : WeierstrassCurve 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    IsDiscreteValuationRing.addVal A (W.map f).Δ=IsDiscreteValuationRing.addVal 𝒪[K] W.Δ := by
  dsimp only
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  rw [WeierstrassCurve.map_Δ]
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact NT0187UnramifiedDepth.addVal_preserved _ hπ
    (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1 W.Δ
end
end NT0187MultiplicativeModel

namespace NT0187NodalAlgebra
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma discriminant_mem_square (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R^2) : W.Δ∈maximalIdeal R^2 := by
  let I := maximalIdeal R
  have h33 : W.a₃^2∈I^2 := Ideal.pow_mem_pow h3 2
  have h44 : W.a₄^2∈I^2 := Ideal.pow_mem_pow h4 2
  have h34 : W.a₃*W.a₄∈I^2 := by simpa only [pow_two] using Ideal.mul_mem_mul h3 h4
  have hb4 : W.b₄∈I := I.add_mem (I.mul_mem_left 2 h4) (I.mul_mem_left W.a₁ h3)
  have hb6 : W.b₆∈I^2 := (I^2).add_mem h33 ((I^2).mul_mem_left 4 h6)
  have hb8 : W.b₈∈I^2 := by
    rw [WeierstrassCurve.b₈]
    apply (I^2).sub_mem
    · apply (I^2).add_mem
      · apply (I^2).sub_mem
        · exact (I^2).add_mem ((I^2).mul_mem_left _ h6) ((I^2).mul_mem_left _ h6)
        · simpa only [mul_assoc] using (I^2).mul_mem_left W.a₁ h34
      · exact (I^2).mul_mem_left W.a₂ h33
    · exact h44
  have hb43 : W.b₄^3∈I^2 :=
    Ideal.pow_le_pow_right (by norm_num : 2≤3) (Ideal.pow_mem_pow hb4 3)
  have hb62 : W.b₆^2∈I^2 := by
    simpa only [pow_two] using (I^2).mul_mem_left W.b₆ hb6
  exact (I^2).add_mem ((I^2).sub_mem ((I^2).sub_mem
    ((I^2).mul_mem_left _ hb8) ((I^2).mul_mem_left _ hb43))
    ((I^2).mul_mem_left _ hb62)) ((I^2).mul_mem_left _ hb6)
lemma constant_not_mem_square (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (hd : W.Δ∉maximalIdeal R^2) : W.a₆∉maximalIdeal R^2 :=
  fun h6 => hd (discriminant_mem_square W h3 h4 h6)
end NT0187NodalAlgebra

namespace NT0187NOSPort
open WeierstrassCurve IsLocalRing
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma all_mem_of_discriminant_order_one (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal A) (h4 : W.a₄∈maximalIdeal A)
    (h6 : W.a₆∈maximalIdeal A) (hd : W.Δ∉maximalIdeal A^2)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    P∈nonsingularReductionSubgroup A W := by
  exact NT0187CoordinateReduction.all_points_reduce_nonsingular_of_constant_not_mem_square
    W h3 h4 h6 (NT0187NodalAlgebra.constant_not_mem_square W h3 h4 hd) P
end NT0187NOSPort

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma normalized_order_one_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h6 : W.a₆∈maximalIdeal 𝒪[K])
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hd2 : W.Δ∉maximalIdeal 𝒪[K] ^ 2) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H 1 (by norm_num)
  · intro P
    change q.symm (1 • P)∈HJ
    rw [map_nsmul]
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hm (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : f x∈maximalIdeal A := by
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hd2' : (W.map f).Δ∉maximalIdeal A^2 := by
      rw [WeierstrassCurve.map_Δ,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ]
      exact hd2
    simpa only [one_smul] using NT0187NOSPort.all_mem_of_discriminant_order_one A
      (W.map f) (hm _ h3) (hm _ h4) (hm _ h6) hd2' (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hz (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      exact hz W.Δ hd
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma order_one_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hd2 : W.Δ∉maximalIdeal 𝒪[K] ^ 2) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨r,t,h3,h4,h6⟩ := NT0187Singular.exists_translation_with_singular_coefficients
    (residue 𝒪[K]) residue_surjective W ((residue_eq_zero_iff _).mpr hd)
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  obtain ⟨c,hc⟩ := normalized_order_one_fixed_torsion_linear O hO V
    ((residue_eq_zero_iff _).mp h3) ((residue_eq_zero_iff _).mp h4)
    ((residue_eq_zero_iff _).mp h6) (hvd.symm ▸ hd) (hvd.symm ▸ hd2)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm
include hO in
lemma unbounded_torsion_discriminant_mem_square (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.Δ∈maximalIdeal 𝒪[K] ^ 2 := by
  by_contra hd2
  obtain ⟨c,hc⟩ := order_one_fixed_torsion_linear O hO W hd hd2
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R]
lemma duplication_numerator (W : WeierstrassCurve R) (x y : R)
    (he : W.toAffine.Equation x y) :
    let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
    let D := 2*y+W.a₁*x+W.a₃
    N^2+W.a₁*N*D-(W.a₂+2*x)*D^2 =
      x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ := by
  dsimp only
  rw [Affine.equation_iff] at he
  simp only [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  linear_combination -(W.a₁^2+4*W.a₂+8*x)*he

variable [IsDomain R] [IsLocalRing R]
lemma improved_translation (W : WeierstrassCurve R) (hb : IsUnit W.b₂)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R) :
    ∃ r t : R, r∈maximalIdeal R ∧ t∈maximalIdeal R ∧
      let V := VariableChange.mk 1 r 0 t • W
      V.a₃=0 ∧ V.a₄∈maximalIdeal R^2 ∧ V.a₆∈maximalIdeal R ∧ IsUnit V.b₂ := by
  have hb0 := hb
  obtain ⟨u,hu⟩ := hb
  let z : R := ↑(u⁻¹)
  have hz : W.b₂*z=1 := by rw [←hu]; exact u.mul_inv
  let r := -(W.a₁*W.a₃+2*W.a₄)*z
  let t := (W.a₁*W.a₄-2*W.a₂*W.a₃)*z
  have hr : r∈maximalIdeal R := (maximalIdeal R).mul_mem_right z
    ((maximalIdeal R).neg_mem ((maximalIdeal R).add_mem
      ((maximalIdeal R).mul_mem_left _ h3) ((maximalIdeal R).mul_mem_left _ h4)))
  have ht : t∈maximalIdeal R := (maximalIdeal R).mul_mem_right z
    ((maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_left _ h4)
      ((maximalIdeal R).mul_mem_left _ h3))
  have he3 : W.a₃+r*W.a₁+2*t=0 := by
    dsimp only [r,t]
    simp only [WeierstrassCurve.b₂] at hz
    linear_combination -W.a₃*hz
  have he4 : W.a₄+2*r*W.a₂-t*W.a₁=0 := by
    dsimp only [r,t]
    simp only [WeierstrassCurve.b₂] at hz
    linear_combination -W.a₄*hz
  refine ⟨r,t,hr,ht,?_⟩
  dsimp only
  simp only [variableChange_a₃,variableChange_a₄,variableChange_a₆,variableChange_b₂,
    inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
  refine ⟨he3,?_,?_,?_⟩
  · have he : W.a₄+2*r*W.a₂-t*W.a₁+3*r^2=3*r^2 := by rw [he4,zero_add]
    rw [he]
    exact (maximalIdeal R^2).mul_mem_left _ (Ideal.pow_mem_pow hr 2)
  · have hr2 : r^2∈maximalIdeal R := by simpa only [pow_two] using (maximalIdeal R).mul_mem_left r hr
    have hr3 : r^3∈maximalIdeal R := by simpa only [pow_succ] using (maximalIdeal R).mul_mem_right r hr2
    have ht2 : t^2∈maximalIdeal R := by simpa only [pow_two] using (maximalIdeal R).mul_mem_left t ht
    exact (maximalIdeal R).sub_mem ((maximalIdeal R).sub_mem
      ((maximalIdeal R).sub_mem ((maximalIdeal R).add_mem
        ((maximalIdeal R).add_mem ((maximalIdeal R).add_mem h6
          ((maximalIdeal R).mul_mem_left _ h4))
          ((maximalIdeal R).mul_mem_right _ hr2)) hr3)
      ((maximalIdeal R).mul_mem_left _ h3)) ht2)
      ((maximalIdeal R).mul_mem_right _ ((maximalIdeal R).mul_mem_left _ ht))
  · apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,map_mul,map_ofNat,(residue_eq_zero_iff _).mpr hr,mul_zero,add_zero]
      using (residue_ne_zero_iff_isUnit _).mpr hb0

lemma constant_mem_square_of_discriminant (W : WeierstrassCurve R)
    (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R) (hb : IsUnit W.b₂)
    (hd : W.Δ∈maximalIdeal R^2) : W.a₆∈maximalIdeal R^2 := by
  let I := maximalIdeal R
  let c := -W.b₂^3-432*W.a₆+72*W.b₂*W.a₄
  have h4m : W.a₄∈I := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h4
  have hc : IsUnit c := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [c,map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat,
      (residue_eq_zero_iff _).mpr h6,(residue_eq_zero_iff _).mpr h4m,
      mul_zero,sub_zero,add_zero,neg_ne_zero,pow_ne_zero_iff (by norm_num : (3:ℕ)≠0)]
      using (residue_ne_zero_iff_isUnit _).mpr hb
  have he : W.Δ = c*W.a₆+W.a₄^2*(W.b₂^2-64*W.a₄) := by
    simp only [c,WeierstrassCurve.Δ,WeierstrassCurve.b₈,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₂,h3]
    ring
  apply (Ideal.unit_mul_mem_iff_mem (I^2) hc).mp
  have hh : W.a₄^2∈I^2 := Ideal.pow_mem_pow h4m 2
  have ht : W.a₄^2*(W.b₂^2-64*W.a₄)∈I^2 := (I^2).mul_mem_right _ hh
  have he' : c*W.a₆=W.Δ-W.a₄^2*(W.b₂^2-64*W.a₄) := by linear_combination -he
  rw [he']
  exact (I^2).sub_mem hd ht

lemma b8_not_mem_cube (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R^2) (hd : W.Δ∉maximalIdeal R^3) :
    W.b₈∉maximalIdeal R^3 := by
  let I := maximalIdeal R
  have hb4 : W.b₄∈I := I.add_mem (I.mul_mem_left _ h4) (I.mul_mem_left _ h3)
  have hb6 : W.b₆∈I^2 := (I^2).add_mem (Ideal.pow_mem_pow h3 2) ((I^2).mul_mem_left _ h6)
  have hb62 : W.b₆^2∈I^3 := by
    apply Ideal.pow_le_pow_right (by norm_num : 3≤4)
    have hh := Ideal.mul_mem_mul hb6 hb6
    rw [←pow_add] at hh
    simpa only [pow_two] using hh
  have hb46 : W.b₄*W.b₆∈I^3 := by
    simpa only [pow_succ,pow_one,mul_comm] using Ideal.mul_mem_mul hb4 hb6
  intro hb8
  apply hd
  rw [WeierstrassCurve.Δ]
  exact (I^3).add_mem ((I^3).sub_mem ((I^3).sub_mem
    ((I^3).mul_mem_left _ hb8) ((I^3).mul_mem_left _ (Ideal.pow_mem_pow hb4 3)))
    ((I^3).mul_mem_left _ hb62))
    (by simpa only [mul_assoc] using (I^3).mul_mem_left (9*W.b₂) hb46)
end NT0187NodalTwo

namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma no_double_x_in_maximal (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R^2) (hb8 : W.b₈∉maximalIdeal R^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : W.toAffine.Equation x y)
    (hd : 2*y+W.a₁*x+W.a₃≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let D := 2*y+W.a₁*x+W.a₃
  let s : K := algebraMap R K N/algebraMap R K D
  have hD : D∈maximalIdeal R := (maximalIdeal R).add_mem
    ((maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_left 2 hy)
      ((maximalIdeal R).mul_mem_left W.a₁ hx)) h3
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        map_add,map_sub,map_mul,map_pow,map_ofNat]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y+W.a₁*x+W.a₃)=0
      simp only [map_add,map_mul,map_ofNat]
      dsimp [Affine.negY,WeierstrassCurve.map] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K (W.a₂+2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂] at he
    simp only [map_add,map_mul,map_ofNat]
    linear_combination -he
  have heq : W.toAffine.Equation x y := by
    exact hP
  have hclear : z*D^2=N^2+W.a₁*N*D-(W.a₂+2*x)*D^2 := by
    apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_add,map_sub,map_ofNat]
    dsimp only [s] at hs
    field_simp [hdK] at hs
    simp only [map_add,map_mul,map_ofNat] at hs
    linear_combination -hs
  have hdup := duplication_numerator W x y heq
  change N^2+W.a₁*N*D-(W.a₂+2*x)*D^2 = _ at hdup
  have he8 : W.b₈=x^4-W.b₄*x^2-2*W.b₆*x-z*D^2 := by linear_combination hdup+hclear
  let I := maximalIdeal R
  have hb4 : W.b₄∈I := I.add_mem (I.mul_mem_left _ h4) (I.mul_mem_left _ h3)
  have hb6 : W.b₆∈I^2 := (I^2).add_mem (Ideal.pow_mem_pow h3 2) ((I^2).mul_mem_left _ h6)
  have hx4 : x^4∈I^3 := Ideal.pow_le_pow_right (by norm_num : 3≤4) (Ideal.pow_mem_pow hx 4)
  have hb4x : W.b₄*x^2∈I^3 := by
    have hh := Ideal.mul_mem_mul hb4 (Ideal.pow_mem_pow hx 2)
    simpa only [pow_succ,pow_one,mul_comm] using hh
  have hb6x : W.b₆*x∈I^3 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul hb6 hx
  have hzd : z*D^2∈I^3 := by
    have hh := Ideal.mul_mem_mul hz (Ideal.pow_mem_pow hD 2)
    simpa only [pow_succ,pow_one,mul_comm] using hh
  apply hb8
  rw [he8]
  exact (I^3).sub_mem ((I^3).sub_mem ((I^3).sub_mem hx4 hb4x)
    (by simpa only [mul_assoc] using (I^3).mul_mem_left 2 hb6x)) hzd

end NT0187NodalTwo

namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R^2) (hb8 : W.b₈∉maximalIdeal R^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w := by
    apply (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp
    exact hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr h3) ((residue_eq_zero_iff _).mpr h4)
    ((residue_eq_zero_iff _).mpr (by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h6)) _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y+W.a₁*x+W.a₃≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_add,map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_double_x_in_maximal W h3 h4 h6 hb8 x y hx hy
      ((Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
        (IsFractionRing.injective R K)).mp hP.1) hd ⟨z,hzm,hcoord.symm⟩

end NT0187NodalTwo
namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma double_above_origin_reduces_nonsingular (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R^2) (hb8 : W.b₈∉maximalIdeal R^3)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact NT0187NodalTwo.doubled_integral_point_nonsingular W h3 h4 h6 hb8
      x y hx hy hP z w hQ' he'

end NT0187NodalTwo
namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (A : ValuationSubring K)
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma all_doubles_mem_nonsingularReductionSubgroup (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal A) (h4 : W.a₄∈maximalIdeal A)
    (h6 : W.a₆∈maximalIdeal A^2) (hb8 : W.b₈∉maximalIdeal A^3)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 2
  have hnotformal : P∉formalKernel A W := fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y (IsFractionRing.injective A K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    ((residue_eq_zero_iff _).mpr h3) ((residue_eq_zero_iff _).mpr h4)
    ((residue_eq_zero_iff _).mpr (by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h6)) _ _ (heq.map (residue A)) hns
  exact NT0187NodalTwo.double_above_origin_reduces_nonsingular
    W h3 h4 h6 hb8 x y ((residue_eq_zero_iff _).mp hx) ((residue_eq_zero_iff _).mp hy) h

end NT0187NodalTwo

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma nodal_two_normalized_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 2)
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hd3 : W.Δ∉maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H 2 (by norm_num)
  · intro P
    change q.symm (2 • P)∈HJ
    rw [map_nsmul]
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hm (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : f x∈maximalIdeal A := by
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have h6' : f W.a₆∈maximalIdeal A^2 :=
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₆ 2).mpr h6
    have h8 := NT0187NodalTwo.b8_not_mem_cube W h3 h4 h6 hd3
    have h8' : (W.map f).b₈∉maximalIdeal A^3 := by
      rw [WeierstrassCurve.map_b₈,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ]
      exact h8
    exact NT0187NodalTwo.all_doubles_mem_nonsingularReductionSubgroup A
      (W.map f) (hm _ h3) (hm _ h4) h6' h8' (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hz (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      exact hz W.Δ hd
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma nodal_two_origin_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h6 : W.a₆∈maximalIdeal 𝒪[K]) (hb : IsUnit W.b₂)
    (hd2 : W.Δ∈maximalIdeal 𝒪[K] ^ 2) (hd3 : W.Δ∉maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨r,t,hr,ht,hv3,hv4,hv6,hvb⟩ := NT0187NodalTwo.improved_translation W hb h3 h4 h6
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  have hv6sq := NT0187NodalTwo.constant_mem_square_of_discriminant V hv3 hv4 hv6 hvb
    (hvd.symm ▸ hd2)
  have hvd2 : V.Δ∈maximalIdeal 𝒪[K] ^ 2 := hvd.symm ▸ hd2
  have hvdm : V.Δ∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) hvd2
  have hv4m : V.a₄∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) hv4
  obtain ⟨c,hc⟩ := nodal_two_normalized_fixed_torsion_linear O hO V
    (by rw [hv3]; exact Ideal.zero_mem _) hv4m hv6sq hvdm (hvd.symm ▸ hd3)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma nodal_two_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hc4 : IsUnit W.c₄)
    (hd2 : W.Δ∈maximalIdeal 𝒪[K] ^ 2) (hd3 : W.Δ∉maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  have hdm : W.Δ∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) hd2
  obtain ⟨r,t,h3,h4,h6,hb⟩ := NT0187NodalAlgebra.nodal_translation W hdm hc4
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  obtain ⟨c,hc⟩ := nodal_two_origin_fixed_torsion_linear O hO V h3 h4 h6 hb
    (hvd.symm ▸ hd2) (hvd.symm ▸ hd3)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_nodal_discriminant_mem_cube (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hc4 : IsUnit W.c₄) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.Δ∈maximalIdeal 𝒪[K] ^ 3 := by
  have hd2 := unbounded_torsion_discriminant_mem_square O hO W hd hu
  by_contra hd3
  obtain ⟨c,hc⟩ := nodal_two_fixed_torsion_linear O hO W hc4 hd2 hd3
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187NodalTwo
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma additive_wild_discriminant_mem_cube (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R) (hc4 : W.c₄∈maximalIdeal R)
    (hw : (2:R)∈maximalIdeal R ∨ (3:R)∈maximalIdeal R) :
    W.Δ∈maximalIdeal R^3 := by
  let I := maximalIdeal R
  have hb4 : W.b₄∈I := I.add_mem (I.mul_mem_left _ h4) (I.mul_mem_left _ h3)
  have hb6 : W.b₆∈I := I.add_mem
    (by simpa only [pow_two] using I.mul_mem_left _ h3) (I.mul_mem_left _ h6)
  have hb2 : W.b₂∈I := by
    apply (residue_eq_zero_iff _).mp
    have he := congrArg (residue R) (show W.b₂^2=W.c₄+24*W.b₄ by rw [WeierstrassCurve.c₄]; ring)
    have hz : (residue R W.b₂)^2=0 := by
      simpa only [map_add,map_mul,map_pow,map_ofNat,(residue_eq_zero_iff _).mpr hc4,
        (residue_eq_zero_iff _).mpr hb4,mul_zero,add_zero] using he
    exact eq_zero_of_pow_eq_zero hz
  have hb8 : W.b₈∈I := by
    rw [WeierstrassCurve.b₈]
    exact I.sub_mem (I.add_mem (I.sub_mem (I.add_mem
      (I.mul_mem_left _ h6) (I.mul_mem_left _ h6))
      (I.mul_mem_right _ (I.mul_mem_left _ h3)))
      (I.mul_mem_left _ (by simpa only [pow_two] using I.mul_mem_left _ h3)))
      (by simpa only [pow_two] using I.mul_mem_left _ h4)
  have ht1 : -W.b₂^2*W.b₈∈I^3 := by
    have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow hb2 2) hb8
    rw [←pow_succ] at hh
    simpa only [neg_mul] using (I^3).neg_mem hh
  have ht2 : 8*W.b₄^3∈I^3 := (I^3).mul_mem_left _ (Ideal.pow_mem_pow hb4 3)
  have ht3 : 27*W.b₆^2∈I^3 := by
    rcases hw with h2 | h3'
    · have hfour : (4:R)∈I := by convert I.mul_mem_left 2 h2 using 1 <;> norm_num
      have hb6sq : W.b₆∈I^2 := (I^2).add_mem (Ideal.pow_mem_pow h3 2)
        (by simpa only [pow_two] using Ideal.mul_mem_mul hfour h6)
      have hh := Ideal.mul_mem_mul hb6sq hb6sq
      rw [←pow_add] at hh
      apply (I^3).mul_mem_left
      apply Ideal.pow_le_pow_right (by norm_num : 3≤4)
      simpa only [pow_two] using hh
    · have h27 : (27:R)∈I^3 := by convert Ideal.pow_mem_pow h3' 3 using 1 <;> norm_num
      exact (I^3).mul_mem_right _ h27
  have ht4 : 9*W.b₂*W.b₄*W.b₆∈I^3 := by
    have hh : W.b₂*W.b₄∈I^2 := by simpa only [pow_two] using Ideal.mul_mem_mul hb2 hb4
    have hh' : W.b₂*W.b₄*W.b₆∈I^3 := by simpa only [pow_succ] using Ideal.mul_mem_mul hh hb6
    simpa only [mul_assoc] using (I^3).mul_mem_left 9 hh'
  exact (I^3).add_mem ((I^3).sub_mem ((I^3).sub_mem ht1 ht2) ht3) ht4
end NT0187NodalTwo

namespace NT0187TameMinimal
open WeierstrassCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum WithZero
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
lemma minimal_of_discriminant_depth (W : WeierstrassCurve R)
    (h : W.Δ∉maximalIdeal R^12) : IsMinimal R (W.map (algebraMap R K)) := by
  have hi : IsIntegral R (W.map (algebraMap R K)) := ⟨W,rfl⟩
  letI := hi
  refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
  intro C hC hle
  letI := hC
  have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u:K) := by
    by_contra hn
    obtain ⟨u,hu,heu⟩ := lift_of_valuation_lt_one (C.u:K) (lt_of_not_ge hn)
    let V := integralModel R (C • W.map (algebraMap R K))
    have he : W.Δ=u^12*V.Δ := by
      apply IsFractionRing.injective R K
      have hh := integralModel_Δ_eq R (C • W.map (algebraMap R K))
      change algebraMap R K V.Δ=_ at hh
      rw [variableChange_Δ,map_Δ] at hh
      rw [map_mul,map_pow,heu,hh]
      simp
    apply h
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu 12)
  have hv : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (C • W.map (algebraMap R K)).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.map (algebraMap R K)).Δ := by
    rw [variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀]
    apply mul_le_of_le_one_left zero_le'
    apply pow_le_one₀ zero_le'
    exact inv_le_one_of_one_le₀ hu
  change (↑(valuation_Δ_aux R (C • W.map (algebraMap R K))) : ℤᵐ⁰) ≤
    ↑(valuation_Δ_aux R (1 • W.map (algebraMap R K)))
  simpa only [one_smul,valuation_Δ_aux_eq_of_isIntegral] using hv
end NT0187TameMinimal

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma order_two_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd2 : W.Δ∈maximalIdeal 𝒪[K] ^ 2) (hd3 : W.Δ∉maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases hc4 : IsUnit W.c₄
  · exact nodal_two_fixed_torsion_linear O hO W hc4 hd2 hd3
  have hc4m : W.c₄∈maximalIdeal 𝒪[K] := by
    simpa only [mem_maximalIdeal,mem_nonunits_iff] using hc4
  have hdm : W.Δ∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) hd2
  have hnw : ¬((2:𝒪[K])∈maximalIdeal 𝒪[K] ∨ (3:𝒪[K])∈maximalIdeal 𝒪[K]) := by
    intro hw
    obtain ⟨r,t,h3,h4,h6⟩ := NT0187Singular.exists_translation_with_singular_coefficients
      (residue 𝒪[K]) residue_surjective W ((residue_eq_zero_iff _).mpr hdm)
    let V := VariableChange.mk 1 r 0 t • W
    have hvd : V.Δ=W.Δ := by
      simp only [V,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
    have hvc : V.c₄=W.c₄ := by
      simp only [V,variableChange_c₄,inv_one,Units.val_one,one_pow,one_mul]
    have hh := NT0187NodalTwo.additive_wild_discriminant_mem_cube V
      ((residue_eq_zero_iff _).mp h3) ((residue_eq_zero_iff _).mp h4)
      ((residue_eq_zero_iff _).mp h6) (hvc.symm ▸ hc4m) hw
    exact hd3 (hvd ▸ hh)
  have h2 : IsUnit (2:𝒪[K]) := by
    by_contra hh
    apply hnw
    left
    simpa only [mem_maximalIdeal,mem_nonunits_iff] using hh
  have h3 : IsUnit (3:𝒪[K]) := by
    by_contra hh
    apply hnw
    right
    simpa only [mem_maximalIdeal,mem_nonunits_iff] using hh
  letI : IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K)) :=
    NT0187TameMinimal.minimal_of_discriminant_depth W
      (fun hh => hd3 (Ideal.pow_le_pow_right (by norm_num : 3≤12) hh))
  exact tame_additive_fixed_torsion_linear O hO W h2 h3 hdm hc4m

include hO in
lemma unbounded_torsion_discriminant_mem_cube (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.Δ∈maximalIdeal 𝒪[K] ^ 3 := by
  have hd2 := unbounded_torsion_discriminant_mem_square O hO W hd hu
  by_contra hd3
  obtain ⟨c,hc⟩ := order_two_fixed_torsion_linear O hO W hd2 hd3
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187NodalThree
open IsLocalRing IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma mem_pow_iff_addVal (x : R) (n : ℕ) :
    x∈IsLocalRing.maximalIdeal R^n ↔ (n:ℕ∞)≤addVal R x := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    ←addVal_le_iff_dvd,hπ.addVal_pow]
lemma exact_factor {π : R} (hπ : Irreducible π) (x : R) (n : ℕ)
    (hx : x∈IsLocalRing.maximalIdeal R^n) (hx' : x∉IsLocalRing.maximalIdeal R^(n+1)) :
    ∃ u : Rˣ, x=(u:R)*π^n := by
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨a,ha⟩ := hx
  have hau : IsUnit a := notMem_maximalIdeal.mp (by
    intro ham
    apply hx'
    rw [ha,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit n) ham)
  obtain ⟨u,hu⟩ := hau
  refine ⟨u,?_⟩
  rw [ha,←hu,mul_comm]
lemma mul_not_mem_next (x y : R) (r s : ℕ)
    (hx : x∈IsLocalRing.maximalIdeal R^r) (hx' : x∉IsLocalRing.maximalIdeal R^(r+1))
    (hy : y∈IsLocalRing.maximalIdeal R^s) (hy' : y∉IsLocalRing.maximalIdeal R^(s+1)) :
    x*y∉IsLocalRing.maximalIdeal R^(r+s+1) := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  obtain ⟨u,hu⟩ := exact_factor hπ x r hx hx'
  obtain ⟨v,hv⟩ := exact_factor hπ y s hy hy'
  have he : x*y=((u*v:Rˣ):R)*π^(r+s) := by
    rw [hu,hv,Units.val_mul,pow_add]
    ring
  intro hm
  have hh := (mem_pow_iff_addVal _ _).mp hm
  rw [he,addVal_def' (u*v) hπ] at hh
  have hn : r+s+1≤r+s := by exact_mod_cast hh
  omega
lemma square_mem_cube (y : R) (hy : y∈IsLocalRing.maximalIdeal R)
    (hh : y^2∈IsLocalRing.maximalIdeal R^3) : y∈IsLocalRing.maximalIdeal R^2 := by
  by_contra hn
  exact mul_not_mem_next y y 1 1 (by simpa using hy) hn (by simpa using hy) hn
    (by simpa only [pow_two] using hh)
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma constant_mem_power_iff_discriminant (W : WeierstrassCurve R)
    (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R) (hb : IsUnit W.b₂)
    (n : ℕ) (hn : n≤4) : W.a₆∈maximalIdeal R^n ↔ W.Δ∈maximalIdeal R^n := by
  let I := maximalIdeal R
  let c := -W.b₂^3-432*W.a₆+72*W.b₂*W.a₄
  have h4m : W.a₄∈I := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h4
  have hc : IsUnit c := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [c,map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat,
      (residue_eq_zero_iff _).mpr h6,(residue_eq_zero_iff _).mpr h4m,
      mul_zero,sub_zero,add_zero,neg_ne_zero,pow_ne_zero_iff (by norm_num : (3:ℕ)≠0)]
      using (residue_ne_zero_iff_isUnit _).mpr hb
  have he : W.Δ = c*W.a₆+W.a₄^2*(W.b₂^2-64*W.a₄) := by
    simp only [c,WeierstrassCurve.Δ,WeierstrassCurve.b₈,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₂,h3]
    ring
  have hh : W.a₄^2∈I^4 := by
    have hh := Ideal.mul_mem_mul h4 h4
    rw [←pow_add] at hh
    simpa only [pow_two] using hh
  have ht : W.a₄^2*(W.b₂^2-64*W.a₄)∈I^n :=
    (I^n).mul_mem_right _ (Ideal.pow_le_pow_right hn hh)
  constructor
  · intro ha
    rw [he]
    exact (I^n).add_mem ((I^n).mul_mem_left _ ha) ht
  · intro hd
    apply (Ideal.unit_mul_mem_iff_mem (I^n) hc).mp
    have he' : c*W.a₆=W.Δ-W.a₄^2*(W.b₂^2-64*W.a₄) := by linear_combination -he
    rw [he']
    exact (I^n).sub_mem hd ht
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma mul_mem_power {x y : R} {r s : ℕ}
    (hx : x∈maximalIdeal R^r) (hy : y∈maximalIdeal R^s) :
    x*y∈maximalIdeal R^(r+s) := by rw [pow_add]; exact Ideal.mul_mem_mul hx hy
lemma x_not_mem_square (W : WeierstrassCurve R)
    (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R^3) (h6' : W.a₆∉maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : x∉maximalIdeal R^2 := by
  intro hx2
  let I := maximalIdeal R
  have heq : y^2+W.a₁*x*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆ := by
    simpa only [Affine.equation_iff,h3,zero_mul,add_zero] using he
  have hx3 : x^3∈I^3 := Ideal.pow_mem_pow hx 3
  have hx4 : x^2∈I^4 := by
    have hh := mul_mem_power hx2 hx2
    simpa only [pow_two] using hh
  have h4x : W.a₄*x∈I^4 := mul_mem_power h4 hx2
  have h4xc : W.a₄*x∈I^3 := Ideal.pow_le_pow_right (by norm_num : 3≤4) h4x
  have hxy3 : W.a₁*x*y∈I^3 := by
    simpa only [mul_assoc] using (I^3).mul_mem_left W.a₁ (mul_mem_power hx2 (show y∈I^1 by simpa using hy))
  have hycube : y^2∈I^3 := by
    have hh : y^2=x^3+W.a₂*x^2+W.a₄*x+W.a₆-W.a₁*x*y := by linear_combination heq
    rw [hh]
    exact (I^3).sub_mem ((I^3).add_mem ((I^3).add_mem ((I^3).add_mem hx3
      ((I^3).mul_mem_left _ (Ideal.pow_le_pow_right (by norm_num : 3≤4) hx4))) h4xc) h6) hxy3
  have hy2 := square_mem_cube y hy hycube
  have hy4 : y^2∈I^4 := by simpa only [pow_two] using mul_mem_power hy2 hy2
  have hxy4 : W.a₁*x*y∈I^4 := by
    simpa only [mul_assoc] using (I^4).mul_mem_left W.a₁ (mul_mem_power hx2 hy2)
  have hx6 : x^3∈I^6 := by
    have hh := mul_mem_power hx4 hx2
    simpa only [←pow_succ] using hh
  apply h6'
  have hh : W.a₆=y^2+W.a₁*x*y-x^3-W.a₂*x^2-W.a₄*x := by linear_combination -heq
  rw [hh]
  exact (I^4).sub_mem ((I^4).sub_mem ((I^4).sub_mem ((I^4).add_mem hy4 hxy4)
    (Ideal.pow_le_pow_right (by norm_num : 4≤6) hx6)) ((I^4).mul_mem_left _ hx4)) h4x
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve IsLocalRing Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma triplication_depths (W : WeierstrassCurve R) (hb : IsUnit W.b₂)
    (h4 : W.b₄∈maximalIdeal R^2) (h6 : W.b₆∈maximalIdeal R^3)
    (h8 : W.b₈∈maximalIdeal R^3) (h8' : W.b₈∉maximalIdeal R^4)
    (x : R) (hx : x∈maximalIdeal R) (hx' : x∉maximalIdeal R^2) :
    W.Ψ₃.eval x∈maximalIdeal R^3 ∧
      (W.Φ 3).eval x∉maximalIdeal R^7 ∧ W.Ψ₂Sq.eval x≠0 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨u,hu⟩ := exact_factor hπ x 1 (by simpa using hx) hx'
  obtain ⟨v,hv⟩ := exact_factor hπ W.b₈ 3 h8 h8'
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4 h6
  obtain ⟨A,hA⟩ := h4
  obtain ⟨B,hB⟩ := h6
  let U : R := ↑u
  let V : R := ↑v
  have hxu : x=π*U := by simpa only [pow_one,mul_comm] using hu
  have h8v : W.b₈=π^3*V := by simpa only [mul_comm] using hv
  let L := W.b₂*U^2+π*(4*U^3+2*A*U+B)
  let T := 3*π*U^4+W.b₂*U^3+3*π*A*U^2+3*π*B*U+V
  let M := W.b₂*V*U+π*(W.b₂*U^5+10*V*U^2+A*V)+
    π^2*(2*U^6+5*A*U^4+10*B*U^3-A*B*U-B^2)
  let N := π*U*T^2-L*M
  have hp0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hL : IsUnit L := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hh := ((hb.map (residue R)).mul ((u.isUnit.map (residue R)).pow 2)).ne_zero
    simpa only [L,U,map_add,map_mul,map_pow,map_ofNat,hp0,zero_mul,add_zero] using hh
  have hM : IsUnit M := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hh := (((hb.map (residue R)).mul (v.isUnit.map (residue R))).mul (u.isUnit.map (residue R))).ne_zero
    simpa [M,U,V,hp0] using hh
  have hN : IsUnit N := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hh := mul_ne_zero (hL.map (residue R)).ne_zero (hM.map (residue R)).ne_zero
    simpa only [N,map_sub,map_mul,map_pow,hp0,zero_mul,zero_sub,neg_ne_zero] using hh
  have heL : W.Ψ₂Sq.eval x=π^2*L := by
    simp only [WeierstrassCurve.Ψ₂Sq,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      hxu,hA,hB,L]
    ring
  have heT : W.Ψ₃.eval x=π^3*T := by
    simp only [WeierstrassCurve.Ψ₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,
      hxu,hA,hB,h8v,T]
    ring
  have heM : W.preΨ₄.eval x=π^4*M := by
    simp only [WeierstrassCurve.preΨ₄,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,
      eval_ofNat,hxu,hA,hB,h8v,M]
    ring
  have heN : (W.Φ 3).eval x=π^6*N := by
    rw [WeierstrassCurve.Φ_three,eval_sub,eval_mul,eval_mul,eval_X,eval_pow,heL,heT,heM,hxu]
    dsimp only [N]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [heT]
    exact (maximalIdeal R^3).mul_mem_right _ (Ideal.pow_mem_pow hπ.not_isUnit 3)
  · intro hm
    have hh := (mem_pow_iff_addVal _ 7).mp hm
    obtain ⟨w,hw⟩ := hN
    rw [heN,←hw,mul_comm,IsDiscreteValuationRing.addVal_def' w hπ] at hh
    have hn : (7:ℕ)≤6 := by exact_mod_cast hh
    omega
  · rw [heL]
    exact mul_ne_zero (pow_ne_zero _ hπ.ne_zero) hL.ne_zero
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial NT0187Division
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma no_singular_triple_x (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R^3) (hd : W.Δ∉maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y))
    (z w : R) (hz : z∈maximalIdeal R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K z) (algebraMap R K w))
    (he : 3 • Point.some _ _ hP=Point.some _ _ hQ) : False := by
  let I := maximalIdeal R
  have h6m : W.a₆∈I := by simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) h6
  have h6' : W.a₆∉I^4 := by
    intro hh
    exact hd ((constant_mem_power_iff_discriminant W h3 h4 h6m hb 4 le_rfl).mp hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y (IsFractionRing.injective R K)).mp hP.1
  have hx' := x_not_mem_square W h3 h4 h6 h6' x y hx hy heq
  have hb4 : W.b₄∈I^2 := by simpa only [WeierstrassCurve.b₄,h3,mul_zero,add_zero] using (I^2).mul_mem_left 2 h4
  have hb6 : W.b₆∈I^3 := by
    simpa [WeierstrassCurve.b₆,h3] using (I^3).mul_mem_left 4 h6
  have h44 : W.a₄^2∈I^4 := by simpa only [pow_two] using mul_mem_power h4 h4
  have hb8eq : W.b₈=W.b₂*W.a₆-W.a₄^2 := by
    simp only [WeierstrassCurve.b₈,WeierstrassCurve.b₂,h3]
    ring
  have hb8 : W.b₈∈I^3 := by
    rw [hb8eq]
    exact (I^3).sub_mem ((I^3).mul_mem_left _ h6) (Ideal.pow_le_pow_right (by norm_num : 3≤4) h44)
  have hb8' : W.b₈∉I^4 := by
    intro hh
    apply h6'
    apply (Ideal.unit_mul_mem_iff_mem (I^4) hb).mp
    have he8 : W.b₂*W.a₆=W.b₈+W.a₄^2 := by linear_combination -hb8eq
    rw [he8]
    exact (I^4).add_mem hh h44
  obtain ⟨hψ,hφ,hψ2⟩ := triplication_depths W hb hb4 hb6 hb8 hb8' x hx hx'
  let E := W.map (algebraMap R K)
  have hψ2map : E.Ψ₂Sq.eval (algebraMap R K x)≠0 := by
    dsimp only [E]
    rw [WeierstrassCurve.map_Ψ₂Sq,eval_map_apply]
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hψ2
  have hv2 : Ward.v E 2 (algebraMap R K x) (algebraMap R K y)≠0 := by
    intro hh
    apply hψ2map
    have hq := Ward.psiSq_eval_eq_v_sq E hP.1 2
    simpa [WeierstrassCurve.ΨSq_two,hh] using hq
  have hv : Ward.v E 3 (algebraMap R K x) (algebraMap R K y)≠0 := by
    intro hh
    have ht := Ward.nsmul_eq_zero_of_first_v_zero E hP (r:=3) (by norm_num) hh (by
      intro k hk hkr
      have hk' : k=1 ∨ k=2 := by omega
      rcases hk' with rfl | rfl
      · simp [Ward.v]
      · exact hv2)
    rw [he] at ht
    exact Point.some_ne_zero hQ ht
  have hxrep := Ward.xRep_nsmul_of_v_ne_zero E hP (by norm_num : 0<(3:ℕ)) hv
  rw [he,Point.xRep_some] at hxrep
  have hward : Ward.wardX E 3 (algebraMap R K x) (algebraMap R K y)=algebraMap R K z :=
    (Matrix.vecCons_inj.mp hxrep).1.symm
  have hdiv := Ward.wardX_eq_divisionX E hP.1 3 hv
  have hden : (E.ΨSq 3).eval (algebraMap R K x)≠0 := by
    rw [Ward.psiSq_eval_eq_v_sq E hP.1]
    exact pow_ne_zero 2 hv
  have hp := (div_eq_iff hden).mp (hdiv.symm.trans hward)
  have hpR : (W.Φ 3).eval x=z*(W.Ψ₃.eval x)^2 := by
    apply IsFractionRing.injective R K
    simpa only [E,WeierstrassCurve.map_Φ,WeierstrassCurve.map_ΨSq,WeierstrassCurve.map_Ψ₃,
      eval_map_apply,WeierstrassCurve.ΨSq_three,eval_pow,map_mul,map_pow] using hp
  apply hφ
  rw [hpR]
  have hψ2 : (W.Ψ₃.eval x)^2∈I^6 := by simpa only [pow_two] using mul_mem_power hψ hψ
  exact mul_mem_power (show z∈I^1 by simpa using hz) hψ2
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma triple_above_origin_reduces_nonsingular (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R^3) (hd : W.Δ∉maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (3 • Point.some _ _ hP) := by
  cases he : 3 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 3 • Point.some _ _ hP=Point.some _ _ hQ' := by simpa only [hz,hw] using he
    by_contra hn
    have heq : W.toAffine.Equation z w :=
      (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w (IsFractionRing.injective R K)).mp hQ'.1
    have h4m : W.a₄∈maximalIdeal R := by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h4
    have h6m : W.a₆∈maximalIdeal R := by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) h6
    obtain ⟨hzm,_⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
      (by simp only [map_a₃,h3,map_zero]) ((residue_eq_zero_iff _).mpr h4m)
      ((residue_eq_zero_iff _).mpr h6m) _ _ (heq.map (residue R)) hn
    exact no_singular_triple_x W hb h3 h4 h6 hd x y hx hy hP z w
      ((residue_eq_zero_iff _).mp hzm) hQ' he'
end NT0187NodalThree

namespace NT0187NodalThree
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma all_triples_mem_nonsingularReductionSubgroup (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal A^2)
    (h6 : W.a₆∈maximalIdeal A^3) (hd : W.Δ∉maximalIdeal A^4)
    (P : (W.map (algebraMap A K)).toAffine.Point) :
    3 • P∈nonsingularReductionSubgroup A W := by
  by_cases hP : P∈nonsingularReductionSubgroup A W
  · exact (nonsingularReductionSubgroup A W).nsmul_mem hP 3
  have hnotformal : P∉formalKernel A W := fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hnotformal
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y (IsFractionRing.injective A K)).mp h.1
  have h4m : W.a₄∈maximalIdeal A := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h4
  have h6m : W.a₆∈maximalIdeal A := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) h6
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [map_a₃,h3,map_zero]) ((residue_eq_zero_iff _).mpr h4m)
    ((residue_eq_zero_iff _).mpr h6m) _ _ (heq.map (residue A)) hns
  exact triple_above_origin_reduces_nonsingular W hb h3 h4 h6 hd x y
    ((residue_eq_zero_iff _).mp hx) ((residue_eq_zero_iff _).mp hy) h
end NT0187NodalThree

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma nodal_three_normalized_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 2)
    (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 3)
    (hd : W.Δ∈maximalIdeal 𝒪[K] ^ 3) (hd4 : W.Δ∉maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H 3 (by norm_num)
  · intro P
    change q.symm (3 • P)∈HJ
    rw [map_nsmul]
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have h4' : f W.a₄∈maximalIdeal A^2 :=
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₄ 2).mpr h4
    have h6' : f W.a₆∈maximalIdeal A^3 :=
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₆ 3).mpr h6
    have hd4' : (W.map f).Δ∉maximalIdeal A^4 := by
      rw [WeierstrassCurve.map_Δ,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ]
      exact hd4
    exact NT0187NodalThree.all_triples_mem_nonsingularReductionSubgroup A
      (W.map f) (by simpa only [WeierstrassCurve.map_b₂] using hb.map f)
      (by simp only [WeierstrassCurve.map_a₃,h3,map_zero]) h4' h6' hd4' (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hz (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      apply hz W.Δ
      simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) hd
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma nodal_three_origin_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h6 : W.a₆∈maximalIdeal 𝒪[K]) (hb : IsUnit W.b₂)
    (hd3 : W.Δ∈maximalIdeal 𝒪[K] ^ 3) (hd4 : W.Δ∉maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨r,t,hr,ht,hv3,hv4,hv6,hvb⟩ := NT0187NodalTwo.improved_translation W hb h3 h4 h6
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  have hvd3 : V.Δ∈maximalIdeal 𝒪[K] ^ 3 := hvd.symm ▸ hd3
  have hv6c := (NT0187NodalThree.constant_mem_power_iff_discriminant V hv3 hv4 hv6 hvb 3
    (by norm_num)).mpr hvd3
  obtain ⟨c,hc⟩ := nodal_three_normalized_fixed_torsion_linear O hO V
    hvb hv3 hv4 hv6c hvd3 (hvd.symm ▸ hd4)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma nodal_three_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hc4 : IsUnit W.c₄)
    (hd3 : W.Δ∈maximalIdeal 𝒪[K] ^ 3) (hd4 : W.Δ∉maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  have hdm : W.Δ∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) hd3
  obtain ⟨r,t,h3,h4,h6,hb⟩ := NT0187NodalAlgebra.nodal_translation W hdm hc4
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  obtain ⟨c,hc⟩ := nodal_three_origin_fixed_torsion_linear O hO V h3 h4 h6 hb
    (hvd.symm ▸ hd3) (hvd.symm ▸ hd4)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_nodal_discriminant_mem_fourth (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hc4 : IsUnit W.c₄) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.Δ∈maximalIdeal 𝒪[K] ^ 4 := by
  have hd3 := unbounded_torsion_discriminant_mem_cube O hO W hd hu
  by_contra hd4
  obtain ⟨c,hc⟩ := nodal_three_fixed_torsion_linear O hO W hc4 hd3 hd4
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187WildThree
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma b2_mem_of_additive_origin (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (hc : W.c₄∈maximalIdeal R) : W.b₂∈maximalIdeal R := by
  let I := maximalIdeal R
  have hb4 : W.b₄∈I := I.add_mem (I.mul_mem_left _ h4) (I.mul_mem_left _ h3)
  apply (residue_eq_zero_iff _).mp
  have he := congrArg (residue R) (show W.b₂^2=W.c₄+24*W.b₄ by rw [WeierstrassCurve.c₄]; ring)
  have hz : (residue R W.b₂)^2=0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,(residue_eq_zero_iff _).mpr hc,
      (residue_eq_zero_iff _).mpr hb4,mul_zero,add_zero] using he
  exact eq_zero_of_pow_eq_zero hz

lemma additive_two_discriminant_mem_fourth (W : WeierstrassCurve R)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R) (hc : W.c₄∈maximalIdeal R)
    (h2 : (2:R)∈maximalIdeal R) : W.Δ∈maximalIdeal R^4 := by
  let I := maximalIdeal R
  have hb2 := b2_mem_of_additive_origin W h3 h4 hc
  have h1 : W.a₁∈I := by
    apply (residue_eq_zero_iff _).mp
    have he := congrArg (residue R) (show W.a₁^2=W.b₂-4*W.a₂ by rw [WeierstrassCurve.b₂]; ring)
    have hfour : residue R (4:R)=0 := by
      apply (residue_eq_zero_iff _).mpr
      convert I.mul_mem_left 2 h2 using 1 <;> norm_num
    have hz : (residue R W.a₁)^2=0 := by
      simpa only [map_sub,map_mul,map_pow,(residue_eq_zero_iff _).mpr hb2,
        hfour,zero_mul,sub_zero] using he
    exact eq_zero_of_pow_eq_zero hz
  have hfour : (4:R)∈I^2 := by convert Ideal.pow_mem_pow h2 2 using 1 <;> norm_num
  have hb22 : W.b₂∈I^2 := by
    rw [WeierstrassCurve.b₂]
    exact (I^2).add_mem (Ideal.pow_mem_pow h1 2) ((I^2).mul_mem_right _ hfour)
  have hb42 : W.b₄∈I^2 := by
    rw [WeierstrassCurve.b₄]
    exact (I^2).add_mem (by simpa only [pow_two] using Ideal.mul_mem_mul h2 h4)
      (by simpa only [pow_two] using Ideal.mul_mem_mul h1 h3)
  have hb62 : W.b₆∈I^2 := by
    rw [WeierstrassCurve.b₆]
    exact (I^2).add_mem (Ideal.pow_mem_pow h3 2) ((I^2).mul_mem_right _ hfour)
  have ht1 : -W.b₂^2*W.b₈∈I^4 := by
    have hh : W.b₂^2∈I^4 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hb22 2
    exact (I^4).mul_mem_right _ ((I^4).neg_mem hh)
  have ht2 : 8*W.b₄^3∈I^4 := by
    have hh : W.b₄^3∈I^6 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hb42 3
    exact (I^4).mul_mem_left _ (Ideal.pow_le_pow_right (by norm_num : 4≤6) hh)
  have ht3 : 27*W.b₆^2∈I^4 := by
    have hh : W.b₆^2∈I^4 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hb62 2
    exact (I^4).mul_mem_left _ hh
  have ht4 : 9*W.b₂*W.b₄*W.b₆∈I^4 := by
    have hh : W.b₂*W.b₄∈I^4 := by simpa only [←pow_add] using Ideal.mul_mem_mul hb22 hb42
    simpa only [mul_assoc] using (I^4).mul_mem_left 9 ((I^4).mul_mem_right W.b₆ hh)
  exact (I^4).add_mem ((I^4).sub_mem ((I^4).sub_mem ht1 ht2) ht3) ht4

lemma char_three_deep_a4_discriminant (W : WeierstrassCurve R)
    [W.IsCharNeTwoNF] (h2 : W.a₂∈maximalIdeal R)
    (h4 : W.a₄∈maximalIdeal R^2) (h6 : W.a₆∈maximalIdeal R)
    (hp : (3:R)∈maximalIdeal R) : W.Δ∈maximalIdeal R^4 := by
  let I := maximalIdeal R
  have hb2 : W.b₂∈I := by rw [W.b₂_of_isCharNeTwoNF]; exact I.mul_mem_left _ h2
  have hb4 : W.b₄∈I^2 := by rw [W.b₄_of_isCharNeTwoNF]; exact (I^2).mul_mem_left _ h4
  have hb6 : W.b₆∈I := by rw [W.b₆_of_isCharNeTwoNF]; exact I.mul_mem_left _ h6
  have hb8 : W.b₈∈I^2 := by
    rw [W.b₈_of_isCharNeTwoNF]
    apply (I^2).sub_mem
    · have hh : W.a₂*W.a₆∈I^2 := by simpa only [pow_two] using Ideal.mul_mem_mul h2 h6
      simpa only [mul_assoc] using (I^2).mul_mem_left 4 hh
    · simpa only [pow_two] using (I^2).mul_mem_right W.a₄ h4
  have ht1 : -W.b₂^2*W.b₈∈I^4 := by
    have hh : W.b₂^2*W.b₈∈I^4 := by
      simpa only [←pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb2 2) hb8
    simpa only [neg_mul] using (I^4).neg_mem hh
  have ht2 : 8*W.b₄^3∈I^4 := by
    have hh : W.b₄^3∈I^6 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hb4 3
    exact (I^4).mul_mem_left _ (Ideal.pow_le_pow_right (by norm_num : 4≤6) hh)
  have ht3 : 27*W.b₆^2∈I^4 := by
    have h27 : (27:R)∈I^3 := by convert Ideal.pow_mem_pow hp 3 using 1 <;> norm_num
    have hh : (27:R)*W.b₆^2∈I^5 := by
      simpa only [←pow_add] using Ideal.mul_mem_mul h27 (Ideal.pow_mem_pow hb6 2)
    exact Ideal.pow_le_pow_right (by norm_num : 4≤5) hh
  have ht4 : 9*W.b₂*W.b₄*W.b₆∈I^4 := by
    have hh : W.b₂*W.b₄∈I^3 := by simpa only [pow_succ',pow_two] using Ideal.mul_mem_mul hb2 hb4
    have hh' : W.b₂*W.b₄*W.b₆∈I^4 := by simpa only [←pow_succ] using Ideal.mul_mem_mul hh hb6
    simpa only [mul_assoc] using (I^4).mul_mem_left 9 hh'
  exact (I^4).add_mem ((I^4).sub_mem ((I^4).sub_mem ht1 ht2) ht3) ht4
end NT0187WildThree

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma order_one_a4_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (h2 : W.a₂∈maximalIdeal 𝒪[K])
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h4sq : W.a₄∉maximalIdeal 𝒪[K] ^ 2) (h6 : W.a₆∈maximalIdeal 𝒪[K])
    (hd : W.Δ∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H 2 (by norm_num)
  · intro P
    change q.symm (2 • P)∈HJ
    rw [map_nsmul]
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hd1 (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : f x∈maximalIdeal A := by
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have h4sq' : (W.map f).a₄∉maximalIdeal A^2 := by
      rw [WeierstrassCurve.map_a₄,NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ]
      exact h4sq
    exact NT0187NOSPort.all_doubles_mem_nonsingularReductionSubgroup A
      (W.map f) (hd1 _ h1) (hd1 _ h2) (hd1 _ h3) (hd1 _ h4) h4sq' (hd1 _ h6) (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hz (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      apply hz W.Δ
      exact hd
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma three_additive_origin_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal 𝒪[K]) (h4 : W.a₄∈maximalIdeal 𝒪[K])
    (h6 : W.a₆∈maximalIdeal 𝒪[K]) (hc4 : W.c₄∈maximalIdeal 𝒪[K])
    (h2 : IsUnit (2:𝒪[K])) (hp : (3:𝒪[K])∈maximalIdeal 𝒪[K])
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hd4 : W.Δ∉maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  letI : Invertible (2:𝒪[K]) := h2.invertible
  let C := W.toCharNeTwoNF
  let V := C • W
  letI : V.IsCharNeTwoNF := W.toCharNeTwoNF_spec
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,toCharNeTwoNF,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have hvb2 : V.b₂=W.b₂ := by
    simp [V,C,toCharNeTwoNF,variableChange_b₂]
  have hvb4 : V.b₄=W.b₄ := by
    simp [V,C,toCharNeTwoNF,variableChange_b₄]
  have hvb6 : V.b₆=W.b₆ := by
    simp [V,C,toCharNeTwoNF,variableChange_b₆]
  have hf : IsUnit (4:𝒪[K]) := by convert h2.pow 2 using 1 <;> norm_num
  have hv2 : V.a₂∈maximalIdeal 𝒪[K] := by
    rw [←Ideal.unit_mul_mem_iff_mem _ hf,←V.b₂_of_isCharNeTwoNF,hvb2]
    exact NT0187WildThree.b2_mem_of_additive_origin W h3 h4 hc4
  have hv4 : V.a₄∈maximalIdeal 𝒪[K] := by
    rw [←Ideal.unit_mul_mem_iff_mem _ h2,←V.b₄_of_isCharNeTwoNF,hvb4,WeierstrassCurve.b₄]
    exact (maximalIdeal 𝒪[K]).add_mem ((maximalIdeal 𝒪[K]).mul_mem_left _ h4)
      ((maximalIdeal 𝒪[K]).mul_mem_left _ h3)
  have hv6 : V.a₆∈maximalIdeal 𝒪[K] := by
    rw [←Ideal.unit_mul_mem_iff_mem _ hf,←V.b₆_of_isCharNeTwoNF,hvb6,WeierstrassCurve.b₆]
    exact (maximalIdeal 𝒪[K]).add_mem
      (by simpa only [pow_two] using (maximalIdeal 𝒪[K]).mul_mem_left _ h3)
      ((maximalIdeal 𝒪[K]).mul_mem_left _ h6)
  have hv4sq : V.a₄∉maximalIdeal 𝒪[K] ^ 2 := by
    intro hh
    apply hd4
    rw [←hvd]
    exact NT0187WildThree.char_three_deep_a4_discriminant V hv2 hh hv6 hp
  obtain ⟨c,hc⟩ := order_one_a4_fixed_torsion_linear O hO V
    (by simp) hv2 (by simp) hv4 hv4sq hv6 (hvd.symm ▸ hd)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma order_three_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd3 : W.Δ∈maximalIdeal 𝒪[K] ^ 3) (hd4 : W.Δ∉maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases hc4 : IsUnit W.c₄
  · exact nodal_three_fixed_torsion_linear O hO W hc4 hd3 hd4
  have hc4m : W.c₄∈maximalIdeal 𝒪[K] := by
    simpa only [mem_maximalIdeal,mem_nonunits_iff] using hc4
  have hd : W.Δ∈maximalIdeal 𝒪[K] := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤3) hd3
  obtain ⟨r,t,h3,h4,h6⟩ := NT0187Singular.exists_translation_with_singular_coefficients
    (residue 𝒪[K]) residue_surjective W ((residue_eq_zero_iff _).mpr hd)
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  have hvd : V.Δ=W.Δ := by
    simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
  have hvc : V.c₄=W.c₄ := by
    simp only [V,C,variableChange_c₄,inv_one,Units.val_one,one_pow,one_mul]
  have hv3 : V.a₃∈maximalIdeal 𝒪[K] := (residue_eq_zero_iff _).mp h3
  have hv4 : V.a₄∈maximalIdeal 𝒪[K] := (residue_eq_zero_iff _).mp h4
  have hv6 : V.a₆∈maximalIdeal 𝒪[K] := (residue_eq_zero_iff _).mp h6
  have h2 : IsUnit (2:𝒪[K]) := by
    by_contra hn
    have h2m : (2:𝒪[K])∈maximalIdeal 𝒪[K] := by
      simpa only [mem_maximalIdeal,mem_nonunits_iff] using hn
    apply hd4
    rw [←hvd]
    exact NT0187WildThree.additive_two_discriminant_mem_fourth V hv3 hv4 hv6
      (hvc.symm ▸ hc4m) h2m
  by_cases hp : IsUnit (3:𝒪[K])
  · letI : IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K)) :=
      NT0187TameMinimal.minimal_of_discriminant_depth W
        (fun hh => hd4 (Ideal.pow_le_pow_right (by norm_num : 4≤12) hh))
    exact tame_additive_fixed_torsion_linear O hO W h2 hp hd hc4m
  have hpm : (3:𝒪[K])∈maximalIdeal 𝒪[K] := by
    simpa only [mem_maximalIdeal,mem_nonunits_iff] using hp
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  obtain ⟨c,hc⟩ := three_additive_origin_fixed_torsion_linear O hO V hv3 hv4 hv6
    (hvc.symm ▸ hc4m) h2 hpm (hvd.symm ▸ hd) (hvd.symm ▸ hd4)
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_discriminant_mem_fourth (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.Δ∈maximalIdeal 𝒪[K] ^ 4 := by
  have hd3 := unbounded_torsion_discriminant_mem_cube O hO W hd hu
  by_contra hd4
  obtain ⟨c,hc⟩ := order_three_fixed_torsion_linear O hO W hd3 hd4
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187NodalHensel
open Polynomial IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]
/-- A unit linear coefficient permits a root in the maximal ideal even when
    the leading coefficient is not a unit. Derived from monic Hensel lifting. -/
lemma quadratic_root_in_maximal (a b c : R) (hb : IsUnit b)
    (hc : c∈maximalIdeal R) :
    ∃ r : R, r∈maximalIdeal R ∧ a*r^2+b*r+c=0 := by
  let p : Polynomial R := X^2-C b*X+C (a*c)
  have hp : p.Monic := by dsimp [p]; monicity!
  have hpb : p.eval b∈maximalIdeal R := by
    have he : p.eval b=a*c := by simp [p]; ring
    rw [he]
    exact (maximalIdeal R).mul_mem_left a hc
  have hpd : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (p.derivative.eval b)) := by
    have he : p.derivative.eval b=b := by simp [p]; ring
    rw [he]
    exact hb.map _
  obtain ⟨z,hz,hzb⟩ := HenselianRing.is_henselian p hp b hpb hpd
  have hzunit : IsUnit z := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have he : residue R z=residue R b := by
      have hh := (residue_eq_zero_iff _).mpr hzb
      simpa only [map_sub,sub_eq_zero] using hh
    rw [he]
    exact (residue_ne_zero_iff_isUnit _).mpr hb
  obtain ⟨u,hu⟩ := hzunit
  let i : R := ↑(u⁻¹)
  have hi : z*i=1 := by rw [←hu]; exact u.mul_inv
  refine ⟨-c*i,(maximalIdeal R).mul_mem_right i ((maximalIdeal R).neg_mem hc),?_⟩
  have he : z^2-b*z+a*c=0 := by simpa [p] using hz
  linear_combination c*i^2*he-c*(z*i+1-b*i)*hi
end NT0187NodalHensel

namespace NT0187NodalHensel
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]
lemma critical_translation (W : WeierstrassCurve R) (hb : IsUnit W.b₂)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) :
    ∃ r t : R, r∈maximalIdeal R ∧ t∈maximalIdeal R ∧
      W.a₃+r*W.a₁+2*t=0 ∧ W.a₄+2*r*W.a₂-t*W.a₁+3*r^2=0 := by
  by_cases h2 : IsUnit (2:R)
  · obtain ⟨u,hu⟩ := h2
    let i : R := ↑(u⁻¹)
    have hi : (2:R)*i=1 := by rw [←hu]; exact u.mul_inv
    have h20 : (2:R)≠0 := by intro hh; rw [hh,zero_mul] at hi; exact zero_ne_one hi
    have hb4 : W.b₄∈maximalIdeal R := (maximalIdeal R).add_mem
      ((maximalIdeal R).mul_mem_left _ h4) ((maximalIdeal R).mul_mem_left _ h3)
    obtain ⟨r,hr,he⟩ := quadratic_root_in_maximal (6:R) W.b₂ W.b₄ hb hb4
    let t := -(W.a₃+r*W.a₁)*i
    have ht : t∈maximalIdeal R := (maximalIdeal R).mul_mem_right i
      ((maximalIdeal R).neg_mem ((maximalIdeal R).add_mem h3
        ((maximalIdeal R).mul_mem_right _ hr)))
    refine ⟨r,t,hr,ht,?_,?_⟩
    · dsimp only [t]
      linear_combination -(W.a₃+r*W.a₁)*hi
    · apply (mul_eq_zero.mp (?_ : (2:R)*(W.a₄+2*r*W.a₂-t*W.a₁+3*r^2)=0)).resolve_left h20
      dsimp only [t]
      simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄] at he
      linear_combination he+W.a₁*(W.a₃+r*W.a₁)*hi
  · have h2m : (2:R)∈maximalIdeal R := by
      simpa only [mem_maximalIdeal,mem_nonunits_iff] using h2
    have hfour : (4:R)∈maximalIdeal R := by
      convert (maximalIdeal R).mul_mem_left 2 h2m using 1 <;> norm_num
    have ha1 : IsUnit W.a₁ := by
      apply (residue_ne_zero_iff_isUnit _).mp
      intro hz
      apply (residue_ne_zero_iff_isUnit _).mpr hb
      simp [WeierstrassCurve.b₂,map_add,map_pow,map_mul,hz,
        (residue_eq_zero_iff _).mpr hfour,zero_pow,OfNat.ofNat_ne_zero,
        zero_mul,add_zero]
    have hl : IsUnit (12*W.a₃-W.a₁*W.b₂) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      simpa only [map_sub,map_mul,map_ofNat,(residue_eq_zero_iff _).mpr h3,
        mul_zero,zero_sub,neg_ne_zero] using
        mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr ha1)
          ((residue_ne_zero_iff_isUnit _).mpr hb)
    have h33 : W.a₃^2∈maximalIdeal R := by
      simpa only [pow_two] using (maximalIdeal R).mul_mem_left W.a₃ h3
    have hc : W.a₁^2*W.a₄-2*W.a₂*W.a₁*W.a₃+3*W.a₃^2∈maximalIdeal R :=
      (maximalIdeal R).add_mem ((maximalIdeal R).sub_mem
        ((maximalIdeal R).mul_mem_left _ h4) ((maximalIdeal R).mul_mem_left _ h3))
        ((maximalIdeal R).mul_mem_left 3 h33)
    obtain ⟨t,ht,he⟩ := quadratic_root_in_maximal (12:R)
      (12*W.a₃-W.a₁*W.b₂) (W.a₁^2*W.a₄-2*W.a₂*W.a₁*W.a₃+3*W.a₃^2) hl hc
    obtain ⟨u,hu⟩ := ha1
    let i : R := ↑(u⁻¹)
    have hi : W.a₁*i=1 := by rw [←hu]; exact u.mul_inv
    let r := -(W.a₃+2*t)*i
    have hr : r∈maximalIdeal R := (maximalIdeal R).mul_mem_right i
      ((maximalIdeal R).neg_mem ((maximalIdeal R).add_mem h3
        ((maximalIdeal R).mul_mem_left _ ht)))
    refine ⟨r,t,hr,ht,?_,?_⟩
    · dsimp only [r]
      linear_combination -(W.a₃+2*t)*hi
    · dsimp only [r]
      simp only [WeierstrassCurve.b₂] at he
      linear_combination i^2*he -
        ((W.a₁*i+1)*(W.a₄-W.a₁*t)-2*W.a₂*(W.a₃+2*t)*i)*hi
end NT0187NodalHensel

namespace NT0187NodalHensel
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]
lemma exact_translation (W : WeierstrassCurve R) (hb : IsUnit W.b₂)
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R)
    (h6 : W.a₆∈maximalIdeal R) :
    ∃ r t : R, r∈maximalIdeal R ∧ t∈maximalIdeal R ∧
      let V := VariableChange.mk 1 r 0 t • W
      V.a₃=0 ∧ V.a₄=0 ∧ V.a₆∈maximalIdeal R ∧ IsUnit V.b₂ := by
  obtain ⟨r,t,hr,ht,he3,he4⟩ := critical_translation W hb h3 h4
  refine ⟨r,t,hr,ht,?_⟩
  dsimp only
  simp only [variableChange_a₃,variableChange_a₄,variableChange_a₆,variableChange_b₂,
    inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
  refine ⟨he3,he4,?_,?_⟩
  · have hr2 : r^2∈maximalIdeal R := by simpa only [pow_two] using (maximalIdeal R).mul_mem_left r hr
    have hr3 : r^3∈maximalIdeal R := by simpa only [pow_succ] using (maximalIdeal R).mul_mem_right r hr2
    have ht2 : t^2∈maximalIdeal R := by simpa only [pow_two] using (maximalIdeal R).mul_mem_left t ht
    exact (maximalIdeal R).sub_mem ((maximalIdeal R).sub_mem
      ((maximalIdeal R).sub_mem ((maximalIdeal R).add_mem
        ((maximalIdeal R).add_mem ((maximalIdeal R).add_mem h6
          ((maximalIdeal R).mul_mem_left _ h4))
          ((maximalIdeal R).mul_mem_right _ hr2)) hr3)
      ((maximalIdeal R).mul_mem_left _ h3)) ht2)
      ((maximalIdeal R).mul_mem_right _ ((maximalIdeal R).mul_mem_left _ ht))
  · apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,map_mul,map_ofNat,(residue_eq_zero_iff _).mpr hr,mul_zero,add_zero]
      using (residue_ne_zero_iff_isUnit _).mpr hb
end NT0187NodalHensel

namespace NT0187NodalHensel
open ValuativeRel WeierstrassCurve IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]]
lemma base_exact_nodal_form (W : WeierstrassCurve 𝒪[K])
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hc : IsUnit W.c₄) :
    ∃ C : VariableChange 𝒪[K], C.u=1 ∧
      (C • W).a₃=0 ∧ (C • W).a₄=0 ∧
      (C • W).a₆∈maximalIdeal 𝒪[K] ∧ IsUnit (C • W).b₂ := by
  letI := NT0187Adic.base_henselian (K:=K)
  obtain ⟨r,t,h3,h4,h6,hb⟩ := NT0187NodalAlgebra.nodal_translation W hd hc
  let C := VariableChange.mk 1 r 0 t
  let V := C • W
  obtain ⟨r',t',hr',ht',hv3,hv4,hv6,hvb⟩ := exact_translation V hb h3 h4 h6
  let D := VariableChange.mk 1 r' 0 t'
  refine ⟨D*C,?_,?_,?_,?_,?_⟩
  · simp [D,C,VariableChange.mul_def]
  · simpa only [mul_smul] using hv3
  · simpa only [mul_smul] using hv4
  · simpa only [mul_smul] using hv6
  · simpa only [mul_smul] using hvb
end NT0187NodalHensel

namespace NT0187NodalHensel
open ValuativeRel IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
/-- The unit-discriminant quadratic splits even for coefficients already in
    the actual inertia ring, not only for coefficients from the base. -/
lemma quadratic_root_inertia
    (a b : NT0187AbsoluteDVR.fixedRing (K:=K) O) (hb : IsUnit (a^2+4*b)) :
    ∃ s : NT0187AbsoluteDVR.fixedRing (K:=K) O,
      s^2+a*s-b=0 ∧ IsUnit (2*s+a) := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  let j : A →+* O :=
    ((J.val.toRingHom).comp (algebraMap A J)).codRestrict O.toSubring (fun x => x.property)
  obtain ⟨s,hs⟩ := NT0187Singular.tangent_root (a.1.1:F) (b.1.1:F)
  have hint : IsIntegral O s := by
    let p : Polynomial O := Polynomial.X^2+Polynomial.C (j a)*Polynomial.X-Polynomial.C (j b)
    refine ⟨p,?_,?_⟩
    · dsimp [p]; monicity!
    · simpa [p,j] using hs
  obtain ⟨sO,hsO⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=O) (K:=F)).mp hint
  change (sO:F)=s at hsO
  have hx : sO^2+j a*sO-j b=0 := by
    apply Subtype.ext
    change (sO:F)^2+(a.1.1:F)*(sO:F)-(b.1.1:F)=0
    rwa [hsO]
  have hdx := NT0187NodalAlgebra.derivative_unit (j a) (j b) sO hx
    (by simpa only [map_add,map_pow,map_mul,map_ofNat] using hb.map j)
  have hfixed : ∀ σ∈O.inertiaSubgroup K, (σ:F≃ₐ[K]F) s=s := by
    intro σ hσ
    have hcoef (c : A) : σ • j c=j c := by
      apply Subtype.ext
      change (σ:F≃ₐ[K]F) (c.1.1:F)=(c.1.1:F)
      apply (NT0187Descent.mem_inertiaField O (c.1.1:F)).mp
      · rw [←NT0187CanonicalInertiaDVR.field_eq O]
        exact c.1.property
      · exact hσ
    have hy : (σ • sO)^2+j a*(σ • sO)-j b=0 := by
      simpa only [smul_sub,smul_add,smul_pow',smul_mul',smul_zero,hcoef] using congrArg (σ • ·) hx
    have he := NT0187NodalAlgebra.congruent_quadratic_roots_eq (j a) (j b) sO (σ • sO)
      hx hy hdx (NT0187NodalRoot.inertia_sub_mem O hσ sO)
    have hh := congrArg (fun z : O => (z:F)) he
    change (σ:F≃ₐ[K]F) (sO:F)=(sO:F) at hh
    simpa only [hsO] using hh
  have hsJ : s∈J := by
    dsimp only [J]
    rw [NT0187CanonicalInertiaDVR.field_eq O]
    exact (NT0187Descent.mem_inertiaField O s).mpr hfixed
  let sA : A := ⟨⟨s,hsJ⟩,hsO ▸ sO.property⟩
  have hr : sA^2+a*sA-b=0 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hs
  refine ⟨sA,hr,NT0187NodalAlgebra.derivative_unit a b sA hr hb⟩
end
end NT0187NodalHensel

namespace NT0187NodalHensel
open ValuativeRel WeierstrassCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma exact_split_inertia_form (W : WeierstrassCurve 𝒪[K])
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ∃ s : A, let V := VariableChange.mk 1 0 s 0 • W.map f
      IsUnit V.a₁ ∧ V.a₂=0 ∧ V.a₃=0 ∧ V.a₄=0 ∧ V.a₆∈maximalIdeal A := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  let f := NT0187ChosenInertia.baseHom A
    (NT0187InertiaExhaustion.restriction_condition O hO J)
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨s,hs,hds⟩ := NT0187NodalRoot.tangent_root_inertia O hO W.a₁ W.a₂ hb
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have h6' : f W.a₆∈maximalIdeal A := by
    simpa only [pow_one] using
      (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₆ 1).mpr (by simpa using h6)
  refine ⟨s,?_⟩
  dsimp only
  simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,
    zero_add,add_zero,zero_sub,sub_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆,h3,h4,map_zero]
  norm_num only [zero_pow,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  refine ⟨?_,?_,True.intro,True.intro,h6'⟩
  · simpa only [add_comm] using hds
  · linear_combination -hs

include hO in
lemma base_exact_split_inertia_form (W : WeierstrassCurve 𝒪[K])
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hc : IsUnit W.c₄) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    let f := NT0187ChosenInertia.baseHom A
      (NT0187InertiaExhaustion.restriction_condition O hO J)
    ∃ C : VariableChange 𝒪[K], C.u=1 ∧
      ∃ s : A, let V := VariableChange.mk 1 0 s 0 • (C • W).map f
        IsUnit V.a₁ ∧ V.a₂=0 ∧ V.a₃=0 ∧ V.a₄=0 ∧ V.a₆∈maximalIdeal A := by
  obtain ⟨C,hCu,h3,h4,h6,hb⟩ := base_exact_nodal_form W hd hc
  refine ⟨C,hCu,?_⟩
  exact exact_split_inertia_form O hO (C • W) hb h3 h4 h6
end
end NT0187NodalHensel

namespace NT0187NodalHensel
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma constant_mem_power_iff (W : WeierstrassCurve R)
    (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆∈maximalIdeal R)
    (hb : IsUnit W.b₂) (n : ℕ) :
    W.a₆∈maximalIdeal R^n ↔ W.Δ∈maximalIdeal R^n := by
  let c := -W.b₂^3-432*W.a₆
  have hc : IsUnit c := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [c,map_sub,map_neg,map_pow,map_mul,map_ofNat,
      (residue_eq_zero_iff _).mpr h6,mul_zero,sub_zero,neg_ne_zero,
      pow_ne_zero_iff (by norm_num : (3:ℕ)≠0)] using
      (residue_ne_zero_iff_isUnit _).mpr hb
  have he : W.Δ=c*W.a₆ := by
    simp only [c,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,h3,h4]
    ring
  rw [he,Ideal.unit_mul_mem_iff_mem _ hc]

lemma branch_factorization (W : WeierstrassCurve R)
    (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (x y g : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (hg : g∈maximalIdeal R) (hgpoly : g^2+W.a₁*g-x=0)
    (hder : IsUnit (2*g+W.a₁)) (he : W.toAffine.Equation x y) :
    ∃ u v : R, u∈maximalIdeal R ∧ v∈maximalIdeal R ∧
      u*v=W.a₆ ∧ v-u=x*(W.a₁+2*g) ∧ IsUnit (W.a₁+2*g) := by
  let u := y-x*g
  let v := y+x*(W.a₁+g)
  have hu : u∈maximalIdeal R := (maximalIdeal R).sub_mem hy
    ((maximalIdeal R).mul_mem_right _ hx)
  have hv : v∈maximalIdeal R := (maximalIdeal R).add_mem hy
    ((maximalIdeal R).mul_mem_right _ hx)
  refine ⟨u,v,hu,hv,?_,?_,?_⟩
  · rw [Affine.equation_iff] at he
    simp only [h2,h3,h4] at he
    dsimp only [u,v]
    linear_combination he-x^2*hgpoly
  · dsimp only [u,v]; ring
  · simpa only [add_comm] using hder
end NT0187NodalHensel

namespace NT0187NodalHensel
open ValuativeRel WeierstrassCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
lemma small_root_inertia (a x : NT0187AbsoluteDVR.fixedRing (K:=K) O)
    (ha : IsUnit a) (hx : x∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O)) :
    ∃ g : NT0187AbsoluteDVR.fixedRing (K:=K) O,
      g∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O) ∧
      g^2+a*g-x=0 ∧ IsUnit (2*g+a) := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  have hd : IsUnit (a^2+4*x) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,map_pow,map_mul,map_ofNat,(residue_eq_zero_iff _).mpr hx,
      mul_zero,add_zero] using pow_ne_zero 2 ((residue_ne_zero_iff_isUnit _).mpr ha)
  obtain ⟨g,hg,hder⟩ := quadratic_root_inertia O a x hd
  by_cases hgm : g∈maximalIdeal A
  · exact ⟨g,hgm,hg,hder⟩
  have hgu : IsUnit g := by
    by_contra hn
    apply hgm
    exact (mem_maximalIdeal g).mpr hn
  have hp : g*(-a-g)∈maximalIdeal A := by
    have he : g*(-a-g) = -x := by linear_combination -hg
    rw [he]
    exact (maximalIdeal A).neg_mem hx
  have hm : -a-g∈maximalIdeal A := (Ideal.unit_mul_mem_iff_mem _ hgu).mp hp
  refine ⟨-a-g,hm,?_,?_⟩
  · linear_combination hg
  · have he : 2*(-a-g)+a=-(2*g+a) := by ring
    rw [he]
    exact hder.neg

lemma singular_point_branch_factorization
    (W : WeierstrassCurve (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (x y : NT0187AbsoluteDVR.fixedRing (K:=K) O)
    (hx : x∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (hy : y∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (he : W.toAffine.Equation x y) :
    ∃ u v : NT0187AbsoluteDVR.fixedRing (K:=K) O,
      u∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O) ∧
      v∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O) ∧
      u*v=W.a₆ ∧ ∃ c : (NT0187AbsoluteDVR.fixedRing (K:=K) O)ˣ, v-u=x*c := by
  obtain ⟨g,hgm,hg,hder⟩ := small_root_inertia O W.a₁ x ha hx
  obtain ⟨u,v,hu,hv,hm,hd,cu⟩ := branch_factorization W h2 h3 h4 x y g hx hy hgm hg hder he
  obtain ⟨c,hc⟩ := cu
  exact ⟨u,v,hu,hv,hm,c,by simpa only [hc] using hd⟩
end
end NT0187NodalHensel

namespace NT0187NodalHensel
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma small_root_difference (a x y g h : R) (ha : IsUnit a)
    (hgm : g∈maximalIdeal R) (hhm : h∈maximalIdeal R)
    (hg : g^2+a*g-x=0) (hh : h^2+a*h-y=0) :
    ∃ c : Rˣ, (g-h)*c=x-y := by
  have hc : IsUnit (g+h+a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,(residue_eq_zero_iff _).mpr hgm,
      (residue_eq_zero_iff _).mpr hhm,zero_add] using
      (residue_ne_zero_iff_isUnit _).mpr ha
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,?_⟩
  rw [hc]
  linear_combination hg-hh

lemma small_root_unique (a x g h : R) (ha : IsUnit a)
    (hgm : g∈maximalIdeal R) (hhm : h∈maximalIdeal R)
    (hg : g^2+a*g-x=0) (hh : h^2+a*h-x=0) : g=h := by
  obtain ⟨c,hc⟩ := small_root_difference a x x g h ha hgm hhm hg hh
  have he : (g-h)*(c:R)=0 := by simpa only [sub_self] using hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right c.ne_zero)
end NT0187NodalHensel

namespace NT0187NodalHensel
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma branch_positive_orders (u v c : R)
    (hu : u∈maximalIdeal R) (hv : v∈maximalIdeal R)
    (hc : c≠0) (hm : u*v=c) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧
      r+s=(IsDiscreteValuationRing.addVal R c).toNat ∧
      IsDiscreteValuationRing.addVal R u=r ∧
      IsDiscreteValuationRing.addVal R v=s := by
  have hu0 : u≠0 := by intro hh; rw [hh,zero_mul] at hm; exact hc hm.symm
  have hv0 : v≠0 := by intro hh; rw [hh,mul_zero] at hm; exact hc hm.symm
  have hun : IsDiscreteValuationRing.addVal R u≠⊤ := by
    intro hh
    exact hu0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp hh)
  have hvn : IsDiscreteValuationRing.addVal R v≠⊤ := by
    intro hh
    exact hv0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp hh)
  let r := (IsDiscreteValuationRing.addVal R u).toNat
  let s := (IsDiscreteValuationRing.addVal R v).toNat
  have hur : (r:ℕ∞)=IsDiscreteValuationRing.addVal R u := ENat.coe_toNat hun
  have hvs : (s:ℕ∞)=IsDiscreteValuationRing.addVal R v := ENat.coe_toNat hvn
  have hr : 0<r := by
    have he : (1:ℕ∞)≤(r:ℕ∞) := by
      rw [hur]
      exact (NT0187NodalThree.mem_pow_iff_addVal u 1).mp (by simpa only [pow_one] using hu)
    exact_mod_cast he
  have hs : 0<s := by
    have he : (1:ℕ∞)≤(s:ℕ∞) := by
      rw [hvs]
      exact (NT0187NodalThree.mem_pow_iff_addVal v 1).mp (by simpa only [pow_one] using hv)
    exact_mod_cast he
  refine ⟨r,s,hr,hs,?_,hur.symm,hvs.symm⟩
  rw [←hm,IsDiscreteValuationRing.addVal_mul,ENat.toNat_add hun hvn]

lemma branch_finite_label (u v c : R)
    (hu : u∈maximalIdeal R) (hv : v∈maximalIdeal R)
    (hc : c≠0) (hm : u*v=c) :
    ∃ r : Fin (IsDiscreteValuationRing.addVal R c).toNat,
      0<r.val ∧ IsDiscreteValuationRing.addVal R u=r.val := by
  obtain ⟨r,s,hr,hs,he,hur,hvs⟩ := branch_positive_orders u v c hu hv hc hm
  exact ⟨⟨r,by omega⟩,hr,hur⟩
lemma addVal_constant_eq_discriminant (W : WeierstrassCurve R)
    (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆∈maximalIdeal R)
    (hb : IsUnit W.b₂) :
    IsDiscreteValuationRing.addVal R W.a₆=IsDiscreteValuationRing.addVal R W.Δ := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [←NT0187NodalThree.mem_pow_iff_addVal W.a₆ n,
    ←NT0187NodalThree.mem_pow_iff_addVal W.Δ n]
  exact constant_mem_power_iff W h3 h4 h6 hb n
end NT0187NodalHensel

namespace NT0187NodalHensel
open ValuativeRel WeierstrassCurve IsLocalRing
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma singular_point_finite_label
    (W : WeierstrassCurve (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆≠0)
    (x y : NT0187AbsoluteDVR.fixedRing (K:=K) O)
    (hx : x∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (hy : y∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O))
    (he : W.toAffine.Equation x y) :
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    ∃ u v : A, u∈maximalIdeal A ∧ v∈maximalIdeal A ∧ u*v=W.a₆ ∧
      (∃ c : Aˣ, v-u=x*c) ∧
      ∃ r : Fin (IsDiscreteValuationRing.addVal A W.Δ).toNat,
        0<r.val ∧ IsDiscreteValuationRing.addVal A u=r.val := by
  dsimp only
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  obtain ⟨u,v,hu,hv,hm,hc⟩ := singular_point_branch_factorization O W ha h2 h3 h4 x y hx hy he
  have hb : IsUnit W.b₂ := by
    rw [WeierstrassCurve.b₂,h2,mul_zero,add_zero]
    exact ha.pow 2
  have h6m : W.a₆∈maximalIdeal (NT0187AbsoluteDVR.fixedRing (K:=K) O) :=
    hm ▸ (maximalIdeal _).mul_mem_right v hu
  have hval := addVal_constant_eq_discriminant W h3 h4 h6m hb
  have hl := branch_finite_label u v W.a₆ hu hv h6 hm
  rw [hval] at hl
  exact ⟨u,v,hu,hv,hm,hc,hl⟩
end
end NT0187NodalHensel

namespace NT0187NodalSecant
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma cleared_difference_x (W : WeierstrassCurve R) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (x₁ y₁ x₂ y₂ z : R) (hx : x₁≠x₂)
    (he : algebraMap R K z=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x₁) (algebraMap R K x₂)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x₁) (algebraMap R K x₂)
        (algebraMap R K y₁)
        ((W.map (algebraMap R K)).toAffine.negY (algebraMap R K x₂) (algebraMap R K y₂)))) :
    let D := x₂-x₁
    let N := -y₂-W.a₁*x₂-y₁
    (z+x₁+x₂)*D^2=N*(N+W.a₁*D) := by
  let D := x₂-x₁
  let N := -y₂-W.a₁*x₂-y₁
  let s : K := algebraMap R K N/algebraMap R K D
  have hxK : algebraMap R K x₁≠algebraMap R K x₂ := (IsFractionRing.injective R K).ne hx
  have hd : algebraMap R K D≠0 := by
    simpa only [D,map_sub,sub_ne_zero] using hxK.symm
  have hslope : (W.map (algebraMap R K)).toAffine.slope
      (algebraMap R K x₁) (algebraMap R K x₂) (algebraMap R K y₁)
      ((W.map (algebraMap R K)).toAffine.negY (algebraMap R K x₂) (algebraMap R K y₂))=s := by
    rw [Affine.slope_of_X_ne hxK]
    simp only [s,N,D,Affine.negY,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,
      h3,map_zero,map_sub,map_neg,map_mul]
    apply (div_eq_div_iff (sub_ne_zero.mpr hxK) (sub_ne_zero.mpr hxK.symm)).mpr
    ring
  rw [hslope] at he
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K x₁-algebraMap R K x₂=
      algebraMap R K z := by
    simpa only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,h2,map_zero,sub_zero]
      using he.symm
  change (z+x₁+x₂)*D^2=N*(N+W.a₁*D)
  apply IsFractionRing.injective R K
  simp only [map_add,map_mul,map_pow]
  dsimp only [s] at hs
  field_simp [hd] at hs
  linear_combination -hs

variable [IsDiscreteValuationRing R]
lemma secant_depth_obstruction (a x₁ x₂ z N D : R) (r : ℕ)
    (hx₁ : x₁∈maximalIdeal R) (hx₂ : x₂∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (hD : D∈maximalIdeal R^r)
    (hN : N∈maximalIdeal R^r) (hN' : N∉maximalIdeal R^(r+1))
    (hM : N+a*D∈maximalIdeal R^r) (hM' : N+a*D∉maximalIdeal R^(r+1))
    (he : (z+x₁+x₂)*D^2=N*(N+a*D)) : False := by
  have hh := NT0187NodalThree.mul_not_mem_next N (N+a*D) r r hN hN' hM hM'
  apply hh
  rw [←he]
  have hsum : z+x₁+x₂∈maximalIdeal R :=
    (maximalIdeal R).add_mem ((maximalIdeal R).add_mem hz hx₁) hx₂
  have hd2 : D^2∈maximalIdeal R^(r+r) := by
    simpa only [pow_two] using NT0187NodalThree.mul_mem_power hD hD
  have ht := NT0187NodalThree.mul_mem_power (r:=1) (by simpa only [pow_one] using hsum) hd2
  simpa only [Nat.add_comm 1] using ht
end NT0187NodalSecant

namespace NT0187NodalSecant
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
lemma exact_depth_of_small_sum (x y : R) (r : ℕ)
    (hx : x∈maximalIdeal R^r) (hx' : x∉maximalIdeal R^(r+1))
    (hxy : x+y∈maximalIdeal R^(r+1)) :
    y∈maximalIdeal R^r ∧ y∉maximalIdeal R^(r+1) := by
  have hxy' : x+y∈maximalIdeal R^r :=
    Ideal.pow_le_pow_right (by omega : r≤r+1) hxy
  constructor
  · simpa only [add_sub_cancel_left] using (maximalIdeal R^r).sub_mem hxy' hx
  · intro hy
    apply hx'
    simpa only [add_sub_cancel_right] using (maximalIdeal R^(r+1)).sub_mem hxy hy

lemma noncentral_secant_orders (a x₁ y₁ x₂ y₂ g₁ g₂ : R) (r : ℕ)
    (hx₁ : x₁∈maximalIdeal R^r) (hx₂ : x₂∈maximalIdeal R^r)
    (hg₁ : g₁∈maximalIdeal R) (hg₂ : g₂∈maximalIdeal R)
    (hu₁ : y₁-x₁*g₁∈maximalIdeal R^r)
    (hu₁' : y₁-x₁*g₁∉maximalIdeal R^(r+1))
    (hu₂ : y₂-x₂*g₂∈maximalIdeal R^r)
    (hu₂' : y₂-x₂*g₂∉maximalIdeal R^(r+1))
    (hv₁ : y₁+x₁*(a+g₁)∈maximalIdeal R^(r+1))
    (hv₂ : y₂+x₂*(a+g₂)∈maximalIdeal R^(r+1)) :
    let D := x₂-x₁
    let N := -y₂-a*x₂-y₁
    N∈maximalIdeal R^r ∧ N∉maximalIdeal R^(r+1) ∧
      N+a*D∈maximalIdeal R^r ∧ N+a*D∉maximalIdeal R^(r+1) := by
  let D := x₂-x₁
  let N := -y₂-a*x₂-y₁
  have hxg₁ : x₁*g₁∈maximalIdeal R^(r+1) := by
    simpa only [pow_succ] using Ideal.mul_mem_mul hx₁ hg₁
  have hxg₂ : x₂*g₂∈maximalIdeal R^(r+1) := by
    simpa only [pow_succ] using Ideal.mul_mem_mul hx₂ hg₂
  have h₁ : (y₁-x₁*g₁)+N∈maximalIdeal R^(r+1) := by
    have he : (y₁-x₁*g₁)+N=-(y₂+x₂*(a+g₂))+(x₂*g₂-x₁*g₁) := by dsimp [N]; ring
    rw [he]
    exact (maximalIdeal R^(r+1)).add_mem ((maximalIdeal R^(r+1)).neg_mem hv₂)
      ((maximalIdeal R^(r+1)).sub_mem hxg₂ hxg₁)
  have h₂ : (y₂-x₂*g₂)+(N+a*D)∈maximalIdeal R^(r+1) := by
    have he : (y₂-x₂*g₂)+(N+a*D)=-(y₁+x₁*(a+g₁))-(x₂*g₂-x₁*g₁) := by dsimp [N,D]; ring
    rw [he]
    exact (maximalIdeal R^(r+1)).sub_mem ((maximalIdeal R^(r+1)).neg_mem hv₁)
      ((maximalIdeal R^(r+1)).sub_mem hxg₂ hxg₁)
  exact ⟨(exact_depth_of_small_sum _ _ r hu₁ hu₁' h₁).1,
    (exact_depth_of_small_sum _ _ r hu₁ hu₁' h₁).2,
    (exact_depth_of_small_sum _ _ r hu₂ hu₂' h₂).1,
    (exact_depth_of_small_sum _ _ r hu₂ hu₂' h₂).2⟩
end NT0187NodalSecant

namespace NT0187NodalCoset
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma difference_integral_point_nonsingular (W : WeierstrassCurve R)
    (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆∈maximalIdeal R)
    (x₁ y₁ x₂ y₂ : R) (hx₁ : x₁∈maximalIdeal R) (hx₂ : x₂∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₁) (algebraMap R K y₁))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₂) (algebraMap R K y₂))
    (r : ℕ) (hD : x₂-x₁∈maximalIdeal R^r)
    (hN : -y₂-W.a₁*x₂-y₁∈maximalIdeal R^r)
    (hN' : -y₂-W.a₁*x₂-y₁∉maximalIdeal R^(r+1))
    (hM : (-y₂-W.a₁*x₂-y₁)+W.a₁*(x₂-x₁)∈maximalIdeal R^r)
    (hM' : (-y₂-W.a₁*x₂-y₁)+W.a₁*(x₂-x₁)∉maximalIdeal R^(r+1))
    (z w : R)
    (hZ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : Point.some _ _ hP-Point.some _ _ hQ=Point.some _ _ hZ) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hZ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [WeierstrassCurve.map_a₃,h3,map_zero])
    (by simp only [WeierstrassCurve.map_a₄,h4,map_zero])
    ((residue_eq_zero_iff _).mpr h6) _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hx : x₁=x₂
  · have hxK := congrArg (algebraMap R K) hx
    rcases Affine.Y_eq_of_X_eq hP.1 hQ.1 hxK with hy | hy
    · have hpq : Point.some _ _ hP=Point.some _ _ hQ := by
        rw [Point.some.injEq]; exact ⟨hxK,hy⟩
      rw [hpq,sub_self] at he
      exact Point.some_ne_zero hZ he.symm
    · have hzero : -y₂-W.a₁*x₂-y₁=0 := by
        apply IsFractionRing.injective R K
        simp only [map_sub,map_neg,map_mul,map_zero]
        simp only [Affine.negY,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,h3,map_zero] at hy
        linear_combination -hy
      apply hN'
      rw [hzero]
      exact (maximalIdeal R^(r+1)).zero_mem
  · have hxK : algebraMap R K x₁≠algebraMap R K x₂ := (IsFractionRing.injective R K).ne hx
    rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hxK] at he
    have hcoord := (Point.some.inj he).1
    have hclear := NT0187NodalSecant.cleared_difference_x (K:=K) W h2 h3
      x₁ y₁ x₂ y₂ z hx hcoord.symm
    exact NT0187NodalSecant.secant_depth_obstruction W.a₁ x₁ x₂ z
      (-y₂-W.a₁*x₂-y₁) (x₂-x₁) r hx₁ hx₂ hzm hD hN hN' hM hM' hclear

lemma difference_reduces_nonsingular (W : WeierstrassCurve R)
    (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0) (h6 : W.a₆∈maximalIdeal R)
    (x₁ y₁ x₂ y₂ : R) (hx₁ : x₁∈maximalIdeal R) (hx₂ : x₂∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₁) (algebraMap R K y₁))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₂) (algebraMap R K y₂))
    (r : ℕ) (hD : x₂-x₁∈maximalIdeal R^r)
    (hN : -y₂-W.a₁*x₂-y₁∈maximalIdeal R^r)
    (hN' : -y₂-W.a₁*x₂-y₁∉maximalIdeal R^(r+1))
    (hM : (-y₂-W.a₁*x₂-y₁)+W.a₁*(x₂-x₁)∈maximalIdeal R^r)
    (hM' : (-y₂-W.a₁*x₂-y₁)+W.a₁*(x₂-x₁)∉maximalIdeal R^(r+1)) :
    HasNonsingularReduction W (Point.some _ _ hP-Point.some _ _ hQ) := by
  cases he : Point.some _ _ hP-Point.some _ _ hQ with
  | zero => trivial
  | some u v hZ =>
    intro z w hz hw
    have hZ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hZ
    have he' : Point.some _ _ hP-Point.some _ _ hQ=Point.some _ _ hZ' := by
      simpa only [hz,hw] using he
    exact difference_integral_point_nonsingular W h2 h3 h4 h6 x₁ y₁ x₂ y₂ hx₁ hx₂ hP hQ
      r hD hN hN' hM hM' z w hZ' he'
end NT0187NodalCoset

namespace NT0187NodalCoset
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma branch_x_mem (a x y g : R) (ha : IsUnit a) (hg : g∈maximalIdeal R)
    (n : ℕ) (hu : y-x*g∈maximalIdeal R^n)
    (hv : y+x*(a+g)∈maximalIdeal R^n) : x∈maximalIdeal R^n := by
  have hc : IsUnit (a+2*g) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add,map_mul,map_ofNat,(residue_eq_zero_iff _).mpr hg,
      mul_zero,add_zero] using (residue_ne_zero_iff_isUnit _).mpr ha
  apply (Ideal.mul_unit_mem_iff_mem _ hc).mp
  have he : x*(a+2*g)=(y+x*(a+g))-(y-x*g) := by ring
  rw [he]
  exact (maximalIdeal R^n).sub_mem hv hu

lemma opposite_secant_orders (a x₁ y₁ x₂ y₂ g₁ g₂ : R) (r : ℕ)
    (hx₁ : x₁∈maximalIdeal R^r) (hx₂ : x₂∈maximalIdeal R^r)
    (hg₁ : g₁∈maximalIdeal R) (hg₂ : g₂∈maximalIdeal R)
    (hv₁ : y₁+x₁*(a+g₁)∈maximalIdeal R^r)
    (hv₁' : y₁+x₁*(a+g₁)∉maximalIdeal R^(r+1))
    (hv₂ : y₂+x₂*(a+g₂)∈maximalIdeal R^r)
    (hv₂' : y₂+x₂*(a+g₂)∉maximalIdeal R^(r+1))
    (hu₁ : y₁-x₁*g₁∈maximalIdeal R^(r+1))
    (hu₂ : y₂-x₂*g₂∈maximalIdeal R^(r+1)) :
    let D := x₂-x₁
    let N := -y₂-a*x₂-y₁
    N∈maximalIdeal R^r ∧ N∉maximalIdeal R^(r+1) ∧
      N+a*D∈maximalIdeal R^r ∧ N+a*D∉maximalIdeal R^(r+1) := by
  let D := x₂-x₁
  let N := -y₂-a*x₂-y₁
  have hxg₁ : x₁*g₁∈maximalIdeal R^(r+1) := by
    simpa only [pow_succ] using Ideal.mul_mem_mul hx₁ hg₁
  have hxg₂ : x₂*g₂∈maximalIdeal R^(r+1) := by
    simpa only [pow_succ] using Ideal.mul_mem_mul hx₂ hg₂
  have h₁ : (y₂+x₂*(a+g₂))+N∈maximalIdeal R^(r+1) := by
    have he : (y₂+x₂*(a+g₂))+N=-(y₁-x₁*g₁)+(x₂*g₂-x₁*g₁) := by dsimp [N]; ring
    rw [he]
    exact (maximalIdeal R^(r+1)).add_mem ((maximalIdeal R^(r+1)).neg_mem hu₁)
      ((maximalIdeal R^(r+1)).sub_mem hxg₂ hxg₁)
  have h₂ : (y₁+x₁*(a+g₁))+(N+a*D)∈maximalIdeal R^(r+1) := by
    have he : (y₁+x₁*(a+g₁))+(N+a*D)=-(y₂-x₂*g₂)-(x₂*g₂-x₁*g₁) := by dsimp [N,D]; ring
    rw [he]
    exact (maximalIdeal R^(r+1)).sub_mem ((maximalIdeal R^(r+1)).neg_mem hu₂)
      ((maximalIdeal R^(r+1)).sub_mem hxg₂ hxg₁)
  exact ⟨(NT0187NodalSecant.exact_depth_of_small_sum _ _ r hv₂ hv₂' h₁).1,
    (NT0187NodalSecant.exact_depth_of_small_sum _ _ r hv₂ hv₂' h₁).2,
    (NT0187NodalSecant.exact_depth_of_small_sum _ _ r hv₁ hv₁' h₂).1,
    (NT0187NodalSecant.exact_depth_of_small_sum _ _ r hv₁ hv₁' h₂).2⟩

lemma same_noncentral_branch_difference (W : WeierstrassCurve R)
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal R)
    (x₁ y₁ x₂ y₂ g₁ g₂ : R)
    (hg₁ : g₁∈maximalIdeal R) (hg₂ : g₂∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₁) (algebraMap R K y₁))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x₂) (algebraMap R K y₂))
    (r s : ℕ) (hr : 0<r) (hs : 0<s) (hrs : r≠s)
    (hu₁ : y₁-x₁*g₁∈maximalIdeal R^r)
    (hu₁' : y₁-x₁*g₁∉maximalIdeal R^(r+1))
    (hu₂ : y₂-x₂*g₂∈maximalIdeal R^r)
    (hu₂' : y₂-x₂*g₂∉maximalIdeal R^(r+1))
    (hv₁ : y₁+x₁*(W.a₁+g₁)∈maximalIdeal R^s)
    (hv₁' : y₁+x₁*(W.a₁+g₁)∉maximalIdeal R^(s+1))
    (hv₂ : y₂+x₂*(W.a₁+g₂)∈maximalIdeal R^s)
    (hv₂' : y₂+x₂*(W.a₁+g₂)∉maximalIdeal R^(s+1)) :
    HasNonsingularReduction W (Point.some _ _ hP-Point.some _ _ hQ) := by
  rcases lt_or_gt_of_ne hrs with hrs | hrs
  · have hv₁r := Ideal.pow_le_pow_right (by omega : r ≤ s) hv₁
    have hv₂r := Ideal.pow_le_pow_right (by omega : r ≤ s) hv₂
    have hx₁ := branch_x_mem W.a₁ x₁ y₁ g₁ ha hg₁ r hu₁ hv₁r
    have hx₂ := branch_x_mem W.a₁ x₂ y₂ g₂ ha hg₂ r hu₂ hv₂r
    obtain ⟨hN,hN',hM,hM'⟩ := NT0187NodalSecant.noncentral_secant_orders
      W.a₁ x₁ y₁ x₂ y₂ g₁ g₂ r hx₁ hx₂ hg₁ hg₂ hu₁ hu₁' hu₂ hu₂'
      (Ideal.pow_le_pow_right (by omega : r+1 ≤ s) hv₁)
      (Ideal.pow_le_pow_right (by omega : r+1 ≤ s) hv₂)
    exact difference_reduces_nonsingular W h2 h3 h4 h6 x₁ y₁ x₂ y₂
      (by simpa only [pow_one] using Ideal.pow_le_pow_right hr hx₁)
      (by simpa only [pow_one] using Ideal.pow_le_pow_right hr hx₂)
      hP hQ r ((maximalIdeal R^r).sub_mem hx₂ hx₁) hN hN' hM hM'
  · have hu₁s := Ideal.pow_le_pow_right (by omega : s ≤ r) hu₁
    have hu₂s := Ideal.pow_le_pow_right (by omega : s ≤ r) hu₂
    have hx₁ := branch_x_mem W.a₁ x₁ y₁ g₁ ha hg₁ s hu₁s hv₁
    have hx₂ := branch_x_mem W.a₁ x₂ y₂ g₂ ha hg₂ s hu₂s hv₂
    obtain ⟨hN,hN',hM,hM'⟩ := opposite_secant_orders
      W.a₁ x₁ y₁ x₂ y₂ g₁ g₂ s hx₁ hx₂ hg₁ hg₂ hv₁ hv₁' hv₂ hv₂'
      (Ideal.pow_le_pow_right (by omega : s+1 ≤ r) hu₁)
      (Ideal.pow_le_pow_right (by omega : s+1 ≤ r) hu₂)
    exact difference_reduces_nonsingular W h2 h3 h4 h6 x₁ y₁ x₂ y₂
      (by simpa only [pow_one] using Ideal.pow_le_pow_right hs hx₁)
      (by simpa only [pow_one] using Ideal.pow_le_pow_right hs hx₂)
      hP hQ s ((maximalIdeal R^s).sub_mem hx₂ hx₁) hN hN' hM hM'
end NT0187NodalCoset

namespace NT0187NodalMiddle
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma cleared_double_x (W : WeierstrassCurve R) (x y z : R)
    (hd : 2*y+W.a₁*x+W.a₃≠0)
    (he : algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y))) :
    let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
    let D := 2*y+W.a₁*x+W.a₃
    z*D^2=N^2+W.a₁*N*D-(W.a₂+2*x)*D^2 := by
  let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let D := 2*y+W.a₁*x+W.a₃
  let s : K := algebraMap R K N/algebraMap R K D
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        map_add,map_sub,map_mul,map_pow,map_ofNat]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y+W.a₁*x+W.a₃)=0
      simp only [map_add,map_mul,map_ofNat]
      dsimp [Affine.negY,WeierstrassCurve.map] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K (W.a₂+2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂] at he
    simp only [map_add,map_mul,map_ofNat]
    linear_combination -he
  change z*D^2=N^2+W.a₁*N*D-(W.a₂+2*x)*D^2
  apply IsFractionRing.injective R K
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat]
  dsimp only [s] at hs
  field_simp [hdK] at hs
  simp only [map_add,map_mul,map_ofNat] at hs
  linear_combination -hs

lemma numerator_exact_middle (a c x : R) (r : ℕ) (hr : 0<r)
    (ha : IsUnit a) (hc : c∈maximalIdeal R^(r+r))
    (hc' : c∉maximalIdeal R^(r+r+1)) (hx : x∈maximalIdeal R^r) :
    x^4-8*c*x-a^2*c∉maximalIdeal R^(r+r+1) := by
  have hxm : x∈maximalIdeal R := by
    simpa only [pow_one] using Ideal.pow_le_pow_right hr hx
  have hu : IsUnit (-8*x-a^2) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_sub,map_mul,map_neg,map_ofNat,map_pow,
      (residue_eq_zero_iff _).mpr hxm,mul_zero,zero_sub,neg_ne_zero]
      using pow_ne_zero 2 ((residue_ne_zero_iff_isUnit _).mpr ha)
  have hprod : c*(-8*x-a^2)∉maximalIdeal R^(r+r+1) := by
    intro hh
    exact hc' ((Ideal.mul_unit_mem_iff_mem _ hu).mp hh)
  have hx4 : x^4∈maximalIdeal R^(r+r+1) := by
    have hp := Ideal.pow_mem_pow hx 4
    rw [←pow_mul] at hp
    exact Ideal.pow_le_pow_right (by omega : r+r+1 ≤ r*4) hp
  intro hh
  apply hprod
  have he : c*(-8*x-a^2)=(x^4-8*c*x-a^2*c)-x^4 := by ring
  rw [he]
  exact (maximalIdeal R^(r+r+1)).sub_mem hh hx4

lemma no_middle_double_x (W : WeierstrassCurve R)
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (r : ℕ) (hr : 0<r)
    (hc : W.a₆∈maximalIdeal R^(r+r)) (hc' : W.a₆∉maximalIdeal R^(r+r+1))
    (x y : R) (hx : x∈maximalIdeal R^r) (hy : y∈maximalIdeal R^r)
    (hP : W.toAffine.Equation x y) (hd : 2*y+W.a₁*x+W.a₃≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  have hclear := cleared_double_x W x y z hd he
  have hdup := NT0187NodalTwo.duplication_numerator W x y hP
  have hfinal : z*(2*y+W.a₁*x)^2=x^4-8*W.a₆*x-W.a₁^2*W.a₆ := by
    dsimp only at hclear hdup
    simp only [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,h2,h3,h4] at hclear hdup
    linear_combination hclear+hdup
  have hD : 2*y+W.a₁*x∈maximalIdeal R^r :=
    (maximalIdeal R^r).add_mem ((maximalIdeal R^r).mul_mem_left 2 hy)
      ((maximalIdeal R^r).mul_mem_left _ hx)
  have hD2 : (2*y+W.a₁*x)^2∈maximalIdeal R^(r+r) := by
    simpa only [pow_two] using NT0187NodalThree.mul_mem_power hD hD
  apply numerator_exact_middle W.a₁ W.a₆ x r hr ha hc hc' hx
  rw [←hfinal]
  have hh := NT0187NodalThree.mul_mem_power (r:=1)
    (by simpa only [pow_one] using hz) hD2
  simpa only [Nat.add_comm 1] using hh
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R)
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (r : ℕ) (hr : 0<r)
    (hc : W.a₆∈maximalIdeal R^(r+r)) (hc' : W.a₆∉maximalIdeal R^(r+r+1))
    (x y : R) (hx : x∈maximalIdeal R^r) (hy : y∈maximalIdeal R^r)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w := by
    apply (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp
    exact hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [WeierstrassCurve.map_a₃,h3,map_zero])
    (by simp only [WeierstrassCurve.map_a₄,h4,map_zero])
    ((residue_eq_zero_iff _).mpr (by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by omega : 1 ≤ r+r) hc)) _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y+W.a₁*x+W.a₃≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_add,map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_middle_double_x W ha h2 h3 h4 r hr hc hc' x y hx hy
      ((Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
        (IsFractionRing.injective R K)).mp hP.1) hd ⟨z,hzm,hcoord.symm⟩


lemma double_above_origin_reduces_nonsingular (W : WeierstrassCurve R)
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (r : ℕ) (hr : 0<r)
    (hc : W.a₆∈maximalIdeal R^(r+r)) (hc' : W.a₆∉maximalIdeal R^(r+r+1))
    (x y : R) (hx : x∈maximalIdeal R^r) (hy : y∈maximalIdeal R^r)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact doubled_integral_point_nonsingular W ha h2 h3 h4 r hr hc hc'
      x y hx hy hP z w hQ' he'


end NT0187NodalMiddle

namespace NT0187NodalFinite
variable {G : Type*} [AddCommGroup G]
lemma uniform_multiple_of_finite_labels (H : AddSubgroup G)
    {I : Type*} [Finite I] (B : G → I → Prop)
    (hcover : ∀ P : G, P∈H ∨ ∃ i, B P i)
    (hlabel : ∀ P Q i, B P i → B Q i → 2 • (P-Q)∈H) :
    ∃ e : ℕ, 0<e ∧ ∀ P : G, e • P∈H := by
  classical
  let q : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let f : G →+ G ⧸ H := 2 • q
  let J := {i : I // ∃ P : G, B P i}
  let repr : J → G := fun i => Classical.choose i.2
  have hrepr (i : J) : B (repr i) i.1 := Classical.choose_spec i.2
  have hfinite : (f.range : Set (G ⧸ H)).Finite := by
    apply (Set.Finite.union (Set.finite_singleton 0) (Set.finite_range (fun i : J => f (repr i)))).subset
    rintro _ ⟨P,rfl⟩
    rcases hcover P with hP | ⟨i,hi⟩
    · left
      have hq : q P=0 := (QuotientAddGroup.eq_zero_iff _).mpr hP
      change 2 • q P=0
      rw [hq,smul_zero]
    · right
      let j : J := ⟨i,P,hi⟩
      refine ⟨j,?_⟩
      apply sub_eq_zero.mp
      have hh := hlabel (repr j) P i (hrepr j) hi
      have hq : q (2 • (repr j-P))=0 := (QuotientAddGroup.eq_zero_iff _).mpr hh
      simpa only [map_nsmul,map_sub,nsmul_sub] using hq
  letI : Finite f.range := hfinite.to_subtype
  let e := Nat.card f.range
  have he : 0<e := Nat.card_pos
  refine ⟨e*2,Nat.mul_pos he (by norm_num),?_⟩
  intro P
  have hz : e • (⟨f P,⟨P,rfl⟩⟩ : f.range)=0 := card_nsmul_eq_zero'
  have hz' : e • f P=0 := congrArg (fun x : f.range => (x : G ⧸ H)) hz
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q ((e*2) • P)=0
  rw [map_nsmul,mul_nsmul]
  change e • (2 • q P)=0 at hz'
  rw [smul_comm e 2] at hz'
  exact hz'
end NT0187NodalFinite

namespace NT0187NodalComponents
open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
noncomputable local instance : DecidableEq K := Classical.decEq _

def BranchData (W : WeierstrassCurve A)
    (P : (W.map (algebraMap A K)).toAffine.Point) (r s : ℕ) : Prop :=
  ∃ x y g : A, ∃ hP : (W.map (algebraMap A K)).toAffine.Nonsingular
      (algebraMap A K x) (algebraMap A K y),
    P=Point.some _ _ hP ∧ g∈maximalIdeal A ∧ 0<r ∧ 0<s ∧
    (y-x*g)*(y+x*(W.a₁+g))=W.a₆ ∧
    y-x*g∈maximalIdeal A^r ∧ y-x*g∉maximalIdeal A^(r+1) ∧
    y+x*(W.a₁+g)∈maximalIdeal A^s ∧ y+x*(W.a₁+g)∉maximalIdeal A^(s+1)

lemma depth_of_addVal (x : A) (r : ℕ) (hr : IsDiscreteValuationRing.addVal A x=r) :
    x∈maximalIdeal A^r ∧ x∉maximalIdeal A^(r+1) := by
  constructor
  · rw [NT0187NodalThree.mem_pow_iff_addVal,hr]
  · intro hh
    have he := (NT0187NodalThree.mem_pow_iff_addVal x (r+1)).mp hh
    rw [hr] at he
    have he' : r+1 ≤ r := by exact_mod_cast he
    omega

lemma same_label_doubled_difference (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal A)
    (P Q : (W.map (algebraMap A K)).toAffine.Point) (r s : ℕ)
    (hP : BranchData A W P r s) (hQ : BranchData A W Q r s) :
    2 • (P-Q)∈nonsingularReductionSubgroup A W := by
  rcases hP with ⟨x₁,y₁,g₁,hP,rfl,hg₁,hr,hs,hc₁,hu₁,hu₁',hv₁,hv₁'⟩
  rcases hQ with ⟨x₂,y₂,g₂,hQ,rfl,hg₂,_,_,hc₂,hu₂,hu₂',hv₂,hv₂'⟩
  by_cases hrs : r=s
  · subst s
    have hc : W.a₆∈maximalIdeal A^(r+r) := by
      rw [←hc₁]
      exact NT0187NodalThree.mul_mem_power hu₁ hv₁
    have hc' : W.a₆∉maximalIdeal A^(r+r+1) := by
      rw [←hc₁]
      exact NT0187NodalThree.mul_not_mem_next _ _ r r hu₁ hu₁' hv₁ hv₁'
    have hx₁ := NT0187NodalCoset.branch_x_mem W.a₁ x₁ y₁ g₁ ha hg₁ r hu₁ hv₁
    have hx₂ := NT0187NodalCoset.branch_x_mem W.a₁ x₂ y₂ g₂ ha hg₂ r hu₂ hv₂
    have hy₁ : y₁∈maximalIdeal A^r := by
      have he : y₁=(y₁-x₁*g₁)+x₁*g₁ := by ring
      rw [he]
      exact (maximalIdeal A^r).add_mem hu₁ ((maximalIdeal A^r).mul_mem_right _ hx₁)
    have hy₂ : y₂∈maximalIdeal A^r := by
      have he : y₂=(y₂-x₂*g₂)+x₂*g₂ := by ring
      rw [he]
      exact (maximalIdeal A^r).add_mem hu₂ ((maximalIdeal A^r).mul_mem_right _ hx₂)
    have hp : 2 • Point.some _ _ hP∈nonsingularReductionSubgroup A W :=
      NT0187NodalMiddle.double_above_origin_reduces_nonsingular
        W ha h2 h3 h4 r hr hc hc' x₁ y₁ hx₁ hy₁ hP
    have hq : 2 • Point.some _ _ hQ∈nonsingularReductionSubgroup A W :=
      NT0187NodalMiddle.double_above_origin_reduces_nonsingular
        W ha h2 h3 h4 r hr hc hc' x₂ y₂ hx₂ hy₂ hQ
    rw [nsmul_sub]
    exact (nonsingularReductionSubgroup A W).sub_mem hp hq
  · exact (nonsingularReductionSubgroup A W).nsmul_mem
      (NT0187NodalCoset.same_noncentral_branch_difference
        W ha h2 h3 h4 h6 x₁ y₁ x₂ y₂ g₁ g₂ hg₁ hg₂ hP hQ r s hr hs hrs
        hu₁ hu₁' hu₂ hu₂' hv₁ hv₁' hv₂ hv₂') 2

lemma branch_data_of_singular (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal A) (h6' : W.a₆≠0)
    (hroot : ∀ x : A, x∈maximalIdeal A → ∃ g : A,
      g∈maximalIdeal A ∧ g^2+W.a₁*g-x=0 ∧ IsUnit (2*g+W.a₁))
    (P : (W.map (algebraMap A K)).toAffine.Point)
    (hP : P∉nonsingularReductionSubgroup A W) :
    ∃ r s : ℕ, r+s=(IsDiscreteValuationRing.addVal A W.a₆).toNat ∧ BranchData A W P r s := by
  have hn : P∉formalKernel A W := fun hh => hP (formalKernel_le_reduction_domain A W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel A W hn
  subst P
  have hns : ¬(W.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y) :=
    fun hh => hP (reduction_domain_some A W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap A K) x y
      (IsFractionRing.injective A K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue A))
    (by simp only [WeierstrassCurve.map_a₃,h3,map_zero])
    (by simp only [WeierstrassCurve.map_a₄,h4,map_zero])
    ((residue_eq_zero_iff _).mpr h6) _ _ (heq.map (residue A)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  obtain ⟨g,hgm,hg,hgu⟩ := hroot x hxm
  obtain ⟨u,v,hu,hv,huv,hd,hdu⟩ :=
    NT0187NodalHensel.branch_factorization W h2 h3 h4 x y g hxm hym hgm hg hgu heq
  have hactual : (y-x*g)*(y+x*(W.a₁+g))=W.a₆ := by
    rw [Affine.equation_iff] at heq
    simp only [h2,h3,h4] at heq
    linear_combination heq-x^2*hg
  have hum : y-x*g∈maximalIdeal A :=
    (maximalIdeal A).sub_mem hym ((maximalIdeal A).mul_mem_right _ hxm)
  have hvm : y+x*(W.a₁+g)∈maximalIdeal A :=
    (maximalIdeal A).add_mem hym ((maximalIdeal A).mul_mem_right _ hxm)
  obtain ⟨r,s,hr,hs,hrs,hur,hvs⟩ := NT0187NodalHensel.branch_positive_orders
    (y-x*g) (y+x*(W.a₁+g)) W.a₆ hum hvm h6' hactual
  obtain ⟨hurm,hurm'⟩ := depth_of_addVal A _ r hur
  obtain ⟨hvsm,hvsm'⟩ := depth_of_addVal A _ s hvs
  exact ⟨r,s,hrs,x,y,g,h,rfl,hgm,hr,hs,hactual,hurm,hurm',hvsm,hvsm'⟩

lemma uniform_multiple (W : WeierstrassCurve A)
    [(W.map (algebraMap A K)).IsElliptic]
    (ha : IsUnit W.a₁) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal A) (h6' : W.a₆≠0)
    (hroot : ∀ x : A, x∈maximalIdeal A → ∃ g : A,
      g∈maximalIdeal A ∧ g^2+W.a₁*g-x=0 ∧ IsUnit (2*g+W.a₁)) :
    ∃ e : ℕ, 0<e ∧ ∀ P : (W.map (algebraMap A K)).toAffine.Point,
      e • P∈nonsingularReductionSubgroup A W := by
  let d := (IsDiscreteValuationRing.addVal A W.a₆).toNat
  let I := Fin (d+1) × Fin (d+1)
  let B := fun (P : (W.map (algebraMap A K)).toAffine.Point) (i : I) =>
    BranchData A W P i.1.val i.2.val
  apply NT0187NodalFinite.uniform_multiple_of_finite_labels (nonsingularReductionSubgroup A W) B
  · intro P
    by_cases hp : P∈nonsingularReductionSubgroup A W
    · exact Or.inl hp
    obtain ⟨r,s,hrs,hb⟩ := branch_data_of_singular A W ha h2 h3 h4 h6 h6' hroot P hp
    have hrs' : r+s=d := hrs
    refine Or.inr ⟨(⟨r,by omega⟩,⟨s,by omega⟩),hb⟩
  · intro P Q i hP hQ
    exact same_label_doubled_difference A W ha h2 h3 h4 h6 P Q i.1.val i.2.val hP hQ
end NT0187NodalComponents

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F := (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
set_option maxHeartbeats 1600000 in
include hO in
lemma split_nodal_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hb : IsUnit W.b₂) (h3 : W.a₃=0) (h4 : W.a₄=0)
    (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  obtain ⟨s,ha,h2,h3',h4',h6'⟩ := NT0187NodalHensel.exact_split_inertia_form O hO W hb h3 h4 h6
  let D : VariableChange A := VariableChange.mk 1 0 s 0
  let V := D • W.map f
  change IsUnit V.a₁ at ha
  change V.a₂=0 at h2
  change V.a₃=0 at h3'
  change V.a₄=0 at h4'
  change V.a₆∈maximalIdeal A at h6'
  have he : (D.map (algebraMap A J)) • ((W.map f).map (algebraMap A J)) =
      V.map (algebraMap A J) := (W.map f).map_variableChange _ D
  letI : (V.map (algebraMap A J)).IsElliptic := by rw [←he]; infer_instance
  have hv6 : V.a₆≠0 := by
    intro hz
    have hd0 : V.Δ=0 := by
      simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
        WeierstrassCurve.b₈,h3',h4',hz]
      ring
    have hh := (V.map (algebraMap A J)).isUnit_Δ.ne_zero
    rw [WeierstrassCurve.map_Δ,hd0,map_zero] at hh
    exact hh rfl
  have hroot (x : A) (hx : x∈maximalIdeal A) : ∃ g : A,
      g∈maximalIdeal A ∧ g^2+V.a₁*g-x=0 ∧ IsUnit (2*g+V.a₁) :=
    NT0187NodalHensel.small_root_inertia O V.a₁ x ha hx
  obtain ⟨e,hepos,hmul⟩ := NT0187NodalComponents.uniform_multiple A V ha h2 h3' h4' h6' hv6 hroot
  let q := ((Affine.Point.equivOfEq he.symm).trans
    (Affine.Point.equivVariableChange ((W.map f).map (algebraMap A J)).toAffine
      (D.map (algebraMap A J)))).trans (integralFixedEquiv O hO W)
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A V
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H e hepos
  · intro P
    change q.symm (e • P)∈HJ
    rw [map_nsmul]
    exact hmul (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    have hs : (V.map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ]
      apply (residue_eq_zero_iff _).mpr
      have hd0 : V.Δ=(-V.b₂^3-432*V.a₆)*V.a₆ := by
        simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
          WeierstrassCurve.b₆,WeierstrassCurve.b₈,h3',h4']
        ring
      rw [hd0]
      exact (maximalIdeal A).mul_mem_left _ h6'
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A V hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:(V.map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound

include hO in
lemma nodal_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K]) (hc4 : IsUnit W.c₄) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨C,hCu,h3,h4,h6,hb⟩ := NT0187NodalHensel.base_exact_nodal_form W hd hc4
  let V := C • W
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  obtain ⟨c,hc⟩ := split_nodal_fixed_torsion_linear O hO V hb h3 h4 h6
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_not_nodal (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) (W.map (algebraMap 𝒪[K] K)) O m) :
    W.c₄∈maximalIdeal 𝒪[K] := by
  by_contra hc4
  have hc4u : IsUnit W.c₄ := by
    by_contra hh
    exact hc4 ((mem_maximalIdeal W.c₄).mpr hh)
  obtain ⟨c,hc⟩ := nodal_fixed_torsion_linear O hO W hd hc4u
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial _ O m htriv,
    NT0187.torsion_card _ m hm1 hadm] at hb
  nlinarith
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
include hO in
lemma multiplicative_model_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (hmult : HasMultiplicativeReduction 𝒪[K] E) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  letI := hmult.toIsMinimal
  let W := E.integralModel 𝒪[K]
  have he : W.map (algebraMap 𝒪[K] K)=E := E.baseChange_integralModel_eq 𝒪[K]
  letI : (W.map (algebraMap 𝒪[K] K)).IsElliptic := he.symm ▸ inferInstance
  have hd : W.Δ∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.Δ).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).Δ) < 1
    rw [integralModel_Δ_eq]
    exact hmult.badReduction
  have hc : IsUnit W.c₄ := by
    by_contra hn
    have hm := (mem_maximalIdeal W.c₄).mpr hn
    have hv := (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.c₄).mpr hm
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).c₄) < 1 at hv
    rw [integralModel_c₄_eq,hmult.multiplicativeReduction] at hv
    exact (lt_irrefl _ hv)
  simpa only [he] using nodal_fixed_torsion_linear O hO W hd hc

include hO in
lemma multiplicative_minimal_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (hmult : HasMultiplicativeReduction 𝒪[K] (E.minimal 𝒪[K])) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  let D := (E.exists_isMinimal 𝒪[K]).choose
  letI : (E.minimal 𝒪[K]).IsElliptic := by
    change (D • E).IsElliptic
    infer_instance
  obtain ⟨c,hc⟩ := multiplicative_model_bound O hO (E.minimal 𝒪[K]) hmult
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O E D m]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_not_multiplicative (E : WeierstrassCurve K) [E.IsElliptic]
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    ¬HasMultiplicativeReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  intro hmult
  obtain ⟨c,hc⟩ := multiplicative_minimal_bound O hO E hmult
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial E O m htriv,
    NT0187.torsion_card E m hm1 hadm] at hb
  nlinarith

include hO in
lemma unbounded_torsion_good_of_two_three_units (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K])) (h3 : IsUnit (3:𝒪[K]))
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    HasGoodReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  rcases unbounded_torsion_good_or_multiplicative O hO E h2 h3 hu with hg | hm
  · exact hg
  · exact (unbounded_torsion_not_multiplicative O hO E hu hm).elim

include hO in
lemma unbounded_torsion_bad_is_wild_additive (E : WeierstrassCurve K) [E.IsElliptic]
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m)
    (hbad : ¬HasGoodReduction 𝒪[K] (E.minimal 𝒪[K])) :
    HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K]) ∧
      ¬(IsUnit (2:𝒪[K]) ∧ IsUnit (3:𝒪[K])) := by
  constructor
  · rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (R:=𝒪[K]) (W:=E.minimal 𝒪[K]) with hg | hm | ha
    · exact (hbad hg).elim
    · exact (unbounded_torsion_not_multiplicative O hO E hu hm).elim
    · exact ha
  · rintro ⟨h2,h3⟩
    exact hbad (unbounded_torsion_good_of_two_three_units O hO E h2 h3 hu)
end
end NT0187CuspFixedBound

/- General exceptional-cubic calculations retaining a2. Adapted from the
short-model calculations above, originally adapted from Vasily Ilin (2026),
Apache-2.0, MazurTorsion/EllipticCurve/TateStarSimpleRoot.lean. -/
namespace NT0187LongStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma equation (W : WeierstrassCurve R) [W.IsCharNeTwoNF] (x y : R)
    (he : W.toAffine.Equation x y) : y^2=x^3+W.a₂*x^2+W.a₄*x+W.a₆ := by
  simpa only [Affine.equation_iff,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,
    zero_mul,zero_add,add_zero] using he

lemma y_mem_square (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R^3) (x y : R)
    (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : y∈maximalIdeal R^2 := by
  apply NT0187DepthSix.lift_square_depth 1 y (by simpa only [pow_one] using hy)
  have hxx : x^2∈maximalIdeal R^2 := Ideal.pow_mem_pow hx 2
  have hx3 : x^3∈maximalIdeal R^3 := Ideal.pow_mem_pow hx 3
  have h2x : W.a₂*x^2∈maximalIdeal R^3 := by
    simpa only [pow_succ',pow_one] using Ideal.mul_mem_mul h2 hxx
  have h4x : W.a₄*x∈maximalIdeal R^3 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h4 hx
  rw [equation W x y he]
  exact (maximalIdeal R^3).add_mem ((maximalIdeal R^3).add_mem
    ((maximalIdeal R^3).add_mem hx3 h2x) h4x) h6

lemma exceptional_root (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (π X A B C x y : R) (hπ : Irreducible π) (hx : x=π*X)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hy : y∈maximalIdeal R^2) (he : W.toAffine.Equation x y) :
    (residue R X)^3+residue R A*(residue R X)^2+
      residue R B*residue R X+residue R C=0 := by
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy
  obtain ⟨Y,hY⟩ := hy
  have heq := equation W x y he
  have hfact : π^3*(X^3+A*X^2+B*X+C-π*Y^2)=0 := by
    rw [hx,hY,h2,h4,h6] at heq
    linear_combination -heq
  have hquot := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 3 hπ.ne_zero)
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hh := congrArg (residue R) hquot
  simpa only [map_sub,map_mul,map_pow,map_add,map_zero,hπ0,zero_mul,sub_zero] using hh

lemma tangent_not_mem_cube (W : WeierstrassCurve R) (π X A B : R)
    (hπ : Irreducible π) (x : R) (hx : x=π*X)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B)
    (hs : residue R (3*X^2+2*A*X+B)≠0) :
    3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^3 := by
  intro hn
  have hd : π^3∣π^2*(3*X^2+2*A*X+B) := by
    rw [←Ideal.mem_span_singleton,←Ideal.span_singleton_pow,←hπ.maximalIdeal_eq]
    convert hn using 1 <;> rw [hx,h2,h4] <;> ring
  have hdiv : π∣3*X^2+2*A*X+B := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)).mp
    simpa only [←pow_succ] using hd
  exact hs ((residue_eq_zero_iff _).mpr (by
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
    exact hdiv))

lemma integral_double_slope (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (x y z : R) (hx : x∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (h2 : W.a₂∈maximalIdeal R)
    (hd : 2*y≠0)
    (he : algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y))) :
    ∃ t : R, t∈maximalIdeal R ∧ z=t^2-W.a₂-2*x ∧
      (2*y)*t=3*x^2+2*W.a₂*x+W.a₄ := by
  let N := 3*x^2+2*W.a₂*x+W.a₄
  let D := 2*y
  let s : K := algebraMap R K N/algebraMap R K D
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope
      (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,
        map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y)=0
      simp only [map_mul,map_ofNat]
      dsimp [Affine.negY,WeierstrassCurve.map] at heq
      simp only [W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,map_zero,zero_mul,sub_zero] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K (0:R)*s-algebraMap R K (W.a₂+2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      W.a₁_of_isCharNeTwoNF,map_zero] at he
    simp only [map_zero,map_add,map_mul,map_ofNat]
    linear_combination -he
  obtain ⟨t,ht,hmt⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    0 (W.a₂+2*x) z (Ideal.zero_mem _)
      ((maximalIdeal R).add_mem h2 ((maximalIdeal R).mul_mem_left 2 hx)) hz s hs
  refine ⟨t,hmt,?_,?_⟩
  · apply IsFractionRing.injective R K
    rw [map_sub,map_sub,map_pow,map_mul,map_ofNat,ht]
    simpa only [map_zero,zero_mul,add_zero,map_add,map_mul,map_ofNat,sub_add_eq_sub_sub] using hs.symm
  · apply IsFractionRing.injective R K
    rw [map_mul,ht]
    change algebraMap R K D*(algebraMap R K N/algebraMap R K D)=algebraMap R K N
    exact mul_div_cancel₀ _ hdK

lemma no_double_x_in_maximal (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (x y : R) (hx : x∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (hy : 2*y∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^(n+1)) (hd : 2*y≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  obtain ⟨t,ht,hzt,hNt⟩ := integral_double_slope W x y z hx hz h2 hd he
  apply hN
  rw [←hNt,pow_succ]
  exact Ideal.mul_mem_mul hy ht

lemma derivative_at_third_root {k : Type*} [Field k] (a b t : k)
    (hd : 3*t^2+2*a*t+b=0) :
    3*(-a-2*t)^2+2*a*(-a-2*t)+b=(a+3*t)^2 := by
  linear_combination hd

lemma third_root_simple {k : Type*} [Field k] (a b t : k)
    (hd : 3*t^2+2*a*t+b=0) (hnt : a+3*t≠0) :
    3*(-a-2*t)^2+2*a*(-a-2*t)+b≠0 := by
  rw [derivative_at_third_root a b t hd]
  exact pow_ne_zero 2 hnt
end NT0187LongStar

namespace NT0187LongStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈(maximalIdeal R)^2)
    (hN : 3*x^2+2*W.a₂*x+W.a₄∉(maximalIdeal R)^3)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_mul,map_ofNat,map_zero] at hh
      dsimp [Affine.negY,WeierstrassCurve.map]
      simp only [W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,map_zero,zero_mul,sub_zero]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_double_x_in_maximal W 2 x y hx h2 ((maximalIdeal R^2).mul_mem_left 2 hy)
      hN hd ⟨z,hzm,hcoord.symm⟩

lemma double_reduces_nonsingular (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R^2)
    (hN : 3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^3)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact doubled_integral_point_nonsingular W h2 h4 h6 x y hx hy hN hP z w hQ' he'

lemma integral_slope_of_double (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (x y z w : R) (hx : x∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (h2 : W.a₂∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • Point.some _ _ hP=Point.some _ _ hQ) :
    ∃ t : R, t∈maximalIdeal R ∧ z=t^2-W.a₂-2*x := by
  have hneg : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hneg
    rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  have hd : 2*y≠0 := by
    intro hh
    apply hneg
    have heq := congrArg (algebraMap R K) hh
    simp only [map_mul,map_ofNat,map_zero] at heq
    dsimp only [Affine.negY]
    simp only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,
      W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,map_zero,zero_mul,sub_zero]
    linear_combination heq
  rw [two_nsmul,Point.add_of_Y_ne hneg] at he
  have hcoord := (Point.some.inj he).1
  obtain ⟨t,ht,hzt,_⟩ := integral_double_slope W x y z hx hz h2 hd hcoord.symm
  exact ⟨t,ht,hzt⟩
end NT0187LongStar

namespace NT0187LongStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma coefficient_depths (W : WeierstrassCurve R) (π A B C : R)
    (hπ : Irreducible π) (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C) :
    W.a₂∈maximalIdeal R ∧ W.a₄∈maximalIdeal R^2 ∧ W.a₆∈maximalIdeal R^3 := by
  refine ⟨?_,?_,?_⟩
  · rw [h2]; exact (maximalIdeal R).mul_mem_right _ hπ.not_isUnit
  · rw [h4]; exact (maximalIdeal R^2).mul_mem_right _ (Ideal.pow_mem_pow hπ.not_isUnit 2)
  · rw [h6]; exact (maximalIdeal R^3).mul_mem_right _ (Ideal.pow_mem_pow hπ.not_isUnit 3)

lemma four_mem_of_double_root (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (π A B C X x y : R) (hπ : Irreducible π) (hx : x=π*X)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hder : 3*(residue R X)^2+2*residue R A*residue R X+residue R B=0)
    (hnt : residue R A+3*residue R X≠0)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    4 • Point.some _ _ hP∈nonsingularReductionSubgroup R W := by
  let P := Point.some _ _ hP
  by_cases hd : 2 • P∈nonsingularReductionSubgroup R W
  · have hh := (nonsingularReductionSubgroup R W).nsmul_mem hd 2
    simpa only [←mul_nsmul] using hh
  have hnotformal : 2 • P∉formalKernel R W :=
    fun hh => hd (formalKernel_le_reduction_domain R W hh)
  obtain ⟨z,w,hQ,he⟩ := integral_rep_of_not_formalKernel R W hnotformal
  obtain ⟨h2m,h4sq,h6c⟩ := coefficient_depths R W π A B C hπ h2 h4 h6
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
    intro hh
    exact hd (he ▸ reduction_domain_some R W z w hQ hh)
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz0,hw0⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue R)) hns
  have hzm := (residue_eq_zero_iff _).mp hz0
  have hwm := (residue_eq_zero_iff _).mp hw0
  have hxm : x∈maximalIdeal R := by
    rw [hx]; exact (maximalIdeal R).mul_mem_right X hπ.not_isUnit
  obtain ⟨t,ht,hzt⟩ := integral_slope_of_double W x y z w hxm hzm h2m hP hQ he
  obtain ⟨T,hT⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ ht)
  let Z := π*T^2-A-2*X
  have hz : z=π*Z := by rw [hzt,hT,hx,h2]; dsimp [Z]; ring
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hZ : residue R Z= -residue R A-2*residue R X := by
    simp only [Z,map_sub,map_mul,map_pow,map_ofNat,hπ0,zero_mul,zero_sub]
  have hNZ : residue R (3*Z^2+2*A*Z+B)≠0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hZ] using
      third_root_simple (residue R A) (residue R B) (residue R X) hder hnt
  have hw2 := y_mem_square W h2m h4sq h6c z w hzm hwm heq
  have hN := tangent_not_mem_cube W π Z A B hπ z hz h2 h4 hNZ
  have hfour : 2 • Point.some _ _ hQ∈nonsingularReductionSubgroup R W :=
    double_reduces_nonsingular W h2m h4m h6m z w hzm hw2 hN hQ
  rw [←he] at hfour
  simpa only [←mul_nsmul] using hfour

lemma all_four_of_nontriple (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (π A B C : R) (hπ : Irreducible π)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hnt : ∀ t : ResidueField R,
      t^3+residue R A*t^2+residue R B*t+residue R C=0 →
      3*t^2+2*residue R A*t+residue R B=0 → residue R A+3*t≠0)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    4 • P∈nonsingularReductionSubgroup R W := by
  obtain ⟨h2m,h4sq,h6c⟩ := coefficient_depths R W π A B C hπ h2 h4 h6
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  by_cases hP : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hP 4
  have hnotformal : P∉formalKernel R W :=
    fun hh => hP (formalKernel_le_reduction_domain R W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel R W hnotformal
  subst P
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) :=
    fun hh => hP (reduction_domain_some R W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue R)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hy2 := y_mem_square W h2m h4sq h6c x y hxm hym heq
  obtain ⟨X,hX⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hxm)
  have hroot := exceptional_root W π X A B C x y hπ hX h2 h4 h6 hy2 heq
  by_cases hder : 3*(residue R X)^2+2*residue R A*residue R X+residue R B=0
  · exact four_mem_of_double_root R W π A B C X x y hπ hX h2 h4 h6 hder
      (hnt _ hroot hder) h
  · have hN : 3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^3 :=
      tangent_not_mem_cube W π X A B hπ x hX h2 h4 (by
        simpa only [map_add,map_mul,map_pow,map_ofNat] using hder)
    have hh : 2 • Point.some _ _ h∈nonsingularReductionSubgroup R W :=
      double_reduces_nonsingular W h2m h4m h6m x y hxm hy2 hN h
    have hf := (nonsingularReductionSubgroup R W).nsmul_mem hh 2
    simpa only [←mul_nsmul] using hf
end NT0187LongStar

namespace NT0187LongStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma triple_coefficients {k : Type*} [Field k] (a b c t : k)
    (hr : t^3+a*t^2+b*t+c=0) (hd : 3*t^2+2*a*t+b=0) (ht : a+3*t=0) :
    a= -3*t ∧ b=3*t^2 ∧ c= -t^3 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination ht
  · linear_combination hd-2*t*ht
  · linear_combination hr-t*hd+t^2*ht

lemma triple_translation (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (π A B C r : R) (hπ : Irreducible π)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hr : (residue R r)^3+residue R A*(residue R r)^2+
      residue R B*residue R r+residue R C=0)
    (hd : 3*(residue R r)^2+2*residue R A*residue R r+residue R B=0)
    (ht : residue R A+3*residue R r=0) :
    let V := VariableChange.mk 1 (π*r) 0 0 • W
    V.IsCharNeTwoNF ∧ V.a₂∈maximalIdeal R^2 ∧ V.a₄∈maximalIdeal R^3 ∧
      V.a₆∈maximalIdeal R^4 := by
  let V := VariableChange.mk 1 (π*r) 0 0 • W
  have hv1 : V.a₁=0 := by simp [V,variableChange_a₁,W.a₁_of_isCharNeTwoNF]
  have hv3 : V.a₃=0 := by
    simp [V,variableChange_a₃,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF]
  have he2 : V.a₂=π*(A+3*r) := by
    simp only [V,variableChange_a₂,Units.val_one,inv_one,one_pow,one_mul,h2]
    ring
  have he4 : V.a₄=π^2*(B+2*A*r+3*r^2) := by
    simp only [V,variableChange_a₄,Units.val_one,inv_one,one_pow,one_mul,h2,h4,
      W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF]
    ring
  have he6 : V.a₆=π^3*(C+B*r+A*r^2+r^3) := by
    simp only [V,variableChange_a₆,Units.val_one,inv_one,one_pow,one_mul,h2,h4,h6,
      W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF]
    ring
  have hm2 : A+3*r∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simpa only [map_add,map_mul,map_ofNat] using ht)
  have hm4 : B+2*A*r+3*r^2∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simp only [map_add,map_mul,map_ofNat,map_pow]
    linear_combination hd)
  have hm6 : C+B*r+A*r^2+r^3∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simp only [map_add,map_mul,map_pow]
    linear_combination hr)
  refine ⟨⟨hv1,hv3⟩,?_,?_,?_⟩
  · rw [he2,pow_two]; exact Ideal.mul_mem_mul hπ.not_isUnit hm2
  · rw [he4,pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 2) hm4
  · rw [he6,pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 3) hm6
end NT0187LongStar

namespace NT0187LongCuspTriple
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma y_not_mem_next (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (hn : 1≤n) (ha2 : W.a₂∈maximalIdeal R^n)
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (h6 : W.a₆∉maximalIdeal R^(2*n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (he : W.toAffine.Equation x y) :
    y∉maximalIdeal R^(n+1) := by
  intro hy
  have hy2 : y^2∈maximalIdeal R^(2*(n+1)) := by
    simpa only [←pow_mul,Nat.mul_comm] using Ideal.pow_mem_pow hy 2
  have hx3 : x^3∈maximalIdeal R^(n*3) := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hx 3
  have ha2x : W.a₂*x^2∈maximalIdeal R^(n*3) := by
    have hx2 : x^2∈maximalIdeal R^(n*2) := by
      simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
    convert NT0187NodalThree.mul_mem_power ha2 hx2 using 1 <;> congr 2 <;> omega
  have ha4x : W.a₄*x∈maximalIdeal R^(2*n+1) := by
    simpa only [show n+1+n=2*n+1 by omega] using NT0187NodalThree.mul_mem_power h4 hx
  have heq := NT0187LongStar.equation W x y he
  have hc : W.a₆=y^2-x^3-W.a₂*x^2-W.a₄*x := by linear_combination -heq
  apply h6
  rw [hc]
  exact (maximalIdeal R^(2*n+1)).sub_mem ((maximalIdeal R^(2*n+1)).sub_mem
    ((maximalIdeal R^(2*n+1)).sub_mem
      (Ideal.pow_le_pow_right (by omega : 2*n+1 ≤ 2*(n+1)) hy2)
      (Ideal.pow_le_pow_right (by omega : 2*n+1 ≤ n*3) hx3))
      (Ideal.pow_le_pow_right (by omega : 2*n+1 ≤ n*3) ha2x)) ha4x

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma slope_eq_of_product (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (x y l : R) (h2 : IsUnit (2:R)) (hy : y≠0)
    (hl : (2*y)*l=3*x^2+2*W.a₂*x+W.a₄) :
    algebraMap R K l=(W.map (algebraMap R K)).toAffine.slope
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have h2K : (2:K)≠0 := by simpa only [map_ofNat] using (h2.map (algebraMap R K)).ne_zero
  have hyK : algebraMap R K y≠0 := by simpa only [map_zero] using (IsFractionRing.injective R K).ne hy
  have hn : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,
      map_zero,zero_mul,sub_zero] at hh
    have he : (2:K)*algebraMap R K y=0 := by linear_combination hh
    exact mul_ne_zero h2K hyK he
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,
    map_zero,zero_mul,zero_add,add_zero,sub_zero,Affine.negY]
  have hd : algebraMap R K y- -algebraMap R K y≠0 := by
    intro hh
    apply mul_ne_zero h2K hyK
    linear_combination hh
  apply (eq_div_iff hd).mpr
  have hh := congrArg (algebraMap R K) hl
  simp only [map_mul,map_add,map_pow,map_ofNat] at hh
  linear_combination hh

lemma tangent_mem_maximal (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (hn : 1≤n) (ha2 : W.a₂∈maximalIdeal R^n)
    (h2 : IsUnit (2:R)) (h4 : W.a₄∈maximalIdeal R^(n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n)
    (hy' : y∉maximalIdeal R^(n+1)) :
    ∃ l : R, l∈maximalIdeal R ∧ algebraMap R K l=
      (W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have hx2 : x^2∈maximalIdeal R^(2*n) := by
    simpa only [←pow_mul,Nat.mul_comm] using Ideal.pow_mem_pow hx 2
  have ha2x : W.a₂*x∈maximalIdeal R^(2*n) := by
    convert NT0187NodalThree.mul_mem_power ha2 hx using 1 <;> congr 2 <;> omega
  have hN : 3*x^2+2*W.a₂*x+W.a₄∈maximalIdeal R^(n+1) := by
    have hfirst := (maximalIdeal R^(n+1)).mul_mem_left 3
      (Ideal.pow_le_pow_right (by omega : n+1 ≤ 2*n) hx2)
    have hsecond : 2*W.a₂*x∈maximalIdeal R^(n+1) := by
      simpa only [mul_assoc] using ((maximalIdeal R^(n+1)).mul_mem_left 2
        (Ideal.pow_le_pow_right (by omega : n+1 ≤ 2*n) ha2x))
    exact (maximalIdeal R^(n+1)).add_mem ((maximalIdeal R^(n+1)).add_mem hfirst hsecond) h4
  obtain ⟨t,ht,het⟩ := NT0187DepthFour.divide_exact_order n y (3*x^2+2*W.a₂*x+W.a₄) hy hy' hN
  obtain ⟨u,hu⟩ := h2
  let l : R := t*↑(u⁻¹)
  refine ⟨l,(maximalIdeal R).mul_mem_right _ ht,?_⟩
  apply slope_eq_of_product W x y l (hu ▸ u.isUnit)
    (by intro hz; apply hy'; rw [hz]; exact Ideal.zero_mem _)
  dsimp only [l]
  rw [←hu]
  calc
    (↑u*y)*(t*↑(u⁻¹)) = (↑u*↑(u⁻¹))*(y*t) := by ring
    _ = _ := by
      simp only [Units.mul_inv,one_mul,het]
      rw [hu]

lemma tripled_integral_point_nonsingular (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (ha2 : W.a₂∈maximalIdeal R^n) (h2 : IsUnit (2 : R)) (h4 : W.a₄∈maximalIdeal R^(n+1))
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉maximalIdeal R^(2*n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    [(W.map (algebraMap R K)).IsElliptic]
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 3 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hbad
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp hP.1
  have hy2 := y_not_mem_next W n hn ha2 h4 h6c x y hx heq
  obtain ⟨l,hl,hls⟩ := tangent_mem_maximal (K:=K) W n hn ha2 h2 h4 x y hx hy hy2
  let xD := l^2-W.a₂-2*x
  let yD := l*(x-xD)-y
  have hl2 : l^2∈maximalIdeal R^n := Ideal.pow_le_pow_right hn2 (Ideal.pow_mem_pow hl 2)
  have hxD : xD∈maximalIdeal R^n := (maximalIdeal R^n).sub_mem
    ((maximalIdeal R^n).sub_mem hl2 ha2) ((maximalIdeal R^n).mul_mem_left 2 hx)
  have hcorr : yD+y∈maximalIdeal R^(n+1) := by
    have hh := Ideal.mul_mem_mul hl ((maximalIdeal R^n).sub_mem hx hxD)
    simpa only [yD,sub_add_cancel,←pow_succ',pow_one,Nat.add_comm 1] using hh
  have h2y : 2*y∉maximalIdeal R^(n+1) := by
    intro hh
    obtain ⟨u,hu⟩ := h2
    apply hy2
    have hm := (maximalIdeal R^(n+1)).mul_mem_left (↑(u⁻¹)) hh
    have hid : ↑(u⁻¹)*(2*y)=y := by rw [←hu]; simp [←mul_assoc]
    rwa [hid] at hm
  have hdy : yD-y∉maximalIdeal R^(n+1) := by
    intro hh
    apply h2y
    have hm := (maximalIdeal R^(n+1)).sub_mem hcorr hh
    have hid : (yD+y)-(yD-y)=2*y := by ring
    rwa [hid] at hm
  have hdyne : algebraMap R K yD≠algebraMap R K y := by
    intro hh
    have hyD : yD=y := (IsFractionRing.injective R K) hh
    exact hdy (by rw [hyD,sub_self]; exact (maximalIdeal R^(n+1)).zero_mem)
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    apply h2y
    have hh' : 2*y=0 := by
      apply IsFractionRing.injective R K
      simp only [Affine.negY,map_a₁,map_a₃,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,
        map_zero,zero_mul,sub_zero] at hh
      simp only [map_mul,map_ofNat,map_zero]
      linear_combination hh
    rw [hh']
    exact (maximalIdeal R^(n+1)).zero_mem
  have hX : algebraMap R K xD=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x) (algebraMap R K x)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [xD,map_sub,map_pow,map_mul,map_ofNat,←hls,Affine.addX,map_a₁,map_a₂,
      W.a₁_of_isCharNeTwoNF,map_zero,zero_mul,add_zero,sub_zero]
    ring
  have hY : algebraMap R K yD=(W.map (algebraMap R K)).toAffine.addY
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [yD,map_sub,map_mul,hX,hls,Affine.addY,Affine.negAddY,Affine.negY,
      map_a₁,map_a₃,W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,map_zero,zero_mul,sub_zero]
    ring
  have hD : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K xD) (algebraMap R K yD) := by
    rw [hX,hY]
    exact Affine.nonsingular_add hP hP (fun hh => hnonvert hh.2)
  have heD : 2 • (Point.some _ _ hP) = Point.some _ _ hD := by
    rw [two_nsmul,Point.add_of_Y_ne hnonvert,Point.some.injEq]
    exact ⟨hX.symm,hY.symm⟩
  have he3 : Point.some _ _ hP + Point.some _ _ hD = Point.some _ _ hQ := by
    rw [←heD]
    simpa only [show (3 : ℕ)=1+2 from rfl,add_nsmul,one_nsmul] using he
  have hxx : algebraMap R K x≠algebraMap R K xD := by
    intro hh
    rcases (W.map (algebraMap R K)).toAffine.Y_eq_of_X_eq hP.1 hD.1 hh with hh'|hh'
    · exact hdyne hh'.symm
    · rw [Point.add_of_Y_eq hh hh'] at he3
      exact Point.some_ne_zero hQ he3.symm
  have hesum := he3
  rw [Point.add_of_X_ne hxx] at hesum
  have hecoord := (Point.some.inj hesum).1
  have heqQ : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : n+1≠0)) h4
  obtain ⟨hz,_⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heqQ.map (residue R)) hbad
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  let s := (W.map (algebraMap R K)).toAffine.slope
    (algebraMap R K x) (algebraMap R K xD) (algebraMap R K y) (algebraMap R K yD)
  have hs : s^2+algebraMap R K (0 : R)*s-algebraMap R K (W.a₂+x+xD)=algebraMap R K z := by
    simp only [Affine.addX,map_a₁,map_a₂,W.a₁_of_isCharNeTwoNF,
      map_zero,zero_mul,add_zero,sub_zero] at hecoord
    simp only [map_zero,zero_mul,add_zero,map_add]
    dsimp only [s]
    linear_combination hecoord
  obtain ⟨t,ht,htm⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    (0 : R) (W.a₂+x+xD) z (maximalIdeal R).zero_mem
    (by simpa only [pow_one] using (Ideal.pow_le_pow_right hn
      ((maximalIdeal R^n).add_mem ((maximalIdeal R^n).add_mem ha2 hx) hxD))) hzm s hs
  have hsec : s*(algebraMap R K x-algebraMap R K xD)=
      algebraMap R K y-algebraMap R K yD := by
    dsimp only [s]
    rw [Affine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hrt : t*(x-xD)=y-yD := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_sub,ht] using hsec
  apply hdy
  have hm := Ideal.mul_mem_mul htm ((maximalIdeal R^n).sub_mem hx hxD)
  have hh : yD-y=-(t*(x-xD)) := by linear_combination hrt
  rw [hh]
  exact (maximalIdeal R^(n+1)).neg_mem (by simpa only [←pow_succ',pow_one,Nat.add_comm 1] using hm)

end NT0187LongCuspTriple

namespace NT0187LongCuspDepths
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma lift_power_depth (n k : ℕ) (x : R) (hx : x∈maximalIdeal R^n)
    (hxp : x^k∈maximalIdeal R^(k*n+1)) : x∈maximalIdeal R^(n+1) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx hxp
  obtain ⟨X,hX⟩ := hx
  have hd : π∣X^k := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (k*n) hπ.ne_zero)).mp
    rw [hX,mul_pow,←pow_mul,Nat.mul_comm n k,pow_succ] at hxp
    exact hxp
  have hX0 : (residue R X)^k=0 := by
    rw [←map_pow]
    exact (residue_eq_zero_iff _).mpr (by
      rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton]; exact hd)
  have hXm : X∈maximalIdeal R := (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hX0)
  rw [hX,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit n) hXm

lemma x_mem_square (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^4) (x y : R)
    (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : x∈maximalIdeal R^2 := by
  have hy2 := NT0187LongStar.y_mem_square W
    (by simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) h2)
    (Ideal.pow_le_pow_right (by norm_num : 2≤3) h4)
    (Ideal.pow_le_pow_right (by norm_num : 3≤4) h6) x y hx hy he
  apply lift_power_depth 1 3 x (by simpa only [pow_one] using hx)
  have hy4 : y^2∈maximalIdeal R^4 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hy2 2
  have h2x : W.a₂*x^2∈maximalIdeal R^4 := by
    simpa only [show (2:ℕ)+2=4 by rfl] using
      NT0187NodalThree.mul_mem_power h2 (Ideal.pow_mem_pow hx 2)
  have h4x : W.a₄*x∈maximalIdeal R^4 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h4 hx
  have heq := NT0187LongStar.equation W x y he
  have hh : x^3=y^2-W.a₂*x^2-W.a₄*x-W.a₆ := by linear_combination -heq
  rw [hh]
  exact (maximalIdeal R^4).sub_mem ((maximalIdeal R^4).sub_mem
    ((maximalIdeal R^4).sub_mem hy4 h2x) h4x) h6

lemma y_mem_cube (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^5) (x y : R)
    (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (he : W.toAffine.Equation x y) : y∈maximalIdeal R^3 := by
  apply lift_power_depth 2 2 y hy
  rw [NT0187LongStar.equation W x y he]
  have hx6 : x^3∈maximalIdeal R^6 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hx 3
  have h2x : W.a₂*x^2∈maximalIdeal R^6 := by
    have hx4 : x^2∈maximalIdeal R^4 := by
      simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
    exact NT0187NodalThree.mul_mem_power h2 hx4
  have h4x : W.a₄*x∈maximalIdeal R^5 := NT0187NodalThree.mul_mem_power h4 hx
  exact (maximalIdeal R^5).add_mem ((maximalIdeal R^5).add_mem
    ((maximalIdeal R^5).add_mem
      (Ideal.pow_le_pow_right (by norm_num : 5≤6) hx6)
      (Ideal.pow_le_pow_right (by norm_num : 5≤6) h2x)) h4x) h6

lemma tangent_not_mem_fourth (W : WeierstrassCurve R)
    (h2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∉maximalIdeal R^4)
    (x : R) (hx : x∈maximalIdeal R^2) :
    3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^4 := by
  intro hn
  apply h4
  have hx4 : x^2∈maximalIdeal R^4 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
  have h2x : W.a₂*x∈maximalIdeal R^4 := NT0187NodalThree.mul_mem_power h2 hx
  have he : W.a₄=(3*x^2+2*W.a₂*x+W.a₄)-3*x^2-2*(W.a₂*x) := by ring
  rw [he]
  exact (maximalIdeal R^4).sub_mem
    ((maximalIdeal R^4).sub_mem hn ((maximalIdeal R^4).mul_mem_left 3 hx4))
    ((maximalIdeal R^4).mul_mem_left 2 h2x)

lemma constant_mem_sixth (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (h2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^3)
    (he : W.toAffine.Equation x y) : W.a₆∈maximalIdeal R^6 := by
  have heq := NT0187LongStar.equation W x y he
  have hh : W.a₆=y^2-x^3-W.a₂*x^2-W.a₄*x := by linear_combination -heq
  rw [hh]
  have hy6 : y^2∈maximalIdeal R^6 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hy 2
  have hx6 : x^3∈maximalIdeal R^6 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hx 3
  have hx4 : x^2∈maximalIdeal R^4 := by
    simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
  exact (maximalIdeal R^6).sub_mem ((maximalIdeal R^6).sub_mem
    ((maximalIdeal R^6).sub_mem hy6 hx6) (NT0187NodalThree.mul_mem_power h2 hx4))
    (NT0187NodalThree.mul_mem_power h4 hx)
end NT0187LongCuspDepths

namespace NT0187LongCubicDescent
lemma triple_root_descends {k L : Type*} [Field k] [PerfectField k] [Field L]
    (f : k →+* L) (a b c : k) (t : L)
    (hr : t^3+f a*t^2+f b*t+f c=0)
    (hd : 3*t^2+2*f a*t+f b=0) (ht : f a+3*t=0) :
    ∃ r : k, f r=t ∧ r^3+a*r^2+b*r+c=0 ∧
      3*r^2+2*a*r+b=0 ∧ a+3*r=0 := by
  have hex : ∃ r : k, f r=t := by
    by_cases h3 : (3:k)=0
    · letI : CharP k 3 := (CharP.charP_iff_prime_eq_zero (R:=k) Nat.prime_three).mpr h3
      have h3L : (3:L)=0 := by
        rw [←map_ofNat f 3,h3,map_zero]
      letI : CharP L 3 := (CharP.charP_iff_prime_eq_zero (R:=L) Nat.prime_three).mpr h3L
      have ha : a=0 := f.injective (by simpa only [h3L,zero_mul,add_zero,map_zero] using ht)
      have hb : b=0 := f.injective (by
        simpa only [h3L,ha,map_zero,zero_mul,mul_zero,zero_add] using hd)
      obtain ⟨r,hroot⟩ := surjective_frobenius k 3 (-c)
      have hr' : r^3= -c := hroot
      refine ⟨r,?_⟩
      apply frobenius_inj L 3
      change (f r)^3=t^3
      have hh := congrArg f hr'
      simp only [map_pow,map_neg] at hh
      simp only [ha,hb,map_zero,zero_mul,zero_add,add_zero] at hr
      linear_combination hh-hr
    · have h3L : (3:L)≠0 := by
        simpa only [map_ofNat,map_zero] using f.injective.ne h3
      refine ⟨-a/3,?_⟩
      simp only [map_div₀,map_neg,map_ofNat]
      apply (div_eq_iff h3L).mpr
      linear_combination -ht
  obtain ⟨r,he⟩ := hex
  refine ⟨r,he,?_,?_,?_⟩
  · apply f.injective
    simpa only [map_add,map_mul,map_pow,map_zero,he] using hr
  · apply f.injective
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero,he] using hd
  · apply f.injective
    simpa only [map_add,map_mul,map_ofNat,map_zero,he] using ht
end NT0187LongCubicDescent

namespace NT0187LongCuspComponents
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma singular_rep (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (P : (W.map (algebraMap R K)).toAffine.Point)
    (hp : P∉nonsingularReductionSubgroup R W) :
    ∃ x y : R, ∃ h : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y),
      P=Point.some _ _ h ∧ x∈maximalIdeal R ∧ y∈maximalIdeal R := by
  have hn : P∉formalKernel R W := fun hh => hp (formalKernel_le_reduction_domain R W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel R W hn
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) :=
    fun hh => hp (he ▸ reduction_domain_some R W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hns
  exact ⟨x,y,h,he,(residue_eq_zero_iff _).mp hx,(residue_eq_zero_iff _).mp hy⟩

lemma triple_reduces (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (ha2 : W.a₂∈maximalIdeal R^n) (h2 : IsUnit (2:R))
    (h4 : W.a₄∈maximalIdeal R^(n+1))
    (h6 : W.a₆∈maximalIdeal R) (h6c : W.a₆∉maximalIdeal R^(2*n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (3 • Point.some _ _ hP) := by
  cases he : 3 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 3 • Point.some _ _ hP=Point.some _ _ hQ' := by simpa only [hz,hw] using he
    exact NT0187LongCuspTriple.tripled_integral_point_nonsingular
      W n hn hn2 ha2 h2 h4 h6 h6c x y hx hy hP z w hQ' he'

lemma all_triples (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (ha2 : W.a₂∈maximalIdeal R^n) (h2 : IsUnit (2:R))
    (h4 : W.a₄∈maximalIdeal R^(n+1))
    (h6 : W.a₆∈maximalIdeal R^(2*n)) (h6c : W.a₆∉maximalIdeal R^(2*n+1))
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    3 • P∈nonsingularReductionSubgroup R W := by
  by_cases hp : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hp 3
  have h4m : W.a₄∈maximalIdeal R := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by omega : 1≤n+1) h4
  have h6m : W.a₆∈maximalIdeal R := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (by omega : 1≤2*n) h6
  obtain ⟨x,y,h,rfl,hx,hy⟩ := singular_rep R W h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have hxy : x∈maximalIdeal R^n ∧ y∈maximalIdeal R^n := by
    by_cases he : n=1
    · simpa only [he,pow_one] using And.intro hx hy
    have he : n=2 := by omega
    subst n
    exact ⟨NT0187LongCuspDepths.x_mem_square W ha2 h4 h6 x y hx hy heq,
      NT0187LongStar.y_mem_square W
        (by simpa only [pow_one] using Ideal.pow_le_pow_right (by norm_num : 1≤2) ha2)
        (Ideal.pow_le_pow_right (by norm_num : 2≤3) h4)
        (Ideal.pow_le_pow_right (by norm_num : 3≤4) h6) x y hx hy heq⟩
  exact triple_reduces R W n hn hn2 ha2 h2 h4 h6m h6c x y hxy.1 hxy.2 h

lemma double_integral_of_depth (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (ha2 : W.a₂∈maximalIdeal R)
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^(n+1))
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • Point.some _ _ hP=Point.some _ _ hQ) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hbad
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    (by simp only [map_a₃,W.a₃_of_isCharNeTwoNF,map_zero])
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hbad
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_mul,map_ofNat,map_zero] at hh
      dsimp only [Affine.negY]
      simp only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,
        W.a₁_of_isCharNeTwoNF,W.a₃_of_isCharNeTwoNF,map_zero,zero_mul,sub_zero]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact NT0187LongStar.no_double_x_in_maximal W n x y hx ha2
      ((maximalIdeal R^n).mul_mem_left 2 hy) hN hd ⟨z,hzm,hcoord.symm⟩

lemma double_reduces_of_depth (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    (n : ℕ) (ha2 : W.a₂∈maximalIdeal R)
    (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄∉maximalIdeal R^(n+1))
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP=Point.some _ _ hQ' := by simpa only [hz,hw] using he
    exact double_integral_of_depth R W n ha2 h4 h6 x y hx hy hN hP z w hQ' he'

lemma all_doubles_depth_six (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (ha2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^5) (h4' : W.a₄∉maximalIdeal R^4)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup R W := by
  by_cases hp : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hp 2
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 3≠0)) h4
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 5≠0)) h6
  have h2m : W.a₂∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 2≠0)) ha2
  obtain ⟨x,y,h,rfl,hx,hy⟩ := singular_rep R W h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have hx2 := NT0187LongCuspDepths.x_mem_square W ha2 h4
    (Ideal.pow_le_pow_right (by norm_num : 4≤5) h6) x y hx hy heq
  have hy2 := NT0187LongStar.y_mem_square W h2m
    (Ideal.pow_le_pow_right (by norm_num : 2≤3) h4)
    (Ideal.pow_le_pow_right (by norm_num : 3≤5) h6) x y hx hy heq
  have hy3 := NT0187LongCuspDepths.y_mem_cube W ha2 h4 h6 x y hx2 hy2 heq
  exact double_reduces_of_depth R W 3 h2m h4m h6m x y hx hy3
    (NT0187LongCuspDepths.tangent_not_mem_fourth W ha2 h4' x hx2) h

lemma all_mem_terminal (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (ha2 : W.a₂∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^4)
    (h6 : W.a₆∈maximalIdeal R^5) (h6' : W.a₆∉maximalIdeal R^6)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    P∈nonsingularReductionSubgroup R W := by
  by_contra hp
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 4≠0)) h4
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 5≠0)) h6
  have h2m : W.a₂∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 2≠0)) ha2
  obtain ⟨x,y,h,rfl,hx,hy⟩ := singular_rep R W h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have h4c := Ideal.pow_le_pow_right (by norm_num : 3≤4) h4
  have hx2 := NT0187LongCuspDepths.x_mem_square W ha2 h4c
    (Ideal.pow_le_pow_right (by norm_num : 4≤5) h6) x y hx hy heq
  have hy2 := NT0187LongStar.y_mem_square W h2m
    (Ideal.pow_le_pow_right (by norm_num : 2≤4) h4)
    (Ideal.pow_le_pow_right (by norm_num : 3≤5) h6) x y hx hy heq
  have hy3 := NT0187LongCuspDepths.y_mem_cube W ha2 h4c h6 x y hx2 hy2 heq
  exact h6' (NT0187LongCuspDepths.constant_mem_sixth W ha2 h4 x y hx2 hy3 heq)

lemma all_twelve_deep (W : WeierstrassCurve R) [W.IsCharNeTwoNF]
    [(W.map (algebraMap R K)).IsElliptic]
    (h2 : IsUnit (2:R)) (ha2 : W.a₂∈maximalIdeal R^2)
    (h4 : W.a₄∈maximalIdeal R^3) (h6 : W.a₆∈maximalIdeal R^4)
    (hmin : W.a₄∉maximalIdeal R^4 ∨ W.a₆∉maximalIdeal R^6)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    12 • P∈nonsingularReductionSubgroup R W := by
  by_cases h6five : W.a₆∈maximalIdeal R^5
  · by_cases h4four : W.a₄∈maximalIdeal R^4
    · have h6six := hmin.resolve_left (not_not_intro h4four)
      exact (nonsingularReductionSubgroup R W).nsmul_mem
        (all_mem_terminal R W ha2 h4four h6five h6six P) 12
    · have hh := (nonsingularReductionSubgroup R W).nsmul_mem
        (all_doubles_depth_six R W ha2 h4 h6five h4four P) 6
      simpa only [←mul_nsmul] using hh
  · have hh := (nonsingularReductionSubgroup R W).nsmul_mem
      (all_triples R W 2 (by norm_num) (by norm_num) ha2 h2 h4 h6 h6five P) 4
    simpa only [←mul_nsmul] using hh
end NT0187LongCuspComponents

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma inertia_multiplier_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (e : ℕ) (he : 0<e)
    (hmul : let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
      let J := NT0187AbsoluteDVR.fixedField (K:=K) O
      let hA := NT0187InertiaExhaustion.restriction_condition O hO J
      let f := NT0187ChosenInertia.baseHom A hA
      letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
        NT0187ActualTameMinimal.generic_elliptic O hO W
      ∀ P : ((W.map f).map (algebraMap A J)).toAffine.Point,
        e • P∈NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  let q := integralFixedEquiv O hO W
  let HJ := NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)
  let H : AddSubgroup (NT0187Reduction.fixedPoints (W.map (algebraMap 𝒪[K] K)) O) :=
    HJ.comap q.symm.toAddMonoidHom
  apply NT0187Reduction.bound_of_uniform_multiple _ O H e he
  · intro P
    change q.symm (e • P)∈HJ
    rw [map_nsmul]
    exact hmul (q.symm P)
  · intro m hm hc
    have hc0 := NT0187.residue_natCast_ne_zero m hm hc
    have hcm : (m:ResidueField A)≠0 :=
      NT0187InertiaModel.natCast_residue_nonzero 𝒪[K] A hA m hc0
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hz (x : 𝒪[K]) (hx : x∈maximalIdeal 𝒪[K]) : residue A (f x)=0 := by
      apply (residue_eq_zero_iff _).mpr
      simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr (by simpa using hx)
    have hs : ((W.map f).map (residue A)).Δ=0 := by
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      exact hz W.Δ hd
    obtain ⟨hfinite,hbound⟩ := NT0187NOSPort.nonsingularReduction_torsion_bound A
      (W.map f) hs m hm hcm
    letI := hfinite
    let i : Killed H m → Killed HJ m := fun P =>
      ⟨⟨q.symm P.1.1,P.1.2⟩,by
        apply Subtype.ext
        change m • q.symm P.1.1=0
        rw [←map_nsmul]
        have ht := congrArg (fun z : H => z.1) P.2
        change m • P.1.1 = 0 at ht
        rw [ht,map_zero]⟩
    have hi : Function.Injective i := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      apply q.symm.injective
      exact congrArg (fun z : Killed HJ m => (z.1:((W.map f).map (algebraMap A J)).toAffine.Point)) he
    exact (Nat.card_le_card_of_injective i hi).trans hbound
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma long_deep_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [W.IsCharNeTwoNF] [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K] ^ 2)
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 3) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  apply inertia_multiplier_fixed_torsion_linear O hO W hd 12 (by norm_num)
  dsimp only
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  letI : (W.map f).IsCharNeTwoNF := ⟨by simp,by simp⟩
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hm (a : 𝒪[K]) (n : ℕ) :
      f a∈maximalIdeal A^n ↔ a∈maximalIdeal 𝒪[K] ^ n :=
    NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ a n
  have hmin : W.a₄∉maximalIdeal 𝒪[K] ^ 4 ∨ W.a₆∉maximalIdeal 𝒪[K] ^ 6 := by
    by_contra hh
    push_neg at hh
    exact NT0187WeightedMinimal.not_minimal_of_weighted_depths (K:=K) W
      (by rw [W.a₁_of_isCharNeTwoNF]; exact Ideal.zero_mem _) ha2
      (by rw [W.a₃_of_isCharNeTwoNF]; exact Ideal.zero_mem _) hh.1 hh.2 inferInstance
  have hmin' : (W.map f).a₄∉maximalIdeal A^4 ∨ (W.map f).a₆∉maximalIdeal A^6 := by
    simpa only [map_a₄,map_a₆,hm] using hmin
  intro P
  apply NT0187LongCuspComponents.all_twelve_deep A (W.map f)
    (by simpa only [map_ofNat] using h2.map f)
    ((hm _ _).mpr ha2) ((hm _ _).mpr h4) ((hm _ _).mpr h6) hmin' P
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma long_star_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [W.IsCharNeTwoNF] [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K])
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 2) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have ha2div := ha2
  have h4div := h4
  have h6div := h6
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at ha2div
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4div h6div
  obtain ⟨a,ha⟩ := ha2div
  obtain ⟨b,hb⟩ := h4div
  obtain ⟨c,hc⟩ := h6div
  by_cases ht : ∃ t : 𝓀[K],
      t^3+residue 𝒪[K] a*t^2+residue 𝒪[K] b*t+residue 𝒪[K] c=0 ∧
      3*t^2+2*residue 𝒪[K] a*t+residue 𝒪[K] b=0 ∧ residue 𝒪[K] a+3*t=0
  · obtain ⟨t,hr,hd',ht'⟩ := ht
    obtain ⟨r,hr'⟩ := residue_surjective t
    rw [←hr'] at hr hd' ht'
    let C := VariableChange.mk 1 (π*r) 0 0
    let V := C • W
    obtain ⟨hNF,hv2,hv4,hv6⟩ := NT0187LongStar.triple_translation W π a b c r hπ ha hb hc hr hd' ht'
    letI : V.IsCharNeTwoNF := hNF
    have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
        V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
    letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
    letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
      rw [←he]
      exact NT0187Minimal.integral_change_u_one_isMinimal _ C rfl
    have hvd : V.Δ=W.Δ := by
      simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
    obtain ⟨d,hd⟩ := long_deep_fixed_torsion_linear O hO V h2 (hvd.symm ▸ hd) hv2 hv4 hv6
    refine ⟨d,?_⟩
    intro m hm hadm
    rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
      (C.map (algebraMap 𝒪[K] K)) m,he]
    exact hd m hm hadm
  · apply inertia_multiplier_fixed_torsion_linear O hO W hd 4 (by norm_num)
    dsimp only
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    have hA := NT0187InertiaExhaustion.restriction_condition O hO J
    let f := NT0187ChosenInertia.baseHom A hA
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
      NT0187ActualTameMinimal.generic_elliptic O hO W
    letI : (W.map f).IsCharNeTwoNF := ⟨by simp,by simp⟩
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    letI : IsLocalHom f := ⟨fun x hx => by
      by_contra hn
      have hn' : x∈maximalIdeal 𝒪[K] ^ 1 := by simpa only [pow_one] using hn
      have hh := (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr hn'
      have hh' : f x∈maximalIdeal A := by simpa only [pow_one] using hh
      exact hh' hx⟩
    let φ := ResidueField.map f
    have hnt : ∀ t : ResidueField A,
        t^3+residue A (f a)*t^2+residue A (f b)*t+residue A (f c)=0 →
        3*t^2+2*residue A (f a)*t+residue A (f b)=0 → residue A (f a)+3*t≠0 := by
      intro t hr hd' ht'
      obtain ⟨r,hr',hr,hd',ht'⟩ := NT0187LongCubicDescent.triple_root_descends φ
        (residue 𝒪[K] a) (residue 𝒪[K] b) (residue 𝒪[K] c) t hr hd' ht'
      exact ht ⟨r,hr,hd',ht'⟩
    intro P
    apply NT0187LongStar.all_four_of_nontriple A (W.map f) (f π) (f a) (f b) (f c)
      hfπ (by simpa only [map_a₂,map_mul] using congrArg f ha)
      (by simpa only [map_a₄,map_mul,map_pow] using congrArg f hb)
      (by simpa only [map_a₆,map_mul,map_pow] using congrArg f hc) hnt P
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma long_cusp_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [W.IsCharNeTwoNF] [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K])
    (h4 : W.a₄∈maximalIdeal 𝒪[K]) (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases hs : W.a₄∈maximalIdeal 𝒪[K] ^ 2 ∧ W.a₆∈maximalIdeal 𝒪[K] ^ 3
  · exact long_star_fixed_torsion_linear O hO W h2 hd ha2 hs.1 hs.2
  apply inertia_multiplier_fixed_torsion_linear O hO W hd 6 (by norm_num)
  dsimp only
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  letI : (W.map f).IsCharNeTwoNF := ⟨by simp,by simp⟩
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hm (a : 𝒪[K]) (n : ℕ) :
      f a∈maximalIdeal A^n ↔ a∈maximalIdeal 𝒪[K] ^ n :=
    NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ a n
  have h2m : (W.map f).a₂∈maximalIdeal A := by
    simpa only [map_a₂,pow_one] using (hm W.a₂ 1).mpr (by simpa using ha2)
  have h4m : (W.map f).a₄∈maximalIdeal A := by
    simpa only [map_a₄,pow_one] using (hm W.a₄ 1).mpr (by simpa using h4)
  have h6m : (W.map f).a₆∈maximalIdeal A := by
    simpa only [map_a₆,pow_one] using (hm W.a₆ 1).mpr (by simpa using h6)
  have h1m : (W.map f).a₁∈maximalIdeal A := by simp
  have h3m : (W.map f).a₃∈maximalIdeal A := by simp
  intro P
  by_cases h6sq : W.a₆∈maximalIdeal 𝒪[K] ^ 2
  · by_cases h4sq : W.a₄∈maximalIdeal 𝒪[K] ^ 2
    · have h6c : W.a₆∉maximalIdeal 𝒪[K] ^ 3 := fun hh => hs ⟨h4sq,hh⟩
      have hh := NT0187LongCuspComponents.all_triples A (W.map f) 1
        (by norm_num) (by norm_num) (by simpa only [pow_one] using h2m)
        (by simpa only [map_ofNat] using h2.map f) ((hm _ _).mpr h4sq)
        ((hm _ _).mpr h6sq) (by simpa only [map_a₆,hm] using h6c) P
      have hh' := (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 2
      simpa only [←mul_nsmul] using hh'
    · have hh := NT0187NOSPort.all_doubles_mem_nonsingularReductionSubgroup A (W.map f)
        h1m h2m h3m h4m (by simpa only [map_a₄,hm] using h4sq) h6m P
      have hh' := (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 3
      simpa only [←mul_nsmul] using hh'
  · have hh : P∈NT0187NOSPort.nonsingularReductionSubgroup A (W.map f) :=
      NT0187CoordinateReduction.all_points_reduce_nonsingular_of_constant_not_mem_square
        (W.map f) h3m h4m h6m (by simpa only [map_a₆,hm] using h6sq) P
    exact (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 6
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma normalized_cusp_two_unit_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hs : W.map (residue 𝒪[K])=⟨0,0,0,0,0⟩) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  letI : Invertible (2:𝒪[K]) := h2.invertible
  let C := W.toCharNeTwoNF
  let V := C • W
  have hu : C.u=1 := rfl
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
    rw [←he]
    exact NT0187Minimal.integral_change_u_one_isMinimal _ C hu
  have hvd : V.Δ=W.Δ := by
    simp only [V,variableChange_Δ,hu,inv_one,Units.val_one,one_pow,one_mul]
  have hz1 : residue 𝒪[K] W.a₁=0 := congrArg WeierstrassCurve.a₁ hs
  have hz2 : residue 𝒪[K] W.a₂=0 := congrArg WeierstrassCurve.a₂ hs
  have hz3 : residue 𝒪[K] W.a₃=0 := congrArg WeierstrassCurve.a₃ hs
  have hz4 : residue 𝒪[K] W.a₄=0 := congrArg WeierstrassCurve.a₄ hs
  have hz6 : residue 𝒪[K] W.a₆=0 := congrArg WeierstrassCurve.a₆ hs
  have hv2 : V.a₂∈maximalIdeal 𝒪[K] := by
    apply (residue_eq_zero_iff _).mp
    simp [V,C,toCharNeTwoNF,variableChange_a₂,hz1,hz2,hz3,hz4,hz6]
  have hv4 : V.a₄∈maximalIdeal 𝒪[K] := by
    apply (residue_eq_zero_iff _).mp
    simp [V,C,toCharNeTwoNF,variableChange_a₄,hz1,hz2,hz3,hz4,hz6]
  have hv6 : V.a₆∈maximalIdeal 𝒪[K] := by
    apply (residue_eq_zero_iff _).mp
    simp [V,C,toCharNeTwoNF,variableChange_a₆,hz1,hz2,hz3,hz4,hz6]
  obtain ⟨c,hc⟩ := long_cusp_fixed_torsion_linear O hO V h2 (hvd.symm ▸ hd) hv2 hv4 hv6
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm

include hO in
lemma two_unit_additive_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h2 : IsUnit (2:𝒪[K])) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hc4 : W.c₄∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨C,hu,hs⟩ := NT0187CuspNormalization.exists_integral_cusp_normalization
    (residue 𝒪[K]) residue_surjective W
    (by rw [map_Δ]; exact (residue_eq_zero_iff _).mpr hd)
    (by rw [map_c₄]; exact (residue_eq_zero_iff _).mpr hc4)
  let V := C • W
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
    rw [←he]
    exact NT0187Minimal.integral_change_u_one_isMinimal _ C hu
  have hvd : V.Δ=W.Δ := by
    simp only [V,variableChange_Δ,hu,inv_one,Units.val_one,one_pow,one_mul]
  obtain ⟨c,hc⟩ := normalized_cusp_two_unit_fixed_torsion_linear O hO V h2 (hvd.symm ▸ hd) hs
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
include hO in
lemma two_unit_additive_model_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K]))
    (hadd : HasAdditiveReduction 𝒪[K] E) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  letI := hadd.toIsMinimal
  let W := E.integralModel 𝒪[K]
  have he : W.map (algebraMap 𝒪[K] K)=E := E.baseChange_integralModel_eq 𝒪[K]
  letI : (W.map (algebraMap 𝒪[K] K)).IsElliptic := he.symm ▸ inferInstance
  letI : IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K)) := he.symm ▸ inferInstance
  have hd : W.Δ∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.Δ).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).Δ) < 1
    rw [integralModel_Δ_eq]
    exact hadd.badReduction
  have hc : W.c₄∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.c₄).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).c₄) < 1
    rw [integralModel_c₄_eq]
    exact hadd.additiveReduction
  simpa only [he] using two_unit_additive_fixed_torsion_linear O hO W h2 hd hc

include hO in
lemma two_unit_additive_minimal_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K]))
    (hadd : HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K])) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  let D := (E.exists_isMinimal 𝒪[K]).choose
  letI : (E.minimal 𝒪[K]).IsElliptic := by
    change (D • E).IsElliptic
    infer_instance
  obtain ⟨c,hc⟩ := two_unit_additive_model_bound O hO (E.minimal 𝒪[K]) h2 hadd
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O E D m]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_not_two_unit_additive (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K]))
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    ¬HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  intro hadd
  obtain ⟨c,hc⟩ := two_unit_additive_minimal_bound O hO E h2 hadd
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial E O m htriv,
    NT0187.torsion_card E m hm1 hadm] at hb
  nlinarith
include hO in
lemma unbounded_torsion_good_of_two_unit (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : IsUnit (2:𝒪[K]))
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    HasGoodReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R:=𝒪[K]) (W:=E.minimal 𝒪[K]) with hg | hm | ha
  · exact hg
  · exact (unbounded_torsion_not_multiplicative O hO E hu hm).elim
  · exact (unbounded_torsion_not_two_unit_additive O hO E h2 hu ha).elim

include hO in
lemma unbounded_torsion_bad_two_nonunit (E : WeierstrassCurve K) [E.IsElliptic]
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m)
    (hbad : ¬HasGoodReduction 𝒪[K] (E.minimal 𝒪[K])) :
    HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K]) ∧ ¬IsUnit (2:𝒪[K]) := by
  refine ⟨(unbounded_torsion_bad_is_wild_additive O hO E hu hbad).1,?_⟩
  intro h2
  exact hbad (unbounded_torsion_good_of_two_unit O hO E h2 hu)
end
end NT0187CuspFixedBound

namespace NT0187WildTwoTriple
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma denominator_exact (W : WeierstrassCurve R) (n : ℕ)
    (h1 : W.a₁∈maximalIdeal R) (h2 : (2:R)∈maximalIdeal R)
    (h3 : W.a₃∈maximalIdeal R^n) (h3' : W.a₃∉maximalIdeal R^(n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n) :
    2*y+W.a₁*x+W.a₃∈maximalIdeal R^n ∧
      2*y+W.a₁*x+W.a₃∉maximalIdeal R^(n+1) := by
  have ht : 2*y+W.a₁*x∈maximalIdeal R^(n+1) := by
    exact (maximalIdeal R^(n+1)).add_mem
      (by simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h2 hy)
      (by simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hx)
  refine ⟨(maximalIdeal R^n).add_mem
    (Ideal.pow_le_pow_right (Nat.le_succ n) ht) h3,?_⟩
  intro hh
  apply h3'
  simpa only [add_sub_cancel_left] using (maximalIdeal R^(n+1)).sub_mem hh ht

lemma numerator_deep (W : WeierstrassCurve R) (n : ℕ) (hn : 1≤n)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^n)
    (h4 : W.a₄∈maximalIdeal R^(n+1))
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n) :
    3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∈maximalIdeal R^(n+1) := by
  have hx2 : x^2∈maximalIdeal R^(2*n) := by
    simpa only [←pow_mul,Nat.mul_comm] using Ideal.pow_mem_pow hx 2
  have hax : W.a₂*x∈maximalIdeal R^(2*n) := by
    simpa only [←pow_add,two_mul] using Ideal.mul_mem_mul h2 hx
  have hay : W.a₁*y∈maximalIdeal R^(n+1) := by
    simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hy
  have hfirst : 3*x^2∈maximalIdeal R^(n+1) :=
    (maximalIdeal R^(n+1)).mul_mem_left 3 (Ideal.pow_le_pow_right (by omega : n+1≤2*n) hx2)
  have hsecond : 2*W.a₂*x∈maximalIdeal R^(n+1) := by
    simpa only [mul_assoc] using ((maximalIdeal R^(n+1)).mul_mem_left 2
      (Ideal.pow_le_pow_right (by omega : n+1≤2*n) hax))
  exact (maximalIdeal R^(n+1)).sub_mem ((maximalIdeal R^(n+1)).add_mem
    ((maximalIdeal R^(n+1)).add_mem hfirst hsecond) h4) hay

lemma slope_eq_of_product (W : WeierstrassCurve R) (x y l : R)
    (hd : 2*y+W.a₁*x+W.a₃≠0)
    (hl : (2*y+W.a₁*x+W.a₃)*l=3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) :
    algebraMap R K l=(W.map (algebraMap R K)).toAffine.slope
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have hdK : algebraMap R K (2*y+W.a₁*x+W.a₃)≠0 :=
    fun hh => hd ((IsFractionRing.injective R K) (by simpa only [map_zero] using hh))
  have hn : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    apply hdK
    simp only [Affine.negY,map_a₁,map_a₃] at hh
    simp only [map_add,map_mul,map_ofNat]
    linear_combination hh
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.negY,map_a₁,map_a₂,map_a₃,map_a₄]
  have hden : algebraMap R K y-(-algebraMap R K y-
      algebraMap R K W.a₁*algebraMap R K x-algebraMap R K W.a₃)≠0 := by
    convert hdK using 1
    simp only [map_add,map_mul,map_ofNat]
    ring
  apply (eq_div_iff hden).mpr
  have hh := congrArg (algebraMap R K) hl
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at hh
  linear_combination hh

lemma tangent_mem_maximal (W : WeierstrassCurve R) (n : ℕ) (hn : 1≤n)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^n)
    (h3 : W.a₃∈maximalIdeal R^n) (h3' : W.a₃∉maximalIdeal R^(n+1))
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (hchar : (2:R)∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n) :
    ∃ l : R, l∈maximalIdeal R ∧ algebraMap R K l=
      (W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y) := by
  have hd := denominator_exact W n h1 hchar h3 h3' x y hx hy
  have hN := numerator_deep W n hn h1 h2 h4 x y hx hy
  obtain ⟨l,hl,he⟩ := NT0187DepthFour.divide_exact_order n
    (2*y+W.a₁*x+W.a₃) (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) hd.1 hd.2 hN
  refine ⟨l,hl,slope_eq_of_product W x y l ?_ he⟩
  intro hz
  apply hd.2
  rw [hz]
  exact Ideal.zero_mem _
end NT0187WildTwoTriple

namespace NT0187WildTwoTriple
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma no_singular_triple_x (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^n)
    (h3 : W.a₃∈maximalIdeal R^n) (h3' : W.a₃∉maximalIdeal R^(n+1))
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (hchar : (2:R)∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) (z w : R) (hzm : z∈maximalIdeal R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K z) (algebraMap R K w))
    (he : 3 • Point.some _ _ hP=Point.some _ _ hQ) : False := by
  obtain ⟨l,hl,hls⟩ := tangent_mem_maximal (K:=K) W n hn h1 ha2 h3 h3' h4 hchar x y hx hy
  let xD := l^2+W.a₁*l-W.a₂-2*x
  let yD := l*(x-xD)-y-W.a₁*xD-W.a₃
  have hl2 : l^2∈maximalIdeal R^n := Ideal.pow_le_pow_right hn2 (Ideal.pow_mem_pow hl 2)
  have ha1l : W.a₁*l∈maximalIdeal R^n := by
    exact Ideal.pow_le_pow_right hn2 (by simpa only [pow_two] using Ideal.mul_mem_mul h1 hl)
  have hxD : xD∈maximalIdeal R^n := (maximalIdeal R^n).sub_mem
    ((maximalIdeal R^n).sub_mem ((maximalIdeal R^n).add_mem hl2 ha1l) ha2)
    ((maximalIdeal R^n).mul_mem_left 2 hx)
  have hcorr : yD-y+W.a₃∈maximalIdeal R^(n+1) := by
    have hm1 : l*(x-xD)∈maximalIdeal R^(n+1) := by
      simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul hl ((maximalIdeal R^n).sub_mem hx hxD)
    have hm2 : 2*y∈maximalIdeal R^(n+1) := by
      simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul hchar hy
    have hm3 : W.a₁*xD∈maximalIdeal R^(n+1) := by
      simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hxD
    have hid : yD-y+W.a₃=l*(x-xD)-2*y-W.a₁*xD := by dsimp [yD]; ring
    rw [hid]
    exact (maximalIdeal R^(n+1)).sub_mem ((maximalIdeal R^(n+1)).sub_mem hm1 hm2) hm3
  have hdy : yD-y∉maximalIdeal R^(n+1) := by
    intro hh
    apply h3'
    simpa only [add_sub_cancel_left] using (maximalIdeal R^(n+1)).sub_mem hcorr hh
  have hdyne : algebraMap R K yD≠algebraMap R K y := by
    intro hh
    have hyD : yD=y := (IsFractionRing.injective R K) hh
    exact hdy (by rw [hyD,sub_self]; exact Ideal.zero_mem _)
  have hnonvert : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hh
    have hd := (denominator_exact W n h1 hchar h3 h3' x y hx hy).2
    apply hd
    have hz : 2*y+W.a₁*x+W.a₃=0 := by
      apply IsFractionRing.injective R K
      simp only [Affine.negY,map_a₁,map_a₃] at hh
      simp only [map_add,map_mul,map_ofNat,map_zero]
      linear_combination hh
    rw [hz]
    exact Ideal.zero_mem _
  have hX : algebraMap R K xD=(W.map (algebraMap R K)).toAffine.addX
      (algebraMap R K x) (algebraMap R K x)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [xD,map_add,map_sub,map_pow,map_mul,map_ofNat,←hls,Affine.addX,map_a₁,map_a₂]
    ring
  have hY : algebraMap R K yD=(W.map (algebraMap R K)).toAffine.addY
      (algebraMap R K x) (algebraMap R K x) (algebraMap R K y)
      ((W.map (algebraMap R K)).toAffine.slope
        (algebraMap R K x) (algebraMap R K x) (algebraMap R K y) (algebraMap R K y)) := by
    simp only [yD,map_sub,map_mul,hX,hls,Affine.addY,Affine.negAddY,Affine.negY,map_a₁,map_a₃]
    ring
  have hD : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K xD) (algebraMap R K yD) := by
    rw [hX,hY]
    exact Affine.nonsingular_add hP hP (fun hh => hnonvert hh.2)
  have heD : 2 • (Point.some _ _ hP) = Point.some _ _ hD := by
    rw [two_nsmul,Point.add_of_Y_ne hnonvert,Point.some.injEq]
    exact ⟨hX.symm,hY.symm⟩
  have he3 : Point.some _ _ hP + Point.some _ _ hD = Point.some _ _ hQ := by
    rw [←heD]
    simpa only [show (3 : ℕ)=1+2 from rfl,add_nsmul,one_nsmul] using he
  have hxx : algebraMap R K x≠algebraMap R K xD := by
    intro hh
    rcases (W.map (algebraMap R K)).toAffine.Y_eq_of_X_eq hP.1 hD.1 hh with hh'|hh'
    · exact hdyne hh'.symm
    · rw [Point.add_of_Y_eq hh hh'] at he3
      exact Point.some_ne_zero hQ he3.symm
  have hesum := he3
  rw [Point.add_of_X_ne hxx] at hesum
  have hecoord := (Point.some.inj hesum).1
  let s := (W.map (algebraMap R K)).toAffine.slope
    (algebraMap R K x) (algebraMap R K xD) (algebraMap R K y) (algebraMap R K yD)
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K (W.a₂+x+xD)=algebraMap R K z := by
    simp only [Affine.addX,map_a₁,map_a₂] at hecoord
    simp only [map_add]
    dsimp only [s]
    linear_combination hecoord
  obtain ⟨t,ht,htm⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    W.a₁ (W.a₂+x+xD) z h1
    (by simpa only [pow_one] using (Ideal.pow_le_pow_right hn
      ((maximalIdeal R^n).add_mem ((maximalIdeal R^n).add_mem ha2 hx) hxD))) hzm s hs
  have hsec : s*(algebraMap R K x-algebraMap R K xD)=
      algebraMap R K y-algebraMap R K yD := by
    dsimp only [s]
    rw [Affine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hrt : t*(x-xD)=y-yD := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_sub,ht] using hsec
  apply hdy
  have hm := Ideal.mul_mem_mul htm ((maximalIdeal R^n).sub_mem hx hxD)
  have hh : yD-y=-(t*(x-xD)) := by linear_combination hrt
  rw [hh]
  exact (maximalIdeal R^(n+1)).neg_mem (by simpa only [←pow_succ',pow_one,Nat.add_comm 1] using hm)
end NT0187WildTwoTriple

namespace NT0187WildTwoDepths
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma equation (W : WeierstrassCurve R) (x y : R) (he : W.toAffine.Equation x y) :
    y^2=x^3+W.a₂*x^2+W.a₄*x+W.a₆-W.a₁*x*y-W.a₃*y := by
  rw [Affine.equation_iff] at he
  linear_combination he
lemma y_mem_square (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (h3 : W.a₃∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^2)
    (h6 : W.a₆∈maximalIdeal R^3) (x y : R)
    (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : y∈maximalIdeal R^2 := by
  apply NT0187DepthSix.lift_square_depth 1 y (by simpa only [pow_one] using hy)
  have hxx : x^2∈maximalIdeal R^2 := Ideal.pow_mem_pow hx 2
  have hx3 : x^3∈maximalIdeal R^3 := Ideal.pow_mem_pow hx 3
  have h2x : W.a₂*x^2∈maximalIdeal R^3 := by
    simpa only [pow_succ',pow_one] using Ideal.mul_mem_mul h2 hxx
  have h4x : W.a₄*x∈maximalIdeal R^3 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h4 hx
  have h1xy : W.a₁*x*y∈maximalIdeal R^3 := by
    have h1x : W.a₁*x∈maximalIdeal R^2 := by simpa only [pow_two] using Ideal.mul_mem_mul h1 hx
    simpa only [pow_succ] using Ideal.mul_mem_mul h1x hy
  have h3y : W.a₃*y∈maximalIdeal R^3 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h3 hy
  rw [equation W x y he]
  exact (maximalIdeal R^3).sub_mem ((maximalIdeal R^3).sub_mem
    ((maximalIdeal R^3).add_mem ((maximalIdeal R^3).add_mem
      ((maximalIdeal R^3).add_mem hx3 h2x) h4x) h6) h1xy) h3y

lemma x_mem_square (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^2) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^4) (x y : R)
    (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R)
    (he : W.toAffine.Equation x y) : x∈maximalIdeal R^2 ∧ y∈maximalIdeal R^2 := by
  have h2m : W.a₂∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 2≠0)) h2
  have hy2 := y_mem_square W h1 h2m h3 (Ideal.pow_le_pow_right (by norm_num : 2≤3) h4)
    (Ideal.pow_le_pow_right (by norm_num : 3≤4) h6) x y hx hy he
  refine ⟨?_,hy2⟩
  apply NT0187LongCuspDepths.lift_power_depth 1 3 x (by simpa only [pow_one] using hx)
  have hy4 : y^2∈maximalIdeal R^4 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hy2 2
  have h2x : W.a₂*x^2∈maximalIdeal R^4 := by
    simpa only [←pow_add] using Ideal.mul_mem_mul h2 (Ideal.pow_mem_pow hx 2)
  have h4x : W.a₄*x∈maximalIdeal R^4 := by
    simpa only [pow_succ] using Ideal.mul_mem_mul h4 hx
  have h1xy : W.a₁*x*y∈maximalIdeal R^4 := by
    have h1x : W.a₁*x∈maximalIdeal R^2 := by simpa only [pow_two] using Ideal.mul_mem_mul h1 hx
    simpa only [←pow_add] using Ideal.mul_mem_mul h1x hy2
  have h3y : W.a₃*y∈maximalIdeal R^4 := by
    simpa only [←pow_add] using Ideal.mul_mem_mul h3 hy2
  have heq := equation W x y he
  have hid : x^3=y^2-W.a₂*x^2-W.a₄*x-W.a₆+W.a₁*x*y+W.a₃*y := by linear_combination -heq
  rw [hid]
  exact (maximalIdeal R^4).add_mem ((maximalIdeal R^4).add_mem
    ((maximalIdeal R^4).sub_mem ((maximalIdeal R^4).sub_mem
      ((maximalIdeal R^4).sub_mem hy4 h2x) h4x) h6) h1xy) h3y
end NT0187WildTwoDepths

namespace NT0187WildTwoComponents
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma singular_rep (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (P : (W.map (algebraMap R K)).toAffine.Point)
    (hp : P∉nonsingularReductionSubgroup R W) :
    ∃ x y : R, ∃ h : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y),
      P=Point.some _ _ h ∧ x∈maximalIdeal R ∧ y∈maximalIdeal R := by
  have hn : P∉formalKernel R W := fun hh => hp (formalKernel_le_reduction_domain R W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel R W hn
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) :=
    fun hh => hp (he ▸ reduction_domain_some R W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr h3)
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hns
  exact ⟨x,y,h,he,(residue_eq_zero_iff _).mp hx,(residue_eq_zero_iff _).mp hy⟩

lemma triple_reduces (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^n)
    (h3 : W.a₃∈maximalIdeal R^n) (h3' : W.a₃∉maximalIdeal R^(n+1))
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (h6 : W.a₆∈maximalIdeal R)
    (hchar : (2:R)∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R^n) (hy : y∈maximalIdeal R^n)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (3 • Point.some _ _ hP) := by
  cases he : 3 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 3 • Point.some _ _ hP=Point.some _ _ hQ' := by simpa only [hz,hw] using he
    by_contra hbad
    have heq : W.toAffine.Equation z w :=
      (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
        (IsFractionRing.injective R K)).mp hQ'.1
    have h3m : W.a₃∈maximalIdeal R := by
      simpa only [pow_one] using Ideal.pow_le_pow_right hn h3
    have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : n+1≠0)) h4
    obtain ⟨hz,_⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
      ((residue_eq_zero_iff _).mpr h3m) ((residue_eq_zero_iff _).mpr h4m)
      ((residue_eq_zero_iff _).mpr h6) _ _ (heq.map (residue R)) hbad
    exact NT0187WildTwoTriple.no_singular_triple_x W n hn hn2 h1 ha2 h3 h3' h4 hchar
      x y hx hy hP z w ((residue_eq_zero_iff _).mp hz) hQ' he'

lemma all_triples (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (n : ℕ) (hn : 1≤n) (hn2 : n≤2)
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^n)
    (h3 : W.a₃∈maximalIdeal R^n) (h3' : W.a₃∉maximalIdeal R^(n+1))
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (h6 : W.a₆∈maximalIdeal R^(2*n))
    (hchar : (2:R)∈maximalIdeal R)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    3 • P∈nonsingularReductionSubgroup R W := by
  by_cases hp : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hp 3
  have h3m : W.a₃∈maximalIdeal R := by
    simpa only [pow_one] using Ideal.pow_le_pow_right hn h3
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : n+1≠0)) h4
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2*n≠0)) h6
  obtain ⟨x,y,h,rfl,hx,hy⟩ := singular_rep R W h3m h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have hxy : x∈maximalIdeal R^n ∧ y∈maximalIdeal R^n := by
    by_cases he : n=1
    · simpa only [he,pow_one] using And.intro hx hy
    have he : n=2 := by omega
    subst n
    exact NT0187WildTwoDepths.x_mem_square W h1 ha2 h3 h4 h6 x y hx hy heq
  exact triple_reduces R W n hn hn2 h1 ha2 h3 h3' h4 h6m hchar x y hxy.1 hxy.2 h
end NT0187WildTwoComponents

namespace NT0187WildTwoSlope
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma integral_double_slope (W : WeierstrassCurve R)
    (x y z : R) (hx : x∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (hd : 2*y+W.a₁*x+W.a₃≠0)
    (he : algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y))) :
    ∃ t : R, t∈maximalIdeal R ∧ z=t^2+W.a₁*t-W.a₂-2*x ∧
      (2*y+W.a₁*x+W.a₃)*t=3*x^2+2*W.a₂*x+W.a₄-W.a₁*y := by
  let N := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let D := 2*y+W.a₁*x+W.a₃
  let s : K := algebraMap R K N/algebraMap R K D
  have hdK : algebraMap R K D≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hd
  have hslope : (W.map (algebraMap R K)).toAffine.slope
      (algebraMap R K x) (algebraMap R K x)
      (algebraMap R K y) (algebraMap R K y)=s := by
    rw [Affine.slope_of_Y_ne rfl]
    · simp only [s,N,D,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,Affine.negY,
        map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      congr 1 <;> ring
    · intro heq
      apply hdK
      change algebraMap R K (2*y+W.a₁*x+W.a₃)=0
      simp only [map_add,map_mul,map_ofNat]
      simp only [Affine.negY,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃] at heq
      linear_combination heq
  rw [hslope] at he
  have hs : s^2+algebraMap R K W.a₁*s-algebraMap R K (W.a₂+2*x)=algebraMap R K z := by
    simp only [Affine.addX,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
      ] at he
    simp only [map_zero,map_add,map_mul,map_ofNat]
    linear_combination -he
  obtain ⟨t,ht,hmt⟩ := NT0187ComponentTwo.slope_mem_maximal_of_double_x_mem
    W.a₁ (W.a₂+2*x) z h1
      ((maximalIdeal R).add_mem h2 ((maximalIdeal R).mul_mem_left 2 hx)) hz s hs
  refine ⟨t,hmt,?_,?_⟩
  · apply IsFractionRing.injective R K
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,ht]
    simp only [map_add,map_mul,map_ofNat] at hs
    linear_combination -hs
  · apply IsFractionRing.injective R K
    rw [map_mul,ht]
    change algebraMap R K D*(algebraMap R K N/algebraMap R K D)=algebraMap R K N
    exact mul_div_cancel₀ _ hdK

lemma no_double_x_in_maximal (W : WeierstrassCurve R)
    (n : ℕ) (x y : R) (hx : x∈maximalIdeal R) (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (hy : 2*y+W.a₁*x+W.a₃∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^(n+1)) (hd : 2*y+W.a₁*x+W.a₃≠0) :
    ¬∃ z : R, z∈maximalIdeal R ∧ algebraMap R K z=
      (W.map (algebraMap R K)).toAffine.addX (algebraMap R K x) (algebraMap R K x)
        ((W.map (algebraMap R K)).toAffine.slope (algebraMap R K x) (algebraMap R K x)
          (algebraMap R K y) (algebraMap R K y)) := by
  rintro ⟨z,hz,he⟩
  obtain ⟨t,ht,hzt,hNt⟩ := integral_double_slope W x y z hx hz h1 h2 hd he
  apply hN
  rw [←hNt,pow_succ]
  exact Ideal.mul_mem_mul hy ht

end NT0187WildTwoSlope

namespace NT0187WildTwoStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma exceptional_root (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^2)
    (π X A B C x y : R) (hπ : Irreducible π) (hx : x=π*X)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hy : y∈maximalIdeal R^2) (he : W.toAffine.Equation x y) :
    (residue R X)^3+residue R A*(residue R X)^2+
      residue R B*residue R X+residue R C=0 := by
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy h3
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at h1
  obtain ⟨U,hU⟩ := h1
  obtain ⟨V,hV⟩ := h3
  obtain ⟨Y,hY⟩ := hy
  have heq := NT0187WildTwoDepths.equation W x y he
  have hfact : π^3*(X^3+A*X^2+B*X+C-π*Y^2-π*U*X*Y-π*V*Y)=0 := by
    rw [hx,hY,h2,h4,h6,hU,hV] at heq
    linear_combination -heq
  have hquot := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 3 hπ.ne_zero)
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hh := congrArg (residue R) hquot
  simpa only [map_sub,map_mul,map_pow,map_add,map_zero,hπ0,zero_mul,sub_zero] using hh

lemma tangent_not_mem_cube (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (π X A B : R)
    (hπ : Irreducible π) (x y : R) (hx : x=π*X) (hy : y∈maximalIdeal R^2)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B)
    (hs : residue R (3*X^2+2*A*X+B)≠0) :
    3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^3 := by
  intro hh
  apply NT0187LongStar.tangent_not_mem_cube W π X A B hπ x hx h2 h4 hs
  have hay : W.a₁*y∈maximalIdeal R^3 := by
    simpa only [pow_succ',pow_one] using Ideal.mul_mem_mul h1 hy
  have hm := (maximalIdeal R^3).add_mem hh hay
  simpa only [sub_add_cancel] using hm

lemma denominator_mem_square (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^2)
    (x y : R) (hx : x∈maximalIdeal R) (hy : y∈maximalIdeal R^2) :
    2*y+W.a₁*x+W.a₃∈maximalIdeal R^2 := by
  exact (maximalIdeal R^2).add_mem ((maximalIdeal R^2).add_mem
    ((maximalIdeal R^2).mul_mem_left 2 hy)
    (by simpa only [pow_two] using Ideal.mul_mem_mul h1 hx)) h3
end NT0187WildTwoStar

namespace NT0187WildTwoSlope
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma doubled_integral_point_nonsingular (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (n : ℕ) (hy : 2*y+W.a₁*x+W.a₃∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^(n+1))
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (z w : R)
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • (Point.some _ _ hP) = (Point.some _ _ hQ)) :
    (W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
  by_contra hn
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz,hw⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr h3)
    ((residue_eq_zero_iff _).mpr h4) ((residue_eq_zero_iff _).mpr h6)
    _ _ (heq.map (residue R)) hn
  have hzm : z∈maximalIdeal R := (residue_eq_zero_iff _).mp hz
  by_cases hneg : algebraMap R K y=(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y)
  · rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  · have hd : 2*y+W.a₁*x+W.a₃≠0 := by
      intro hd
      apply hneg
      have hh := congrArg (algebraMap R K) hd
      simp only [map_add,map_mul,map_ofNat,map_zero] at hh
      simp only [Affine.negY,map_a₁,map_a₃]
      linear_combination hh
    rw [two_nsmul,Point.add_of_Y_ne hneg] at he
    have hcoord := (Point.some.inj he).1
    exact no_double_x_in_maximal W n x y hx h1 h2 hy
      hN hd ⟨z,hzm,hcoord.symm⟩

lemma double_reduces_nonsingular (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R) (h4 : W.a₄∈maximalIdeal R) (h6 : W.a₆∈maximalIdeal R)
    (x y : R) (hx : x∈maximalIdeal R) (n : ℕ) (hy : 2*y+W.a₁*x+W.a₃∈maximalIdeal R^n)
    (hN : 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^(n+1))
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    HasNonsingularReduction W (2 • Point.some _ _ hP) := by
  cases he : 2 • Point.some _ _ hP with
  | zero => trivial
  | some u v hQ =>
    intro z w hz hw
    have hQ' : (W.map (algebraMap R K)).toAffine.Nonsingular
        (algebraMap R K z) (algebraMap R K w) := by simpa only [hz,hw] using hQ
    have he' : 2 • Point.some _ _ hP = Point.some _ _ hQ' := by
      simpa only [hz,hw] using he
    exact doubled_integral_point_nonsingular W h1 h2 h3 h4 h6 x y hx n hy hN hP z w hQ' he'

lemma integral_slope_of_double (W : WeierstrassCurve R)
    (x y z w : R) (hx : x∈maximalIdeal R) (hz : z∈maximalIdeal R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y))
    (hQ : (W.map (algebraMap R K)).toAffine.Nonsingular (algebraMap R K z) (algebraMap R K w))
    (he : 2 • Point.some _ _ hP=Point.some _ _ hQ) :
    ∃ t : R, t∈maximalIdeal R ∧ z=t^2+W.a₁*t-W.a₂-2*x := by
  have hneg : algebraMap R K y≠(W.map (algebraMap R K)).toAffine.negY
      (algebraMap R K x) (algebraMap R K y) := by
    intro hneg
    rw [two_nsmul,Point.add_of_Y_eq rfl hneg] at he
    exact Point.some_ne_zero hQ he.symm
  have hd : 2*y+W.a₁*x+W.a₃≠0 := by
    intro hh
    apply hneg
    have heq := congrArg (algebraMap R K) hh
    simp only [map_add,map_mul,map_ofNat,map_zero] at heq
    simp only [Affine.negY,map_a₁,map_a₃]
    linear_combination heq
  rw [two_nsmul,Point.add_of_Y_ne hneg] at he
  have hcoord := (Point.some.inj he).1
  obtain ⟨t,ht,hzt,_⟩ := integral_double_slope W x y z hx hz h1 h2 hd hcoord.symm
  exact ⟨t,ht,hzt⟩
end NT0187WildTwoSlope

namespace NT0187WildTwoStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma four_mem_of_double_root (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^2)
    (π A B C X x y : R) (hπ : Irreducible π) (hx : x=π*X)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hder : 3*(residue R X)^2+2*residue R A*residue R X+residue R B=0)
    (hnt : residue R A+3*residue R X≠0)
    (hP : (W.map (algebraMap R K)).toAffine.Nonsingular
      (algebraMap R K x) (algebraMap R K y)) :
    4 • Point.some _ _ hP∈nonsingularReductionSubgroup R W := by
  let P := Point.some _ _ hP
  by_cases hd : 2 • P∈nonsingularReductionSubgroup R W
  · have hh := (nonsingularReductionSubgroup R W).nsmul_mem hd 2
    simpa only [←mul_nsmul] using hh
  have hnotformal : 2 • P∉formalKernel R W :=
    fun hh => hd (formalKernel_le_reduction_domain R W hh)
  obtain ⟨z,w,hQ,he⟩ := integral_rep_of_not_formalKernel R W hnotformal
  obtain ⟨h2m,h4sq,h6c⟩ := NT0187LongStar.coefficient_depths R W π A B C hπ h2 h4 h6
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R z) (residue R w) := by
    intro hh
    exact hd (he ▸ reduction_domain_some R W z w hQ hh)
  have heq : W.toAffine.Equation z w :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) z w
      (IsFractionRing.injective R K)).mp hQ.1
  obtain ⟨hz0,hw0⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr ((Ideal.pow_le_self (by norm_num : 2≠0)) h3))
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue R)) hns
  have hzm := (residue_eq_zero_iff _).mp hz0
  have hwm := (residue_eq_zero_iff _).mp hw0
  have hxm : x∈maximalIdeal R := by
    rw [hx]; exact (maximalIdeal R).mul_mem_right X hπ.not_isUnit
  obtain ⟨t,ht,hzt⟩ := NT0187WildTwoSlope.integral_slope_of_double W x y z w hxm hzm h1 h2m hP hQ he
  obtain ⟨T,hT⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ ht)
  let Z := π*T^2+W.a₁*T-A-2*X
  have hz : z=π*Z := by rw [hzt,hT,hx,h2]; dsimp [Z]; ring
  have hπ0 : residue R π=0 := (residue_eq_zero_iff _).mpr hπ.not_isUnit
  have hZ : residue R Z= -residue R A-2*residue R X := by
    simp only [Z,map_add,map_sub,map_mul,map_pow,map_ofNat,hπ0,zero_mul,zero_sub, (residue_eq_zero_iff _).mpr h1,zero_add]
  have hNZ : residue R (3*Z^2+2*A*Z+B)≠0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hZ] using
      NT0187LongStar.third_root_simple (residue R A) (residue R B) (residue R X) hder hnt
  have hw2 := NT0187WildTwoDepths.y_mem_square W h1 h2m h3 h4sq h6c z w hzm hwm heq
  have hN := tangent_not_mem_cube W h1 π Z A B hπ z w hz hw2 h2 h4 hNZ
  have hfour : 2 • Point.some _ _ hQ∈nonsingularReductionSubgroup R W :=
    NT0187WildTwoSlope.double_reduces_nonsingular W h1 h2m
      ((Ideal.pow_le_self (by norm_num : 2≠0)) h3) h4m h6m z w hzm 2
      (denominator_mem_square W h1 h3 z w hzm hw2) hN hQ
  rw [←he] at hfour
  simpa only [←mul_nsmul] using hfour

lemma all_four_of_nontriple (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^2)
    (π A B C : R) (hπ : Irreducible π)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hnt : ∀ t : ResidueField R,
      t^3+residue R A*t^2+residue R B*t+residue R C=0 →
      3*t^2+2*residue R A*t+residue R B=0 → residue R A+3*t≠0)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    4 • P∈nonsingularReductionSubgroup R W := by
  obtain ⟨h2m,h4sq,h6c⟩ := NT0187LongStar.coefficient_depths R W π A B C hπ h2 h4 h6
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by omega : 2≠0)) h4sq
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by omega : 3≠0)) h6c
  by_cases hP : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hP 4
  have hnotformal : P∉formalKernel R W :=
    fun hh => hP (formalKernel_le_reduction_domain R W hh)
  obtain ⟨x,y,h,he⟩ := integral_rep_of_not_formalKernel R W hnotformal
  subst P
  have hns : ¬(W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) :=
    fun hh => hP (reduction_domain_some R W x y h hh)
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  obtain ⟨hx,hy⟩ := NT0187Singular.singular_at_origin_unique (W.map (residue R))
    ((residue_eq_zero_iff _).mpr ((Ideal.pow_le_self (by norm_num : 2≠0)) h3))
    ((residue_eq_zero_iff _).mpr h4m) ((residue_eq_zero_iff _).mpr h6m)
    _ _ (heq.map (residue R)) hns
  have hxm := (residue_eq_zero_iff _).mp hx
  have hym := (residue_eq_zero_iff _).mp hy
  have hy2 := NT0187WildTwoDepths.y_mem_square W h1 h2m h3 h4sq h6c x y hxm hym heq
  obtain ⟨X,hX⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hxm)
  have hroot := exceptional_root W h1 h3 π X A B C x y hπ hX h2 h4 h6 hy2 heq
  by_cases hder : 3*(residue R X)^2+2*residue R A*residue R X+residue R B=0
  · exact four_mem_of_double_root R W h1 h3 π A B C X x y hπ hX h2 h4 h6 hder
      (hnt _ hroot hder) h
  · have hN : 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^3 :=
      tangent_not_mem_cube W h1 π X A B hπ x y hX hy2 h2 h4 (by
        simpa only [map_add,map_mul,map_pow,map_ofNat] using hder)
    have hh : 2 • Point.some _ _ h∈nonsingularReductionSubgroup R W :=
      NT0187WildTwoSlope.double_reduces_nonsingular W h1 h2m
        ((Ideal.pow_le_self (by norm_num : 2≠0)) h3) h4m h6m x y hxm 2
        (denominator_mem_square W h1 h3 x y hxm hy2) hN h
    have hf := (nonsingularReductionSubgroup R W).nsmul_mem hh 2
    simpa only [←mul_nsmul] using hf
end NT0187WildTwoStar

namespace NT0187WildTwoDepths
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma y_mem_cube (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^5) (x y : R)
    (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^2)
    (he : W.toAffine.Equation x y) : y∈maximalIdeal R^3 := by
  apply NT0187DepthSix.lift_square_depth 2 y hy
  have hx3 : x^3∈maximalIdeal R^6 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hx 3
  have ha2x : W.a₂*x^2∈maximalIdeal R^6 := by
    have hx4 : x^2∈maximalIdeal R^4 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
    simpa only [←pow_add] using Ideal.mul_mem_mul h2 hx4
  have ha4x : W.a₄*x∈maximalIdeal R^5 := by simpa only [←pow_add] using Ideal.mul_mem_mul h4 hx
  have ha1xy : W.a₁*x*y∈maximalIdeal R^5 := by
    have hax : W.a₁*x∈maximalIdeal R^3 := by simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hx
    simpa only [←pow_add] using Ideal.mul_mem_mul hax hy
  have ha3y : W.a₃*y∈maximalIdeal R^5 := by simpa only [←pow_add] using Ideal.mul_mem_mul h3 hy
  rw [equation W x y he]
  exact (maximalIdeal R^5).sub_mem ((maximalIdeal R^5).sub_mem
    ((maximalIdeal R^5).add_mem ((maximalIdeal R^5).add_mem
      ((maximalIdeal R^5).add_mem (Ideal.pow_le_pow_right (by norm_num : 5≤6) hx3)
        (Ideal.pow_le_pow_right (by norm_num : 5≤6) ha2x)) ha4x) h6) ha1xy) ha3y

lemma tangent_not_mem_fourth (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^2)
    (h4 : W.a₄∉maximalIdeal R^4) (x y : R)
    (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^3) :
    3*x^2+2*W.a₂*x+W.a₄-W.a₁*y∉maximalIdeal R^4 := by
  intro hh
  apply NT0187LongCuspDepths.tangent_not_mem_fourth W h2 h4 x hx
  have hay : W.a₁*y∈maximalIdeal R^4 := by
    simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hy
  simpa only [sub_add_cancel] using (maximalIdeal R^4).add_mem hh hay

lemma constant_mem_sixth (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^4)
    (x y : R) (hx : x∈maximalIdeal R^2) (hy : y∈maximalIdeal R^3)
    (he : W.toAffine.Equation x y) : W.a₆∈maximalIdeal R^6 := by
  have hy2 : y^2∈maximalIdeal R^6 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hy 2
  have hx3 : x^3∈maximalIdeal R^6 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hx 3
  have ha2x : W.a₂*x^2∈maximalIdeal R^6 := by
    have hx4 : x^2∈maximalIdeal R^4 := by simpa only [←pow_mul] using Ideal.pow_mem_pow hx 2
    simpa only [←pow_add] using Ideal.mul_mem_mul h2 hx4
  have ha4x : W.a₄*x∈maximalIdeal R^6 := by simpa only [←pow_add] using Ideal.mul_mem_mul h4 hx
  have ha1xy : W.a₁*x*y∈maximalIdeal R^6 := by
    have hax : W.a₁*x∈maximalIdeal R^3 := by simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hx
    simpa only [←pow_add] using Ideal.mul_mem_mul hax hy
  have ha3y : W.a₃*y∈maximalIdeal R^6 := by simpa only [←pow_add] using Ideal.mul_mem_mul h3 hy
  have heq := equation W x y he
  have hid : W.a₆=y^2-x^3-W.a₂*x^2-W.a₄*x+W.a₁*x*y+W.a₃*y := by linear_combination -heq
  rw [hid]
  exact (maximalIdeal R^6).add_mem ((maximalIdeal R^6).add_mem
    ((maximalIdeal R^6).sub_mem ((maximalIdeal R^6).sub_mem
      ((maximalIdeal R^6).sub_mem hy2 hx3) ha2x) ha4x) ha1xy) ha3y
end NT0187WildTwoDepths

namespace NT0187WildTwoTranslate
open WeierstrassCurve IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (ResidueField R)]
lemma improve_constant (W : WeierstrassCurve R) (n : ℕ)
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^(n+1))
    (h4 : W.a₄∈maximalIdeal R^(n+1)) (h6 : W.a₆∈maximalIdeal R^(2*n))
    (hchar : (2:R)∈maximalIdeal R) :
    ∃ C : VariableChange R, C.u=1 ∧
      (C • W).a₁=W.a₁ ∧ (C • W).a₂=W.a₂ ∧
      (C • W).a₃∈maximalIdeal R^(n+1) ∧
      (C • W).a₄∈maximalIdeal R^(n+1) ∧ (C • W).a₆∈maximalIdeal R^(2*n+1) := by
  have htwo : (2:ResidueField R)=0 := by
    simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr hchar
  letI : CharP (ResidueField R) 2 :=
    (CharP.charP_iff_prime_eq_zero (R:=ResidueField R) Nat.prime_two).mpr htwo
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h6div := h6
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h6div
  obtain ⟨a,ha⟩ := h6div
  obtain ⟨t,ht⟩ := surjective_frobenius (ResidueField R) 2 (residue R a)
  change t^2=residue R a at ht
  obtain ⟨r,hr⟩ := residue_surjective t
  have hrs : r^2-a∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simp only [map_sub,map_pow,hr,ht,sub_self])
  let c := π^n*r
  have hcm : c∈maximalIdeal R^n := by
    exact (maximalIdeal R^n).mul_mem_right _ (Ideal.pow_mem_pow hπ.not_isUnit n)
  let C := VariableChange.mk 1 0 0 c
  have he1 : (C • W).a₁=W.a₁ := by simp [C,variableChange_a₁]
  have he2 : (C • W).a₂=W.a₂ := by simp [C,variableChange_a₂]
  have he3 : (C • W).a₃=W.a₃+2*c := by simp [C,variableChange_a₃]
  have he4 : (C • W).a₄=W.a₄-c*W.a₁ := by simp [C,variableChange_a₄]
  have he6 : (C • W).a₆=W.a₆-c*W.a₃-c^2 := by simp [C,variableChange_a₆]
  refine ⟨C,rfl,he1,he2,?_,?_,?_⟩
  · rw [he3]
    exact (maximalIdeal R^(n+1)).add_mem h3 (by
      simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul hchar hcm)
  · rw [he4]
    exact (maximalIdeal R^(n+1)).sub_mem h4 (by
      simpa only [pow_one,←pow_succ] using Ideal.mul_mem_mul hcm h1)
  · have hconst : W.a₆-c^2∈maximalIdeal R^(2*n+1) := by
      have he : W.a₆-c^2= -(π^(2*n)*(r^2-a)) := by
        rw [ha]; dsimp only [c]; ring
      rw [he]
      apply (maximalIdeal R^(2*n+1)).neg_mem
      simpa only [pow_one,←pow_succ] using Ideal.mul_mem_mul
        (Ideal.pow_mem_pow hπ.not_isUnit (2*n)) hrs
    have hprod : c*W.a₃∈maximalIdeal R^(2*n+1) := by
      simpa only [←pow_add,show n+(n+1)=2*n+1 by omega] using Ideal.mul_mem_mul hcm h3
    rw [he6]
    have he : W.a₆-c*W.a₃-c^2=(W.a₆-c^2)-c*W.a₃ := by ring
    rw [he]
    exact (maximalIdeal R^(2*n+1)).sub_mem hconst hprod
end NT0187WildTwoTranslate

namespace NT0187WildTwoComponents
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing NT0187CoordinateReduction NT0187NOSPort
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
noncomputable local instance : DecidableEq K := Classical.decEq _
lemma all_doubles_depth_six (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^5) (h4' : W.a₄∉maximalIdeal R^4)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup R W := by
  by_cases hp : P∈nonsingularReductionSubgroup R W
  · exact (nonsingularReductionSubgroup R W).nsmul_mem hp 2
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 3≠0)) h4
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 5≠0)) h6
  have h2m : W.a₂∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 2≠0)) ha2
  obtain ⟨x,y,h,rfl,hx,hy⟩ := NT0187WildTwoComponents.singular_rep R W
    ((Ideal.pow_le_self (by norm_num : 3≠0)) h3) h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have hxy2 := NT0187WildTwoDepths.x_mem_square W h1 ha2
    (Ideal.pow_le_pow_right (by norm_num : 2≤3) h3) h4
    (Ideal.pow_le_pow_right (by norm_num : 4≤5) h6) x y hx hy heq
  have hx2 := hxy2.1
  have hy2 := hxy2.2
  have hy3 := NT0187WildTwoDepths.y_mem_cube W h1 ha2 h3 h4 h6 x y hx2 hy2 heq
  have hd : 2*y+W.a₁*x+W.a₃∈maximalIdeal R^3 := by
    exact (maximalIdeal R^3).add_mem ((maximalIdeal R^3).add_mem
      ((maximalIdeal R^3).mul_mem_left 2 hy3)
      (by simpa only [pow_one,←pow_succ'] using Ideal.mul_mem_mul h1 hx2)) h3
  exact NT0187WildTwoSlope.double_reduces_nonsingular W h1 h2m
    ((Ideal.pow_le_self (by norm_num : 3≠0)) h3) h4m h6m x y hx 3 hd
    (NT0187WildTwoDepths.tangent_not_mem_fourth W h1 ha2 h4' x y hx2 hy3) h

lemma all_mem_terminal (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^4)
    (h6 : W.a₆∈maximalIdeal R^5) (h6' : W.a₆∉maximalIdeal R^6)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    P∈nonsingularReductionSubgroup R W := by
  by_contra hp
  have h4m : W.a₄∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 4≠0)) h4
  have h6m : W.a₆∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 5≠0)) h6
  have h2m : W.a₂∈maximalIdeal R := (Ideal.pow_le_self (by norm_num : 2≠0)) ha2
  obtain ⟨x,y,h,rfl,hx,hy⟩ := NT0187WildTwoComponents.singular_rep R W
    ((Ideal.pow_le_self (by norm_num : 3≠0)) h3) h4m h6m P hp
  have heq : W.toAffine.Equation x y :=
    (Affine.map_equation (W:=W.toAffine) (f:=algebraMap R K) x y
      (IsFractionRing.injective R K)).mp h.1
  have h4c := Ideal.pow_le_pow_right (by norm_num : 3≤4) h4
  have hxy2 := NT0187WildTwoDepths.x_mem_square W h1 ha2
    (Ideal.pow_le_pow_right (by norm_num : 2≤3) h3) h4c
    (Ideal.pow_le_pow_right (by norm_num : 4≤5) h6) x y hx hy heq
  have hx2 := hxy2.1
  have hy2 := hxy2.2
  have hy3 := NT0187WildTwoDepths.y_mem_cube W h1 ha2 h3 h4c h6 x y hx2 hy2 heq
  exact h6' (NT0187WildTwoDepths.constant_mem_sixth W h1 ha2 h3 h4 x y hx2 hy3 heq)

lemma all_doubles_deep (W : WeierstrassCurve R)
    [(W.map (algebraMap R K)).IsElliptic]
    (h1 : W.a₁∈maximalIdeal R) (ha2 : W.a₂∈maximalIdeal R^2)
    (h3 : W.a₃∈maximalIdeal R^3) (h4 : W.a₄∈maximalIdeal R^3)
    (h6 : W.a₆∈maximalIdeal R^5)
    (hmin : W.a₄∉maximalIdeal R^4 ∨ W.a₆∉maximalIdeal R^6)
    (P : (W.map (algebraMap R K)).toAffine.Point) :
    2 • P∈nonsingularReductionSubgroup R W := by
  by_cases h4' : W.a₄∈maximalIdeal R^4
  · exact (nonsingularReductionSubgroup R W).nsmul_mem
      (all_mem_terminal R W h1 ha2 h3 h4' h6 (hmin.resolve_left (not_not_intro h4')) P) 2
  · exact all_doubles_depth_six R W h1 ha2 h3 h4 h6 h4' P
end NT0187WildTwoComponents

namespace NT0187WildTwoStar
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
lemma triple_translation (W : WeierstrassCurve R)
    (h1 : W.a₁∈maximalIdeal R) (h3 : W.a₃∈maximalIdeal R^2)
    (π A B C r : R) (hπ : Irreducible π)
    (h2 : W.a₂=π*A) (h4 : W.a₄=π^2*B) (h6 : W.a₆=π^3*C)
    (hr : (residue R r)^3+residue R A*(residue R r)^2+
      residue R B*residue R r+residue R C=0)
    (hd : 3*(residue R r)^2+2*residue R A*residue R r+residue R B=0)
    (ht : residue R A+3*residue R r=0) :
    let V := VariableChange.mk 1 (π*r) 0 0 • W
    V.a₁∈maximalIdeal R ∧ V.a₂∈maximalIdeal R^2 ∧ V.a₃∈maximalIdeal R^2 ∧
      V.a₄∈maximalIdeal R^3 ∧ V.a₆∈maximalIdeal R^4 := by
  let V := VariableChange.mk 1 (π*r) 0 0 • W
  have hv1 : V.a₁=W.a₁ := by simp [V,variableChange_a₁]
  have hv3 : V.a₃=W.a₃+π*r*W.a₁ := by simp [V,variableChange_a₃]
  have he2 : V.a₂=π*(A+3*r) := by
    simp only [V,variableChange_a₂,Units.val_one,inv_one,one_pow,one_mul,h2]
    ring
  have he4 : V.a₄=π^2*(B+2*A*r+3*r^2) := by
    simp only [V,variableChange_a₄,Units.val_one,inv_one,one_pow,one_mul,h2,h4]
    ring
  have he6 : V.a₆=π^3*(C+B*r+A*r^2+r^3) := by
    simp only [V,variableChange_a₆,Units.val_one,inv_one,one_pow,one_mul,h2,h4,h6]
    ring
  have hm2 : A+3*r∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simpa only [map_add,map_mul,map_ofNat] using ht)
  have hm4 : B+2*A*r+3*r^2∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simp only [map_add,map_mul,map_ofNat,map_pow]
    linear_combination hd)
  have hm6 : C+B*r+A*r^2+r^3∈maximalIdeal R := (residue_eq_zero_iff _).mp (by
    simp only [map_add,map_mul,map_pow]
    linear_combination hr)
  have hvm3 : V.a₃∈maximalIdeal R^2 := by
    rw [hv3]
    exact (maximalIdeal R^2).add_mem h3 (by
      simpa only [pow_two] using Ideal.mul_mem_mul
        ((maximalIdeal R).mul_mem_right r hπ.not_isUnit) h1)
  refine ⟨hv1.symm ▸ h1,?_,hvm3,?_,?_⟩
  · rw [he2,pow_two]; exact Ideal.mul_mem_mul hπ.not_isUnit hm2
  · rw [he4,pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 2) hm4
  · rw [he6,pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ.not_isUnit 3) hm6
end NT0187WildTwoStar

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma wild_two_terminal_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K] ^ 2)
    (h3 : W.a₃∈maximalIdeal 𝒪[K] ^ 3)
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 3) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 5) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  apply inertia_multiplier_fixed_torsion_linear O hO W hd 2 (by norm_num)
  dsimp only
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hm (a : 𝒪[K]) (n : ℕ) :
      f a∈maximalIdeal A^n ↔ a∈maximalIdeal 𝒪[K] ^ n :=
    NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ a n
  have hmin : W.a₄∉maximalIdeal 𝒪[K] ^ 4 ∨ W.a₆∉maximalIdeal 𝒪[K] ^ 6 := by
    by_contra hh
    push_neg at hh
    exact NT0187WeightedMinimal.not_minimal_of_weighted_depths (K:=K) W
      h1 ha2 h3 hh.1 hh.2 inferInstance
  have hmin' : (W.map f).a₄∉maximalIdeal A^4 ∨ (W.map f).a₆∉maximalIdeal A^6 := by
    simpa only [map_a₄,map_a₆,hm] using hmin
  intro P
  apply NT0187WildTwoComponents.all_doubles_deep A (W.map f)
    (by simpa only [pow_one] using (hm _ 1).mpr (by simpa using h1))
    ((hm _ _).mpr ha2) ((hm _ _).mpr h3) ((hm _ _).mpr h4) ((hm _ _).mpr h6) hmin' P
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma wild_two_deep_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (hchar : (2:𝒪[K])∈maximalIdeal 𝒪[K])
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K] ^ 2) (h3 : W.a₃∈maximalIdeal 𝒪[K] ^ 2)
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 3) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 4) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases h3c : W.a₃∈maximalIdeal 𝒪[K] ^ 3
  · obtain ⟨C,hu,hv1,hv2,hv3,hv4,hv6⟩ :=
      NT0187WildTwoTranslate.improve_constant W 2 h1 h3c h4 h6 hchar
    let V := C • W
    have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
        V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
    letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
    letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
      rw [←he]
      exact NT0187Minimal.integral_change_u_one_isMinimal _ C hu
    have hvd : V.Δ=W.Δ := by
      simp only [V,variableChange_Δ,hu,inv_one,Units.val_one,one_pow,one_mul]
    obtain ⟨c,hc⟩ := wild_two_terminal_fixed_torsion_linear O hO V
      (hv1.symm ▸ h1) (hvd.symm ▸ hd) (hv2.symm ▸ ha2) hv3 hv4 hv6
    refine ⟨c,?_⟩
    intro m hm hadm
    rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
      (C.map (algebraMap 𝒪[K] K)) m,he]
    exact hc m hm hadm
  · apply inertia_multiplier_fixed_torsion_linear O hO W hd 3 (by norm_num)
    dsimp only
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    have hA := NT0187InertiaExhaustion.restriction_condition O hO J
    let f := NT0187ChosenInertia.baseHom A hA
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
      NT0187ActualTameMinimal.generic_elliptic O hO W
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    have hm (a : 𝒪[K]) (n : ℕ) :
        f a∈maximalIdeal A^n ↔ a∈maximalIdeal 𝒪[K] ^ n :=
      NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ a n
    apply NT0187WildTwoComponents.all_triples A (W.map f) 2 (by norm_num) (by norm_num)
      (by simpa only [pow_one] using (hm _ 1).mpr (by simpa using h1))
      ((hm _ _).mpr ha2) ((hm _ _).mpr h3) (by simpa only [map_a₃,hm] using h3c)
      ((hm _ _).mpr h4) ((hm _ _).mpr h6)
    simpa only [map_ofNat,pow_one] using (hm 2 1).mpr (by simpa using hchar)
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma wild_two_star_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (hchar : (2:𝒪[K])∈maximalIdeal 𝒪[K])
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (h3 : W.a₃∈maximalIdeal 𝒪[K] ^ 2) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K])
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 2) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 3) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have ha2div := ha2
  have h4div := h4
  have h6div := h6
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at ha2div
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h4div h6div
  obtain ⟨a,ha⟩ := ha2div
  obtain ⟨b,hb⟩ := h4div
  obtain ⟨c,hc⟩ := h6div
  by_cases ht : ∃ t : 𝓀[K],
      t^3+residue 𝒪[K] a*t^2+residue 𝒪[K] b*t+residue 𝒪[K] c=0 ∧
      3*t^2+2*residue 𝒪[K] a*t+residue 𝒪[K] b=0 ∧ residue 𝒪[K] a+3*t=0
  · obtain ⟨t,hr,hd',ht'⟩ := ht
    obtain ⟨r,hr'⟩ := residue_surjective t
    rw [←hr'] at hr hd' ht'
    let C := VariableChange.mk 1 (π*r) 0 0
    let V := C • W
    obtain ⟨hv1,hv2,hv3,hv4,hv6⟩ := NT0187WildTwoStar.triple_translation W h1 h3 π a b c r hπ ha hb hc hr hd' ht'
    have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
        V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
    letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
    letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
      rw [←he]
      exact NT0187Minimal.integral_change_u_one_isMinimal _ C rfl
    have hvd : V.Δ=W.Δ := by
      simp only [V,C,variableChange_Δ,inv_one,Units.val_one,one_pow,one_mul]
    obtain ⟨d,hd⟩ := wild_two_deep_fixed_torsion_linear O hO V hchar hv1 (hvd.symm ▸ hd) hv2 hv3 hv4 hv6
    refine ⟨d,?_⟩
    intro m hm hadm
    rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
      (C.map (algebraMap 𝒪[K] K)) m,he]
    exact hd m hm hadm
  · apply inertia_multiplier_fixed_torsion_linear O hO W hd 4 (by norm_num)
    dsimp only
    let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
    let J := NT0187AbsoluteDVR.fixedField (K:=K) O
    have hA := NT0187InertiaExhaustion.restriction_condition O hO J
    let f := NT0187ChosenInertia.baseHom A hA
    letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
    letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
      NT0187ActualTameMinimal.generic_elliptic O hO W
    have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
    letI : IsLocalHom f := ⟨fun x hx => by
      by_contra hn
      have hn' : x∈maximalIdeal 𝒪[K] ^ 1 := by simpa only [pow_one] using hn
      have hh := (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ x 1).mpr hn'
      have hh' : f x∈maximalIdeal A := by simpa only [pow_one] using hh
      exact hh' hx⟩
    let φ := ResidueField.map f
    have hnt : ∀ t : ResidueField A,
        t^3+residue A (f a)*t^2+residue A (f b)*t+residue A (f c)=0 →
        3*t^2+2*residue A (f a)*t+residue A (f b)=0 → residue A (f a)+3*t≠0 := by
      intro t hr hd' ht'
      obtain ⟨r,hr',hr,hd',ht'⟩ := NT0187LongCubicDescent.triple_root_descends φ
        (residue 𝒪[K] a) (residue 𝒪[K] b) (residue 𝒪[K] c) t hr hd' ht'
      exact ht ⟨r,hr,hd',ht'⟩
    intro P
    apply NT0187WildTwoStar.all_four_of_nontriple A (W.map f)
      (by simpa only [pow_one] using
        (NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₁ 1).mpr (by simpa using h1))
      ((NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ W.a₃ 2).mpr h3) (f π) (f a) (f b) (f c)
      hfπ (by simpa only [map_a₂,map_mul] using congrArg f ha)
      (by simpa only [map_a₄,map_mul,map_pow] using congrArg f hb)
      (by simpa only [map_a₆,map_mul,map_pow] using congrArg f hc) hnt P
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma wild_two_quasi_star_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (hchar : (2:𝒪[K])∈maximalIdeal 𝒪[K])
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K]) (h3 : W.a₃∈maximalIdeal 𝒪[K] ^ 2)
    (h4 : W.a₄∈maximalIdeal 𝒪[K] ^ 2) (h6 : W.a₆∈maximalIdeal 𝒪[K] ^ 2) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  obtain ⟨C,hu,hv1,hv2,hv3,hv4,hv6⟩ :=
    NT0187WildTwoTranslate.improve_constant W 1 h1 h3 h4 h6 hchar
  let V := C • W
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
    rw [←he]
    exact NT0187Minimal.integral_change_u_one_isMinimal _ C hu
  have hvd : V.Δ=W.Δ := by
    simp only [V,variableChange_Δ,hu,inv_one,Units.val_one,one_pow,one_mul]
  obtain ⟨c,hc⟩ := wild_two_star_fixed_torsion_linear O hO V hchar
    (hv1.symm ▸ h1) hv3 (hvd.symm ▸ hd) (hv2.symm ▸ ha2) hv4 hv6
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma wild_two_cusp_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (hchar : (2:𝒪[K])∈maximalIdeal 𝒪[K])
    (h1 : W.a₁∈maximalIdeal 𝒪[K]) (h3 : W.a₃∈maximalIdeal 𝒪[K]) (hd : W.Δ∈maximalIdeal 𝒪[K])
    (ha2 : W.a₂∈maximalIdeal 𝒪[K])
    (h4 : W.a₄∈maximalIdeal 𝒪[K]) (h6 : W.a₆∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases hs : W.a₃∈maximalIdeal 𝒪[K] ^ 2 ∧ W.a₄∈maximalIdeal 𝒪[K] ^ 2 ∧ W.a₆∈maximalIdeal 𝒪[K] ^ 2
  · exact wild_two_quasi_star_fixed_torsion_linear O hO W hchar h1 hd ha2 hs.1 hs.2.1 hs.2.2
  apply inertia_multiplier_fixed_torsion_linear O hO W hd 6 (by norm_num)
  dsimp only
  let A := NT0187AbsoluteDVR.fixedRing (K:=K) O
  let J := NT0187AbsoluteDVR.fixedField (K:=K) O
  have hA := NT0187InertiaExhaustion.restriction_condition O hO J
  let f := NT0187ChosenInertia.baseHom A hA
  letI := NT0187AbsoluteDVR.fixedRing_isDiscreteValuationRing O hO
  letI : ((W.map f).map (algebraMap A J)).IsElliptic :=
    NT0187ActualTameMinimal.generic_elliptic O hO W
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfπ := (NT0187AbsoluteDVR.uniformizer_and_dvr O hO hπ).1
  have hm (a : 𝒪[K]) (n : ℕ) :
      f a∈maximalIdeal A^n ↔ a∈maximalIdeal 𝒪[K] ^ n :=
    NT0187UnramifiedDepth.mem_pow_iff f hπ hfπ a n
  have h2m : (W.map f).a₂∈maximalIdeal A := by
    simpa only [map_a₂,pow_one] using (hm W.a₂ 1).mpr (by simpa using ha2)
  have h4m : (W.map f).a₄∈maximalIdeal A := by
    simpa only [map_a₄,pow_one] using (hm W.a₄ 1).mpr (by simpa using h4)
  have h6m : (W.map f).a₆∈maximalIdeal A := by
    simpa only [map_a₆,pow_one] using (hm W.a₆ 1).mpr (by simpa using h6)
  have h1m : (W.map f).a₁∈maximalIdeal A := by
    simpa only [map_a₁,pow_one] using (hm W.a₁ 1).mpr (by simpa using h1)
  have h3m : (W.map f).a₃∈maximalIdeal A := by
    simpa only [map_a₃,pow_one] using (hm W.a₃ 1).mpr (by simpa using h3)
  intro P
  by_cases h6sq : W.a₆∈maximalIdeal 𝒪[K] ^ 2
  · by_cases h4sq : W.a₄∈maximalIdeal 𝒪[K] ^ 2
    · have h3sq : W.a₃∉maximalIdeal 𝒪[K] ^ 2 := fun hh => hs ⟨hh,h4sq,h6sq⟩
      have hh := NT0187WildTwoComponents.all_triples A (W.map f) 1
        (by norm_num) (by norm_num) h1m (by simpa only [pow_one] using h2m)
        (by simpa only [pow_one] using h3m) (by simpa only [map_a₃,hm] using h3sq)
        ((hm _ _).mpr h4sq) ((hm _ _).mpr h6sq)
        (by simpa only [map_ofNat,pow_one] using (hm 2 1).mpr (by simpa using hchar)) P
      have hh' := (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 2
      simpa only [←mul_nsmul] using hh'
    · have hh := NT0187NOSPort.all_doubles_mem_nonsingularReductionSubgroup A (W.map f)
        h1m h2m h3m h4m (by simpa only [map_a₄,hm] using h4sq) h6m P
      have hh' := (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 3
      simpa only [←mul_nsmul] using hh'
  · have hh : P∈NT0187NOSPort.nonsingularReductionSubgroup A (W.map f) :=
      NT0187CoordinateReduction.all_points_reduce_nonsingular_of_constant_not_mem_square
        (W.map f) h3m h4m h6m (by simpa only [map_a₆,hm] using h6sq) P
    exact (NT0187NOSPort.nonsingularReductionSubgroup A (W.map f)).nsmul_mem hh 6
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing NT0187Counting
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
noncomputable local instance (L : IntermediateField K F) : DecidableEq L := Classical.decEq _
local instance : IsAlgClosure K F :=
  (isAlgClosure_iff K F).mpr ⟨inferInstance,inferInstance⟩
local instance : IsGalois K F := ⟨⟩
include hO in
lemma additive_fixed_torsion_linear (W : WeierstrassCurve 𝒪[K])
    [(W.map (algebraMap 𝒪[K] K)).IsElliptic]
    [IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K))]
    (hd : W.Δ∈maximalIdeal 𝒪[K])
    (hc4 : W.c₄∈maximalIdeal 𝒪[K]) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion (W.map (algebraMap 𝒪[K] K)) O m) ≤ C * m := by
  by_cases h2 : IsUnit (2:𝒪[K])
  · exact two_unit_additive_fixed_torsion_linear O hO W h2 hd hc4
  obtain ⟨C,hu,hs⟩ := NT0187CuspNormalization.exists_integral_cusp_normalization
    (residue 𝒪[K]) residue_surjective W
    (by rw [map_Δ]; exact (residue_eq_zero_iff _).mpr hd)
    (by rw [map_c₄]; exact (residue_eq_zero_iff _).mpr hc4)
  let V := C • W
  have he : (C.map (algebraMap 𝒪[K] K)) • W.map (algebraMap 𝒪[K] K) =
      V.map (algebraMap 𝒪[K] K) := W.map_variableChange _ C
  letI : (V.map (algebraMap 𝒪[K] K)).IsElliptic := by rw [←he]; infer_instance
  letI : IsMinimal 𝒪[K] (V.map (algebraMap 𝒪[K] K)) := by
    rw [←he]
    exact NT0187Minimal.integral_change_u_one_isMinimal _ C hu
  have hvd : V.Δ=W.Δ := by
    simp only [V,variableChange_Δ,hu,inv_one,Units.val_one,one_pow,one_mul]
  have hv1 : V.a₁∈maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff _).mp (congrArg WeierstrassCurve.a₁ hs)
  have hv2 : V.a₂∈maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff _).mp (congrArg WeierstrassCurve.a₂ hs)
  have hv3 : V.a₃∈maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff _).mp (congrArg WeierstrassCurve.a₃ hs)
  have hv4 : V.a₄∈maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff _).mp (congrArg WeierstrassCurve.a₄ hs)
  have hv6 : V.a₆∈maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff _).mp (congrArg WeierstrassCurve.a₆ hs)
  obtain ⟨c,hc⟩ := wild_two_cusp_fixed_torsion_linear O hO V
    ((mem_maximalIdeal _).mpr h2) hv1 hv3 (hvd.symm ▸ hd) hv2 hv4 hv6
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O (W.map (algebraMap 𝒪[K] K))
    (C.map (algebraMap 𝒪[K] K)) m,he]
  exact hc m hm hadm
end
end NT0187CuspFixedBound

namespace NT0187CuspFixedBound
open ValuativeRel WeierstrassCurve LeanNTBench.EllipticCurve IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
noncomputable section
variable {K F : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [PerfectField K] [PerfectField 𝓀[K]] [Field F] [Algebra K F]
  [IsAlgClosed F] [Algebra.IsAlgebraic K F]
  (O : ValuationSubring F)
  (hO : (O.comap (algebraMap K F)).toSubring=(algebraMap 𝒪[K] K).range)
noncomputable local instance : DecidableEq F := Classical.decEq _
include hO in
lemma additive_model_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (hadd : HasAdditiveReduction 𝒪[K] E) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  letI := hadd.toIsMinimal
  let W := E.integralModel 𝒪[K]
  have he : W.map (algebraMap 𝒪[K] K)=E := E.baseChange_integralModel_eq 𝒪[K]
  letI : (W.map (algebraMap 𝒪[K] K)).IsElliptic := he.symm ▸ inferInstance
  letI : IsMinimal 𝒪[K] (W.map (algebraMap 𝒪[K] K)) := he.symm ▸ inferInstance
  have hd : W.Δ∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.Δ).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).Δ) < 1
    rw [integralModel_Δ_eq]
    exact hadd.badReduction
  have hc : W.c₄∈maximalIdeal 𝒪[K] := by
    apply (valuation_lt_one_iff_mem (K:=K) (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) W.c₄).mp
    change valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
      (algebraMap 𝒪[K] K (E.integralModel 𝒪[K]).c₄) < 1
    rw [integralModel_c₄_eq]
    exact hadd.additiveReduction
  simpa only [he] using additive_fixed_torsion_linear O hO W hd hc

include hO in
lemma additive_minimal_bound (E : WeierstrassCurve K) [E.IsElliptic]
    (hadd : HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K])) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
      Nat.card (NT0187.InertiaFixedTorsion E O m) ≤ C * m := by
  let D := (E.exists_isMinimal 𝒪[K]).choose
  letI : (E.minimal 𝒪[K]).IsElliptic := by
    change (D • E).IsElliptic
    infer_instance
  obtain ⟨c,hc⟩ := additive_model_bound O hO (E.minimal 𝒪[K]) hadd
  refine ⟨c,?_⟩
  intro m hm hadm
  rw [fixed_torsion_card_variableChange O E D m]
  exact hc m hm hadm

include hO in
lemma unbounded_torsion_not_additive (E : WeierstrassCurve K) [E.IsElliptic]
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    ¬HasAdditiveReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  intro hadd
  obtain ⟨c,hc⟩ := additive_minimal_bound O hO E hadd
  obtain ⟨m,hm,hm1,hadm,htriv⟩ := hu (c+1)
  have hb := hc m hm1 hadm
  rw [NT0187.fixed_torsion_card_of_trivial E O m htriv,
    NT0187.torsion_card E m hm1 hadm] at hb
  nlinarith
include hO in
lemma unbounded_torsion_good (E : WeierstrassCurve K) [E.IsElliptic]
    (hu : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
      IsInertiaTrivialOnTorsion (Kbar:=F) E O m) :
    HasGoodReduction 𝒪[K] (E.minimal 𝒪[K]) := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R:=𝒪[K]) (W:=E.minimal 𝒪[K]) with hg | hm | ha
  · exact hg
  · exact (unbounded_torsion_not_multiplicative O hO E hu hm).elim
  · exact (unbounded_torsion_not_additive O hO E hu ha).elim

include hO in
lemma bad_reduction_bound (E : WeierstrassCurve K) [E.IsElliptic] :
    NT0187.BadReductionBound E O := by
  intro hbad
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R:=𝒪[K]) (W:=E.minimal 𝒪[K]) with hg | hm | ha
  · exact (hbad hg).elim
  · exact multiplicative_minimal_bound O hO E hm
  · exact additive_minimal_bound O hO E ha
end
end NT0187CuspFixedBound

namespace GTM106Arith_Ch7_P201

open ValuativeRel
open LeanNTBench.EllipticCurve

namespace GTM106.NumberTheoryBenchmark.Ch7

/-- Silverman VII.7.1: the Neron-Ogg-Shafarevich criterion for an elliptic
curve over a complete discretely valued field with the perfectness
conventions of Chapter VII (printed p.185). Local compactness and finiteness
of the residue field are not required. The minimal Weierstrass equation,
geometric torsion, Tate module and inertia action are all canonically
constructed from the curve, the closure and the valuation above the base. -/
theorem thm_7_1
    (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (𝒪bar : ValuationSubring Kbar)
    (h𝒪bar : (𝒪bar.comap (algebraMap K Kbar)).toSubring =
      (algebraMap 𝒪[K] K).range) :
    List.TFAE
      [ WeierstrassCurve.HasGoodReduction 𝒪[K] (W.minimal 𝒪[K]),
        (∀ m : ℕ, 1 ≤ m → (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) →
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W 𝒪bar m),
        (∃ ℓ : ℕ, ℓ.Prime ∧ ringChar 𝓀[K] ≠ ℓ ∧
          IsInertiaTrivialOnTate (Kbar := Kbar) W 𝒪bar ℓ),
        (∀ ℓ : ℕ, ℓ.Prime → ringChar 𝓀[K] ≠ ℓ →
          IsInertiaTrivialOnTate (Kbar := Kbar) W 𝒪bar ℓ),
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ (ringChar 𝓀[K] = 0 ∨ Nat.Coprime m (ringChar 𝓀[K])) ∧
          IsInertiaTrivialOnTorsion (Kbar := Kbar) W 𝒪bar m) ] := by
  classical
  tfae_have 1 → 2 := NT0187.good_implies_torsion W 𝒪bar h𝒪bar
  tfae_have 2 → 4 := NT0187.all_torsion_implies_all_tate W 𝒪bar
  tfae_have 4 → 3 := NT0187.all_tate_implies_exists_tate W 𝒪bar
  tfae_have 3 → 5 := NT0187.exists_tate_implies_unbounded_torsion W 𝒪bar
  tfae_have 5 → 1 := NT0187CuspFixedBound.unbounded_torsion_good 𝒪bar h𝒪bar W
  tfae_finish

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P201

#print axioms GTM106Arith_Ch7_P201.GTM106.NumberTheoryBenchmark.Ch7.thm_7_1
