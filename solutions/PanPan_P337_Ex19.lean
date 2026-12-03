/- @problem
id:          NT-0374
book:        PanPan
source:      PanPan, P337 Ex19
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P337_Ex19.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/383
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-!
NT0374 / Pan--Pan, Foundations of Analytic Number Theory, P337 Ex19.
Standalone proof assembled from the verified NT0374 round 1 development.

The proof uses the genuine classical Vinogradov mean value theorem and
analytic large sieve ported from Salt commit
64d4770765f318fca91bdf686c0fa6e05535bc68. Original copyright and attribution
are retained below. Proof-only analytic constructions and all dependencies
are inlined in this file.
-/

/- Source: .workspace/tmp/NT0374R1VmvtBase.lean -/
section

/-! Standalone genuine Salt VMVT dependency assembly for NT0374.
Recovered commit 64d4770765f318fca91bdf686c0fa6e05535bc68.
Compatibility-ported source; original source attribution retained. -/

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/ExpSum/Basic.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Exponential sums: the additive character `eR` and the Weyl–van der Corput A-process

This file opens the exponential-sum track of the LITTLEWOOD campaign.

## The additive character

We work with the normalized additive character `e(x) = exp(2πix)`, written `eR`
here. We define it locally rather than reuse mathlib's `Real.fourierChar`: the
latter lands in the group `Circle` and drags a `↑(·) : Circle → ℂ` coercion plus
`AddChar` plumbing through every manipulation. For sums of complex numbers with
norms and conjugation — all we need — a bare `eR : ℝ → ℂ` with a five-lemma API
is strictly cleaner. The API: `eR_add`, `norm_eR`, `eR_neg`, `conj_eR`, and the
differencing identity `eR_mul_conj`.

## The A-process (Weyl differencing / van der Corput)

For a phase `f : ℤ → ℝ` we bound the exponential sum `S = ∑ eR (f n)` over a
window `Ioc a (a+N)` by an average of *differenced* sums. This is the
foundational inequality of the van der Corput method
(Iwaniec–Kowalski Lemma 8.17, Graham–Kolesnik Lemma 2.5), absent from mathlib.

We take `f : ℤ → ℝ` (not `ℕ → ℝ`): the differenced phase `f (n + h) - f n` with
`h : ℤ` an integer shift is then well-typed with no `toNat`/coercion friction,
and the window `Finset.Ioc (a : ℤ) (a + N)` translates cleanly. This is strictly
more general than `ℕ → ℝ` and composes fine with the k-th derivative test
(the intended consumer), which samples a real phase at integer points.
-/

namespace Salt.ExpSum

open Finset
open scoped ComplexConjugate

/-- The normalized additive character `e(x) = exp(2πix)`. -/
noncomputable def eR (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

@[simp] lemma norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  have h : eR x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [eR]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  rw [eR, eR, eR, ← Complex.exp_add]; congr 1; push_cast; ring

lemma eR_neg (x : ℝ) : eR (-x) = (eR x)⁻¹ := by
  rw [eR, eR, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma conj_eR (x : ℝ) : conj (eR x) = eR (-x) := by
  rw [eR_neg]; exact (Complex.inv_eq_conj (norm_eR x)).symm

/-- The differencing identity: `eR x · conj (eR y) = eR (x - y)`. -/
lemma eR_mul_conj (x y : ℝ) : eR x * conj (eR y) = eR (x - y) := by
  rw [conj_eR, ← eR_add, ← sub_eq_add_neg]

/-! ## Reindexing helpers for the A-process -/

/-- Translating the window: for `z` vanishing off `Ioc a (a+N)` and a shift
`0 ≤ r ≤ H`, summing `z (· + r)` over the enlarged window `Ioc (a-H) (a+N)`
recovers the full sum of `z`. -/
lemma sum_shift_single (z : ℤ → ℂ) (a : ℤ) (N H : ℕ)
    (hz : ∀ n ∉ Ioc a (a + N), z n = 0) {r : ℤ} (hr0 : 0 ≤ r) (hrH : r ≤ H) :
    ∑ n ∈ Ioc (a - H) (a + N), z (n + r) = ∑ n ∈ Ioc a (a + N), z n := by
  have hmap : (Ioc (a - (H : ℤ)) (a + N)).map (addRightEmbedding r)
      = Ioc (a - H + r) (a + N + r) := map_add_right_Ioc _ _ _
  calc ∑ n ∈ Ioc (a - (H : ℤ)) (a + N), z (n + r)
      = ∑ m ∈ (Ioc (a - (H : ℤ)) (a + N)).map (addRightEmbedding r), z m := by
        rw [Finset.sum_map]; simp only [addRightEmbedding_apply]
    _ = ∑ m ∈ Ioc (a - H + r) (a + N + r), z m := by rw [hmap]
    _ = ∑ n ∈ Ioc a (a + N), z n := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_Ioc] at hx ⊢
          omega
        · intro x _ hx
          exact hz x hx

/-- Translating the *product* window: shifting both factors by `-r'` collects the
differenced product over the overlap window with `h = r - r'`. -/
lemma sum_shift_prod (z : ℤ → ℂ) (a : ℤ) (N H : ℕ)
    (hz : ∀ n ∉ Ioc a (a + N), z n = 0) {r r' : ℤ}
    (hr'0 : 0 ≤ r') (hr'H : r' ≤ H) :
    ∑ n ∈ Ioc (a - (H : ℤ)) (a + N), z (n + r) * conj (z (n + r')) =
      ∑ m ∈ (Ioc a (a + N)).filter (fun m => m + (r - r') ∈ Ioc a (a + N)),
        z (m + (r - r')) * conj (z m) := by
  have hmap : (Ioc (a - (H : ℤ)) (a + N)).map (addRightEmbedding r')
      = Ioc (a - H + r') (a + N + r') := map_add_right_Ioc _ _ _
  calc ∑ n ∈ Ioc (a - (H : ℤ)) (a + N), z (n + r) * conj (z (n + r'))
      = ∑ n ∈ Ioc (a - (H : ℤ)) (a + N),
          z ((n + r') + (r - r')) * conj (z (n + r')) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [show (n + r') + (r - r') = n + r by ring]
    _ = ∑ m ∈ (Ioc (a - (H : ℤ)) (a + N)).map (addRightEmbedding r'),
          z (m + (r - r')) * conj (z m) := by
        rw [Finset.sum_map]; simp only [addRightEmbedding_apply]
    _ = ∑ m ∈ Ioc (a - H + r') (a + N + r'), z (m + (r - r')) * conj (z m) := by
        rw [hmap]
    _ = ∑ m ∈ (Ioc a (a + N)).filter (fun m => m + (r - r') ∈ Ioc a (a + N)),
          z (m + (r - r')) * conj (z m) := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
          omega
        · intro x _ hxni
          rw [Finset.mem_filter, not_and] at hxni
          by_cases hxI : x ∈ Ioc a (a + N)
          · rw [hz _ (hxni hxI), zero_mul]
          · rw [hz x hxI, map_zero, mul_zero]

/-! ## The A-process inequality -/

/-- **The Weyl–van der Corput A-process inequality** (Iwaniec–Kowalski Lemma 8.17,
Graham–Kolesnik Lemma 2.5), abstract complex-sequence form. For `z : ℤ → ℂ`
supported on the window `Ioc a (a+N)`, the squared norm of `∑ z` is bounded by an
average — with explicit constant `(N+H)/(H+1)` — of the differenced
auto-correlation sums over the `2H+1` shifts `|h| ≤ H`.

Proof: write `(H+1)·S` as a shifted double count over the enlarged window
`Ioc (a-H) (a+N)`, apply Cauchy–Schwarz, expand the square and collect the
diagonal pairs `(r, r')` by their difference `h = r - r'`. -/
theorem weyl_vdC_sq (z : ℤ → ℂ) (a : ℤ) (N H : ℕ) (_hH : 1 ≤ H) (_hHN : H ≤ N)
    (hz : ∀ n ∉ Ioc a (a + N), z n = 0) :
    ‖∑ n ∈ Ioc a (a + N), z n‖ ^ 2 ≤
      ((N + H : ℝ) / (H + 1)) *
        ∑ h ∈ Icc (-(H : ℤ)) H,
          ‖∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
              z (n + h) * conj (z n)‖ := by
  classical
  set S : ℂ := ∑ n ∈ Ioc a (a + N), z n with hSdef
  set R : Finset ℤ := Icc (0 : ℤ) H with hRdef
  set J : Finset ℤ := Ioc (a - (H : ℤ)) (a + N) with hJdef
  set w : ℤ → ℂ := fun n => ∑ r ∈ R, z (n + r) with hwdef
  set G : ℤ → ℂ :=
    fun h => ∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
      z (n + h) * conj (z n) with hGdef
  -- Fold the goal's inner sums into `G`.
  rw [show (∑ h ∈ Icc (-(H : ℤ)) H,
        ‖∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
            z (n + h) * conj (z n)‖) = ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ from by
      simp only [hGdef]]
  -- Cardinalities.
  have hRcard : R.card = H + 1 := by rw [hRdef, Int.card_Icc]; omega
  have hJcard : (J.card : ℝ) = N + H := by
    have hc : J.card = N + H := by rw [hJdef, Int.card_Ioc]; omega
    rw [hc]; push_cast; ring
  -- Claim 1: `(H+1)·S` as a shifted double count.
  have hClaim1 : ∑ n ∈ J, w n = ((H : ℂ) + 1) * S := by
    have hinner : ∀ r ∈ R, ∑ n ∈ J, z (n + r) = S := by
      intro r hr
      rw [hRdef, Finset.mem_Icc] at hr
      rw [hJdef, hSdef]
      exact sum_shift_single z a N H hz hr.1 hr.2
    calc ∑ n ∈ J, w n = ∑ n ∈ J, ∑ r ∈ R, z (n + r) := by simp only [hwdef]
      _ = ∑ r ∈ R, ∑ n ∈ J, z (n + r) := Finset.sum_comm
      _ = ∑ r ∈ R, S := Finset.sum_congr rfl hinner
      _ = R.card • S := Finset.sum_const S
      _ = ((H : ℂ) + 1) * S := by rw [hRcard, nsmul_eq_mul]; push_cast; ring
  -- Claim 2: Cauchy–Schwarz for the double count.
  have hClaim2 : ‖∑ n ∈ J, w n‖ ^ 2 ≤ (N + H : ℝ) * ∑ n ∈ J, ‖w n‖ ^ 2 := by
    have h1 : ‖∑ n ∈ J, w n‖ ≤ ∑ n ∈ J, ‖w n‖ := norm_sum_le _ _
    have h2 : (∑ n ∈ J, ‖w n‖) ^ 2 ≤ (J.card : ℝ) * ∑ n ∈ J, ‖w n‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun n => ‖w n‖)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
    calc ‖∑ n ∈ J, w n‖ ^ 2 ≤ (∑ n ∈ J, ‖w n‖) ^ 2 := by
          nlinarith [h1, norm_nonneg (∑ n ∈ J, w n),
            Finset.sum_nonneg (fun n (_ : n ∈ J) => norm_nonneg (w n))]
      _ ≤ (J.card : ℝ) * ∑ n ∈ J, ‖w n‖ ^ 2 := h2
      _ = (N + H : ℝ) * ∑ n ∈ J, ‖w n‖ ^ 2 := by rw [hJcard]
  -- Claim 3: expand the square, collect by the difference `h = r - r'`.
  have hstep1 : ((∑ n ∈ J, ‖w n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ J, w n * conj (w n) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstep2 : ∑ n ∈ J, w n * conj (w n)
      = ∑ n ∈ J, ∑ r ∈ R, ∑ r' ∈ R, z (n + r) * conj (z (n + r')) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hwdef]
    rw [map_sum, Finset.sum_mul_sum]
  have hstep3 : ∑ n ∈ J, ∑ r ∈ R, ∑ r' ∈ R, z (n + r) * conj (z (n + r'))
      = ∑ r ∈ R, ∑ r' ∈ R, G (r - r') := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r' hr' => ?_)
    rw [hRdef, Finset.mem_Icc] at hr'
    rw [hGdef, hJdef]
    exact sum_shift_prod z a N H hz hr'.1 hr'.2
  have h3a : (∑ n ∈ J, ‖w n‖ ^ 2 : ℝ) = (∑ r ∈ R, ∑ r' ∈ R, G (r - r')).re := by
    have hC : ((∑ n ∈ J, ‖w n‖ ^ 2 : ℝ) : ℂ)
        = ∑ r ∈ R, ∑ r' ∈ R, G (r - r') := by
      rw [hstep1, hstep2, hstep3]
    calc (∑ n ∈ J, ‖w n‖ ^ 2 : ℝ)
        = (((∑ n ∈ J, ‖w n‖ ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]
      _ = (∑ r ∈ R, ∑ r' ∈ R, G (r - r')).re := by rw [hC]
  have h3b : (∑ r ∈ R, ∑ r' ∈ R, G (r - r')).re
      ≤ (H + 1 : ℝ) * ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := by
    rw [Complex.re_sum]
    have hre : ∀ r ∈ R, (∑ r' ∈ R, G (r - r')).re
        ≤ ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := by
      intro r hr
      rw [hRdef, Finset.mem_Icc] at hr
      obtain ⟨hr0, hrH⟩ := hr
      rw [Complex.re_sum]
      calc ∑ r' ∈ R, (G (r - r')).re
          ≤ ∑ r' ∈ R, ‖G (r - r')‖ := Finset.sum_le_sum (fun r' _ => Complex.re_le_norm _)
        _ = ∑ h ∈ R.image (fun r' => r - r'), ‖G h‖ := by
            have hinj : Set.InjOn (fun r' : ℤ => r - r') (R : Set ℤ) := by
              intro x _ y _ hxy
              simp only [sub_right_inj] at hxy
              exact hxy
            rw [Finset.sum_image hinj]
        _ ≤ ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro h hh
              simp only [Finset.mem_image] at hh
              obtain ⟨r', hr', rfl⟩ := hh
              rw [hRdef, Finset.mem_Icc] at hr'
              obtain ⟨hr'0, hr'H⟩ := hr'
              simp only [Finset.mem_Icc]
              omega
            · intro h _ _; exact norm_nonneg _
    calc ∑ r ∈ R, (∑ r' ∈ R, G (r - r')).re
        ≤ ∑ r ∈ R, ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := Finset.sum_le_sum hre
      _ = R.card • ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := Finset.sum_const _
      _ = (H + 1 : ℝ) * ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖ := by
          rw [hRcard, nsmul_eq_mul]; push_cast; ring
  -- Combine the three claims.
  have hnormEq : ‖∑ n ∈ J, w n‖ = ((H : ℝ) + 1) * ‖S‖ := by
    rw [hClaim1, norm_mul]
    congr 1
    rw [show ((H : ℂ) + 1) = (((H : ℝ) + 1 : ℝ) : ℂ) from by push_cast; ring]
    exact Complex.norm_of_nonneg (by positivity)
  have hbig : ((H : ℝ) + 1) ^ 2 * ‖S‖ ^ 2
      ≤ (N + H : ℝ) * ((H + 1 : ℝ) * ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖) := by
    calc ((H : ℝ) + 1) ^ 2 * ‖S‖ ^ 2 = ‖∑ n ∈ J, w n‖ ^ 2 := by rw [hnormEq]; ring
      _ ≤ (N + H : ℝ) * ∑ n ∈ J, ‖w n‖ ^ 2 := hClaim2
      _ ≤ (N + H : ℝ) * ((H + 1 : ℝ) * ∑ h ∈ Icc (-(H : ℤ)) H, ‖G h‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [h3a]; exact h3b
  have hHpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  nlinarith [hbig, hHpos, mul_pos hHpos hHpos]

/-- **The A-process for exponential sums.** Specializing `weyl_vdC_sq` to the
sequence `z n = e(f n)` (extended by zero off the window). The differenced
auto-correlations become the classical `∑ e(f (n+h) - f n)`. This is the form the
van der Corput derivative tests consume. -/
theorem weyl_vdC_expSum (f : ℤ → ℝ) (a : ℤ) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N) :
    ‖∑ n ∈ Ioc a (a + N), eR (f n)‖ ^ 2 ≤
      ((N + H : ℝ) / (H + 1)) *
        ∑ h ∈ Icc (-(H : ℤ)) H,
          ‖∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
              eR (f (n + h) - f n)‖ := by
  classical
  set z : ℤ → ℂ := fun n => if n ∈ Ioc a (a + N) then eR (f n) else 0 with hzdef
  have hz : ∀ n ∉ Ioc a (a + N), z n = 0 := by
    intro n hn; simp only [hzdef, if_neg hn]
  have hLHS : ∑ n ∈ Ioc a (a + N), z n = ∑ n ∈ Ioc a (a + N), eR (f n) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [hzdef, if_pos hn]
  have hInner : ∀ h : ℤ,
      ∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
          z (n + h) * conj (z n)
        = ∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
            eR (f (n + h) - f n) := by
    intro h
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hnhI⟩ := hn
    simp only [hzdef]
    rw [if_pos hnhI, if_pos hnI, eR_mul_conj]
  calc ‖∑ n ∈ Ioc a (a + N), eR (f n)‖ ^ 2
      = ‖∑ n ∈ Ioc a (a + N), z n‖ ^ 2 := by rw [hLHS]
    _ ≤ ((N + H : ℝ) / (H + 1)) *
          ∑ h ∈ Icc (-(H : ℤ)) H,
            ‖∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
                z (n + h) * conj (z n)‖ := weyl_vdC_sq z a N H hH hHN hz
    _ = ((N + H : ℝ) / (H + 1)) *
          ∑ h ∈ Icc (-(H : ℤ)) H,
            ‖∑ n ∈ (Ioc a (a + N)).filter (fun n => n + h ∈ Ioc a (a + N)),
                eR (f (n + h) - f n)‖ := by
        congr 1
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [hInner h]

end Salt.ExpSum

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Defs.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The Vinogradov mean-value counting object `J_k`

This file opens the VMVT campaign by porting the counting object `J_k(A, b)`
and the elementary parts of **Lemma 24.1** of Vaughan's PSU Chapter 24 notes.

## The object

For `k b : ℕ` and a finite set `A ⊆ ℤ`, `J_k(A, b)` counts the pairs of
`b`-tuples `(m, n) ∈ A^b × A^b` whose power sums agree up to degree `k`:
`∑_q (m q)^j = ∑_q (n q)^j` for every `j` with `1 ≤ j ≤ k`.  This is the number
of solutions of the Vinogradov system (24.1) and, by Parseval, equals the mean
value `∫_{T^k} |S(α, A)|^{2b} dα`.

## Representation choices (documented deliberately)

* **Value type `ℤ`, not `ℕ`.**  The notes work with intervals of *integers* and
  the load-bearing symmetry of `J_k` is the *dilation–translation invariance*
  `J_k(qA + r, b) = J_k(A, b)`.  Translation needs subtraction and dilation
  needs `q^j ≠ 0`; both are cleanest over the integral domain `ℤ`.

* **Tuples as `Fin b → ℤ` via `Fintype.piFinset`, not `Finset.pi`.**  The tuple
  space is `Fintype.piFinset (fun _ : Fin b => A)`, a `Finset (Fin b → ℤ)` of
  *total* functions.  This makes the invariance bijections literal function
  composition `g ∘ m` (no dependent-`Finset.pi` friction), and
  `Fintype.mem_piFinset : m ∈ piFinset t ↔ ∀ q, m q ∈ t q` gives a clean
  membership characterisation.

* **The power-sum equalities as `∀ j ∈ Finset.Icc 1 k`.**  Bounded `∀` over a
  `Finset` is decidable (`Finset.decidableBAll`), so `solSet` is a genuine
  `Finset.filter` with a computable cardinality.

## Scope

Landed here: the object `Jk`/`JkI`, the API (`mem_solSet`, `Jk_nonneg`,
`Jk_mono`), the diagonal lower bound `A.card ^ b ≤ Jk`, the **translation
invariance** (`Jk_image_add`), the **dilation invariance** (`Jk_image_mul`), and
their combined **affine invariance** `J_k(qA + r, b) = J_k(A, b)`
(`Jk_image_affine`).  The `ℓ`-shifted general count `N(B, C, ℓ)`
[Lemma 24.1(b),(e)] and the union/splitting bound [24.1(c)] are deferred as
named residuals for the next VMVT node.
-/

namespace Salt.Vmvt

open Finset

/-- The power-sum agreement predicate: the tuples `m, n : Fin b → ℤ` have equal
power sums `∑_q (m q)^j = ∑_q (n q)^j` for every degree `j` with `1 ≤ j ≤ k`.
This is the defining relation of the Vinogradov system (24.1). -/
def PowerSumEq (k b : ℕ) (m n : Fin b → ℤ) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, ∑ q, (m q) ^ j = ∑ q, (n q) ^ j

instance (k b : ℕ) (m n : Fin b → ℤ) : Decidable (PowerSumEq k b m n) := by
  unfold PowerSumEq; infer_instance

/-- The set of solution pairs `(m, n) ∈ A^b × A^b` of the Vinogradov system:
`b`-tuples over `A` whose power sums agree for every degree `1 ≤ j ≤ k`. -/
def solSet (k b : ℕ) (A : Finset ℤ) : Finset ((Fin b → ℤ) × (Fin b → ℤ)) :=
  ((Fintype.piFinset fun _ : Fin b => A) ×ˢ (Fintype.piFinset fun _ : Fin b => A)).filter
    fun mn => PowerSumEq k b mn.1 mn.2

/-- `J_k(A, b)`: the number of solutions of the Vinogradov system (24.1). -/
def Jk (k b : ℕ) (A : Finset ℤ) : ℕ := (solSet k b A).card

/-- The interval specialisation `J_k(x, b) = J_k((0, x], b)` of the notes, with
`(0, x]` the integer interval `{1, …, x}`. -/
noncomputable def JkI (k b x : ℕ) : ℕ := Jk k b (Finset.Ioc (0 : ℤ) (x : ℤ))

/-- Membership in the solution set: both tuples lie in `A`, and their power sums
agree up to degree `k`. -/
theorem mem_solSet {k b : ℕ} {A : Finset ℤ} {mn : (Fin b → ℤ) × (Fin b → ℤ)} :
    mn ∈ solSet k b A ↔
      (∀ q, mn.1 q ∈ A) ∧ (∀ q, mn.2 q ∈ A) ∧ PowerSumEq k b mn.1 mn.2 := by
  unfold solSet
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  tauto

/-- Trivial nonnegativity (`Jk` is a `ℕ`-valued count). -/
theorem Jk_nonneg (k b : ℕ) (A : Finset ℤ) : 0 ≤ Jk k b A := Nat.zero_le _

/-- **Lemma 24.1(a).**  `J_k` is monotone in the underlying set. -/
theorem Jk_mono {k b : ℕ} {A B : Finset ℤ} (h : A ⊆ B) : Jk k b A ≤ Jk k b B := by
  apply Finset.card_le_card
  intro mn hmn
  rw [mem_solSet] at hmn ⊢
  exact ⟨fun q => h (hmn.1 q), fun q => h (hmn.2.1 q), hmn.2.2⟩

/-- **Lemma 24.1(c), diagonal case.**  The diagonal solutions `(m, m)` give the
lower bound `|A|^b ≤ J_k(A, b)`. -/
theorem Jk_ge_card_pow (k b : ℕ) (A : Finset ℤ) : A.card ^ b ≤ Jk k b A := by
  rw [← Fintype.card_piFinset_const A b]
  apply Finset.card_le_card_of_injOn (fun m => (m, m))
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hm
    rw [Finset.mem_coe, mem_solSet]
    exact ⟨hm, hm, fun j _ => rfl⟩
  · intro m _ m' _ h
    exact congrArg Prod.fst h

/-!
## Translation invariance (Lemma 24.1(d), `r`-part)

The load-bearing symmetry: shifting every entry of the tuples by a constant `c`
preserves the power-sum agreement.  Mechanism (binomial theorem): for a fixed
degree `j`,
`∑_q (f q + c)^j = ∑_{i ≤ j} c^{j-i} C(j,i) ∑_q (f q)^i`,
and the inner sums agree for `m` and `n` at every `i ≤ j ≤ k` (the `i = 0`
term is `b` on both sides, the `i ≥ 1` terms by hypothesis).
-/

/-- **Translation-stability of equal power sums.**  If `m, n` have equal power
sums up to degree `k`, so do the translates `m + c`, `n + c`. -/
theorem powerSums_translate {k b : ℕ} {m n : Fin b → ℤ} (c : ℤ)
    (h : PowerSumEq k b m n) :
    PowerSumEq k b (fun q => m q + c) (fun q => n q + c) := by
  intro j hj
  have key : ∀ f : Fin b → ℤ,
      ∑ q, (f q + c) ^ j
        = ∑ i ∈ Finset.range (j + 1), c ^ (j - i) * (j.choose i : ℤ) * ∑ q, (f q) ^ i := by
    intro f
    calc ∑ q, (f q + c) ^ j
        = ∑ q, ∑ i ∈ Finset.range (j + 1), (f q) ^ i * c ^ (j - i) * (j.choose i : ℤ) := by
          refine Finset.sum_congr rfl (fun q _ => ?_); rw [add_pow]
      _ = ∑ i ∈ Finset.range (j + 1), ∑ q, (f q) ^ i * c ^ (j - i) * (j.choose i : ℤ) :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (j + 1), c ^ (j - i) * (j.choose i : ℤ) * ∑ q, (f q) ^ i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun q _ => by ring)
  simp only [key m, key n]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · subst hi0; simp
  · rw [h i (Finset.mem_Icc.mpr ⟨hipos, le_trans hi (Finset.mem_Icc.mp hj).2⟩)]

/-- **Lemma 24.1(d), translation part.**  `J_k` is invariant under translating
the underlying set by a constant `c`: `J_k(A + c, b) = J_k(A, b)`. -/
theorem Jk_image_add (k b : ℕ) (A : Finset ℤ) (c : ℤ) :
    Jk k b (A.image (· + c)) = Jk k b A := by
  have himg : ∀ y : ℤ, y ∈ A.image (· + c) ↔ y - c ∈ A := by
    intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro hy; exact ⟨y - c, hy, by ring⟩
  refine Finset.card_nbij' (fun mn => (fun q => mn.1 q - c, fun q => mn.2 q - c))
    (fun mn => (fun q => mn.1 q + c, fun q => mn.2 q + c)) ?_ ?_ ?_ ?_
  · -- MapsTo the `-c` shift : solSet (A + c) → solSet A
    intro mn hmn
    rw [Finset.mem_coe, mem_solSet] at hmn
    obtain ⟨hm, hn, hpred⟩ := hmn
    rw [Finset.mem_coe, mem_solSet]
    refine ⟨fun q => (himg _).mp (hm q), fun q => (himg _).mp (hn q), ?_⟩
    intro j hj
    have h2 := powerSums_translate (-c) hpred j hj
    simpa only [← sub_eq_add_neg] using h2
  · -- MapsTo the `+c` shift : solSet A → solSet (A + c)
    intro mn hmn
    rw [Finset.mem_coe, mem_solSet] at hmn
    obtain ⟨hm, hn, hpred⟩ := hmn
    rw [Finset.mem_coe, mem_solSet]
    exact ⟨fun q => Finset.mem_image.mpr ⟨mn.1 q, hm q, rfl⟩,
      fun q => Finset.mem_image.mpr ⟨mn.2 q, hn q, rfl⟩, powerSums_translate c hpred⟩
  · intro mn _; ext q <;> simp
  · intro mn _; ext q <;> simp

/-!
## Dilation invariance (Lemma 24.1(d), `q`-part)

Scaling every tuple entry by a nonzero `q` scales the degree-`j` power sum by
`q^j`.  Since `ℤ` is an integral domain, `q^j ≠ 0`, so power-sum equality is
preserved and reflected.  Together with translation this gives the full
`J_k(qA + r, b) = J_k(A, b)` of the notes.
-/

/-- **Dilation-stability of equal power sums.**  Scaling both tuples by a common
`q` preserves power-sum agreement (the degree-`j` sums both scale by `q^j`). -/
theorem powerSums_mul {k b : ℕ} {m n : Fin b → ℤ} (q : ℤ)
    (h : PowerSumEq k b m n) :
    PowerSumEq k b (fun i => q * m i) (fun i => q * n i) := by
  intro j hj
  have e : ∀ f : Fin b → ℤ, ∑ i, (q * f i) ^ j = q ^ j * ∑ i, (f i) ^ j := fun f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [mul_pow])
  simp only [e, h j hj]

/-- **Lemma 24.1(d), dilation part.**  For `q ≠ 0`, `J_k` is invariant under
scaling the underlying set: `J_k(qA, b) = J_k(A, b)`. -/
theorem Jk_image_mul (k b : ℕ) (A : Finset ℤ) (q : ℤ) (hq : q ≠ 0) :
    Jk k b (A.image (q * ·)) = Jk k b A := by
  refine Finset.card_nbij' (fun mn => (fun i => mn.1 i / q, fun i => mn.2 i / q))
    (fun mn => (fun i => q * mn.1 i, fun i => q * mn.2 i)) ?_ ?_ ?_ ?_
  · -- MapsTo the `/q` shrink : solSet (qA) → solSet A
    intro mn hmn
    rw [Finset.mem_coe, mem_solSet] at hmn
    obtain ⟨hm, hn, hpred⟩ := hmn
    have dvd1 : ∀ i, q ∣ mn.1 i := fun i => by
      obtain ⟨a, _, hqa⟩ := Finset.mem_image.mp (hm i); exact ⟨a, hqa.symm⟩
    have dvd2 : ∀ i, q ∣ mn.2 i := fun i => by
      obtain ⟨a, _, hqa⟩ := Finset.mem_image.mp (hn i); exact ⟨a, hqa.symm⟩
    rw [Finset.mem_coe, mem_solSet]
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · obtain ⟨a, ha, hqa⟩ := Finset.mem_image.mp (hm i)
      have hdiv : mn.1 i / q = a := by rw [← hqa]; exact Int.mul_ediv_cancel_left a hq
      simpa only [hdiv] using ha
    · obtain ⟨a, ha, hqa⟩ := Finset.mem_image.mp (hn i)
      have hdiv : mn.2 i / q = a := by rw [← hqa]; exact Int.mul_ediv_cancel_left a hq
      simpa only [hdiv] using ha
    · intro j hj
      have hp := hpred j hj
      have r1 : ∑ i, (mn.1 i) ^ j = q ^ j * ∑ i, (mn.1 i / q) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [← mul_pow, Int.mul_ediv_cancel' (dvd1 i)])
      have r2 : ∑ i, (mn.2 i) ^ j = q ^ j * ∑ i, (mn.2 i / q) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [← mul_pow, Int.mul_ediv_cancel' (dvd2 i)])
      rw [r1, r2] at hp
      exact mul_left_cancel₀ (pow_ne_zero j hq) hp
  · -- MapsTo the `*q` stretch : solSet A → solSet (qA)
    intro mn hmn
    rw [Finset.mem_coe, mem_solSet] at hmn
    obtain ⟨hm, hn, hpred⟩ := hmn
    rw [Finset.mem_coe, mem_solSet]
    exact ⟨fun i => Finset.mem_image.mpr ⟨mn.1 i, hm i, rfl⟩,
      fun i => Finset.mem_image.mpr ⟨mn.2 i, hn i, rfl⟩, powerSums_mul q hpred⟩
  · -- left inverse: `*q` after `/q` on solSet (qA)
    intro mn hmn
    rw [Finset.mem_coe, mem_solSet] at hmn
    obtain ⟨hm, hn, _⟩ := hmn
    have dvd1 : ∀ i, q ∣ mn.1 i := fun i => by
      obtain ⟨a, _, hqa⟩ := Finset.mem_image.mp (hm i); exact ⟨a, hqa.symm⟩
    have dvd2 : ∀ i, q ∣ mn.2 i := fun i => by
      obtain ⟨a, _, hqa⟩ := Finset.mem_image.mp (hn i); exact ⟨a, hqa.symm⟩
    ext i
    · exact Int.mul_ediv_cancel' (dvd1 i)
    · exact Int.mul_ediv_cancel' (dvd2 i)
  · -- right inverse: `/q` after `*q` on solSet A
    intro mn _
    ext i
    · exact Int.mul_ediv_cancel_left (mn.1 i) hq
    · exact Int.mul_ediv_cancel_left (mn.2 i) hq

/-- **Lemma 24.1(d), full form.**  The dilation–translation invariance
`J_k(qA + r, b) = J_k(A, b)` for `q ≠ 0`, obtained by composing the dilation and
translation invariances (`qA + r = (qA) + r` as an image). -/
theorem Jk_image_affine (k b : ℕ) (A : Finset ℤ) (q r : ℤ) (hq : q ≠ 0) :
    Jk k b (A.image (fun a => q * a + r)) = Jk k b A := by
  have himg : A.image (fun a => q * a + r) = (A.image (q * ·)).image (· + r) := by
    simp only [Finset.image_image, Function.comp_def]
  rw [himg, Jk_image_add, Jk_image_mul k b A q hq]

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Shifted.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The `ℓ`-shifted counting object `N(B, C, ℓ)` and the remaining Lemma 24.1 items

This file ports the still-open parts of **Lemma 24.1** of Vaughan's PSU
Chapter 24 notes: the general shifted solution count `N(B, C, ℓ)` and the
inequalities (b), (c), (e).  With `s_j(m) = ∑_q (m q)^j` the degree-`j` power
sum, `N(B, C, ℓ)` counts the pairs `(m, n) ∈ B × C` of `b`-tuples solving the
**shifted Vinogradov system**
`s_j(m) = s_j(n) + ℓ_j`  for `1 ≤ j ≤ k`,
and the notes abbreviate `N(B, ℓ) = N(B, B, ℓ)`, `N(B) = N(B, 0)`,
`J_k(A, b, ℓ) = N(A^b, ℓ)`, so `J_k(A, b) = N(A^b) = N(A^b, 0)`.

## The porting frame: combinatorial, not generating-function

The notes state Lemma 24.1 with proof "homework"; the later analytic proof of
Lemma 24.3(d) writes `J_k(x, b, ℓ) = ∫ |f(α)|^{2b} e(ℓ·α) dα` and deduces
`J_k(x, b, ℓ) ≤ J_k(x, b)` from `|e(ℓ·α)| = 1`.  We port the **combinatorial
mirror**: grouping the pairs by the power-sum *signature* `σ(m) = (s_1(m), …,
s_k(m))` turns `N` into a convolution of the fibre-counting function
`r_D(h) = #{m ∈ D : σ(m) = h}`:
`N(B, C, ℓ) = ∑_h r_B(h + ℓ) · r_C(h)`.
Then (b)/(e) is `∑_h r_B(h+ℓ) r_B(h) ≤ ∑_h r_B(h)²`, exactly the discrete
Cauchy–Schwarz — provable by the elementary `2ab ≤ a² + b²` (AM–GM) plus the
translation invariance `∑_h r_B(h+ℓ)² = ∑_h r_B(h)²` of the square-sum, with no
Parseval/generating-function machinery.  So the analytic `|e(ℓ·α)| = 1` step is
*not* needed: the combinatorial frame carries (b),(c),(e) in full.

## Signatures as `Deg k → ℤ`

`Deg k = {j // j ∈ Icc 1 k}` is the (finite, decidable-eq) index of active
degrees, so `σ = sig k b : (Fin b → ℤ) → (Deg k → ℤ)` lands in a `Fintype`-Pi
where `Finset.image`/`card_eq_sum_card_fiberwise` apply.  `sigOf k ℓ` is the
shift `ℓ` read as an element of `Deg k → ℤ`.
-/

namespace Salt.Vmvt

open Finset

/-- The shifted power-sum predicate: `s_j(m) = s_j(n) + ℓ_j` for `1 ≤ j ≤ k`,
i.e. the defining relation of the shifted Vinogradov system.  With `ℓ = 0` this
is `PowerSumEq`. -/
def PowerSumShiftEq (k b : ℕ) (ℓ : ℕ → ℤ) (m n : Fin b → ℤ) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, ∑ q, (m q) ^ j = (∑ q, (n q) ^ j) + ℓ j

instance (k b : ℕ) (ℓ : ℕ → ℤ) (m n : Fin b → ℤ) :
    Decidable (PowerSumShiftEq k b ℓ m n) := by
  unfold PowerSumShiftEq; infer_instance

/-- `N(B, C, ℓ)` as a `Finset`: the pairs `(m, n) ∈ B × C` solving the shifted
system.  `B, C` are finite sets of `b`-tuples (subsets of `ℤ^b`), matching the
notes' `B, C ⊆ ℝ^b`. -/
def solSetN (k b : ℕ) (ℓ : ℕ → ℤ) (B C : Finset (Fin b → ℤ)) :
    Finset ((Fin b → ℤ) × (Fin b → ℤ)) :=
  (B ×ˢ C).filter fun mn => PowerSumShiftEq k b ℓ mn.1 mn.2

/-- **The shifted count `N(B, C, ℓ)`** of Lemma 24.1. -/
def Ncount (k b : ℕ) (ℓ : ℕ → ℤ) (B C : Finset (Fin b → ℤ)) : ℕ :=
  (solSetN k b ℓ B C).card

/-- `J_k(A, b, ℓ) = N(A^b, ℓ)`, the shifted mean value. -/
noncomputable def JkShift (k b : ℕ) (A : Finset ℤ) (ℓ : ℕ → ℤ) : ℕ :=
  Ncount k b ℓ (Fintype.piFinset fun _ : Fin b => A) (Fintype.piFinset fun _ : Fin b => A)

/-- Membership in the shifted solution set. -/
theorem mem_solSetN {k b : ℕ} {ℓ : ℕ → ℤ} {B C : Finset (Fin b → ℤ)}
    {mn : (Fin b → ℤ) × (Fin b → ℤ)} :
    mn ∈ solSetN k b ℓ B C ↔
      mn.1 ∈ B ∧ mn.2 ∈ C ∧ PowerSumShiftEq k b ℓ mn.1 mn.2 := by
  unfold solSetN
  rw [Finset.mem_filter, Finset.mem_product]
  tauto

/-- **Lemma 24.1(a).**  `N(B, C, ℓ)` is monotone in each of the two boxes; in
particular `B ⊆ C ⟹ N(B, ℓ) ≤ N(C, ℓ)` (take the diagonal). -/
theorem Ncount_mono (k b : ℕ) (ℓ : ℕ → ℤ) {B B' C C' : Finset (Fin b → ℤ)}
    (hB : B ⊆ B') (hC : C ⊆ C') : Ncount k b ℓ B C ≤ Ncount k b ℓ B' C' := by
  apply Finset.card_le_card
  intro mn hmn
  rw [mem_solSetN] at hmn ⊢
  exact ⟨hB hmn.1, hC hmn.2.1, hmn.2.2⟩

/-! ## Signatures -/

/-- The active-degree index `{1, …, k}` as a finite decidable-eq type. -/
abbrev Deg (k : ℕ) : Type := {j : ℕ // j ∈ Finset.Icc 1 k}

/-- The power-sum signature `σ(m) = (s_1(m), …, s_k(m))`. -/
def sig (k b : ℕ) (m : Fin b → ℤ) : Deg k → ℤ := fun j => ∑ q, (m q) ^ (j : ℕ)

/-- The shift vector `ℓ` read as a signature offset. -/
def sigOf (k : ℕ) (ℓ : ℕ → ℤ) : Deg k → ℤ := fun j => ℓ (j : ℕ)

@[simp] theorem sigOf_zero (k : ℕ) : sigOf k (0 : ℕ → ℤ) = 0 := by
  funext j; simp [sigOf]

/-- `PowerSumEq` is signature equality. -/
theorem powerSumEq_iff_sig (k b : ℕ) (m n : Fin b → ℤ) :
    PowerSumEq k b m n ↔ sig k b m = sig k b n := by
  constructor
  · intro h; funext j; exact h j.1 j.2
  · intro h j hj; exact congrFun h ⟨j, hj⟩

/-- `PowerSumShiftEq` is signature equality up to the shift `sigOf k ℓ`. -/
theorem powerSumShiftEq_iff_sig (k b : ℕ) (ℓ : ℕ → ℤ) (m n : Fin b → ℤ) :
    PowerSumShiftEq k b ℓ m n ↔ sig k b m = sig k b n + sigOf k ℓ := by
  constructor
  · intro h; funext j
    simp only [Pi.add_apply, sig, sigOf]
    exact h j.1 j.2
  · intro h j hj
    have := congrFun h ⟨j, hj⟩
    simpa only [Pi.add_apply, sig, sigOf] using this

/-! ## The fibre-counting function and the convolution identity -/

/-- `r_D(h) = #{m ∈ D : σ(m) = h}`, the number of `b`-tuples in `D` of
signature `h`. -/
def rcount (k b : ℕ) (D : Finset (Fin b → ℤ)) (h : Deg k → ℤ) : ℕ :=
  (D.filter fun m => sig k b m = h).card

/-- Signatures outside the image are unrepresented. -/
theorem rcount_eq_zero (k b : ℕ) (B : Finset (Fin b → ℤ)) (h : Deg k → ℤ)
    (hh : h ∉ B.image (sig k b)) : rcount k b B h = 0 := by
  unfold rcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hcon
  exact hh (Finset.mem_image.mpr ⟨m, hm, hcon⟩)

/-- Elementary AM–GM over `ℕ`: `2ab ≤ a² + b²`. -/
theorem two_mul_mul_le_sq_add_sq (a c : ℕ) : 2 * (a * c) ≤ a ^ 2 + c ^ 2 := by
  have h : (2 * (a * c) : ℤ) ≤ (a : ℤ) ^ 2 + (c : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - c)]
  exact_mod_cast h

/-- Cauchy–Schwarz `(∑ f)² ≤ #s · ∑ f²` over `ℕ` (via `ℤ`). -/
theorem sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i : ℤ))
  exact_mod_cast h

/-- **The convolution identity.**  Grouping the shifted pairs by the signature
of the second tuple, `N(B, C, ℓ) = ∑_h r_B(h + ℓ) · r_C(h)` over any index set
`W` containing the signatures occurring in `C`. -/
theorem Ncount_eq_sum_rcount (k b : ℕ) (ℓ : ℕ → ℤ) (B C : Finset (Fin b → ℤ))
    (W : Finset (Deg k → ℤ)) (hW : C.image (sig k b) ⊆ W) :
    Ncount k b ℓ B C = ∑ h ∈ W, rcount k b B (h + sigOf k ℓ) * rcount k b C h := by
  have H : ∀ mn ∈ solSetN k b ℓ B C, sig k b mn.2 ∈ W := by
    intro mn hmn
    rw [mem_solSetN] at hmn
    exact hW (Finset.mem_image.mpr ⟨mn.2, hmn.2.1, rfl⟩)
  rw [Ncount, Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  unfold rcount
  rw [← Finset.card_product]
  refine congrArg Finset.card ?_
  ext mn
  constructor
  · intro hmn
    rw [Finset.mem_filter, mem_solSetN] at hmn
    obtain ⟨⟨hm, hn, hpred⟩, hsig⟩ := hmn
    rw [powerSumShiftEq_iff_sig] at hpred
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨hm, ?_⟩, ⟨hn, hsig⟩⟩
    rw [hpred, hsig]
  · intro hmn
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmn
    obtain ⟨⟨hm, hm2⟩, ⟨hn, hn2⟩⟩ := hmn
    rw [Finset.mem_filter, mem_solSetN]
    refine ⟨⟨hm, hn, ?_⟩, hn2⟩
    rw [powerSumShiftEq_iff_sig, hm2, hn2]

/-- The unshifted count as a sum of squares: `N(D) = ∑_h r_D(h)²`. -/
theorem Ncount_zero_eq_sum_sq (k b : ℕ) (D : Finset (Fin b → ℤ))
    (W : Finset (Deg k → ℤ)) (hW : D.image (sig k b) ⊆ W) :
    Ncount k b 0 D D = ∑ h ∈ W, rcount k b D h ^ 2 := by
  rw [Ncount_eq_sum_rcount k b 0 D D W hW, sigOf_zero]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [add_zero, pow_two]

/-- **Translation invariance of the square-sum.**  Shifting every signature by a
fixed `L` cannot increase `∑_h r_B(h)²`: the reindexed sum only misses (never
gains) support, because `r_B` vanishes off the signature image. -/
theorem translation_sq_bound (k b : ℕ) (B : Finset (Fin b → ℤ)) (L : Deg k → ℤ) :
    ∑ h ∈ B.image (sig k b), rcount k b B (h + L) ^ 2
      ≤ ∑ h ∈ B.image (sig k b), rcount k b B h ^ 2 := by
  have hinj : Set.InjOn (· + L) (↑(B.image (sig k b))) :=
    fun x _ y _ hxy => add_right_cancel hxy
  have reindex : ∑ h ∈ B.image (sig k b), rcount k b B (h + L) ^ 2
      = ∑ h' ∈ (B.image (sig k b)).image (· + L), rcount k b B h' ^ 2 := by
    rw [Finset.sum_image hinj]
  rw [reindex]
  calc ∑ h' ∈ (B.image (sig k b)).image (· + L), rcount k b B h' ^ 2
      ≤ ∑ h' ∈ B.image (sig k b) ∪ (B.image (sig k b)).image (· + L),
          rcount k b B h' ^ 2 :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
    _ = ∑ h' ∈ B.image (sig k b), rcount k b B h' ^ 2 := by
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro x _ hxI
        rw [rcount_eq_zero k b B x hxI]; simp

/-- Aggregate AM–GM over an abstract finite index: `2 ∑ f·g ≤ ∑ f² + ∑ g²`.
Kept generic (no `Deg`/`rcount`) so the heavy termwise step never touches the
symbolic decidable-eq instances on `Deg k → ℤ`. -/
theorem two_mul_sum_mul_le {α : Type*} (s : Finset α) (f g : α → ℕ) :
    2 * ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i ^ 2) + ∑ i ∈ s, g i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => two_mul_mul_le_sq_add_sq (f i) (g i)

/-- **Lemma 24.1(b).**  `N(B, ℓ) ≤ N(B)` for every shift `ℓ`.  This is the
discrete Cauchy–Schwarz `∑_h r_B(h+ℓ) r_B(h) ≤ ∑_h r_B(h)²`, obtained from AM–GM
`2ab ≤ a² + b²` and the translation invariance of the square-sum. -/
theorem Ncount_shift_le (k b : ℕ) (ℓ : ℕ → ℤ) (B : Finset (Fin b → ℤ)) :
    Ncount k b ℓ B B ≤ Ncount k b 0 B B := by
  have hWsub : B.image (sig k b) ⊆ B.image (sig k b) := subset_rfl
  have hL : Ncount k b ℓ B B
      = ∑ h ∈ B.image (sig k b), rcount k b B (h + sigOf k ℓ) * rcount k b B h :=
    Ncount_eq_sum_rcount k b ℓ B B _ hWsub
  have h0 : Ncount k b 0 B B = ∑ h ∈ B.image (sig k b), rcount k b B h ^ 2 :=
    Ncount_zero_eq_sum_sq k b B _ hWsub
  have key : 2 * ∑ h ∈ B.image (sig k b), rcount k b B (h + sigOf k ℓ) * rcount k b B h
      ≤ (∑ h ∈ B.image (sig k b), rcount k b B (h + sigOf k ℓ) ^ 2)
          + ∑ h ∈ B.image (sig k b), rcount k b B h ^ 2 :=
    two_mul_sum_mul_le _ _ _
  have tsb : (∑ h ∈ B.image (sig k b), rcount k b B (h + sigOf k ℓ) ^ 2)
      ≤ ∑ h ∈ B.image (sig k b), rcount k b B h ^ 2 :=
    translation_sq_bound k b B (sigOf k ℓ)
  have amgm : 2 * Ncount k b ℓ B B ≤ 2 * Ncount k b 0 B B := by
    rw [hL, h0, two_mul (∑ h ∈ B.image (sig k b), rcount k b B h ^ 2)]
    exact key.trans (Nat.add_le_add_right tsb _)
  exact Nat.le_of_mul_le_mul_left amgm (by norm_num)

/-- The `ℓ = 0` shifted count on the product box `A^b` is the landed `J_k(A, b)`:
the general object subsumes `Jk` as its unshifted special case. -/
theorem Ncount_zero_eq_Jk (k b : ℕ) (A : Finset ℤ) :
    Ncount k b 0 (Fintype.piFinset fun _ : Fin b => A)
        (Fintype.piFinset fun _ : Fin b => A) = Jk k b A := by
  unfold Ncount Jk
  congr 1
  ext mn
  simp only [mem_solSetN, mem_solSet, Fintype.mem_piFinset]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h j hj; simpa [Pi.zero_apply] using h j hj
  · intro h j hj; simpa [Pi.zero_apply] using h j hj

/-- **Lemma 24.1(e).**  `J_k(A, b, ℓ) ≤ J_k(A, b)`: the shifted mean value is
dominated by the diagonal one.  Immediate from (b) on the box `A^b`. -/
theorem Jk_shift_le (k b : ℕ) (ℓ : ℕ → ℤ) (A : Finset ℤ) :
    JkShift k b A ℓ ≤ Jk k b A := by
  unfold JkShift
  rw [← Ncount_zero_eq_Jk]
  exact Ncount_shift_le k b ℓ _

/-- Each fibre count over a union is at most the sum of the piece fibre counts. -/
theorem rcount_biUnion_le (k b : ℕ) {ι : Type*} (s : Finset ι)
    (Bf : ι → Finset (Fin b → ℤ)) (h : Deg k → ℤ) :
    rcount k b (s.biUnion Bf) h ≤ ∑ i ∈ s, rcount k b (Bf i) h := by
  unfold rcount
  calc ((s.biUnion Bf).filter fun m => sig k b m = h).card
      ≤ (s.biUnion fun i => (Bf i).filter fun m => sig k b m = h).card := by
        apply Finset.card_le_card
        intro m hm
        rw [Finset.mem_filter, Finset.mem_biUnion] at hm
        obtain ⟨⟨i, hi, hmi⟩, hsig⟩ := hm
        rw [Finset.mem_biUnion]
        exact ⟨i, hi, Finset.mem_filter.mpr ⟨hmi, hsig⟩⟩
    _ ≤ ∑ i ∈ s, ((Bf i).filter fun m => sig k b m = h).card := Finset.card_biUnion_le

/-- **Lemma 24.1(c).**  If `C = ⋃_{i} B_i` then `N(C) ≤ j · ∑_i N(B_i)` with
`j = #s` the number of pieces.  Combinatorial proof: `N(D) = ∑_h r_D(h)²`,
`r_C(h) ≤ ∑_i r_{B_i}(h)`, and `(∑_i a_i)² ≤ j ∑_i a_i²` (Cauchy–Schwarz),
summed over signatures `h`. -/
theorem Ncount_union_le (k b : ℕ) {ι : Type*} (s : Finset ι)
    (Bf : ι → Finset (Fin b → ℤ)) :
    Ncount k b 0 (s.biUnion Bf) (s.biUnion Bf)
      ≤ s.card * ∑ i ∈ s, Ncount k b 0 (Bf i) (Bf i) := by
  have hBi : ∀ i ∈ s, Ncount k b 0 (Bf i) (Bf i)
      = ∑ h ∈ (s.biUnion Bf).image (sig k b), rcount k b (Bf i) h ^ 2 := by
    intro i hi
    apply Ncount_zero_eq_sum_sq
    exact Finset.image_subset_image (Finset.subset_biUnion_of_mem Bf hi)
  rw [Ncount_zero_eq_sum_sq k b (s.biUnion Bf) _ subset_rfl]
  calc ∑ h ∈ (s.biUnion Bf).image (sig k b), rcount k b (s.biUnion Bf) h ^ 2
      ≤ ∑ h ∈ (s.biUnion Bf).image (sig k b),
          s.card * ∑ i ∈ s, rcount k b (Bf i) h ^ 2 := by
        refine Finset.sum_le_sum (fun h _ => ?_)
        calc rcount k b (s.biUnion Bf) h ^ 2
            ≤ (∑ i ∈ s, rcount k b (Bf i) h) ^ 2 :=
              Nat.pow_le_pow_left (rcount_biUnion_le k b s Bf h) 2
          _ ≤ s.card * ∑ i ∈ s, rcount k b (Bf i) h ^ 2 :=
              sq_sum_le_card_mul_sum_sq_nat s _
    _ = s.card * ∑ i ∈ s, ∑ h ∈ (s.biUnion Bf).image (sig k b),
          rcount k b (Bf i) h ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = s.card * ∑ i ∈ s, Ncount k b 0 (Bf i) (Bf i) := by
        congr 1
        exact Finset.sum_congr rfl (fun i hi => (hBi i hi).symm)

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Transversal.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — the transversality split (VMVT node R2)

This file ports the **transversality argument** of Vaughan PSU Chapter 24,
Theorem 24.5 (the large-`x` p-adic step), following the source's `S₁`/`S₂` split
and the prime-pigeonhole that makes the transversal case work.

## The Zeno ladder (three rungs)

* **R2-1 — the pigeonhole (`transversal_prime_exists`).**  Given `k` integer
  values `m : Fin k → ℤ` in `(0, x]`, pairwise distinct as integers, and a set of
  primes `P` each `> y` with `y^k ≥ x` and `#P > ½k²(k−1)`, *some* `p ∈ P` has the
  `mᵢ` pairwise distinct modulo `p`.  Mechanism: the product `P(m) = ∏_{i<j}(mᵢ−mⱼ)`
  is a nonzero integer of size `≤ x^{k(k−1)/2} ≤ y^{k²(k−1)/2}`, so at most
  `½k²(k−1)` primes `> y` divide it (each contributes a factor `≥ y`); the surplus
  prime is transversal.  **Catch #66**: the source's printed prime count
  `½k(k−1)` is an OCR error — the correct supply is `½k(k²−1) = Θ(k³)`, and the
  margin `½k(k²−1) − ½k²(k−1) = ½k(k−1) > 0` is exactly what closes the box.

* **R2-2 — the split** (below): `J_k ≤ 2(S₁ + S₂)` with `Sᵢ = ∑_h Rᵢ(h)²`, and the
  transversal union bound `R₁(h) ≤ ∑_{p∈P} R₄(h,p)`.

* **R2-3 — the degenerate count** (below): the `S₂` term.

## The prime-count engineering (R2-1)

The clean chain over `ℕ`, division-free (all `/2`'s are dodged by working with the
*full* off-diagonal exponent `k(k−1)` on the squared count).  Let
`bad = {p ∈ P : p ∣ P(m)}`.  Distinct primes multiply into a divisor of `P(m)`, so
`∏_{p∈bad} p ≤ |P(m)|`, and each `p ≥ y` gives `y^{#bad} ≤ ∏_{p∈bad} p`.  Then
`y^{#bad} ≤ |P(m)| ≤ x^{C(k,2)} ≤ (y^k)^{C(k,2)} = y^{k·C(k,2)}`, so
`#bad ≤ k·C(k,2) = ½k²(k−1)`.  With `#P > ½k²(k−1)`, `bad ⊊ P`.
-/

namespace Salt.Vmvt

open Finset

/-! ## R2-1: the strict-upper-triangle index and its cardinality -/

/-- The strict-upper-triangle set of ordered index pairs `(i, j)` with `i < j`,
the domain of the difference product `P(m) = ∏_{i<j}(mᵢ − mⱼ)`. -/
def offPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- `#{(i,j) : i < j} = C(k,2)`, in the division-free form `2·#offPairs = k(k−1)`.
Proof: `offPairs` and its mirror `{j < i}` are equinumerous (`Prod.swap`), disjoint,
and union to the off-diagonal `univ.offDiag` of cardinality `k·k − k`. -/
lemma two_mul_offPairs_card (k : ℕ) : 2 * (offPairs k).card = k * (k - 1) := by
  classical
  let G : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij => ij.2 < ij.1)
  have hcardEq : (offPairs k).card = G.card := by
    apply Finset.card_bij (fun ij _ => Prod.swap ij)
    · intro ij hij
      simp only [offPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
      exact hij
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · intro ij hij
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨Prod.swap ij, ?_, ?_⟩
      · simp only [offPairs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap]
        exact hij
      · simp [Prod.swap_swap]
  have hunion : offPairs k ∪ G = (Finset.univ : Finset (Fin k)).offDiag := by
    ext ij
    simp only [Finset.mem_union, offPairs, G, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    constructor
    · rintro (h | h)
      · exact ne_of_lt h
      · exact (ne_of_lt h).symm
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint (offPairs k) G := by
    simp only [Finset.disjoint_left, offPairs, G, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ij h1 h2
    exact absurd h1 (not_lt.mpr (le_of_lt h2))
  have hcardUnion : (offPairs k ∪ G).card = (offPairs k).card + G.card :=
    Finset.card_union_of_disjoint hdisj
  have hoff : (Finset.univ : Finset (Fin k)).offDiag.card = k * k - k := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [hunion, hoff, ← hcardEq] at hcardUnion
  have hks : k * k - k = k * (k - 1) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rfl
    · have h1 : 1 ≤ k := h
      have hle : k ≤ k * k := by nlinarith [h]
      zify [hle, h1]
      ring
  omega

/-! ## R2-1: the pigeonhole -/

/-- **R2-1 — the transversal prime exists.**  Let `m : Fin k → ℤ` be `k` integer
values in `(0, x]`, pairwise distinct as integers, and `P` a set of primes each
`> y`, with `y^k ≥ x` and `#P > ½k²(k−1)` (division-free: `k·k·(k−1) < 2·#P`).
Then *some* `p ∈ P` has the `mᵢ` pairwise distinct modulo `p`.

This is the heart of the transversality argument: the difference product
`P(m) = ∏_{i<j}(mᵢ − mⱼ)` has at most `½k²(k−1)` prime divisors `> y`, fewer than
the `> ½k²(k−1)` available primes, so a surplus prime avoids `P(m)` entirely. -/
theorem transversal_prime_exists
    {k : ℕ} (x y : ℕ) (hy : 2 ≤ y) (hyx : x ≤ y ^ k)
    (m : Fin k → ℤ) (hm_pos : ∀ i, 1 ≤ m i) (hm_le : ∀ i, m i ≤ (x : ℤ))
    (hm_inj : Function.Injective m)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, p.Prime) (hP_gt : ∀ p ∈ P, y < p)
    (hP_card : k * k * (k - 1) < 2 * P.card) :
    ∃ p ∈ P, ∀ i j : Fin k, i ≠ j → ¬ ((p : ℤ) ∣ (m i - m j)) := by
  classical
  -- The difference product and its nonvanishing.
  set Pm : ℤ := ∏ ij ∈ offPairs k, (m ij.1 - m ij.2) with hPmdef
  have hPm_ne : Pm ≠ 0 := by
    rw [hPmdef, Finset.prod_ne_zero_iff]
    intro ij hij
    rw [offPairs, Finset.mem_filter] at hij
    exact sub_ne_zero.mpr (fun h => (ne_of_lt hij.2) (hm_inj h))
  -- Each difference has natAbs at most x.
  have hdiff_le : ∀ i j : Fin k, (m i - m j).natAbs ≤ x := by
    intro i j
    have hi : ((m i).toNat : ℤ) = m i := Int.toNat_of_nonneg (by linarith [hm_pos i])
    have hj : ((m j).toNat : ℤ) = m j := Int.toNat_of_nonneg (by linarith [hm_pos j])
    have hix : (m i).toNat ≤ x := by
      have : ((m i).toNat : ℤ) ≤ (x : ℤ) := by rw [hi]; exact hm_le i
      exact_mod_cast this
    have hjx : (m j).toNat ≤ x := by
      have : ((m j).toNat : ℤ) ≤ (x : ℤ) := by rw [hj]; exact hm_le j
      exact_mod_cast this
    calc (m i - m j).natAbs
        = (((m i).toNat : ℤ) - ((m j).toNat : ℤ)).natAbs := by rw [hi, hj]
      _ ≤ x := Int.natAbs_coe_sub_coe_le_of_le hix hjx
  -- |P(m)| ≤ x ^ #offPairs.
  have hPm_natAbs_le : Pm.natAbs ≤ x ^ (offPairs k).card := by
    have hmap : Pm.natAbs = ∏ ij ∈ offPairs k, (m ij.1 - m ij.2).natAbs := by
      rw [hPmdef]; exact map_prod Int.natAbsHom _ _
    rw [hmap]
    calc ∏ ij ∈ offPairs k, (m ij.1 - m ij.2).natAbs
        ≤ ∏ _ij ∈ offPairs k, x := Finset.prod_le_prod' (fun ij _ => hdiff_le ij.1 ij.2)
      _ = x ^ (offPairs k).card := by rw [Finset.prod_const]
  -- The bad primes (those dividing P(m)).
  set bad : Finset ℕ := P.filter (fun p => (p : ℤ) ∣ Pm) with hbaddef
  have hbadsub : bad ⊆ P := Finset.filter_subset _ _
  -- ∏_{p ∈ bad} p divides |P(m)|.
  have hprod_dvd : (∏ p ∈ bad, p) ∣ Pm.natAbs := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (hP_prime p (hbadsub hp)).prime
    · intro p hp
      rw [hbaddef, Finset.mem_filter] at hp
      have : ((p : ℤ)).natAbs ∣ Pm.natAbs := Int.natAbs_dvd_natAbs.mpr hp.2
      simpa using this
  -- Count bound: #bad ≤ k · #offPairs.
  have hcount : bad.card ≤ k * (offPairs k).card := by
    have hchain : y ^ bad.card ≤ y ^ (k * (offPairs k).card) := by
      calc y ^ bad.card
          = ∏ _p ∈ bad, y := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ bad, p := Finset.prod_le_prod' (fun p hp => le_of_lt (hP_gt p (hbadsub hp)))
        _ ≤ Pm.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hPm_ne) hprod_dvd
        _ ≤ x ^ (offPairs k).card := hPm_natAbs_le
        _ ≤ (y ^ k) ^ (offPairs k).card := Nat.pow_le_pow_left hyx _
        _ = y ^ (k * (offPairs k).card) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < y)).1 hchain
  -- Pigeonhole: #bad < #P, so a prime avoids P(m).
  have hval : 2 * (k * (offPairs k).card) = k * k * (k - 1) := by
    have h := two_mul_offPairs_card k
    calc 2 * (k * (offPairs k).card)
        = k * (2 * (offPairs k).card) := by ring
      _ = k * (k * (k - 1)) := by rw [h]
      _ = k * k * (k - 1) := by ring
  have hlt : bad.card < P.card := by omega
  have hexists : (P \ bad).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbadsub]
    omega
  obtain ⟨p, hp⟩ := hexists
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpP, hpbad⟩ := hp
  refine ⟨p, hpP, ?_⟩
  intro i j hij hdvd
  apply hpbad
  rw [hbaddef, Finset.mem_filter]
  refine ⟨hpP, ?_⟩
  rw [hPmdef]
  rcases lt_or_gt_of_ne hij with hlt' | hgt'
  · have hmem : (i, j) ∈ offPairs k := by
      rw [offPairs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt'⟩
    exact hdvd.trans (Finset.dvd_prod_of_mem (fun ij => m ij.1 - m ij.2) hmem)
  · have hmem : (j, i) ∈ offPairs k := by
      rw [offPairs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgt'⟩
    have hdvd2 : (p : ℤ) ∣ (m j - m i) := by
      have : (p : ℤ) ∣ -(m i - m j) := dvd_neg.mpr hdvd
      simpa using this
    exact hdvd2.trans (Finset.dvd_prod_of_mem (fun ij => m ij.1 - m ij.2) hmem)

/-! ## R2-2: the transversality split

The full solution box `solBox b x = (0, x]^b`, split by whether the `k` designated
coordinates `e : Fin k → Fin b` are pairwise distinct (as integers).  The
combinatorial split `J_k ≤ 2(S₁ + S₂)` is `Jk_le_two_mul_filter_split`; the
transversal bound `S₁ ≤ #P · ∑_p I(p)` is `distinctBox_le_card_mul_sum`, feeding
R2-1's pigeonhole through `Ncount_mono` + the landed `Ncount_union_le`. -/

/-- The full solution box `(0, x]^b` of `b`-tuples of integers in `(0, x]`. -/
noncomputable def solBox (b x : ℕ) : Finset (Fin b → ℤ) :=
  Fintype.piFinset fun _ : Fin b => Finset.Ioc (0 : ℤ) (x : ℤ)

/-- The designated block (`k` coordinates `e`) is pairwise distinct as integers. -/
def blockDistinct {k b : ℕ} (e : Fin k → Fin b) (m : Fin b → ℤ) : Prop :=
  ∀ i j : Fin k, i ≠ j → m (e i) ≠ m (e j)

instance {k b : ℕ} (e : Fin k → Fin b) : DecidablePred (blockDistinct e) :=
  fun m => by unfold blockDistinct; infer_instance

/-- The designated block is pairwise distinct modulo `p`. -/
def blockDistinctMod {k b : ℕ} (e : Fin k → Fin b) (p : ℕ) (m : Fin b → ℤ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (m (e i) - m (e j))

instance {k b : ℕ} (e : Fin k → Fin b) (p : ℕ) : DecidablePred (blockDistinctMod e p) :=
  fun m => by unfold blockDistinctMod; infer_instance

/-- The transversal (block-distinct) sub-box `D₁`. -/
noncomputable def distinctBox {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) :
    Finset (Fin b → ℤ) :=
  (solBox b x).filter (blockDistinct e)

/-- The degenerate (block-not-distinct) sub-box `D₂`. -/
noncomputable def degenBox {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) : Finset (Fin b → ℤ) :=
  (solBox b x).filter (fun m => ¬ blockDistinct e m)

/-- The `p`-transversal sub-box `D₄(p)`: block distinct modulo `p`. -/
noncomputable def transBox {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) (p : ℕ) :
    Finset (Fin b → ℤ) :=
  (solBox b x).filter (blockDistinctMod e p)

/-- **The `Q`/¬`Q` fibre split of `J_k` (general form).**  For any decidable
predicate `Q` on tuples, `J_k(A,b) ≤ 2(S₁ + S₂)` where `Sᵢ` are the diagonal counts
of the `Q`- and `¬Q`-filtered boxes.  This is the source's `J_k ≤ 2(S₁ + S₂)` from
`R = R₁ + R₂` and `(a+b)² ≤ 2(a²+b²)`, summed over signatures with the common index
`W = D.image σ`. -/
theorem Jk_le_two_mul_filter_split (k b : ℕ) (A : Finset ℤ) (Q : (Fin b → ℤ) → Prop)
    [DecidablePred Q] :
    Jk k b A ≤ 2 * (Ncount k b 0 ((Fintype.piFinset fun _ : Fin b => A).filter Q)
                      ((Fintype.piFinset fun _ : Fin b => A).filter Q)
                    + Ncount k b 0 ((Fintype.piFinset fun _ : Fin b => A).filter (fun m => ¬ Q m))
                      ((Fintype.piFinset fun _ : Fin b => A).filter (fun m => ¬ Q m))) := by
  classical
  set D := Fintype.piFinset fun _ : Fin b => A with hD
  set DQ := D.filter Q with hDQ
  set DnQ := D.filter (fun m => ¬ Q m) with hDnQ
  -- fibre split: r_D = r_DQ + r_DnQ
  have hfib : ∀ h, rcount k b D h = rcount k b DQ h + rcount k b DnQ h := by
    intro h
    have hdisj : Disjoint (DQ.filter fun m => sig k b m = h)
        (DnQ.filter fun m => sig k b m = h) := by
      rw [Finset.disjoint_left]
      intro m hmQ hmnQ
      simp only [hDQ, hDnQ, Finset.mem_filter] at hmQ hmnQ
      exact hmnQ.1.2 hmQ.1.2
    unfold rcount
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext m
    simp only [hDQ, hDnQ, Finset.mem_union, Finset.mem_filter]
    tauto
  -- Jk = Ncount 0 D D = ∑_{h ∈ W} r_D(h)^2, with W = D.image σ
  set W := D.image (sig k b) with hW
  have hJ : Jk k b A = ∑ h ∈ W, rcount k b D h ^ 2 := by
    rw [← Ncount_zero_eq_Jk, Ncount_zero_eq_sum_sq k b D W subset_rfl]
  have hSQ : Ncount k b 0 DQ DQ = ∑ h ∈ W, rcount k b DQ h ^ 2 :=
    Ncount_zero_eq_sum_sq k b DQ W (Finset.image_subset_image (Finset.filter_subset _ _))
  have hSnQ : Ncount k b 0 DnQ DnQ = ∑ h ∈ W, rcount k b DnQ h ^ 2 :=
    Ncount_zero_eq_sum_sq k b DnQ W (Finset.image_subset_image (Finset.filter_subset _ _))
  rw [hJ, hSQ, hSnQ, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  rw [hfib h]
  nlinarith [two_mul_mul_le_sq_add_sq (rcount k b DQ h) (rcount k b DnQ h)]

/-- **`J_k(x, b) ≤ 2(S₁ + S₂)`** on the interval box, split by block distinctness:
`S₁ = Ncount(D₁)`, `S₂ = Ncount(D₂)`.  The interval specialisation of
`Jk_le_two_mul_filter_split` with `Q = blockDistinct e`. -/
theorem JkI_le_two_mul_split {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) :
    JkI k b x ≤ 2 * (Ncount k b 0 (distinctBox x e) (distinctBox x e)
                     + Ncount k b 0 (degenBox x e) (degenBox x e)) := by
  unfold JkI distinctBox degenBox solBox
  exact Jk_le_two_mul_filter_split k b (Finset.Ioc (0 : ℤ) (x : ℤ)) (blockDistinct e)

/-- **R2-2 — the transversal bound `S₁ ≤ #P · ∑_p I(p)`.**  Given the pigeonhole
prime set `P` (each prime `> y`, `y^k ≥ x`, `#P > ½k²(k−1)`), the transversal box
`D₁` is covered by `⋃_{p∈P} D₄(p)` (R2-1 supplies the covering prime per tuple), so
`Ncount(D₁) ≤ #P · ∑_{p∈P} Ncount(D₄(p))` via `Ncount_mono` + the landed
`Ncount_union_le`.  `Ncount(D₄(p)) = I(p)` is R3's transversal count. -/
theorem distinctBox_le_card_mul_sum {k r : ℕ} (x y : ℕ) (e : Fin k → Fin (k * r))
    (hy : 2 ≤ y) (hyx : x ≤ y ^ k)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, p.Prime) (hP_gt : ∀ p ∈ P, y < p)
    (hP_card : k * k * (k - 1) < 2 * P.card) :
    Ncount k (k * r) 0 (distinctBox x e) (distinctBox x e)
      ≤ P.card * ∑ p ∈ P, Ncount k (k * r) 0 (transBox x e p) (transBox x e p) := by
  classical
  -- The covering: every block-distinct tuple lands in some D₄(p).
  have hsub : distinctBox x e ⊆ P.biUnion (fun p => transBox x e p) := by
    intro m hm
    rw [distinctBox, Finset.mem_filter] at hm
    obtain ⟨hmD, hmdist⟩ := hm
    have hmem : ∀ i, m (e i) ∈ Finset.Ioc (0 : ℤ) (x : ℤ) := by
      intro i; rw [solBox, Fintype.mem_piFinset] at hmD; exact hmD (e i)
    have hpos : ∀ i, 1 ≤ m (e i) := by
      intro i; have := hmem i; rw [Finset.mem_Ioc] at this; omega
    have hle : ∀ i, m (e i) ≤ (x : ℤ) := by
      intro i; have := hmem i; rw [Finset.mem_Ioc] at this; exact this.2
    have hinj : Function.Injective (fun i => m (e i)) := by
      intro i j hij; by_contra hne; exact hmdist i j hne hij
    obtain ⟨p, hpP, hpdist⟩ :=
      transversal_prime_exists x y hy hyx (fun i => m (e i)) hpos hle hinj P hP_prime hP_gt hP_card
    rw [Finset.mem_biUnion]
    exact ⟨p, hpP, Finset.mem_filter.mpr ⟨hmD, hpdist⟩⟩
  calc Ncount k (k * r) 0 (distinctBox x e) (distinctBox x e)
      ≤ Ncount k (k * r) 0 (P.biUnion (fun p => transBox x e p))
          (P.biUnion (fun p => transBox x e p)) := Ncount_mono k (k * r) 0 hsub hsub
    _ ≤ P.card * ∑ p ∈ P, Ncount k (k * r) 0 (transBox x e p) (transBox x e p) :=
        Ncount_union_le k (k * r) P (fun p => transBox x e p)

/-! ## R2-3: the degenerate decomposition (partial — Hölder closure flagged)

The degenerate box `D₂` (block not distinct) is the union over pairs `a < b` of the
**pair-collapse boxes** `D_{a=b}` (tuples with `m(e a) = m(e b)`).  This lands the
source's "the degenerate S₂-case collapses two variables" as a clean union bound
`S₂ ≤ #offPairs · ∑_{a<b} Ncount(D_{a=b})` via the landed `Ncount_union_le`.

⚠ **FLAGGED (node R2-3, `docs/blueprints/flags.md`).**  Closing each
`Ncount(D_{a=b})` term to beat the target exponent `E(k,r)` needs the source's
**self-improving fractional Hölder** `S₂ ≤ k⁴·J_k^{1−2/(kr)}` (via
`Finset.inner_le_Lp_mul_Lq`) — the "second named gap".  Crude routes provably fail:
`S₂ ≤ |D₂|²` lands at `x^{2kr−2}`, and `2kr−2 > E(k,r)` for `k ≥ 2` (wrong side);
`Ncount(D_{a=b}) ≤ x²·J_k(x,kr−2) ≤ J_k(x,kr)` is linear-in-`J_k`, hence circular
(`J_k ≤ 4S₂ ≤ 4k⁴J_k` is vacuous). Only the strictly-sublinear fractional power
self-improves. -/

/-- The pair-collapse box: tuples in `(0,x]^b` whose designated coordinates
`e a`, `e b` coincide. -/
noncomputable def pairEqBox {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) (ab : Fin k × Fin k) :
    Finset (Fin b → ℤ) :=
  (solBox b x).filter (fun m => m (e ab.1) = m (e ab.2))

/-- **R2-3 (partial) — the degenerate decomposition.**  `S₂ = Ncount(D₂) ≤
#offPairs · ∑_{a<b} Ncount(D_{a=b})`: the degenerate box splits as the union over
pairs of the pair-collapse boxes, and the landed `Ncount_union_le` closes it. -/
theorem degenBox_Ncount_le {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r)) :
    Ncount k (k * r) 0 (degenBox x e) (degenBox x e)
      ≤ (offPairs k).card * ∑ ab ∈ offPairs k,
          Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) := by
  classical
  have hbeq : degenBox x e = (offPairs k).biUnion (fun ab => pairEqBox x e ab) := by
    ext m
    constructor
    · intro hm
      rw [degenBox, Finset.mem_filter] at hm
      obtain ⟨hmD, hnd⟩ := hm
      have hnd' : ∃ i j : Fin k, i ≠ j ∧ m (e i) = m (e j) := by
        by_contra hc
        exact hnd (fun i j hij heq => hc ⟨i, j, hij, heq⟩)
      obtain ⟨i, j, hij, heq⟩ := hnd'
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), by rw [offPairs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt⟩,
          by rw [pairEqBox, Finset.mem_filter]; exact ⟨hmD, heq⟩⟩
      · exact ⟨(j, i), by rw [offPairs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgt⟩,
          by rw [pairEqBox, Finset.mem_filter]; exact ⟨hmD, heq.symm⟩⟩
    · intro hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨ab, hab, hmab⟩ := hm
      rw [offPairs, Finset.mem_filter] at hab
      rw [pairEqBox, Finset.mem_filter] at hmab
      rw [degenBox, Finset.mem_filter]
      refine ⟨hmab.1, ?_⟩
      intro hcon
      exact (hcon ab.1 ab.2 (ne_of_lt hab.2)) hmab.2
  rw [hbeq]
  exact Ncount_union_le k (k * r) (offPairs k) (fun ab => pairEqBox x e ab)

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/BaseCase.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The base case of the Vinogradov mean-value bound

This file ports the **base case** `J_k(A, b) ≤ b! · |A|^b` for `b ≤ k`
(Vaughan PSU Chapter 24, Lemmas 24.2(i) and 24.3).

## The keystone (Lemma 24.2(i))

The load-bearing fact is that *equal power sums up to the tuple length force a
permutation*: if two `b`-tuples `m, n : Fin b → ℤ` have `∑_q (m q)^j = ∑_q (n q)^j`
for every `j = 1, …, b`, then the value multisets `univ.val.map m` and
`univ.val.map n` are equal (`multiset_map_eq_of_powerSum_eq`), and hence `n` is a
permutation of `m` (`exists_perm_of_powerSum_eq`).

## Route (everything over `ℤ`)

The proof stays entirely over the integers.  Newton's identity
`MvPolynomial.mul_esymm_eq_sum` only *multiplies* the `k`-th elementary symmetric
function by `k`, so we cancel `k` in the integral domain `ℤ` (`k ≥ 1`) instead of
dividing over `ℚ` — no field of fractions is needed.

* Evaluate Newton's identity at the tuple via `aeval`, landing on
  `Multiset.esymm` through `MvPolynomial.aeval_esymm_eq_multiset_esymm`.
* Equal power sums `p_1, …, p_b` give equal `Multiset.esymm e_0, …, e_b` by
  strong induction (`esymm_eq_of_powerSum_eq`).
* Equal `esymm` give equal characteristic polynomials
  `∏ (X - C x)` (Vieta, `Multiset.prod_X_sub_X_eq_sum_esymm`), hence equal root
  multisets (`Polynomial.roots_multiset_prod_X_sub_C`).

## The count (Lemma 24.3)

Fibring the solution set over the first coordinate and using that each fibre
injects into `Equiv.Perm (Fin b)` (of cardinality `b!`) gives
`Jk_le_of_le : Jk k b A ≤ b! · |A|^b` for `b ≤ k`, with the interval corollary
`JkI_le`.
-/

namespace Salt.Vmvt

open Finset Polynomial

/-- Evaluating the multivariate power sum `psum` at a tuple `x` gives the ordinary
power sum `∑ i, (x i)^n`. -/
lemma aeval_psum {b : ℕ} (x : Fin b → ℤ) (n : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.psum (Fin b) ℤ n) = ∑ i, (x i) ^ n := by
  simp [MvPolynomial.psum, map_sum]

/-- The zeroth elementary symmetric function of any multiset is `1`. -/
lemma esymm_zero' (s : Multiset ℤ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

/-- **Newton's identities, evaluated (Lemma 24.2 core).**  Equal power sums up to
degree `b` force equal `Multiset.esymm` of the value multisets up to degree `b`.

Proof by strong induction on `k`: the Newton recurrence `k · e_k = …` (obtained
by evaluating `MvPolynomial.mul_esymm_eq_sum` at the tuple) expresses `e_k` from
lower `e`'s (handled by the induction hypothesis) and power sums `p_{k-i}` with
`1 ≤ k - i ≤ k ≤ b` (handled by the assumption); cancelling `k ≥ 1` over `ℤ`
finishes. -/
lemma esymm_eq_of_powerSum_eq {b : ℕ} {m n : Fin b → ℤ}
    (h : ∀ j ∈ Finset.Icc 1 b, ∑ i, (m i) ^ j = ∑ i, (n i) ^ j) :
    ∀ k, k ≤ b → (Finset.univ.val.map m).esymm k = (Finset.univ.val.map n).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [esymm_zero', esymm_zero']
    · have Hm := congrArg (MvPolynomial.aeval m) (MvPolynomial.mul_esymm_eq_sum (Fin b) ℤ k)
      have Hn := congrArg (MvPolynomial.aeval n) (MvPolynomial.mul_esymm_eq_sum (Fin b) ℤ k)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum] at Hm Hn
      have key : (k : ℤ) * (univ.val.map m).esymm k = (k : ℤ) * (univ.val.map n).esymm k := by
        rw [Hm, Hn]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        obtain ⟨hsum, hlt⟩ := ha
        rw [IH a.1 hlt (by omega), h a.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hkpos.ne') key

/-- **Lemma 24.2(i), multiset form (the keystone).**  If two `b`-tuples have equal
power sums for every degree `1 ≤ j ≤ b`, then their value multisets are equal. -/
lemma multiset_map_eq_of_powerSum_eq {b : ℕ} {m n : Fin b → ℤ}
    (h : ∀ j ∈ Finset.Icc 1 b, ∑ i, (m i) ^ j = ∑ i, (n i) ^ j) :
    Finset.univ.val.map m = Finset.univ.val.map n := by
  have hE := esymm_eq_of_powerSum_eq h
  set S := Finset.univ.val.map m with hS
  set T := Finset.univ.val.map n with hT
  have hcardS : Multiset.card S = b := by rw [hS]; simp
  have hcardT : Multiset.card T = b := by rw [hT]; simp
  have hpoly : (S.map fun a => X - C a).prod = (T.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcardS, hcardT]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [hE j hj]
  have hroots := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots

/-- The value multiset of a tuple equals the coercion of its `List.ofFn`. -/
lemma coe_ofFn_eq_map_univ {b : ℕ} (f : Fin b → ℤ) :
    (↑(List.ofFn f) : Multiset ℤ) = Finset.univ.val.map f := by
  simp only [List.ofFn_eq_map, Finset.val_univ_fin, Multiset.map_coe]

/-- **The permutation bridge.**  Two tuples with equal value multisets differ by a
permutation of the index set.  Constructed by sorting both tuples (`Tuple.sort`):
the sorted rearrangements are monotone lists with equal underlying multiset, hence
equal (`List.Perm.eq_of_sortedLE`); composing the two sorting permutations yields
the required `σ`. -/
lemma perm_of_map_univ_eq {b : ℕ} {m n : Fin b → ℤ}
    (h : Finset.univ.val.map m = Finset.univ.val.map n) :
    ∃ σ : Equiv.Perm (Fin b), n = m ∘ σ := by
  set σm := Tuple.sort m with hσm
  set σn := Tuple.sort n with hσn
  have hmono_m : Monotone (m ∘ σm) := Tuple.monotone_sort m
  have hmono_n : Monotone (n ∘ σn) := Tuple.monotone_sort n
  -- sorting preserves the value multiset
  have hval : Finset.univ.val.map (m ∘ σm) = Finset.univ.val.map (n ∘ σn) := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Multiset.map_map,
      Multiset.map_univ_val_equiv, h]
  -- the sorted lists are equal
  have hlist : List.ofFn (m ∘ σm) = List.ofFn (n ∘ σn) := by
    refine List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hmono_m)
      (List.sortedLE_ofFn_iff.mpr hmono_n) ?_
    rw [← Multiset.coe_eq_coe, coe_ofFn_eq_map_univ, coe_ofFn_eq_map_univ, hval]
  have hfun : m ∘ σm = n ∘ σn := List.ofFn_injective hlist
  refine ⟨σm * σn⁻¹, funext fun i => ?_⟩
  have hi := congrFun hfun (σn⁻¹ i)
  have hcancel : σn (σn⁻¹ i) = i := σn.apply_symm_apply i
  simp only [Function.comp_apply, hcancel] at hi
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  exact hi.symm

/-- **Lemma 24.2(i), permutation form.**  Equal power sums up to degree `b` force
`n` to be a permutation of `m`. -/
theorem exists_perm_of_powerSum_eq {b : ℕ} {m n : Fin b → ℤ}
    (h : ∀ j ∈ Finset.Icc 1 b, ∑ i, (m i) ^ j = ∑ i, (n i) ^ j) :
    ∃ σ : Equiv.Perm (Fin b), n = m ∘ σ :=
  perm_of_map_univ_eq (multiset_map_eq_of_powerSum_eq h)

/-- **Lemma 24.3, the base case.**  For `b ≤ k`, the Vinogradov count is bounded by
`b! · |A|^b`.  For each fixed first tuple `m`, the admissible second tuples `n` are
permutations of `m`, of which there are at most `b!`; summing over `m ∈ A^b` gives
the bound. -/
theorem Jk_le_of_le {k b : ℕ} (A : Finset ℤ) (hbk : b ≤ k) :
    Jk k b A ≤ b.factorial * A.card ^ b := by
  -- each fibre over the first coordinate has at most `b!` elements
  have hbound : ∀ m : Fin b → ℤ,
      ((solSet k b A).filter fun mn => mn.1 = m).card ≤ b.factorial := by
    intro m
    calc ((solSet k b A).filter fun mn => mn.1 = m).card
        ≤ (Finset.image
            (fun σ : Equiv.Perm (Fin b) => ((m, m ∘ σ) : (Fin b → ℤ) × (Fin b → ℤ)))
            Finset.univ).card := by
          apply Finset.card_le_card
          intro mn hmn
          rw [Finset.mem_filter, mem_solSet] at hmn
          obtain ⟨⟨_, _, hpred⟩, hfst⟩ := hmn
          obtain ⟨σ, hσ⟩ := exists_perm_of_powerSum_eq (m := mn.1) (n := mn.2)
            (fun j hj => hpred j (Finset.Icc_subset_Icc_right hbk hj))
          rw [Finset.mem_image]
          exact ⟨σ, Finset.mem_univ _, Prod.ext hfst.symm (by rw [hσ, hfst])⟩
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin b))).card := Finset.card_image_le
      _ = b.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- sum the fibre bound over the first coordinate
  have hfiber : Jk k b A =
      ∑ m ∈ Fintype.piFinset fun _ : Fin b => A,
        ((solSet k b A).filter fun mn => mn.1 = m).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro mn hmn
    simp only [Finset.mem_coe] at hmn ⊢
    rw [mem_solSet] at hmn
    exact Fintype.mem_piFinset.mpr hmn.1
  rw [hfiber]
  calc ∑ m ∈ Fintype.piFinset fun _ : Fin b => A,
          ((solSet k b A).filter fun mn => mn.1 = m).card
      ≤ ∑ _m ∈ Fintype.piFinset fun _ : Fin b => A, b.factorial :=
        Finset.sum_le_sum fun m _ => hbound m
    _ = b.factorial * A.card ^ b := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, smul_eq_mul, Nat.mul_comm]

/-- **Interval corollary.**  `J_k((0, x], b) ≤ b! · x^b` for `b ≤ k`. -/
theorem JkI_le {k b : ℕ} (x : ℕ) (hbk : b ≤ k) :
    JkI k b x ≤ b.factorial * x ^ b := by
  have hcard : (Finset.Ioc (0 : ℤ) (x : ℤ)).card = x := by
    rw [Int.card_Ioc]; simp
  have := Jk_le_of_le (k := k) (b := b) (Finset.Ioc (0 : ℤ) (x : ℤ)) hbk
  rwa [hcard] at this

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Linnik.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Linnik's Lemma (Vaughan PSU Chapter 24, Lemma 24.4)

For a prime `p > k` and any target vector `h`, the number of tuples
`m : Fin k → ZMod (p^k)` whose reductions modulo `p` are pairwise distinct and
which satisfy the graded congruence system
`∑_q (m q)^j ≡ h_j (mod p^j)` for `1 ≤ j ≤ k`
is at most `k! · p^{k(k-1)/2}`.

## Route

* **The Newton–Vieta transfer over `ZMod (p^k)`.**  Because `p > k`, every
  `r` with `1 ≤ r ≤ k` is a *unit* in `ZMod (p^k)` (`p ∤ r`), so the
  integral Newton–Girard cancellation of `BaseCase.lean` goes through verbatim
  with `mul_left_cancel₀` replaced by unit cancellation.  Equal power sums
  `∑ (m i)^j = ∑ (n i)^j` for `1 ≤ j ≤ k` therefore force the monic polynomials
  `∏ (X - C (m i))` and `∏ (X - C (n i))` to be *equal* (not merely to share
  roots — `ZMod (p^k)` is not a domain, so we never pass to roots).

* **Root rigidity via distinctness.**  Evaluating that polynomial identity at
  `n s` gives `∏_q (n s - m q) = 0`.  Reducing modulo `p` (a field) pins a `q`
  with `n s ≡ m q (mod p)`; distinctness makes it unique, the remaining factors
  are units in `ZMod (p^k)`, and cancelling them yields `n s = m q` outright.
  Hence `n` is a permutation of `m`.

* **The count.**  Fibring the solution set over the exact power-sum vector
  `g = (∑ (m q)^j)_{j}` gives `card ≤ (number of admissible g) · k!`; each fibre
  injects into `Equiv.Perm (Fin k)` (`≤ k!`), and the admissible `g` form a
  product of `castHom` fibres of sizes `p^{k-j}`, total `p^{k(k-1)/2}`.
-/

namespace Salt.Vmvt

open Finset Polynomial

/-! ### Unit cancellation and the Newton–Vieta transfer over a commutative ring -/

/-- Cancellation of a unit factor in a commutative ring (works with zero
divisors, unlike `mul_left_cancel₀`). -/
lemma unit_mul_cancel {R : Type*} [CommRing R] {a A B : R} (hu : IsUnit a)
    (h : a * A = a * B) : A = B := by
  obtain ⟨u, rfl⟩ := hu
  calc A = ↑u⁻¹ * (↑u * A) := by rw [← mul_assoc, u.inv_mul, one_mul]
    _ = ↑u⁻¹ * (↑u * B) := by rw [h]
    _ = B := by rw [← mul_assoc, u.inv_mul, one_mul]

/-- Evaluating the multivariate power sum `psum` at a tuple `x` gives the ordinary
power sum `∑ i, (x i)^n`. -/
lemma aeval_psum' {R : Type*} [CommRing R] {b : ℕ} (x : Fin b → R) (n : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.psum (Fin b) R n) = ∑ i, (x i) ^ n := by
  simp [MvPolynomial.psum, map_sum]

/-- The zeroth elementary symmetric function of any multiset is `1`. -/
lemma esymm_zero'' {R : Type*} [CommRing R] (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

/-- **Newton's identities, evaluated, over any commutative ring with the low
degrees invertible.**  If `1, …, b` are units in `R` and two `b`-tuples have equal
power sums up to degree `b`, then their value multisets have equal
`Multiset.esymm` up to degree `b`.  (Generalises `BaseCase.esymm_eq_of_powerSum_eq`
from `ℤ` to any such `R`; the cancellation of `d` uses `unit_mul_cancel`.) -/
lemma esymm_eq_of_powerSum_eq_units {R : Type*} [CommRing R] {b : ℕ} {m n : Fin b → R}
    (hu : ∀ r ∈ Finset.Icc 1 b, IsUnit (r : R))
    (h : ∀ j ∈ Finset.Icc 1 b, ∑ i, (m i) ^ j = ∑ i, (n i) ^ j) :
    ∀ d, d ≤ b → (Finset.univ.val.map m).esymm d = (Finset.univ.val.map n).esymm d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rw [esymm_zero'', esymm_zero'']
    · have Hm := congrArg (MvPolynomial.aeval m) (MvPolynomial.mul_esymm_eq_sum (Fin b) R d)
      have Hn := congrArg (MvPolynomial.aeval n) (MvPolynomial.mul_esymm_eq_sum (Fin b) R d)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum'] at Hm Hn
      have key : (d : R) * (univ.val.map m).esymm d = (d : R) * (univ.val.map n).esymm d := by
        rw [Hm, Hn]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        obtain ⟨hsum, hlt⟩ := ha
        rw [IH a.1 hlt (by omega), h a.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact unit_mul_cancel (hu d (Finset.mem_Icc.mpr ⟨hdpos, hd⟩)) key

/-- **The Newton–Vieta transfer.**  If `1, …, b` are units in `R` and two
`b`-tuples have equal power sums for every degree `1 ≤ j ≤ b`, then the monic
polynomials `∏ (X - C (m i))` and `∏ (X - C (n i))` are equal.  (Vieta packages
the equal elementary symmetric functions; no passage to roots is used, so this
holds even when `R` has zero divisors.) -/
lemma prod_X_sub_C_eq_of_powerSum_eq {R : Type*} [CommRing R] {b : ℕ} {m n : Fin b → R}
    (hu : ∀ r ∈ Finset.Icc 1 b, IsUnit (r : R))
    (h : ∀ j ∈ Finset.Icc 1 b, ∑ i, (m i) ^ j = ∑ i, (n i) ^ j) :
    ∏ i, (X - C (m i)) = ∏ i, (X - C (n i)) := by
  have hE := esymm_eq_of_powerSum_eq_units hu h
  set S := Finset.univ.val.map m with hS
  set T := Finset.univ.val.map n with hT
  have hcardS : Multiset.card S = b := by rw [hS]; simp
  have hcardT : Multiset.card T = b := by rw [hT]; simp
  have hpoly : (S.map fun a => X - C a).prod = (T.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcardS, hcardT]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [hE j hj]
  -- rewrite both Finset products into the multiset form of `hpoly`
  have lhs : ∏ i, (X - C (m i)) = (S.map fun a => X - C a).prod := by
    rw [hS, Multiset.map_map]; rfl
  have rhs : ∏ i, (X - C (n i)) = (T.map fun a => X - C a).prod := by
    rw [hT, Multiset.map_map]; rfl
  rw [lhs, rhs, hpoly]

/-! ### The mod-`p` reduction of `ZMod (p^k)` and unit detection -/

/-- The `castHom` reduction `ZMod (p^k) → ZMod p` (for `k ≥ 1`) computed via `val`. -/
lemma castHom_eq_val_cast {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) (x : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x = ((x.val : ℕ) : ZMod p) := by
  rw [ZMod.castHom_apply, ZMod.natCast_val]

/-- **Unit detection via the residue field.**  An element of `ZMod (p^k)` whose
mod-`p` reduction is nonzero is a unit (`ZMod (p^k)` is local with residue field
`ZMod p`; concretely `p ∤ x.val` gives `Coprime x.val (p^k)`). -/
lemma isUnit_of_red_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {x : ZMod (p ^ k)}
    (h : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hval : ((x.val : ℕ) : ZMod p) ≠ 0 := by rwa [castHom_eq_val_cast hk x] at h
  have hnd : ¬ p ∣ x.val := fun hd => hval ((ZMod.natCast_eq_zero_iff x.val p).mpr hd)
  have hcop : Nat.Coprime x.val (p ^ k) :=
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm).pow_right k
  have : IsUnit ((x.val : ℕ) : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime x.val (p ^ k)).mpr hcop
  rwa [ZMod.natCast_rightInverse x] at this

/-! ### The permutation rigidity (`B(p, g) ≤ k!` at its core) -/

/-- Pairwise-distinct-mod-`p` predicate for a tuple over `ZMod (p^k)`, phrased via
`val` (total, so it makes sense for every `k`). -/
def DistinctModP {p k : ℕ} (m : Fin k → ZMod (p ^ k)) : Prop :=
  Function.Injective (fun q => ((m q).val : ZMod p))

instance {p k : ℕ} (m : Fin k → ZMod (p ^ k)) : Decidable (DistinctModP m) := by
  unfold DistinctModP; infer_instance

/-- **Linnik's rigidity (the heart of `B(p, g) ≤ k!`).**  Two tuples over
`ZMod (p^k)`, each with pairwise-distinct mod-`p` reductions, that have equal power
sums for every degree `1 ≤ j ≤ k`, differ by a permutation of the index set.

Mechanism: the Newton–Vieta transfer forces `∏ (X - C (m q)) = ∏ (X - C (n q))`;
evaluating at `n s` gives `∏_q (n s - m q) = 0`; reducing mod `p` (a field) pins a
unique `q` with `n s ≡ m q (mod p)` (uniqueness from distinctness), the other
factors are units, and cancelling them yields `n s = m q` exactly. -/
theorem perm_of_powerSum_eq_distinct {p k : ℕ} (hp : p.Prime) (hpk : k < p) (hk : 0 < k)
    {m n : Fin k → ZMod (p ^ k)} (hm : DistinctModP m) (hn : DistinctModP n)
    (h : ∀ j ∈ Finset.Icc 1 k, ∑ q, (m q) ^ j = ∑ q, (n q) ^ j) :
    ∃ σ : Equiv.Perm (Fin k), n = m ∘ σ := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  haveI : Fact p.Prime := ⟨hp⟩
  set red := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) with hred_def
  -- the low degrees are units in `ZMod (p^k)`
  have hu : ∀ r ∈ Finset.Icc 1 k, IsUnit ((r : ℕ) : ZMod (p ^ k)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrp : r < p := lt_of_le_of_lt hr.2 hpk
    have hnd : ¬ p ∣ r := fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    exact (ZMod.isUnit_iff_coprime r (p ^ k)).mpr
      (((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm.pow_right k)
  -- the Newton–Vieta polynomial identity
  have hpoly : ∏ q, (X - C (m q)) = ∏ q, (X - C (n q)) :=
    prod_X_sub_C_eq_of_powerSum_eq hu h
  -- `red` computed pointwise, and distinctness in `red`-form
  have hred_val : ∀ x, red x = ((x.val : ℕ) : ZMod p) := fun x => castHom_eq_val_cast hk x
  have hm_red : Function.Injective (fun q => red (m q)) := by
    have : (fun q => red (m q)) = (fun q => ((m q).val : ZMod p)) := funext fun q => hred_val (m q)
    rw [this]; exact hm
  have hn_red : Function.Injective (fun q => red (n q)) := by
    have : (fun q => red (n q)) = (fun q => ((n q).val : ZMod p)) := funext fun q => hred_val (n q)
    rw [this]; exact hn
  -- evaluate the identity at `n s`
  have evalP : ∀ (f : Fin k → ZMod (p ^ k)) (y : ZMod (p ^ k)),
      eval y (∏ q, (X - C (f q))) = ∏ q, (y - f q) := by
    intro f y; rw [eval_prod]
    exact Finset.prod_congr rfl fun q _ => by rw [eval_sub, eval_X, eval_C]
  have hzero : ∀ s, ∏ q, (n s - m q) = 0 := by
    intro s
    have he := congrArg (eval (n s)) hpoly
    rw [evalP m (n s), evalP n (n s)] at he
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (sub_self (n s))
  -- reduce mod `p` and locate a matching index
  have hexists : ∀ s, ∃ q, red (n s) = red (m q) := by
    intro s
    have := congrArg red (hzero s)
    rw [map_prod] at this
    simp only [map_sub, map_zero] at this
    obtain ⟨q, _, hq⟩ := Finset.prod_eq_zero_iff.mp this
    exact ⟨q, sub_eq_zero.mp hq⟩
  classical
  set σ0 : Fin k → Fin k := fun s => (hexists s).choose with hσ0_def
  have hσ0 : ∀ s, red (n s) = red (m (σ0 s)) := fun s => (hexists s).choose_spec
  -- upgrade the mod-`p` match to an exact equality
  have hnm : ∀ s, n s = m (σ0 s) := by
    intro s
    have hzs := hzero s
    rw [← Finset.mul_prod_erase univ (fun q => n s - m q) (Finset.mem_univ (σ0 s))] at hzs
    have hU : IsUnit (∏ q ∈ univ.erase (σ0 s), (n s - m q)) := by
      apply Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one
      intro q hq
      rw [Finset.mem_erase] at hq
      apply isUnit_of_red_ne_zero hp hk
      rw [map_sub, hσ0 s]
      intro hcontra
      exact hq.1 (hm_red (sub_eq_zero.mp hcontra)).symm
    exact sub_eq_zero.mp ((hU.mul_left_eq_zero).mp hzs)
  -- `σ0` is injective, hence a permutation
  have hσ0inj : Function.Injective σ0 := by
    intro s t hst
    exact hn_red (by rw [hσ0 s, hσ0 t, hst] : red (n s) = red (n t))
  refine ⟨Equiv.ofBijective σ0 (Finite.injective_iff_bijective.mp hσ0inj), funext fun s => ?_⟩
  simp only [Function.comp_apply, Equiv.ofBijective_apply]
  exact hnm s

/-! ### The fibre count of the reduction `ZMod (p^k) → ZMod (p^j)` -/

/-- **Each fibre of the reduction `ZMod (p^k) → ZMod (p^j)` has size `p^{k-j}`.**
The reduction is a surjective additive hom, so all fibres are equinumerous
(translation by a lift of the difference); there are `p^j` of them partitioning
`p^k` elements, giving `p^{k-j}` each.  This is the source's count of admissible
`g_j` (residues mod `p^k` reducing to a fixed value mod `p^j`). -/
lemma card_castHom_fiber {p : ℕ} (hp : p.Prime) {j k : ℕ} [NeZero (p ^ k)] [NeZero (p ^ j)]
    (hjk : j ≤ k) (c : ZMod (p ^ j)) :
    (Finset.univ.filter fun x : ZMod (p ^ k) =>
      ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j)) x = c).card = p ^ (k - j) := by
  set f := ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j)) with hf_def
  have hsurj : Function.Surjective f := by
    intro y0
    exact ⟨((y0.val : ℕ) : ZMod (p ^ k)), by rw [map_natCast]; exact ZMod.natCast_rightInverse y0⟩
  -- all fibres are equinumerous (translate by a lift of `b - a`)
  have equi : ∀ a b : ZMod (p ^ j),
      (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = b).card := by
    intro a b
    obtain ⟨d, hd⟩ := hsurj (b - a)
    apply Finset.card_bij (fun x _ => x + d)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, hx.2, hd]; ring⟩
    · intro x _ y _ hxy; exact add_right_cancel hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y - d, ?_, by ring⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_sub, hy.2, hd]; ring⟩
  -- the fibres partition `ZMod (p^k)`
  have hsum : ∑ a : ZMod (p ^ j), (univ.filter fun x => f x = a).card = p ^ k := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x)),
      Finset.card_univ, ZMod.card]
  -- rewriting each summand to the `c`-fibre: `p^j · |c-fibre| = p^k`
  have hconst : ∑ a : ZMod (p ^ j), (univ.filter fun x => f x = a).card
      = Fintype.card (ZMod (p ^ j)) * (univ.filter fun x => f x = c).card := by
    rw [Finset.sum_congr rfl (fun a _ => equi a c), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hsum, ZMod.card] at hconst
  have hpk : p ^ j * p ^ (k - j) = p ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]
  have hcancel : p ^ j * p ^ (k - j) = p ^ j * (univ.filter fun x => f x = c).card := by
    rw [hpk]; exact hconst
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) hcancel).symm

/-! ### The solution set and Linnik's Lemma -/

/-- **`A(p, h)`: the solution set of Linnik's congruence system.**  Tuples
`m : Fin k → ZMod (p^k)` with pairwise-distinct mod-`p` reductions satisfying the
graded system `∑_q (m q)^{j+1} ≡ h_j (mod p^{j+1})` for `j : Fin k` (i.e. the
`i`-th equation, `1 ≤ i ≤ k`, taken modulo `p^i`).  The graded congruence is
encoded as equality of the mod-`p^{j+1}` reductions (`ZMod.castHom`) of the power
sum and of the target `h j`. -/
def LinnikSol (p k : ℕ) [NeZero (p ^ k)] (h : Fin k → ZMod (p ^ k)) :
    Finset (Fin k → ZMod (p ^ k)) :=
  Finset.univ.filter fun m => DistinctModP m ∧ ∀ j : Fin k,
    ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (∑ q, (m q) ^ ((j : ℕ) + 1))
      = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j)

/-- Membership in the Linnik solution set. -/
theorem mem_LinnikSol {p k : ℕ} [NeZero (p ^ k)] {h m : Fin k → ZMod (p ^ k)} :
    m ∈ LinnikSol p k h ↔ DistinctModP m ∧ ∀ j : Fin k,
      ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (∑ q, (m q) ^ ((j : ℕ) + 1))
        = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j) := by
  unfold LinnikSol
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- **Linnik's Lemma (Vaughan PSU 24.4).**  For a prime `p > k` and any target
vector `h`, the Linnik congruence system has at most `k! · p^{k(k-1)/2}`
solutions.

The proof fibres `LinnikSol` over the *exact* power-sum vector
`g_j = ∑_q (m q)^{j+1} ∈ ZMod (p^k)`.  Each fibre injects into `Equiv.Perm (Fin k)`
(`perm_of_powerSum_eq_distinct`, the rigidity core), so has `≤ k!` elements; the
admissible `g` form a product of `castHom` fibres (`card_castHom_fiber`) of sizes
`p^{k-(j+1)}`, whose total is `p^{k(k-1)/2}`. -/
theorem linnik_lemma (p k : ℕ) [NeZero (p ^ k)] (hp : p.Prime) (hpk : k < p)
    (h : Fin k → ZMod (p ^ k)) :
    (LinnikSol p k h).card ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `k = 0`: a single (empty) tuple, bound `= 1`
    refine le_trans (Finset.card_le_univ _) ?_
    simp
  -- the power-sum vector map and the admissible-target product `Gh`
  set Φ : (Fin k → ZMod (p ^ k)) → (Fin k → ZMod (p ^ k)) :=
    fun m j => ∑ q, (m q) ^ ((j : ℕ) + 1) with hΦ
  set Gh : Finset (Fin k → ZMod (p ^ k)) :=
    Fintype.piFinset fun j : Fin k => Finset.univ.filter fun x : ZMod (p ^ k) =>
      ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) x
        = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j) with hGh
  -- every solution's power-sum vector is admissible
  have hmaps : ∀ m ∈ LinnikSol p k h, Φ m ∈ Gh := by
    intro m hm
    rw [mem_LinnikSol] at hm
    rw [hGh, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hm.2 j⟩
  -- each fibre has at most `k!` elements (the rigidity core)
  have hfibre : ∀ g : Fin k → ZMod (p ^ k),
      ((LinnikSol p k h).filter fun m => Φ m = g).card ≤ k.factorial := by
    intro g
    rcases Finset.eq_empty_or_nonempty ((LinnikSol p k h).filter fun m => Φ m = g) with
      he | ⟨m0, hm0⟩
    · rw [he]; simp
    · rw [Finset.mem_filter, mem_LinnikSol] at hm0
      obtain ⟨⟨hd0, _⟩, hΦ0⟩ := hm0
      calc ((LinnikSol p k h).filter fun m => Φ m = g).card
          ≤ (Finset.image (fun σ : Equiv.Perm (Fin k) => m0 ∘ σ) Finset.univ).card := by
            apply Finset.card_le_card
            intro m' hm'
            rw [Finset.mem_filter, mem_LinnikSol] at hm'
            obtain ⟨⟨hd', _⟩, hΦ'⟩ := hm'
            have hps : ∀ i ∈ Finset.Icc 1 k, ∑ q, (m0 q) ^ i = ∑ q, (m' q) ^ i := by
              intro i hi
              rw [Finset.mem_Icc] at hi
              have hlt : i - 1 < k := by omega
              have key : Φ m0 ⟨i - 1, hlt⟩ = Φ m' ⟨i - 1, hlt⟩ := by rw [hΦ0, hΦ']
              have hval : (i - 1) + 1 = i := by omega
              simpa only [hΦ, Fin.val_mk, hval] using key
            obtain ⟨σ, hσ⟩ := perm_of_powerSum_eq_distinct hp hpk hk hd0 hd' hps
            rw [Finset.mem_image]
            exact ⟨σ, Finset.mem_univ _, hσ.symm⟩
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
        _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- the admissible targets number exactly `p^{k(k-1)/2}`
  have hGhcard : Gh.card = p ^ (k * (k - 1) / 2) := by
    rw [hGh, Fintype.card_piFinset]
    have hcard_j : ∀ j : Fin k, (Finset.univ.filter fun x : ZMod (p ^ k) =>
        ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) x
          = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j)).card
        = p ^ (k - ((j : ℕ) + 1)) := by
      intro j
      haveI : NeZero (p ^ ((j : ℕ) + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      exact card_castHom_fiber hp j.2 _
    rw [Finset.prod_congr rfl (fun j _ => hcard_j j), Finset.prod_pow_eq_pow_sum]
    congr 1
    have e1 : ∑ j : Fin k, (k - ((j : ℕ) + 1)) = ∑ i ∈ Finset.range k, i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => k - (i + 1)) k,
        ← Finset.sum_range_reflect (fun i => k - (i + 1)) k]
      apply Finset.sum_congr rfl
      intro i hi; rw [Finset.mem_range] at hi; omega
    rw [e1]
    have h2 := Finset.sum_range_id_mul_two k
    omega
  -- assemble: fibre-sum ≤ (#admissible targets) · k!
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ g ∈ Gh, ((LinnikSol p k h).filter fun m => Φ m = g).card
      ≤ ∑ _g ∈ Gh, k.factorial := Finset.sum_le_sum fun g _ => hfibre g
    _ = Gh.card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ = k.factorial * p ^ (k * (k - 1) / 2) := by rw [hGhcard, Nat.mul_comm]

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/MeanValue.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — the Vinogradov Mean Value Theorem (Linnik–Karatsuba induction)

This file is the centerpiece of the VMVT campaign: the explicit form of the
Vinogradov Mean Value Theorem (Vaughan PSU Chapter 24, **Theorem 24.5**),
proved — over multiple sessions — by the elementary Linnik–Karatsuba p-adic
induction on `r`.

## The target statement (source Theorem 24.5)

> There is a positive number `C` such that when `k ≥ 2`, `r` is a positive
> integer and `x ≥ 1`,
> `J_k(x, kr) ≤ D(k,r) · x^{2rk − ½k(k+1) + η(k,r)}`,
> `D(k,r) = exp(C·r·k²·log k)`,  `η(k,r) = ½k²(1 − 1/k)^r`.

We port it in the **consumer's form** on the interval object `JkI` and — as the
task authorises ("`D` as any closed form that the induction produces … constants
utterly free, track honestly") — we take the algebraic closed form

* `η(k,r) = vmvtEta k r  = ½·k²·(1 − 1/k)^r`   (**the exponent is load-bearing;
  it matches the source EXACTLY**),
* `E(k,r) = vmvtExp k r  = 2rk − ½k(k+1) + η(k,r)`,
* `D(k,r) = vmvtConst k r = (C₀ k)^r` with `C₀ k = k⁶·k!·2^{k²}·3`.

`C₀ k` is the per-step constant the induction produces (see the D-recursion
below); it is `r`-independent, so `D(k,r) = (C₀ k)^r`, and `3 > e` absorbs the
`(1+tiny)^{E} ≤ e` slack of the large-`x` regime. The whole bound is packaged as
the predicate `VmvtBound k r x`.

## The proof skeleton (from the source — the recollection-guide)

Induction on `r`, `k` fixed.

* **Base `r = 1`.** The exponent is exactly `k` (verified: `vmvtExp_one`), and
  `J_k(x,k) ≤ k!·x^k` is the landed base case `JkI_le` (Lemma 24.3(a)).  Landed
  here as `vmvt_base`.
* **Step `r → r`, `r ≥ 2`.** Two regimes.
  - *Small `x`* (`x ≤ exp(C·max(k,r)·log k)`): the trivial estimate
    `J_k(x,kr) ≤ x^{2kr}` already gives the bound because
    `½k(k+1) − η(k,r) ≤ min(k², rk)` (source (3.1) discussion).
  - *Large `x`* (`x > exp(C·max(k,r)·log k)`): the p-adic argument.
    1. `y := x^{1/k}`; choose the least `z` with `#{p prime : y < p ≤ y+z} =
       ½k(k²−1)` (= Θ(k³); NB the source OCR "½k(k−1)" is missing a factor of
       `k` — the pigeonhole below needs the count to *exceed* the bad-prime
       bound `½k²(k−1)`).  By PNT `z ≤ y`, so every chosen `p ∈ (x^{1/k},
       2x^{1/k}]`.
    2. **Transversality split.** `J_k = ∑_h R(h)²` with `R = R₁ + R₂`, `R₁`/`R₂`
       counting the tuples whose first `k` coordinates are distinct / not
       distinct.  `J_k ≤ 2(S₁+S₂)`, `Sᵢ = ∑ Rᵢ²`.  The degenerate `S₂`-case
       collapses two variables and is dominated by a Hölder-on-counts step
       (the `Ncount_union_le` machinery); the transversal `S₁`-case is the main
       term.  A solution counted by `R₁` has `P(m) = ∏_{i<j≤k}(mᵢ−mⱼ)` with
       `0 < |P(m)| < x^{½k(k−1)} = y^{½k²(k−1)}`, so at most `½k²(k−1)` primes
       `p > y` divide it; since the range holds `½k(k²−1) > ½k²(k−1)` primes,
       **some** chosen `p ∤ P(m)` — the `m_q` are then distinct mod `p`.  Hence
       `R₁(h) ≤ ∑_{p} R₄(h,p)`.
    3. **The transversal count via Linnik.**  `I(p) := ∑_h R₄(h,p)² ≤
       p^{2rk−2k}·max_a I₁(p,a)`, and `I₁(p,a) ≤ card B(p,a)·J_k(⟨a/p,(x−a)/p⟩,
       (r−1)k)`.  `B(p,a)` is a p-adic residue count: by **`linnik_lemma`**
       (range→`ZMod p^k` bridge) `card B(p,a) ≤ x^k·k!·p^{k(k−1)/2}`.  The
       remaining `(r−1)k` variables live in an affine box → `Jk_image_affine`
       + the inductive hypothesis on `JkI` at scale `x/p`.
    4. **Assembly.**  Collecting exponents (see the arithmetic below) gives the
       recursion, which the closed forms satisfy on the nose.

## The recursion arithmetic (worked on paper, VALIDATED in Lean below)

Substituting `p = θ·x^{1/k}`, `θ ∈ (1,2]`, and the IH at scale `x/p`, the total
`x`-exponent produced by one step is

  `k` (the `x^k` Linnik `m`-freedom)
  `+ (2rk−2k)/k = 2r−2`  (the `p^{2rk−2k}` Hölder factor)
  `+ ½k(k−1)/k = ½(k−1)`  (the `p^{k(k−1)/2}` Linnik residue count)
  `+ (1−1/k)·E(k,r−1)`   (the `(x/p)^{E(k,r−1)}` inductive box),

whose sum is `3/2·k + 2r − 5/2 + (1−1/k)·E(k,r−1)`.  Using the **η-recursion**
`η(k,r) = (1−1/k)·η(k,r−1)` one checks this equals `E(k,r)` exactly:

  **`vmvtExp_succ`  :  E(k,r+1) = 3/2·k + 2(r+1) − 5/2 + (1−1/k)·E(k,r)`**.

The net residual **prime power** is
`B = (2rk−2k) + ½k(k−1) − E(k,r−1) = k² − η(k,r−1) ∈ [½k², k²]`,
so the leftover constant `θ^B ≤ 2^B ≤ 2^{k²}`.  Together with `k⁶·k!` (the
`k⁶ = (k²·binom)²`-grade combinatorial losses and the `card B` factorial) and
the `(1+tiny)^{E} ≤ e < 3` regime factor, the **D-recursion** is

  `D(k,r) ≤ C₀(k)·D(k,r−1)`,   `C₀(k) = k⁶·k!·2^{k²}·3`,

which the closed form `D(k,r) = (C₀ k)^r` satisfies with equality
(`vmvtConst_succ`).

## Status / resume map (updated per rung)

* **R1 — DONE (this session).**  Statement (`VmvtBound`), the closed forms
  (`vmvtEta`/`vmvtExp`/`vmvtConst`/`vmvtC0`), the validated recursion arithmetic
  (`vmvtEta_succ`, `vmvtExp_one`, `vmvtExp_succ`, `vmvtConst_succ`), and the base
  case `vmvt_base : VmvtBound k 1 x`.  All sorry-free, axioms clean.
* **R2 — NEXT.**  Two halves.
  - *Prime selection (PNT-dependent — the named obstruction).*  Need
    `½k(k²−1) = Θ(k³)` primes in `(y, 2y]`, `y = x^{1/k}`.  Bertrand
    (`Nat.exists_prime_lt_and_le_two_mul`) gives only **one** prime per dyadic
    block, not Θ(k³); the real requirement is a Chebyshev lower bound
    `π(2y) − π(y) ≥ ½k(k²−1)`, to be wired from the corpus
    (`Salt/Chen/MertensPNT`, `Salt/BrunLower` prime-in-interval counts) — valid
    once `y ≳ k³·log k`, i.e. in the large-`x` regime.  `p > k` is free from
    `p > y ≥ k`.
  - *Transversality covering (PNT-free — landable now).*  Given a prime set `P`
    with the pigeonhole property, `R₁(h) ≤ ∑_{p∈P} R₄(h,p)` is a pure union
    bound (mirror of `rcount_biUnion_le`).  Needs the counting objects
    `R₁`/`R₄` (distinct-mod-`p` on the first `k` of the `kr` coordinates) atop
    the `sig`/`rcount` frame of `Shifted.lean`.  The degenerate `S₂` collapse
    via `Ncount_union_le`; **CAUTION** the `S₂ ≥ S₁` sub-case needs a genuine
    *Hölder-on-counts* (self-improving `J ≤ 4k⁴·J^{1−1/(kr)}`) that is **not**
    in the toolkit — a second named gap.
* **R3.**  The transversal count: the range→`ZMod p^k` bridge feeding
  `linnik_lemma`, giving `card B(p,a) ≤ x^k·k!·p^{k(k−1)/2}`; the affine box via
  `Jk_image_affine` at scale `x/p`.
* **R4.**  The one-step recursion inequality `VmvtBound k (r−1) · → VmvtBound k r`
  (large-`x`), assembled on the validated exponent arithmetic; the small-`x`
  trivial branch.
* **R5.**  The unwound closed form: strong induction on `r` off `vmvt_base` +
  R4, delivering the full `∃ C, …` Theorem 24.5.
-/

namespace Salt.Vmvt

open Finset

/-! ## The closed forms (η, exponent, constant) -/

/-- `η(k,r) = ½·k²·(1 − 1/k)^r` — the source's exponent decay term. -/
noncomputable def vmvtEta (k r : ℕ) : ℝ := (1 / 2) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ r

/-- The load-bearing exponent `E(k,r) = 2rk − ½k(k+1) + η(k,r)` of Theorem 24.5.
This matches the source EXACTLY (the exponent is what makes VMVT nontrivial). -/
noncomputable def vmvtExp (k r : ℕ) : ℝ :=
  2 * (r : ℝ) * (k : ℝ) - (1 / 2) * (k : ℝ) * ((k : ℝ) + 1) + vmvtEta k r

/-- The per-step constant `C₀(k) = k^{24k²}` the induction produces (`r`-independent).

**Re-grade (2026-07-18 house authorization; VMVT-R5b, then VMVT-SUMMIT-2).**
Source-faithful free constant: Vaughan PSU Theorem 24.5's `D(k,r) = exp(C·r·k²·log k)`
has `C` FREE, so `C₀(k)` is unconstrained (only the exponent `E(k,r)` is
load-bearing).  The original value `k⁶·k!·2^{k²}·3` was exp-grade too small for the
medium-`x` regime — the trivial small-`x` bound could not reach the prime-pigeonhole
threshold (R4/R5b flags, `docs/blueprints/flags.md`).  The R5b re-grade `k^{8k²}`
still could not bridge to the effective prime supply; the SUMMIT-2 re-grade to
`k^{24k²} = exp(24k²·log k)` (SECOND authorized statement change, same source
free-constant justification, `C` still free) makes the two-arm bridge
`Xmed = k^{24·max(k,r)} ≥ Y'(k)^k` clear at `k ≥ 2` (both the `y₁ ≤ 2¹⁴` supply arm
and the `64(k³+1)²` pigeonhole arm; see `Summit2.lean`).  The old value survives as a
lower bound through `old_c0_le`, so every landed proof that consumed it re-closes
through the bridge. -/
noncomputable def vmvtC0 (k : ℕ) : ℝ := (k : ℝ) ^ (24 * k ^ 2)

/-- The constant `D(k,r) = (C₀ k)^r`.  A closed form the induction produces;
`D` is unconstrained by the source (only `E` is load-bearing). -/
noncomputable def vmvtConst (k r : ℕ) : ℝ := (vmvtC0 k) ^ r

/-- **The mean-value bound predicate.**  `VmvtBound k r x` is the conclusion of
Theorem 24.5 in the consumer's interval form:
`J_k(x, kr) ≤ D(k,r)·x^{E(k,r)}` (with `^` the real power `Real.rpow`). -/
def VmvtBound (k r x : ℕ) : Prop :=
  (JkI k (k * r) x : ℝ) ≤ vmvtConst k r * (x : ℝ) ^ (vmvtExp k r)

/-! ## The recursion arithmetic (paper derivation, validated by the kernel) -/

/-- **η-recursion.**  `η(k,r+1) = (1 − 1/k)·η(k,r)`.  Holds for every `k` (it is
just `pow_succ` on `(1−1/k)^r`). -/
theorem vmvtEta_succ (k r : ℕ) : vmvtEta k (r + 1) = (1 - 1 / (k : ℝ)) * vmvtEta k r := by
  unfold vmvtEta
  rw [pow_succ]
  ring

/-- **Base exponent check.**  `E(k,1) = k` (needs `k ≠ 0` to cancel `1/k`).  This
is the numerical heart of the base case: the `r = 1` exponent collapses to `k`,
matching Lemma 24.3(a)'s `J_k(x,k) ≤ k!·x^k`. -/
theorem vmvtExp_one (k : ℕ) (hk : (k : ℝ) ≠ 0) : vmvtExp k 1 = (k : ℝ) := by
  unfold vmvtExp vmvtEta
  rw [pow_one]
  field_simp
  ring

/-- **The exponent recursion (load-bearing).**  `E(k,r+1) = 3/2·k + 2(r+1) − 5/2
+ (1 − 1/k)·E(k,r)`.  Every term on the right is exactly the `x`-exponent that
one Linnik–Karatsuba step contributes (file header).  Proving it in the kernel
rigorously validates the hand arithmetic of the assembly. -/
theorem vmvtExp_succ (k r : ℕ) (hk : (k : ℝ) ≠ 0) :
    vmvtExp k (r + 1) =
      3 / 2 * (k : ℝ) + 2 * ((r : ℝ) + 1) - 5 / 2 + (1 - 1 / (k : ℝ)) * vmvtExp k r := by
  unfold vmvtExp
  rw [vmvtEta_succ]
  push_cast
  -- treat the opaque power `(1 − 1/k)^r` inside `vmvtEta` as an atom
  unfold vmvtEta
  field_simp
  ring

/-- **The D-recursion.**  `D(k,r+1) = C₀(k)·D(k,r)` — exact, since
`D(k,r) = (C₀ k)^r`.  The induction only needs `D(k,r+1) ≥ C₀(k)·D(k,r)`; the
closed form gives equality. -/
theorem vmvtConst_succ (k r : ℕ) : vmvtConst k (r + 1) = vmvtC0 k * vmvtConst k r := by
  unfold vmvtConst
  rw [pow_succ]
  ring

/-- **The re-grade bridge (VMVT-R5b / SUMMIT-2).**  The former per-step constant
`k⁶·k!·2^{k²}·3` sits below the re-graded `vmvtC0 k = k^{24k²}` for `k ≥ 2`.  Proof:
`k! ≤ k^k`, `2^{k²} ≤ k^{k²}`, `3 ≤ k²`, so the product is `≤ k^{6+k+k²+2} ≤ k^{24k²}`
(exponents: `k²+k+8 ≤ 24k²` for `k ≥ 2`).  Every landed proof that consumed the old
value re-closes THROUGH this bridge (its type `… ≤ vmvtC0 k` is re-grade-stable). -/
theorem old_c0_le {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3 ≤ vmvtC0 k := by
  have hnat : k ^ 6 * k.factorial * 2 ^ (k ^ 2) * 3 ≤ k ^ (24 * k ^ 2) := by
    have hf : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    have h2 : 2 ^ (k ^ 2) ≤ k ^ (k ^ 2) := Nat.pow_le_pow_left hk (k ^ 2)
    have h3 : 3 ≤ k ^ 2 := by nlinarith [hk]
    have step : k ^ 6 * k.factorial * 2 ^ (k ^ 2) * 3 ≤ k ^ 6 * k ^ k * k ^ (k ^ 2) * k ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hf) h2) h3
    calc k ^ 6 * k.factorial * 2 ^ (k ^ 2) * 3
        ≤ k ^ 6 * k ^ k * k ^ (k ^ 2) * k ^ 2 := step
      _ = k ^ (6 + k + k ^ 2 + 2) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ k ^ (24 * k ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith [hk])
  calc (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3
      = ((k ^ 6 * k.factorial * 2 ^ (k ^ 2) * 3 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((k ^ (24 * k ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = vmvtC0 k := by rw [vmvtC0]; push_cast; ring

/-! ## The base case `r = 1` (Lemma 24.3(a)) -/

/-- `k! ≤ D(k,1) = C₀(k) = k⁶·k!·2^{k²}·3`.  The factorial sits under the whole
per-step constant — trivially, since the cofactor `k⁶·2^{k²}·3 ≥ 1`. -/
theorem factorial_le_vmvtConst_one {k : ℕ} (hk : 2 ≤ k) :
    (k.factorial : ℝ) ≤ vmvtConst k 1 := by
  unfold vmvtConst
  rw [pow_one]
  have hbridge := old_c0_le hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hp6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
  have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := one_le_pow₀ (by norm_num)
  have hfac0 : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
  have hcof : (k.factorial : ℝ)
      ≤ (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3 := by
    nlinarith [hp6, hp2, hfac0, mul_nonneg hfac0 (le_trans zero_le_one hp2),
      mul_nonneg (mul_nonneg hfac0 (le_trans zero_le_one hp6)) (le_trans zero_le_one hp2)]
  linarith [hcof, hbridge]

/-- **Theorem 24.5, base case `r = 1`.**  `VmvtBound k 1 x`, i.e.
`J_k(x, k) ≤ D(k,1)·x^{E(k,1)}`.  Since `E(k,1) = k` (`vmvtExp_one`) this is the
landed `J_k(x,k) ≤ k!·x^k` (`JkI_le`, Lemma 24.3(a)) with `k! ≤ D(k,1)`. -/
theorem vmvt_base {k x : ℕ} (hk : 2 ≤ k) (_hx : 1 ≤ x) : VmvtBound k 1 x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold VmvtBound
  rw [mul_one, vmvtExp_one k hk0, Real.rpow_natCast]
  -- ℕ base bound, cast to ℝ
  have hcast : (JkI k k x : ℝ) ≤ (k.factorial : ℝ) * (x : ℝ) ^ k := by
    exact_mod_cast JkI_le (k := k) (b := k) x (le_refl k)
  refine hcast.trans ?_
  have hxk : (0 : ℝ) ≤ (x : ℝ) ^ k := by positivity
  exact mul_le_mul_of_nonneg_right (factorial_le_vmvtConst_one hk) hxk

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Holder.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The self-improving fractional Hölder engine — the `S₂`-regime closure (VMVT R2-3)

This file supplies the toolkit around the **self-improving fractional Hölder**
step of Vaughan PSU Ch. 24 (Theorem 24.5, the `S₂ ≥ S₁` degenerate sub-case):
the mechanism by which a *strictly sublinear* bound on the degenerate count
`S₂` forces `J_k` down to an `x`-free constant.

## The source's `S₂` step (analytic) and what it needs

On the signature frame of `Shifted.lean`, `S₂ = Ncount(D₂)` where `D₂` is the
degenerate box; `degenBox_Ncount_le` (landed, `Transversal.lean`) collapses it to
the pair-boxes `D_{a=b}` (`pairEqBox`).  The source bounds each collapsed count by
the doubled-variable moment and applies **Hölder's inequality** to
`∫ |f(2α)|² |f(α)|^{2kr−4} dα`, giving the strictly-sublinear
`S₂ ≤ k⁴ · J_k(x,kr)^{1 − 1/(kr)}`
(the campaign's own resume map, `MeanValue.lean`, records the target exponent as
`1 − 1/(kr)`; the source OCR "`1 − 2/kr`" is a looser variant — **both**
self-improve, see below).

## Why the gain is analytic, not combinatorial (the flagged obstruction)

The gain lives in the **α-domain** (the exponential sum `f`), Fourier-dual to the
**h-domain** (signatures `h`) that the `rcount` frame inhabits.  The `Ncount`/`sig`
machinery was *deliberately* built Fourier-free (`Shifted.lean` docstring), so it
cannot mirror the α-domain Hölder — moving between the domains is exactly Parseval,
which the frame avoids.  Concretely, every purely-combinatorial route provably
fails to beat linear:

* **pointwise `r_D ≤ r_A`** (`D ⊆ A^{kr}`) feeds any Hölder split back into
  `Σ r_D²` on the right → self-referential, recovering only the linear `S₂ ≤ J`;
* **geometric interpolation** of the two crude true bounds (`S₂ ≤ J` and
  `S₂ ≤ |D|²`) gives `J^{1−1/kr} · x^{+}` with a **positive** `x`-power, which
  makes the self-improvement produce the `x`-dependent `x^{2kr−2}` (wrong side of
  `E(k,r)`, see `crude_exp_ge_vmvtExp`);
* **Cauchy–Schwarz on the collapsed-variable sum** (`Σ_{u,v} N_B(2σv−2σu)` with
  `N_B(ℓ) ≤ N_B(0)`) is linear-in-`J_k(x,kr−2)`, hence circular.

So the fractional bound is a genuine **analytic input**: `R4` must carry it as a
named hypothesis (this file's `PairEqFracBound`), or the whole `Vmvt` frame must be
extended with torus integration + Parseval.  What this file *does* mechanize, in
full and sorry-free:

1. **The self-improvement engine** `rpow_self_improve`: `J ≤ 4K·J^{1−θ}` ⟹
   `J ≤ (4K)^{1/θ}`, an `x`-free constant (pure `Real.rpow` arithmetic).
2. **The packaged consumer closure** `pairEqDominant_JkI_le_const`: given the
   per-pair fractional bound (`PairEqFracBound`, `θ` abstract so it covers both
   `1/kr` and `2/kr`) and the `S₂`-dominant hypothesis `J ≤ 4·S₂`, `J_k(x,kr)`
   is bounded by an `x`-free constant — exactly the R4 plug-in.
3. **The true weaker forms** `pairEq_Ncount_le_JkI` (linear) and
   `Ncount_le_card_sq` / `pairEq_Ncount_le_geomMean` (crude / CS ½-power).
4. **The sharp negative verification** `crude_exp_ge_vmvtExp`: the crude/CS route's
   effective `x`-exponent `2kr−2` satisfies `2kr−2 ≥ E(k,r)` for all `k ≥ 2`, so
   it is on the wrong side of the target — the CS fallback **does not** close R4 at
   any parameter shift; the full sublinear-in-`J` fractional form is required.
-/

namespace Salt.Vmvt

open Finset

/-! ## Part A — the self-improvement engine (pure `ℝ`) -/

/-- **The self-improvement engine.**  If a nonnegative `J` satisfies the
strictly-sublinear self-bound `J ≤ 4K · J^{1−θ}` with `0 < θ ≤ 1` and `4K ≥ 1`,
then `J` is bounded by the **`x`-free constant** `(4K)^{1/θ}`.  This is the exact
mechanism of Vaughan's `S₂ ≥ S₁` case: `J ≤ 4S₂ ≤ 4K·J^{1−θ}` forces
`J^θ ≤ 4K`, i.e. `J ≤ (4K)^{1/θ}`. -/
theorem rpow_self_improve {J K θ : ℝ} (hJ : 0 ≤ J) (hK1 : (1 : ℝ) ≤ 4 * K)
    (hθ0 : 0 < θ) (hstep : J ≤ 4 * K * J ^ (1 - θ)) :
    J ≤ (4 * K) ^ (1 / θ) := by
  have h4K : (0 : ℝ) ≤ 4 * K := le_trans zero_le_one hK1
  rcases eq_or_lt_of_le hJ with hJ0 | hJpos
  · -- `J = 0`: the constant is nonnegative.
    rw [← hJ0]; exact Real.rpow_nonneg h4K _
  · -- `J > 0`: divide out `J^{1−θ}` to isolate `J^θ ≤ 4K`, then raise to `1/θ`.
    have hpow_pos : (0 : ℝ) < J ^ (1 - θ) := Real.rpow_pos_of_pos hJpos _
    have hsplit : J = J ^ θ * J ^ (1 - θ) := by
      rw [← Real.rpow_add hJpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    have hcancel : J ^ θ ≤ 4 * K := by
      have hs := hstep
      nth_rewrite 1 [hsplit] at hs
      exact le_of_mul_le_mul_right hs hpow_pos
    have hmono : (J ^ θ) ^ (1 / θ) ≤ (4 * K) ^ (1 / θ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hJ _) hcancel (by positivity)
    rwa [← Real.rpow_mul hJ, mul_one_div, div_self (ne_of_gt hθ0), Real.rpow_one] at hmono

/-! ## Part B — true combinatorial bounds on the pair-collapse count -/

/-- The shifted count is at most the product of the box cardinalities: the
solution set is a subset of `B ×ˢ C`. -/
theorem Ncount_le_card_sq (k b : ℕ) (ℓ : ℕ → ℤ) (B C : Finset (Fin b → ℤ)) :
    Ncount k b ℓ B C ≤ B.card * C.card := by
  unfold Ncount solSetN
  calc ((B ×ˢ C).filter fun mn => PowerSumShiftEq k b ℓ mn.1 mn.2).card
      ≤ (B ×ˢ C).card := Finset.card_filter_le _ _
    _ = B.card * C.card := Finset.card_product _ _

/-- The pair-collapse box is a sub-box of the full solution box. -/
theorem pairEqBox_subset_solBox {k b : ℕ} (x : ℕ) (e : Fin k → Fin b)
    (ab : Fin k × Fin k) : pairEqBox x e ab ⊆ solBox b x :=
  Finset.filter_subset _ _

/-- **The linear true form.**  `Ncount(D_{a=b}) ≤ J_k(x, kr)`: the pair-collapse
count is dominated by the full mean value, since `D_{a=b} ⊆ (0,x]^{kr}` (monotone
`Ncount`).  True and reusable — but *linear* in `J_k`, hence (per the flag)
circular for closing R4 on its own. -/
theorem pairEq_Ncount_le_JkI {k b : ℕ} (x : ℕ) (e : Fin k → Fin b)
    (ab : Fin k × Fin k) :
    Ncount k b 0 (pairEqBox x e ab) (pairEqBox x e ab) ≤ JkI k b x := by
  have hsub : pairEqBox x e ab ⊆ solBox b x := pairEqBox_subset_solBox x e ab
  calc Ncount k b 0 (pairEqBox x e ab) (pairEqBox x e ab)
      ≤ Ncount k b 0 (solBox b x) (solBox b x) := Ncount_mono k b 0 hsub hsub
    _ = Jk k b (Finset.Ioc (0 : ℤ) (x : ℤ)) := by
        rw [solBox]; exact Ncount_zero_eq_Jk k b _
    _ = JkI k b x := rfl

/-! ## Part C — the crude / Cauchy–Schwarz ½-power form and the `η′` negative check

The two crude true bounds `N ≤ J_k` (linear) and `N ≤ |D|²` combine to the
Cauchy–Schwarz ½-power form `N² ≤ J_k · |D|²`, i.e. `N ≤ (J_k)^{1/2}·|D|`.  This
*is* sublinear in `J_k` — but the `|D| ~ x^{kr−1}` factor makes its effective
`x`-exponent `2(kr−1) = 2kr−2` under the self-improvement, and
`crude_exp_ge_vmvtExp` shows `2kr−2 ≥ E(k,r)` for every `k ≥ 2`.  So the CS
fallback lands on the **wrong side** of the target exponent: it does *not* close
R4 at any parameter shift, and the honest analytic `1 − 1/(kr)` form is required. -/

/-- **The Cauchy–Schwarz ½-power form.**  `N² ≤ J_k(x,kr)·|D_{a=b}|²`, i.e.
`N ≤ (J_k)^{1/2}·|D|` — the `p = q = 2` Hölder case, from the two crude true
bounds `N ≤ J_k` and `N ≤ |D|²`.  Sublinear in `J_k`, but with an `x`-power that
(`crude_exp_ge_vmvtExp`) fails to beat the target. -/
theorem pairEq_Ncount_sq_le {k b : ℕ} (x : ℕ) (e : Fin k → Fin b) (ab : Fin k × Fin k) :
    (Ncount k b 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) ^ 2
      ≤ (JkI k b x : ℝ) * ((pairEqBox x e ab).card : ℝ) ^ 2 := by
  set N := Ncount k b 0 (pairEqBox x e ab) (pairEqBox x e ab) with hN
  set c := (pairEqBox x e ab).card with hc
  have hlin : (N : ℝ) ≤ (JkI k b x : ℝ) := by exact_mod_cast pairEq_Ncount_le_JkI x e ab
  have hcrude : (N : ℝ) ≤ (c : ℝ) ^ 2 := by
    have h := Ncount_le_card_sq k b 0 (pairEqBox x e ab) (pairEqBox x e ab)
    calc (N : ℝ) ≤ ((c * c : ℕ) : ℝ) := by exact_mod_cast h
      _ = (c : ℝ) ^ 2 := by push_cast; ring
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (JkI k b x : ℝ) := Nat.cast_nonneg _
  calc (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := by ring
    _ ≤ (JkI k b x : ℝ) * (c : ℝ) ^ 2 := mul_le_mul hlin hcrude hN0 hJ0

/-- `η(k,r) ≤ ½·k·(k−1)` for `r ≥ 1`: the exponent-decay term is largest at
`r = 1`, where `½k²(1−1/k) = ½k(k−1)`. -/
theorem vmvtEta_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    vmvtEta k r ≤ (1 / 2) * (k : ℝ) * ((k : ℝ) - 1) := by
  unfold vmvtEta
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hinv0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hbase0 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]; exact hk1
  have hbase1 : (1 - 1 / (k : ℝ)) ≤ 1 := by linarith
  have hpow : (1 - 1 / (k : ℝ)) ^ r ≤ (1 - 1 / (k : ℝ)) ^ 1 :=
    pow_le_pow_of_le_one hbase0 hbase1 hr
  rw [pow_one] at hpow
  have hk2 : (0 : ℝ) ≤ (1 / 2) * (k : ℝ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hk2
  refine hmul.trans_eq ?_
  field_simp

/-- **The `η′` negative verification.**  The crude / CS ½-power route's effective
`x`-exponent `2kr − 2` satisfies `E(k,r) ≤ 2kr − 2` for all `k ≥ 2`, `r ≥ 1`.
Since a bound `≤ x^{2kr−2}` therefore never beats the target `≤ D·x^{E(k,r)}`
(indeed `2kr−2 − E = ½k(k+1) − η − 2 ≥ k − 2 ≥ 0`), the CS fallback closes R4 at
*no* parameter shift — the strictly-sublinear-in-`J` fractional form is required. -/
theorem crude_exp_ge_vmvtExp {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    vmvtExp k r ≤ 2 * ((k : ℝ) * (r : ℝ)) - 2 := by
  unfold vmvtExp
  have hη : vmvtEta k r ≤ (1 / 2) * (k : ℝ) * ((k : ℝ) - 1) := vmvtEta_le (by omega) hr
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [hη, hk2]

/-! ## Part D — the packaged consumer closure (the R4 plug-in)

The fractional bound is carried as the named hypothesis `PairEqFracBound` (`θ`
abstract, so a downstream proof of either the honest `θ = 1/(kr)` or the source's
`θ = 2/(kr)` slots in unchanged).  Given it and the `S₂`-dominant hypothesis
`J ≤ 4·S₂`, `pairEqDominant_JkI_le_const` delivers the `x`-free constant bound on
`J_k(x,kr)` — the entire content of Vaughan's `S₂ ≥ S₁` case, mechanized. -/

/-- **The per-pair fractional Hölder bound**, as a named hypothesis for R4.
`(Ncount(D_{a=b}) : ℝ) ≤ Cc · J_k(x,kr)^{1−θ}` for every off-diagonal pair.
`θ` is abstract (covers the honest `1/(kr)` and the source-OCR `2/(kr)`); `Cc` is
the `x`-free constant (`k⁴`-grade in the source). -/
def PairEqFracBound (k r x : ℕ) (e : Fin k → Fin (k * r)) (θ Cc : ℝ) : Prop :=
  ∀ ab ∈ offPairs k,
    (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
      ≤ Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ)

/-- **Aggregation.**  The per-pair fractional bound lifts through the landed
`degenBox_Ncount_le` to `S₂ = Ncount(D₂) ≤ (#offPairs)²·Cc·J_k^{1−θ}` — the
`x`-free constant `K = (#offPairs)²·Cc` times the sublinear power. -/
theorem degen_Ncount_le_frac {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    {θ Cc : ℝ} (H : PairEqFracBound k r x e θ Cc) :
    (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ)
      ≤ ((offPairs k).card : ℝ) ^ 2 * Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ) := by
  have hJpow0 : (0 : ℝ) ≤ (JkI k (k * r) x : ℝ) ^ (1 - θ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- sum over the pairs
  have hsum : ∑ ab ∈ offPairs k,
      (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
      ≤ ((offPairs k).card : ℝ) * (Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ)) := by
    calc ∑ ab ∈ offPairs k,
          (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
        ≤ ∑ _ab ∈ offPairs k, Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ) := Finset.sum_le_sum H
      _ = ((offPairs k).card : ℝ) * (Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- degenBox_Ncount_le, cast to ℝ
  have hdcast : (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ)
      ≤ ((offPairs k).card : ℝ)
          * ∑ ab ∈ offPairs k,
              (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := by
    calc (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ)
        ≤ (((offPairs k).card * ∑ ab ∈ offPairs k,
              Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℕ) : ℝ) := by
          exact_mod_cast degenBox_Ncount_le x e
      _ = ((offPairs k).card : ℝ)
            * ∑ ab ∈ offPairs k,
                (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := by
          push_cast; ring
  calc (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ)
      ≤ ((offPairs k).card : ℝ) * ∑ ab ∈ offPairs k,
          (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := hdcast
    _ ≤ ((offPairs k).card : ℝ)
          * (((offPairs k).card : ℝ) * (Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = ((offPairs k).card : ℝ) ^ 2 * Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ) := by ring

/-- **The packaged R4 closure.**  Given the per-pair fractional bound
`PairEqFracBound` and the `S₂`-dominant hypothesis `J ≤ 4·Ncount(D₂)`, the mean
value `J_k(x,kr)` is bounded by the **`x`-free constant** `(4·(#offPairs)²·Cc)^{1/θ}`.
This is the `S₂ ≥ S₁` case of Theorem 24.5, complete — the only missing ingredient
is the analytic fractional bound itself (see the file header). -/
theorem pairEqDominant_JkI_le_const {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    {θ Cc : ℝ} (hk : 2 ≤ k) (hθ0 : 0 < θ) (hCc : 1 ≤ Cc)
    (H : PairEqFracBound k r x e θ Cc)
    (hdom : (JkI k (k * r) x : ℝ)
              ≤ 4 * (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ)) :
    (JkI k (k * r) x : ℝ) ≤ (4 * (((offPairs k).card : ℝ) ^ 2 * Cc)) ^ (1 / θ) := by
  -- `#offPairs ≥ 1` from `2·#offPairs = k(k−1) ≥ 2`.
  have hoff1 : 1 ≤ (offPairs k).card := by
    have h2 : 2 * (offPairs k).card = k * (k - 1) := two_mul_offPairs_card k
    have hkk : 2 ≤ k * (k - 1) := by
      calc 2 = 2 * 1 := rfl
        _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
    omega
  have hoff1R : (1 : ℝ) ≤ ((offPairs k).card : ℝ) := by exact_mod_cast hoff1
  have hCc0 : (0 : ℝ) ≤ Cc := le_trans zero_le_one hCc
  have hoffsq : (1 : ℝ) ≤ ((offPairs k).card : ℝ) ^ 2 := by
    nlinarith [hoff1R, sq_nonneg (((offPairs k).card : ℝ) - 1)]
  set K : ℝ := ((offPairs k).card : ℝ) ^ 2 * Cc with hKdef
  have hK1 : (1 : ℝ) ≤ 4 * K := by
    rw [hKdef]; nlinarith [hoffsq, hCc, hCc0, mul_nonneg (sub_nonneg.mpr hoffsq) hCc0]
  have hstep : (JkI k (k * r) x : ℝ) ≤ 4 * K * (JkI k (k * r) x : ℝ) ^ (1 - θ) := by
    calc (JkI k (k * r) x : ℝ)
        ≤ 4 * (Ncount k (k * r) 0 (degenBox x e) (degenBox x e) : ℝ) := hdom
      _ ≤ 4 * (K * (JkI k (k * r) x : ℝ) ^ (1 - θ)) := by
          have hfrac := degen_Ncount_le_frac x e H
          have hKrw : K * (JkI k (k * r) x : ℝ) ^ (1 - θ)
              = ((offPairs k).card : ℝ) ^ 2 * Cc * (JkI k (k * r) x : ℝ) ^ (1 - θ) := by
            rw [hKdef]
          rw [hKrw]; linarith [hfrac]
      _ = 4 * K * (JkI k (k * r) x : ℝ) ^ (1 - θ) := by ring
  exact rpow_self_improve (Nat.cast_nonneg _) hK1 hθ0 hstep

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Fourier.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The minimal torus module — the α-domain counting identity and the Hölder step (VMVT R2-3)

This file supplies the single **analytic** ingredient that the combinatorial `rcount`
frame provably cannot: it moves between the `h`-domain (signatures) and the `α`-domain
(exponential sums) via genuine torus integration.  This is exactly the Parseval step
that `Shifted.lean` was deliberately built to avoid (see `Holder.lean`'s header and the
`flags.md` VMVT tail: "the whole `Vmvt` frame must be extended with torus integration +
Parseval").

## The generating function and the counting identity (the keystone)

For `A : Finset ℤ` and a torus point `α : Deg k → ℝ`, the generating function is
`F(α) = ∑_{n ∈ A} ∏_j e(α_j · n^j)` (`genFun`), with `e(x) = eR x = exp(2πi x)` reused
from `Salt.ExpSum`.  Expanding `|F|^{2b} = F^b · conj(F)^b` into a double sum over
`2b`-tuples and integrating over the torus `[0,1]^k` collapses each coordinate by the
**1-D orthogonality** `∫₀¹ e(t·h) dt = [h = 0]`, giving the mean value:

  `∫_{[0,1]^k} |F(α)|^{2b} dα = J_k(A, b)`   (`integral_norm_pow_eq_Jk`).

More generally, for any finite set `D` of `b`-tuples,
`∫ ‖F_D(α)‖² dα = N(D, D, 0) = Ncount k b 0 D D`  (`integral_setGen_normSq`), where
`F_D(α) = ∑_{m ∈ D} ∏_j e(α_j · s_j(m))` sums the signature characters.  This is the
general **α-domain ⇆ h-domain bridge**; the two named consumers are its diagonal
(`A^b`, giving `J_k`) and the pair-collapse box (`pairEqBox`, feeding the Hölder step).

## Representation

The torus is `[0,1]^k` realised as `Measure.pi (fun _ : Deg k => unitMeasure)` with
`unitMeasure = volume.restrict (0,1]` a probability measure.  The k-fold product of the
1-D orthogonalities is `MeasureTheory.integral_fintype_prod_eq_prod` (Fubini for a finite
product of single-coordinate factors); the finite sum ⇆ integral swap is
`integral_finsetSum` (**not** the deprecated `integral_finset_sum`).
-/

namespace Salt.Vmvt

open Finset MeasureTheory
open scoped ComplexConjugate
open Salt.ExpSum

/-! ## Part A — the torus measure and the additive character -/

/-- The unit-interval probability measure on `ℝ`: Lebesgue restricted to `(0, 1]`. -/
noncomputable def unitMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitMeasure := by
  constructor
  rw [unitMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- The `k`-fold torus (product) measure on `[0,1]^k`, indexed by degrees `Deg k`. -/
noncomputable def torusMeasure (k : ℕ) : Measure (Deg k → ℝ) :=
  Measure.pi (fun _ : Deg k => unitMeasure)

instance (k : ℕ) : IsProbabilityMeasure (torusMeasure k) := by
  rw [torusMeasure]; infer_instance

/-- `eR` is continuous (registered for `fun_prop`/`continuity`). -/
@[continuity, fun_prop]
theorem continuous_eR : Continuous eR := by
  unfold Salt.ExpSum.eR; fun_prop

/-- `e(0) = 1`. -/
theorem eR_zero : eR (0 : ℝ) = 1 := by
  unfold Salt.ExpSum.eR; simp

/-- The character turns finite sums into products: `e(∑ f) = ∏ e(f)`. -/
theorem eR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eR_add, ih]

/-! ## Part B — the 1-D orthogonality -/

/-- **The 1-D orthogonality of the character.**  `∫₀¹ e(t·h) dt = [h = 0]` for `h : ℤ`:
the exponential integrates to `(e(h) − 1)/(2πih) = 0` when `h ≠ 0` (as `e(h) = 1` for
integer `h`), and to `1` when `h = 0`.  This is the atom the k-fold torus integral
factors into. -/
theorem integral_eR_unit (h : ℤ) :
    ∫ t, eR (t * (h : ℝ)) ∂unitMeasure = if h = 0 then 1 else 0 := by
  have hbridge : ∫ t, eR (t * (h : ℝ)) ∂unitMeasure
      = ∫ t in (0 : ℝ)..1, eR (t * (h : ℝ)) := by
    rw [unitMeasure]; exact (intervalIntegral.integral_of_le (by norm_num)).symm
  rw [hbridge]
  by_cases hh : h = 0
  · subst hh
    simp only [Int.cast_zero, mul_zero, eR_zero, if_true]
    simp
  · rw [if_neg hh]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) with hc
    have hcne : c ≠ 0 := by
      rw [hc]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      simp only [mul_ne_zero_iff]
      exact ⟨⟨⟨by norm_num, hpi⟩, hI⟩, hhc⟩
    have hrw : (fun t : ℝ => eR (t * (h : ℝ)))
        = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; rw [Salt.ExpSum.eR, hc]; push_cast; ring_nf
    rw [hrw, integral_exp_mul_complex hcne]
    have hexp : Complex.exp (c * (1 : ℝ)) = 1 := by
      rw [hc]
      have : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (h : ℂ) * ((1 : ℝ) : ℂ)
          = (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [this]; exact_mod_cast Complex.exp_int_mul_two_pi_mul_I h
    rw [hexp]
    simp

/-! ## Part C — the per-signature-difference term and its torus integral -/

/-- The single term `g_Δ(α) = ∏_j e(α_j · Δ_j)` attached to a signature difference `Δ`.
Its torus integral is the k-fold product of 1-D orthogonalities. -/
noncomputable def gterm (k : ℕ) (Δ : Deg k → ℤ) (α : Deg k → ℝ) : ℂ :=
  ∏ j : Deg k, eR (α j * (Δ j : ℝ))

/-- `‖g_Δ(α)‖ = 1` pointwise (product of unit-modulus characters). -/
theorem norm_gterm (k : ℕ) (Δ : Deg k → ℤ) (α : Deg k → ℝ) :
    ‖gterm k Δ α‖ = 1 := by
  rw [gterm, norm_prod]
  simp [norm_eR]

/-- `g_Δ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_gterm (k : ℕ) (Δ : Deg k → ℤ) : Continuous (gterm k Δ) := by
  unfold gterm; fun_prop

/-- `g_Δ` is torus-integrable (bounded by `1` on a probability measure). -/
theorem integrable_gterm (k : ℕ) (Δ : Deg k → ℤ) :
    Integrable (gterm k Δ) (torusMeasure k) :=
  ⟨(continuous_gterm k Δ).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1)
      (Filter.Eventually.of_forall (fun α => le_of_eq (norm_gterm k Δ α)))⟩

/-- **The k-fold orthogonality.**  `∫_{[0,1]^k} g_Δ(α) dα = ∏_j [Δ_j = 0]`, by Fubini
over the product measure and the 1-D orthogonality on each coordinate. -/
theorem integral_gterm (k : ℕ) (Δ : Deg k → ℤ) :
    ∫ α, gterm k Δ α ∂(torusMeasure k)
      = ∏ j : Deg k, (if Δ j = 0 then (1 : ℂ) else 0) := by
  simp only [gterm, torusMeasure]
  calc
    (∫ α, ∏ j : Deg k, eR (α j * (Δ j : ℝ))
        ∂Measure.pi (fun _ : Deg k => unitMeasure)) =
        ∏ j : Deg k, ∫ a, eR (a * (Δ j : ℝ)) ∂unitMeasure :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Deg k => unitMeasure)
        (fun (j : Deg k) (a : ℝ) => eR (a * (Δ j : ℝ)))
    _ = _ := Finset.prod_congr rfl (fun j _ => integral_eR_unit (Δ j))

/-- A product of `[· = 0]` indicators is the indicator of the conjunction. -/
theorem prod_ite_eq_forall (k : ℕ) (Δ : Deg k → ℤ) :
    ∏ j : Deg k, (if Δ j = 0 then (1 : ℂ) else 0) = if (∀ j, Δ j = 0) then 1 else 0 := by
  by_cases h : ∀ j, Δ j = 0
  · rw [if_pos h]; exact Finset.prod_eq_one (fun j _ => if_pos (h j))
  · rw [if_neg h]; obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-! ## Part D — the set generating function and the counting identity -/

/-- The **set generating function** `F_D(α) = ∑_{m ∈ D} ∏_j e(α_j · s_j(m))` attaching a
signature character to each tuple `m ∈ D`. -/
noncomputable def setGen (k b : ℕ) (D : Finset (Fin b → ℤ)) (α : Deg k → ℝ) : ℂ :=
  ∑ m ∈ D, ∏ j : Deg k, eR (α j * (sig k b m j : ℝ))

/-- The **generating function** `F(α) = ∑_{n ∈ A} ∏_j e(α_j · n^j)` over an integer set. -/
noncomputable def genFun (k : ℕ) (A : Finset ℤ) (α : Deg k → ℝ) : ℂ :=
  ∑ n ∈ A, ∏ j : Deg k, eR (α j * (n : ℝ) ^ (j : ℕ))

/-- Expanding the product `F_D · conj F_E` into a double sum of signature-difference
terms. -/
theorem setGen_mul_conj_eq_sum (k b : ℕ) (D E : Finset (Fin b → ℤ)) (α : Deg k → ℝ) :
    setGen k b D α * conj (setGen k b E α)
      = ∑ p ∈ D ×ˢ E, gterm k (fun j => sig k b p.1 j - sig k b p.2 j) α := by
  have hpair : ∀ (m n : Fin b → ℤ),
      (∏ j : Deg k, eR (α j * (sig k b m j : ℝ)))
          * conj (∏ j : Deg k, eR (α j * (sig k b n j : ℝ)))
        = gterm k (fun j => sig k b m j - sig k b n j) α := by
    intro m n
    rw [map_prod, ← Finset.prod_mul_distrib, gterm]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [conj_eR, ← eR_add]
    congr 1
    push_cast; ring
  rw [setGen, setGen, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => hpair m n))

/-- **The counting identity (bilinear form).**  `∫ F_D(α)·conj F_E(α) dα = N(D, E, 0)`:
the torus integral of the signature-character correlation counts the pairs with equal
power sums.  This is the α-domain ⇆ h-domain bridge in full. -/
theorem integral_setGen_mul_conj (k b : ℕ) (D E : Finset (Fin b → ℤ)) :
    ∫ α, setGen k b D α * conj (setGen k b E α) ∂(torusMeasure k)
      = (Ncount k b 0 D E : ℂ) := by
  have hiff : ∀ p : (Fin b → ℤ) × (Fin b → ℤ),
      (∀ j, sig k b p.1 j - sig k b p.2 j = 0) ↔ PowerSumEq k b p.1 p.2 := by
    intro p
    rw [powerSumEq_iff_sig, funext_iff]
    exact forall_congr' (fun j => sub_eq_zero)
  have hpse : ∀ m n : Fin b → ℤ,
      PowerSumEq k b m n ↔ PowerSumShiftEq k b (0 : ℕ → ℤ) m n := by
    intro m n
    constructor
    · intro h j hj; rw [h j hj]; simp
    · intro h j hj; have := h j hj; simpa using this
  calc ∫ α, setGen k b D α * conj (setGen k b E α) ∂(torusMeasure k)
      = ∫ α, ∑ p ∈ D ×ˢ E, gterm k (fun j => sig k b p.1 j - sig k b p.2 j) α
          ∂(torusMeasure k) :=
        integral_congr_ae (Filter.Eventually.of_forall
          (fun α => setGen_mul_conj_eq_sum k b D E α))
    _ = ∑ p ∈ D ×ˢ E, ∫ α, gterm k (fun j => sig k b p.1 j - sig k b p.2 j) α
          ∂(torusMeasure k) :=
        integral_finset_sum (D ×ˢ E) (fun p _ => integrable_gterm k _)
    _ = ∑ p ∈ D ×ˢ E, (if PowerSumEq k b p.1 p.2 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [integral_gterm, prod_ite_eq_forall]
        exact if_congr (hiff p) rfl rfl
    _ = (((D ×ˢ E).filter (fun p => PowerSumEq k b p.1 p.2)).card : ℂ) := by
        rw [Finset.sum_boole]
    _ = (Ncount k b 0 D E : ℂ) := by
        norm_cast
        unfold Ncount solSetN
        exact congrArg Finset.card (Finset.filter_congr (fun p _ => hpse p.1 p.2))

/-- **The counting identity (diagonal norm form).**  `∫ ‖F_D(α)‖² dα = N(D) = Ncount D`. -/
theorem integral_setGen_normSq (k b : ℕ) (D : Finset (Fin b → ℤ)) :
    ∫ α, ‖setGen k b D α‖ ^ 2 ∂(torusMeasure k) = (Ncount k b 0 D D : ℝ) := by
  have hptc : ∀ α, setGen k b D α * conj (setGen k b D α)
      = ((‖setGen k b D α‖ ^ 2 : ℝ) : ℂ) := by
    intro α; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : ∫ α, setGen k b D α * conj (setGen k b D α) ∂(torusMeasure k)
      = ∫ α, ((‖setGen k b D α‖ ^ 2 : ℝ) : ℂ) ∂(torusMeasure k) :=
    integral_congr_ae (Filter.Eventually.of_forall hptc)
  have h2 : ∫ α, ((‖setGen k b D α‖ ^ 2 : ℝ) : ℂ) ∂(torusMeasure k)
      = ((∫ α, ‖setGen k b D α‖ ^ 2 ∂(torusMeasure k) : ℝ) : ℂ) :=
    integral_complex_ofReal
  have h3 := integral_setGen_mul_conj k b D D
  rw [h1, h2] at h3
  exact_mod_cast h3

/-! ## Part E — the two named consumers -/

/-- `F(α)^b` is the set generating function over the box `A^b`. -/
theorem genFun_pow_eq_setGen (k b : ℕ) (A : Finset ℤ) (α : Deg k → ℝ) :
    (genFun k A α) ^ b = setGen k b (Fintype.piFinset fun _ : Fin b => A) α := by
  rw [genFun, Finset.sum_pow', setGen]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [sig]
  push_cast
  rw [Finset.mul_sum, eR_sum]

/-- **The keystone counting identity.**  `∫_{[0,1]^k} |F(α)|^{2b} dα = J_k(A, b)`. -/
theorem integral_norm_pow_eq_Jk (k b : ℕ) (A : Finset ℤ) :
    ∫ α, ‖genFun k A α‖ ^ (2 * b) ∂(torusMeasure k) = (Jk k b A : ℝ) := by
  have hpt : ∀ α, ‖genFun k A α‖ ^ (2 * b)
      = ‖setGen k b (Fintype.piFinset fun _ : Fin b => A) α‖ ^ 2 := by
    intro α
    rw [← genFun_pow_eq_setGen, norm_pow, ← pow_mul, mul_comm b 2]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_setGen_normSq]
  exact_mod_cast Ncount_zero_eq_Jk k b A

/-- **The pairEq integral identity.**  The pair-collapse count is the second moment of the
pair-collapse box's generating function: `Ncount(D_{a=b}) = ∫ ‖F_{D_{a=b}}(α)‖² dα`.  This
is the α-domain object on which Vaughan's self-improving Hölder step acts. -/
theorem pairEqBox_Ncount_eq_integral {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (ab : Fin k × Fin k) :
    (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
      = ∫ α, ‖setGen k (k * r) (pairEqBox x e ab) α‖ ^ 2 ∂(torusMeasure k) :=
  (integral_setGen_normSq k (k * r) (pairEqBox x e ab)).symm

/-! ## Part F — pointwise generating-function bounds (Hölder scaffolding)

The α-domain Hölder step (Vaughan Thm 24.5, `S₂ ≥ S₁` sub-case) acts on the pairEq integral
above via the factorization `F_{D_{a=b}} = G · F^{kr-2}` with `G(α) = ∑_v ∏_j e(2α_j v^j)`
the doubled generating function.  The pointwise bound `‖G‖ ≤ |A|` is the crude `G`-moment
input; the finish (factorization + integral Hölder) is flagged — see `docs/blueprints/flags.md`
(node `VMVT-FOURIER`) and the file-final note. -/

/-- `‖F_D(α)‖ ≤ |D|`: the set generating function is a sum of `|D|` unit-modulus terms. -/
theorem norm_setGen_le (k b : ℕ) (D : Finset (Fin b → ℤ)) (α : Deg k → ℝ) :
    ‖setGen k b D α‖ ≤ (D.card : ℝ) := by
  calc ‖setGen k b D α‖
      = ‖∑ m ∈ D, ∏ j : Deg k, eR (α j * (sig k b m j : ℝ))‖ := by rw [setGen]
    _ ≤ ∑ m ∈ D, ‖∏ j : Deg k, eR (α j * (sig k b m j : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ D, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun m _ => ?_); rw [norm_prod]; simp [norm_eR]
    _ = (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `‖F(α)‖ ≤ |A|`: the generating function is a sum of `|A|` unit-modulus terms. -/
theorem norm_genFun_le (k : ℕ) (A : Finset ℤ) (α : Deg k → ℝ) :
    ‖genFun k A α‖ ≤ (A.card : ℝ) := by
  calc ‖genFun k A α‖
      = ‖∑ n ∈ A, ∏ j : Deg k, eR (α j * (n : ℝ) ^ (j : ℕ))‖ := by rw [genFun]
    _ ≤ ∑ n ∈ A, ‖∏ j : Deg k, eR (α j * (n : ℝ) ^ (j : ℕ))‖ := norm_sum_le _ _
    _ = ∑ _n ∈ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun n _ => ?_); rw [norm_prod]; simp [norm_eR]
    _ = (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/HolderTwo.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The honest `γ = 2` fractional `S₂` bound (VMVT R2-3, the `S₂`-dominant closure)

This file discharges the analytic residual `(R1)+(R2)` flagged by `VMVT-FOURIER`
(`docs/blueprints/flags.md`): the factorization of the pair-collapse generating
function plus the self-improving Hölder step, in its **honest `γ = 2`, `θ = 2/(kr)`
shape**.  The end product is

  `Ncount(pairEqBox x e ab) ≤ x² · J_k(x, kr)^{1 − 2/(kr)}`   (`pairEq_Ncount_le_frac`)

for any off-diagonal pair with `e ab.1 ≠ e ab.2` (catch #74: the injectivity of the
designated coordinates is REQUIRED — without it `pairEqBox = solBox` and the count is
`J_k`, so the bound is false).  The house has re-verified that this `x²`-carrying,
`θ = 2/(kr)` form closes R4 in the `S₂`-dominant branch for `r ≥ (k+1)/2`; it does
**not** fit `PairEqFracBound` (whose `Cc` is `x`-free), so it stands as its own named
theorem that R4 consumes directly.

## The two rungs

* **Part A — the factorization (the stone).**  `setGen(pairEqBox) = G₂ · F^{kr−2}`
  where `F = genFun k (0,x]` and `G₂ = ∑_{n∈(0,x]} gcoord(n)²` is the "doubled"
  generating function (`‖G₂‖ ≤ x`).  Derived from a subtype-free combinatorial
  identity (`sum_prod_filter_eq`): pinning the two tied coordinates via a doubled
  indicator and collapsing with `Finset.sum_prod_piFinset` — no `Fin (kr)`-complement
  gymnastics.

* **Part B — the Hölder + moments (the node).**  `∫ |G₂|²|F|^{2kr−4}` bounded by
  `(∫|G₂|^{kr})^{2/kr}·(∫|F|^{2kr})^{1−2/kr}` via `ENNReal.lintegral_mul_norm_pow_le`
  (the `p+q=1` Hölder), the crude `∫|G₂|^{kr} ≤ x^{kr}` moment, and the landed keystone
  `∫|F|^{2kr} = J_k(x, kr)`.  The `ENNReal ↔ ℝ` transfer is the expected friction.
-/

namespace Salt.Vmvt

open Finset MeasureTheory
open scoped ComplexConjugate
open Salt.ExpSum

/-! ## Part A — the combinatorial factorization -/

/-- The per-coordinate character block `∏_j e(α_j · v^j)` — the summand of `genFun`,
and the atom into which each `setGen` signature-character factors. -/
noncomputable def gcoord (k : ℕ) (α : Deg k → ℝ) (v : ℤ) : ℂ :=
  ∏ j : Deg k, eR (α j * (v : ℝ) ^ (j : ℕ))

/-- `genFun` is the sum of the coordinate blocks. -/
theorem genFun_eq_sum_gcoord (k : ℕ) (A : Finset ℤ) (α : Deg k → ℝ) :
    genFun k A α = ∑ v ∈ A, gcoord k α v := rfl

/-- Each block has unit modulus (product of unit-modulus characters). -/
theorem norm_gcoord (k : ℕ) (α : Deg k → ℝ) (v : ℤ) : ‖gcoord k α v‖ = 1 := by
  rw [gcoord, norm_prod]; simp [norm_eR]

/-- The `setGen` signature character factors over coordinates:
`∏_j e(α_j · s_j(m)) = ∏_q gcoord(m q)`. -/
theorem setGen_summand_eq_prod (k b : ℕ) (m : Fin b → ℤ) (α : Deg k → ℝ) :
    (∏ j : Deg k, eR (α j * (sig k b m j : ℝ))) = ∏ q : Fin b, gcoord k α (m q) := by
  have hj : ∀ j : Deg k, eR (α j * (sig k b m j : ℝ))
      = ∏ q : Fin b, eR (α j * (m q : ℝ) ^ (j : ℕ)) := by
    intro j
    simp only [sig]
    push_cast
    rw [Finset.mul_sum, eR_sum]
  rw [Finset.prod_congr rfl (fun j _ => hj j), Finset.prod_comm]
  rfl

/-- **The subtype-free pair-collapse identity.**  For a coefficient function `g` and a
pair of distinct coordinates `s ≠ t`, summing `∏_q g(m q)` over the tuples in `A^b` with
`m s = m t` factors as `(∑_n g(n)²) · (∑_v g(v))^{b−2}`.  Proof: pin the tied value with
a doubled indicator, then collapse the free product with `Finset.sum_prod_piFinset`. -/
theorem sum_prod_filter_eq {R : Type*} [CommSemiring R] {b : ℕ} (A : Finset ℤ)
    (g : ℤ → R) {s t : Fin b} (hst : s ≠ t) :
    ∑ m ∈ (Fintype.piFinset fun _ : Fin b => A).filter (fun m => m s = m t),
        ∏ q, g (m q)
      = (∑ n ∈ A, g n ^ 2) * (∑ v ∈ A, g v) ^ (b - 2) := by
  classical
  set P : Finset (Fin b → ℤ) := Fintype.piFinset fun _ : Fin b => A with hP
  -- the doubly-pinned integrand
  set h : ℤ → Fin b → ℤ → R := fun n q v =>
      g v * (if q = s then (if v = n then 1 else 0) else 1)
          * (if q = t then (if v = n then 1 else 0) else 1) with hh
  -- per-coordinate collapsed sums
  have hval_s : ∀ n ∈ A, (∑ v ∈ A, h n s v) = g n := by
    intro n hn
    have hpt : ∀ v, h n s v = if v = n then g v else 0 := by
      intro v
      by_cases hv : v = n <;> simp [hh, hst, hv]
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_ite_eq' A n g, if_pos hn]
  have hval_t : ∀ n ∈ A, (∑ v ∈ A, h n t v) = g n := by
    intro n hn
    have hpt : ∀ v, h n t v = if v = n then g v else 0 := by
      intro v
      by_cases hv : v = n <;> simp [hh, Ne.symm hst, hv]
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_ite_eq' A n g, if_pos hn]
  have hval_o : ∀ n, ∀ q, q ≠ s → q ≠ t → (∑ v ∈ A, h n q v) = ∑ v ∈ A, g v := by
    intro n q hqs hqt
    simp only [hh, if_neg hqs, if_neg hqt, mul_one]
  -- per-`n` product collapse: ∏_q (∑_v h n q v) = g n ^ 2 * (∑ g)^(b-2)
  have perN : ∀ n ∈ A, (∑ m ∈ P, ∏ q, h n q (m q))
      = g n ^ 2 * (∑ v ∈ A, g v) ^ (b - 2) := by
    intro n hn
    rw [hP, Finset.sum_prod_piFinset]
    have hsub : ({s, t} : Finset (Fin b)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub]
    have hpair : (∏ q ∈ ({s, t} : Finset (Fin b)), ∑ v ∈ A, h n q v) = g n ^ 2 := by
      rw [Finset.prod_pair hst, hval_s n hn, hval_t n hn, ← pow_two]
    have hcard : (Finset.univ \ ({s, t} : Finset (Fin b))).card = b - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hst),
        Finset.card_singleton]
    have hother : (∏ q ∈ Finset.univ \ ({s, t} : Finset (Fin b)), ∑ v ∈ A, h n q v)
        = (∑ v ∈ A, g v) ^ (b - 2) := by
      have hstep : (∏ q ∈ Finset.univ \ ({s, t} : Finset (Fin b)), ∑ v ∈ A, h n q v)
          = ∏ q ∈ Finset.univ \ ({s, t} : Finset (Fin b)), ∑ v ∈ A, g v := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hq
        exact hval_o n q (fun hqs => hq.2 (Or.inl hqs)) (fun hqt => hq.2 (Or.inr hqt))
      rw [hstep, Finset.prod_const, hcard]
    rw [hpair, hother, mul_comm]
  -- the doubled-indicator key: (if m s = m t then ∏ g else 0) = ∑_n ∏_q h n q (m q)
  have hkey : ∀ m ∈ P, (if m s = m t then ∏ q, g (m q) else 0)
      = ∑ n ∈ A, ∏ q, h n q (m q) := by
    intro m hm
    have hmsA : m s ∈ A := Fintype.mem_piFinset.mp hm s
    have hexpand : ∀ n, (∏ q, h n q (m q))
        = (∏ q, g (m q)) * ((if m s = n then 1 else 0) * (if m t = n then 1 else 0)) := by
      intro n
      simp only [hh]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ s (fun q => if m q = n then (1 : R) else 0),
        Finset.prod_ite_eq' Finset.univ t (fun q => if m q = n then (1 : R) else 0),
        if_pos (Finset.mem_univ s), if_pos (Finset.mem_univ t), mul_assoc]
    rw [Finset.sum_congr rfl (fun n _ => hexpand n), ← Finset.mul_sum]
    have hinner : (∑ n ∈ A, (if m s = n then (1 : R) else 0) * (if m t = n then 1 else 0))
        = if m s = m t then 1 else 0 := by
      have : ∀ n, (if m s = n then (1 : R) else 0) * (if m t = n then 1 else 0)
          = if m s = n then (if m t = n then 1 else 0) else 0 := by
        intro n; rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun n _ => this n),
        Finset.sum_ite_eq A (m s) (fun n => if m t = n then (1 : R) else 0), if_pos hmsA]
      by_cases hmt : m s = m t
      · rw [if_pos hmt, if_pos hmt.symm]
      · rw [if_neg hmt, if_neg (fun h => hmt h.symm)]
    rw [hinner, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter, Finset.sum_congr rfl hkey, Finset.sum_comm,
    Finset.sum_congr rfl perN, ← Finset.sum_mul]

/-- The "doubled" generating function `G₂(α) = ∑_{n∈(0,x]} gcoord(n)²` — the tied-pair
factor of the pair-collapse generating function. -/
noncomputable def G2 (k x : ℕ) (α : Deg k → ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc (0 : ℤ) (x : ℤ), gcoord k α n ^ 2

/-- The integer interval `(0, x]` has exactly `x` elements. -/
theorem card_Ioc_zero (x : ℕ) : (Finset.Ioc (0 : ℤ) (x : ℤ)).card = x := by
  rw [Int.card_Ioc, sub_zero, Int.toNat_natCast]

/-- **The crude `G₂`-bound.**  `‖G₂(α)‖ ≤ x`: a sum of `x` unit-modulus squares. -/
theorem norm_G2_le (k x : ℕ) (α : Deg k → ℝ) : ‖G2 k x α‖ ≤ (x : ℝ) := by
  rw [G2]
  calc ‖∑ n ∈ Finset.Ioc (0 : ℤ) (x : ℤ), gcoord k α n ^ 2‖
      ≤ ∑ n ∈ Finset.Ioc (0 : ℤ) (x : ℤ), ‖gcoord k α n ^ 2‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Ioc (0 : ℤ) (x : ℤ), (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [norm_pow, norm_gcoord, one_pow]
    _ = ((Finset.Ioc (0 : ℤ) (x : ℤ)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (x : ℝ) := by rw [card_Ioc_zero]

/-- **The factorization (the stone).**  For a pair with distinct designated coordinates
(`e ab.1 ≠ e ab.2`), the pair-collapse generating function factors:
`setGen(pairEqBox) = G₂ · F^{kr−2}` with `F = genFun k (0,x]`. -/
theorem setGen_pairEqBox_factor {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (ab : Fin k × Fin k) (he : e ab.1 ≠ e ab.2) (α : Deg k → ℝ) :
    setGen k (k * r) (pairEqBox x e ab) α
      = G2 k x α * (genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α) ^ (k * r - 2) := by
  rw [setGen,
    Finset.sum_congr rfl (fun m _ => setGen_summand_eq_prod k (k * r) m α),
    pairEqBox, solBox,
    sum_prod_filter_eq (Finset.Ioc (0 : ℤ) (x : ℤ)) (gcoord k α) he,
    G2, genFun_eq_sum_gcoord]

/-! ## Part B — continuity, integrability, and the Hölder step -/

@[fun_prop]
theorem continuous_gcoord (k : ℕ) (v : ℤ) :
    Continuous (fun α : Deg k → ℝ => gcoord k α v) := by unfold gcoord; fun_prop

theorem continuous_genFun (k : ℕ) (A : Finset ℤ) :
    Continuous (fun α : Deg k → ℝ => genFun k A α) := by unfold genFun; fun_prop

theorem continuous_G2 (k x : ℕ) :
    Continuous (fun α : Deg k → ℝ => G2 k x α) := by unfold G2; fun_prop

/-- Bounded continuous real functions are torus-integrable (probability measure). -/
theorem integrable_cont_bdd {k : ℕ} {φ : (Deg k → ℝ) → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hbd : ∀ α, ‖φ α‖ ≤ C) : Integrable φ (torusMeasure k) :=
  ⟨hφ.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall hbd)⟩

theorem integrable_norm_G2_pow (k x n : ℕ) :
    Integrable (fun α => ‖G2 k x α‖ ^ n) (torusMeasure k) := by
  refine integrable_cont_bdd ((continuous_G2 k x).norm.pow n) (C := (x : ℝ) ^ n) (fun α => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_G2_le k x α) n

theorem integrable_norm_genFun_pow (k x n : ℕ) :
    Integrable (fun α => ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ n) (torusMeasure k) := by
  refine integrable_cont_bdd ((continuous_genFun k _).norm.pow n) (C := (x : ℝ) ^ n) (fun α => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
  calc ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ≤ ((Finset.Ioc (0 : ℤ) (x : ℤ)).card : ℝ) :=
        norm_genFun_le _ _ _
    _ = (x : ℝ) := by rw [card_Ioc_zero]

theorem integrable_G2_mul_genFun (k x b : ℕ) :
    Integrable (fun α => ‖G2 k x α‖ ^ 2
        * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2))) (torusMeasure k) := by
  refine integrable_cont_bdd
    (((continuous_G2 k x).norm.pow 2).mul ((continuous_genFun k _).norm.pow (2 * (b - 2))))
    (C := (x : ℝ) ^ 2 * (x : ℝ) ^ (2 * (b - 2))) (fun α => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_G2_le k x α) 2) ?_
    (by positivity) (by positivity)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * (b - 2))
  calc ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ≤ ((Finset.Ioc (0 : ℤ) (x : ℤ)).card : ℝ) :=
        norm_genFun_le _ _ _
    _ = (x : ℝ) := by rw [card_Ioc_zero]

/-- **The Hölder step (the node).**
`∫ |G₂|²|F|^{2(kr−2)} ≤ (∫|G₂|^{kr})^{2/kr}·(∫|F|^{2kr})^{1−2/kr}`, the `p + q = 1` Hölder
(`ENNReal.lintegral_mul_norm_pow_le`) with `p = 2/kr`, `q = 1 − 2/kr`, via the `ℝ≥0∞ ↔ ℝ`
transfer. -/
theorem holder_step (k x b : ℕ) (hb : 2 ≤ b) :
    (∫ α, ‖G2 k x α‖ ^ 2
        * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2)) ∂(torusMeasure k))
      ≤ (∫ α, ‖G2 k x α‖ ^ b ∂(torusMeasure k)) ^ ((2 : ℝ) / b)
        * (∫ α, ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b) ∂(torusMeasure k))
            ^ (1 - (2 : ℝ) / b) := by
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt hbR
  have hp0 : (0 : ℝ) ≤ 2 / (b : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ 1 - 2 / (b : ℝ) := by
    rw [sub_nonneg, div_le_one hbR]; exact_mod_cast hb
  have hpq : 2 / (b : ℝ) + (1 - 2 / (b : ℝ)) = 1 := by ring
  -- real rpow arithmetic on the pointwise exponents
  have hpowG : ∀ c : ℝ, 0 ≤ c → (c ^ b) ^ ((2 : ℝ) / b) = c ^ 2 := by
    intro c hc
    have he : (b : ℝ) * (2 / b) = 2 := by field_simp
    rw [← Real.rpow_natCast c b, ← Real.rpow_mul hc, he,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpowF : ∀ c : ℝ, 0 ≤ c → (c ^ (2 * b)) ^ (1 - (2 : ℝ) / b) = c ^ (2 * (b - 2)) := by
    intro c hc
    have he : ((2 * b : ℕ) : ℝ) * (1 - 2 / (b : ℝ)) = ((2 * (b - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hb]
      field_simp
    rw [← Real.rpow_natCast c (2 * b), ← Real.rpow_mul hc, he, Real.rpow_natCast]
  -- measurability of the ENNReal functions
  set μ := torusMeasure k with hμ
  have hfEm : AEMeasurable (fun α => ENNReal.ofReal (‖G2 k x α‖ ^ b)) μ :=
    ((continuous_G2 k x).norm.pow b).measurable.ennreal_ofReal.aemeasurable
  have hgEm : AEMeasurable
      (fun α => ENNReal.ofReal (‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b))) μ :=
    ((continuous_genFun k _).norm.pow (2 * b)).measurable.ennreal_ofReal.aemeasurable
  have H := ENNReal.lintegral_mul_norm_pow_le hfEm hgEm hp0 hq0 hpq
  -- pointwise identity for the LHS integrand
  have hptL : ∀ α, (ENNReal.ofReal (‖G2 k x α‖ ^ b)) ^ ((2 : ℝ) / b)
        * (ENNReal.ofReal (‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b)))
            ^ (1 - (2 : ℝ) / b)
      = ENNReal.ofReal (‖G2 k x α‖ ^ 2
          * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2))) := by
    intro α
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
      ← ENNReal.ofReal_mul (by positivity),
      hpowG _ (norm_nonneg _), hpowF _ (norm_nonneg _)]
  -- nonnegativity and the three lintegral transfers
  have hnnG : (0 : (Deg k → ℝ) → ℝ) ≤ᵐ[μ] fun α => ‖G2 k x α‖ ^ b :=
    Filter.Eventually.of_forall (fun α => pow_nonneg (norm_nonneg _) b)
  have hnnF : (0 : (Deg k → ℝ) → ℝ) ≤ᵐ[μ]
      fun α => ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b) :=
    Filter.Eventually.of_forall (fun α => pow_nonneg (norm_nonneg _) (2 * b))
  have hnnGF : (0 : (Deg k → ℝ) → ℝ) ≤ᵐ[μ] fun α => ‖G2 k x α‖ ^ 2
      * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2)) :=
    Filter.Eventually.of_forall (fun α =>
      mul_nonneg (pow_nonneg (norm_nonneg _) 2) (pow_nonneg (norm_nonneg _) (2 * (b - 2))))
  have hIG0 : (0 : ℝ) ≤ ∫ α, ‖G2 k x α‖ ^ b ∂μ :=
    integral_nonneg (fun α => pow_nonneg (norm_nonneg _) b)
  have hIF0 : (0 : ℝ) ≤ ∫ α, ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b) ∂μ :=
    integral_nonneg (fun α => pow_nonneg (norm_nonneg _) (2 * b))
  have hIntG : ∫⁻ α, ENNReal.ofReal (‖G2 k x α‖ ^ b) ∂μ
      = ENNReal.ofReal (∫ α, ‖G2 k x α‖ ^ b ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_norm_G2_pow k x b) hnnG).symm
  have hIntF : ∫⁻ α, ENNReal.ofReal (‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b)) ∂μ
      = ENNReal.ofReal (∫ α, ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_norm_genFun_pow k x (2 * b)) hnnF).symm
  have hIntGF : ∫⁻ α, ENNReal.ofReal (‖G2 k x α‖ ^ 2
        * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2))) ∂μ
      = ENNReal.ofReal (∫ α, ‖G2 k x α‖ ^ 2
          * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (b - 2)) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_G2_mul_genFun k x b) hnnGF).symm
  -- rewrite H into `ofReal ≤ ofReal` and strip
  simp_rw [hptL] at H
  rw [hIntGF, hIntG, hIntF,
    ENNReal.ofReal_rpow_of_nonneg hIG0 hp0,
    ENNReal.ofReal_rpow_of_nonneg hIF0 hq0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIG0 _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hIG0 _) (Real.rpow_nonneg hIF0 _))).mp H

/-! ## Part C — the assembled `γ = 2` bound (the R4 plug-in) -/

/-- **The honest `γ = 2` fractional `S₂` bound.**  For an off-diagonal pair with distinct
designated coordinates,
`Ncount(pairEqBox) ≤ x² · J_k(x, kr)^{1 − 2/(kr)}`.
This is the `θ = 2/(kr)`, `Cc = 1`, `x²`-carrying shape re-verified by the house to close R4
in the `S₂`-dominant branch (`r ≥ (k+1)/2`).  It does **not** fit `PairEqFracBound` (`Cc`
`x`-free); R4 consumes this directly. -/
theorem pairEq_Ncount_le_frac {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (ab : Fin k × Fin k) (he : e ab.1 ≠ e ab.2) (hb : 2 ≤ k * r) :
    (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
      ≤ (x : ℝ) ^ 2 * (JkI k (k * r) x : ℝ) ^ (1 - 2 / (k * r : ℝ)) := by
  have hbpos : 0 < k * r := by omega
  have hbR : (0 : ℝ) < ((k * r : ℕ) : ℝ) := by exact_mod_cast hbpos
  have hbne : ((k * r : ℕ) : ℝ) ≠ 0 := ne_of_gt hbR
  -- Ncount = ∫ ‖setGen‖² = ∫ ‖G₂‖²‖F‖^{2(kr-2)}
  have hNc : (Ncount k (k * r) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
      = ∫ α, ‖G2 k x α‖ ^ 2
          * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (k * r - 2)) ∂(torusMeasure k) := by
    rw [pairEqBox_Ncount_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun α => ?_))
    change ‖setGen k (k * r) (pairEqBox x e ab) α‖ ^ 2
        = ‖G2 k x α‖ ^ 2 * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (k * r - 2))
    rw [setGen_pairEqBox_factor x e ab he α, norm_mul, norm_pow, mul_pow, ← pow_mul,
      mul_comm (k * r - 2) 2]
  rw [hNc]
  refine (holder_step k x (k * r) hb).trans ?_
  -- the crude G-moment and the keystone F-moment
  have hGmom : (∫ α, ‖G2 k x α‖ ^ (k * r) ∂(torusMeasure k)) ≤ (x : ℝ) ^ (k * r) := by
    calc ∫ α, ‖G2 k x α‖ ^ (k * r) ∂(torusMeasure k)
        ≤ ∫ _α, (x : ℝ) ^ (k * r) ∂(torusMeasure k) :=
          integral_mono (integrable_norm_G2_pow k x (k * r)) (integrable_const _)
            (fun α => pow_le_pow_left₀ (norm_nonneg _) (norm_G2_le k x α) (k * r))
      _ = (x : ℝ) ^ (k * r) := by simp
  have hFmom : (∫ α, ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (k * r)) ∂(torusMeasure k))
      = (JkI k (k * r) x : ℝ) := integral_norm_pow_eq_Jk k (k * r) (Finset.Ioc (0 : ℤ) (x : ℤ))
  have hp0 : (0 : ℝ) ≤ 2 / ((k * r : ℕ) : ℝ) := by positivity
  have hIG0 : (0 : ℝ) ≤ ∫ α, ‖G2 k x α‖ ^ (k * r) ∂(torusMeasure k) :=
    integral_nonneg (fun α => pow_nonneg (norm_nonneg _) (k * r))
  have hx2 : ((x : ℝ) ^ (k * r)) ^ (2 / ((k * r : ℕ) : ℝ)) = (x : ℝ) ^ 2 := by
    have he2 : ((k * r : ℕ) : ℝ) * (2 / ((k * r : ℕ) : ℝ)) = 2 := by field_simp
    rw [← Real.rpow_natCast (x : ℝ) (k * r), ← Real.rpow_mul (by positivity), he2,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (∫ α, ‖G2 k x α‖ ^ (k * r) ∂(torusMeasure k)) ^ (2 / ((k * r : ℕ) : ℝ))
          * (∫ α, ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * (k * r)) ∂(torusMeasure k))
            ^ (1 - 2 / ((k * r : ℕ) : ℝ))
      ≤ ((x : ℝ) ^ (k * r)) ^ (2 / ((k * r : ℕ) : ℝ))
          * (JkI k (k * r) x : ℝ) ^ (1 - 2 / ((k * r : ℕ) : ℝ)) := by
        rw [hFmom]
        exact mul_le_mul (Real.rpow_le_rpow hIG0 hGmom hp0) (le_refl _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) (k * r)) _)
    _ = (x : ℝ) ^ 2 * (JkI k (k * r) x : ℝ) ^ (1 - 2 / (k * r : ℝ)) := by
        rw [hx2, Nat.cast_mul]

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Step.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — the one-step recursion (VMVT nodes R3, R4)

This file assembles the fully-stocked larder of the VMVT campaign into the
one-step Linnik–Karatsuba recursion `VmvtBound k r x → VmvtBound k (r+1) x`
(the large-`x` p-adic step), following Vaughan PSU Chapter 24, Theorem 24.5.

## The two branches (source `S₁`/`S₂` split)

Fix `b = k(r+1)` coordinates and an injective designated block
`e : Fin k → Fin b`.  The transversality split `JkI_le_two_mul_split` gives
`J = J_k(x, b) ≤ 2(S₁ + S₂)` with `S₁ = Ncount(distinctBox)`,
`S₂ = Ncount(degenBox)`.  Whichever of `S₁, S₂` dominates, `J ≤ 4·max(S₁,S₂)`,
and we close each case:

* **`S₂`-dominant (degenerate) — landed here as `degen_dominant_self_improve`.**
  Chaining `degenBox_Ncount_le` and the honest `γ = 2` fractional bound
  `pairEq_Ncount_le_frac` gives the strictly-sublinear self-bound
  `J ≤ 4·(#offPairs)²·x²·J^{1−2/b}`, and the self-improvement engine
  `rpow_self_improve` collapses it to the `x`-power constant
  `J ≤ (4·(#offPairs)²·x²)^{b/2}`.  This is `≤ D·x^{E(k,r+1)}` for
  `r+1 ≥ (k+1)/2` (the exponent `b = k(r+1) ≤ E(k,r+1)` there).

* **`S₁`-dominant (transversal) — the Linnik route (R3 + R4).**  The pigeonhole
  `distinctBox_le_card_mul_sum` covers `S₁` by `#P·∑_p Ncount(transBox p)`, and
  R3's transversal count bounds each `Ncount(transBox p)` via `linnik_lemma` and
  the affine box `Jk_image_affine` at scale `x/p`.

## Status / resume map

* **R4-`S₂` — DONE (this session).**
  - `degen_dominant_self_improve` — the self-improvement to the `x`-power constant.
  - `mul_pred_le_two_pow`, `mul_pred_pow_le_vmvtC0` — the `S₂` constant fits `C₀`.
  - `vmvt_step_degen_branch` — the complete `S₂`-dominant branch to `VmvtBound k (r+1) x`
    (range `k(r+1) ≤ E(k,r+1)`).  This discharges the campaign's flagged "second named gap"
    (the `S₂` Hölder closure) at the *step* level.
* **R4 case-split — DONE (this session).**  `vmvt_step_of_transversal_dominant` reduces the
  full step to the transversal-dominant premise `J ≤ 4·Ncount(distinctBox)` (the degenerate
  case handled internally).  So the ONLY residual for `vmvt_step` is the `S₁`/Linnik route.
* **Prime input — DONE (this session).**  `exists_transversal_prime_set` supplies the
  pigeonhole cardinality `k·k·(k−1) < 2·#{p ∈ (y,2y] : prime}` for `y ≥ Y(k)` — the input
  to `distinctBox_le_card_mul_sum`.
* **R3 — RESIDUAL (flagged).**  The transversal count `Ncount(transBox p) ≤
  k!·p^{k(k−1)/2}·x^k·[IH box at scale x/p]`.  Needs NEW frame machinery: a block-split of
  the `Ncount`/`sig` counting object into the designated-`k` and rest-`kr` blocks, plus the
  p-adic reduction that lands the designated block in `LinnikSol` (feeding `linnik_lemma`)
  and the rest in an affine box (`Jk_image_affine`).  See `docs/blueprints/flags.md`.
* **R4-`S₁` assembly — RESIDUAL (flagged).**  Consumes R3 + `exists_transversal_prime_set`
  + `distinctBox_le_card_mul_sum` + the IH, converting the `p`-powers to `x`-powers with
  `p ∈ (x^{1/k}, 2x^{1/k}]` (the `x^{1/k}` construction) and the IH at scale `x/p`, matching
  the kernel-verified `vmvtExp_succ`.  See `docs/blueprints/flags.md`.
-/

namespace Salt.Vmvt

open Finset

/-! ## R4, the `S₂`-dominant branch: self-improvement to an `x`-power constant -/

/-- `#offPairs k ≥ 1` for `k ≥ 2` (from `2·#offPairs = k(k−1) ≥ 2`). -/
theorem one_le_offPairs_card {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (offPairs k).card := by
  have h2 : 2 * (offPairs k).card = k * (k - 1) := two_mul_offPairs_card k
  have hkk : 2 ≤ k * (k - 1) := by
    calc 2 = 2 * 1 := rfl
      _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
  omega

/-- **R4, the `S₂`-dominant closure (the self-improving Hölder step).**  With
`b = k(r+1)`, an injective designated block `e`, `x ≥ 1`, and the degenerate-
dominant hypothesis `J ≤ 4·Ncount(degenBox)`, the mean value `J = J_k(x, b)` is
bounded by the `x`-power constant `(4·(#offPairs)²·x²)^{b/2}`.

Chain: `degenBox_Ncount_le` (the pair-collapse union) → `pairEq_Ncount_le_frac`
(the honest `γ = 2` fractional bound, needing `e` injective) →
`rpow_self_improve` (the self-improvement engine). -/
theorem degen_dominant_self_improve {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (hk : 2 ≤ k) (hx : 1 ≤ x) (hinj : Function.Injective e)
    (hdom : (JkI k (k * (r + 1)) x : ℝ)
              ≤ 4 * (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)) :
    (JkI k (k * (r + 1)) x : ℝ)
      ≤ (4 * (((offPairs k).card : ℝ) ^ 2 * (x : ℝ) ^ 2))
          ^ ((k : ℝ) * ((r : ℝ) + 1) / 2) := by
  classical
  have hb2 : 2 ≤ k * (r + 1) := by
    calc 2 = 2 * 1 := rfl
      _ ≤ k * (r + 1) := Nat.mul_le_mul hk (by omega)
  set J : ℝ := (JkI k (k * (r + 1)) x : ℝ) with hJdef
  set n : ℝ := ((offPairs k).card : ℝ) with hndef
  -- the fractional exponent, exactly as `pairEq_Ncount_le_frac` produces it
  set θ : ℝ := 2 / ((k : ℝ) * ((r + 1 : ℕ) : ℝ)) with hθdef
  have hbR : (0 : ℝ) < (k : ℝ) * ((r + 1 : ℕ) : ℝ) := by positivity
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  -- per-pair fractional bound
  have hpair : ∀ ab ∈ offPairs k,
      (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
        ≤ (x : ℝ) ^ 2 * J ^ (1 - θ) := by
    intro ab hab
    have hne : e ab.1 ≠ e ab.2 := by
      rw [offPairs, Finset.mem_filter] at hab
      exact fun h => (ne_of_lt hab.2) (hinj h)
    have hp := pairEq_Ncount_le_frac (k := k) (r := r + 1) x e ab hne hb2
    exact hp
  -- aggregate: Ncount(degenBox) ≤ n² · x² · J^{1−θ}
  have hdegen : (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)
      ≤ n ^ 2 * ((x : ℝ) ^ 2 * J ^ (1 - θ)) := by
    have hsum : ∑ ab ∈ offPairs k,
        (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
        ≤ n * ((x : ℝ) ^ 2 * J ^ (1 - θ)) := by
      calc ∑ ab ∈ offPairs k,
            (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ)
          ≤ ∑ _ab ∈ offPairs k, (x : ℝ) ^ 2 * J ^ (1 - θ) := Finset.sum_le_sum hpair
        _ = n * ((x : ℝ) ^ 2 * J ^ (1 - θ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hndef]
    have hdcast : (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)
        ≤ n * ∑ ab ∈ offPairs k,
            (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := by
      calc (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)
          ≤ (((offPairs k).card * ∑ ab ∈ offPairs k,
                Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℕ) : ℝ) := by
            exact_mod_cast degenBox_Ncount_le x e
        _ = n * ∑ ab ∈ offPairs k,
              (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := by
            rw [hndef]; push_cast; ring
    calc (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)
        ≤ n * ∑ ab ∈ offPairs k,
            (Ncount k (k * (r + 1)) 0 (pairEqBox x e ab) (pairEqBox x e ab) : ℝ) := hdcast
      _ ≤ n * (n * ((x : ℝ) ^ 2 * J ^ (1 - θ))) :=
          mul_le_mul_of_nonneg_left hsum (by rw [hndef]; positivity)
      _ = n ^ 2 * ((x : ℝ) ^ 2 * J ^ (1 - θ)) := by ring
  -- the self-bound `J ≤ 4·K·J^{1−θ}`, `K = n²·x²`
  have hn1 : (1 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast one_le_offPairs_card hk
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hK1 : (1 : ℝ) ≤ 4 * (n ^ 2 * (x : ℝ) ^ 2) := by
    nlinarith [hn1, hx1, sq_nonneg (n - 1), sq_nonneg ((x : ℝ) - 1)]
  have hstep : J ≤ 4 * (n ^ 2 * (x : ℝ) ^ 2) * J ^ (1 - θ) := by
    calc J ≤ 4 * (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ) := hdom
      _ ≤ 4 * (n ^ 2 * ((x : ℝ) ^ 2 * J ^ (1 - θ))) :=
          mul_le_mul_of_nonneg_left hdegen (by norm_num)
      _ = 4 * (n ^ 2 * (x : ℝ) ^ 2) * J ^ (1 - θ) := by ring
  have hself := rpow_self_improve (J := J) (K := n ^ 2 * (x : ℝ) ^ 2) (θ := θ)
    (Nat.cast_nonneg _) hK1 hθ0 hstep
  -- rewrite `1/θ = b/2` to match the goal
  have hrecip : 1 / θ = (k : ℝ) * ((r : ℝ) + 1) / 2 := by
    rw [hθdef, one_div_div]; push_cast; ring
  rwa [hrecip] at hself

/-! ## The `S₂` constant fits under `C₀`

The self-improved bound carries the constant `(4·(#offPairs)²)^{b/2} = (k(k−1))^b`;
`mul_pred_pow_le_vmvtC0` shows the per-step piece `(k(k−1))^k` fits under `C₀(k)`
(via `(k(k−1))^k ≤ (2^k)^k = 2^{k²} ≤ C₀`), so the full constant fits under
`D(k,r+1) = C₀^{r+1}`. -/

/-- `k(k−1) ≤ 2^k` for every `k` (the crude bound feeding the `S₂` constant). -/
lemma mul_pred_le_two_pow (k : ℕ) : k * (k - 1) ≤ 2 ^ k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> decide
  · induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm IH =>
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      have e1 : t + 2 + 1 - 1 = t + 2 := by omega
      have e2 : t + 2 - 1 = t + 1 := by omega
      rw [e1]; rw [e2] at IH
      have hpow : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      have h2 : 2 * t + 4 ≤ 2 ^ (t + 2) := by
        have hpe : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
        rw [hpe]; nlinarith [hpow]
      calc (t + 2 + 1) * (t + 2)
          = (t + 2) * (t + 1) + (2 * t + 4) := by ring
        _ ≤ 2 ^ (t + 2) + 2 ^ (t + 2) := Nat.add_le_add IH h2
        _ = 2 ^ (t + 2 + 1) := by rw [pow_succ]; ring

/-- **The per-step `S₂` constant fits under `C₀`.**  `(k(k−1))^k ≤ C₀(k)`:
`(k(k−1))^k ≤ (2^k)^k = 2^{k²} ≤ k⁶·k!·2^{k²}·3 = C₀(k)`. -/
theorem mul_pred_pow_le_vmvtC0 {k : ℕ} (hk : 2 ≤ k) :
    (((k * (k - 1)) ^ k : ℕ) : ℝ) ≤ vmvtC0 k := by
  have hnat : (k * (k - 1)) ^ k ≤ 2 ^ (k ^ 2) := by
    calc (k * (k - 1)) ^ k ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (mul_pred_le_two_pow k) k
      _ = 2 ^ (k * k) := by rw [← pow_mul]
      _ = 2 ^ (k ^ 2) := by rw [pow_two]
  have h1 : (((k * (k - 1)) ^ k : ℕ) : ℝ) ≤ ((2 ^ (k ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine h1.trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  -- route the old `2^{k²} ≤ C₀`-fold through the re-grade bridge `old_c0_le`
  have hbridge := old_c0_le hk
  have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr k.factorial_pos
  have hcof : (1 : ℝ) ≤ (k : ℝ) ^ 6 * (k.factorial : ℝ) * 3 := by nlinarith [hk1, hf1]
  have hstep : (2 : ℝ) ^ (k ^ 2)
      ≤ (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3 := by
    have hrw : (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3
        = (2 : ℝ) ^ (k ^ 2) * ((k : ℝ) ^ 6 * (k.factorial : ℝ) * 3) := by ring
    rw [hrw]; exact le_mul_of_one_le_right hbase hcof
  linarith [hstep, hbridge]

/-! ## R4, the `S₂`-dominant branch to the target `VmvtBound` -/

/-- **R4, the `S₂`-dominant branch (complete).**  In the degenerate-dominant case
(`J ≤ 4·Ncount(degenBox)`) and the exponent range `b = k(r+1) ≤ E(k,r+1)`, the
self-improved constant bound closes to the target `VmvtBound k (r+1) x`.  The
exponent `b ≤ E(k,r+1)` and the constant `(k(k−1))^b ≤ C₀^{r+1}` are exactly the
`r+1 ≥ (k+1)/2` regime of the source. -/
theorem vmvt_step_degen_branch {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (hk : 2 ≤ k) (hx : 1 ≤ x) (hinj : Function.Injective e)
    (hrange : ((k * (r + 1) : ℕ) : ℝ) ≤ vmvtExp k (r + 1))
    (hdom : (JkI k (k * (r + 1)) x : ℝ)
              ≤ 4 * (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) : ℝ)) :
    VmvtBound k (r + 1) x := by
  classical
  set n : ℝ := ((offPairs k).card : ℝ) with hndef
  set E2 : ℝ := (k : ℝ) * ((r : ℝ) + 1) / 2 with hE2def
  set B : ℝ := ((k * (r + 1) : ℕ) : ℝ) with hBdef
  set M : ℝ := ((k * (k - 1) : ℕ) : ℝ) * (x : ℝ) with hMdef
  have hself := degen_dominant_self_improve x e hk hx hinj hdom
  -- 4·(n²·x²) = M², via 2n = k(k−1)
  have hcard : ((k * (k - 1) : ℕ) : ℝ) = 2 * n := by
    rw [hndef]; rw [← two_mul_offPairs_card k]; push_cast; ring
  have hkkx : (4 : ℝ) * (n ^ 2 * (x : ℝ) ^ 2) = M ^ 2 := by
    rw [hMdef, hcard]; ring
  have hM0 : (0 : ℝ) ≤ M := by rw [hMdef]; positivity
  -- (M²)^E2 = M^B
  have hexpeq : ((2 : ℕ) : ℝ) * E2 = B := by rw [hE2def, hBdef]; push_cast; ring
  have hMB : (M ^ 2) ^ E2 = M ^ B := by
    rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM0, hexpeq]
  unfold VmvtBound
  refine hself.trans ?_
  rw [hkkx, hMB]
  -- M^B = (k(k−1))^b · x^B, split
  have hMsplit : M ^ B = ((k * (k - 1) : ℕ) : ℝ) ^ B * (x : ℝ) ^ B := by
    rw [hMdef, Real.mul_rpow (by positivity) (by positivity)]
  rw [hMsplit]
  -- the constant factor: (k(k−1))^B = (k(k−1))^{k(r+1)} ≤ C₀^{r+1} = D(k,r+1)
  have hCB : ((k * (k - 1) : ℕ) : ℝ) ^ B = (((k * (k - 1)) ^ (k * (r + 1)) : ℕ) : ℝ) := by
    rw [hBdef, Real.rpow_natCast, Nat.cast_pow]
  have hConst : (((k * (k - 1)) ^ (k * (r + 1)) : ℕ) : ℝ) ≤ vmvtConst k (r + 1) := by
    have hpm : ((k * (k - 1)) ^ (k * (r + 1)) : ℕ) = ((k * (k - 1)) ^ k) ^ (r + 1) := by
      rw [← pow_mul]
    rw [hpm, Nat.cast_pow]
    unfold vmvtConst
    exact pow_le_pow_left₀ (by positivity) (mul_pred_pow_le_vmvtC0 hk) (r + 1)
  -- the x-factor: x^B ≤ x^{E(k,r+1)} by exponent monotonicity (x ≥ 1, B ≤ E)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxB : (x : ℝ) ^ B ≤ (x : ℝ) ^ (vmvtExp k (r + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBdef]; exact hrange)
  rw [hCB]
  refine mul_le_mul hConst hxB (Real.rpow_nonneg (by positivity) _) ?_
  exact le_trans (Nat.cast_nonneg _) hConst

/-! ## R4, the step reduced to the transversal-dominant case

The transversality split `JkI_le_two_mul_split` gives `J ≤ 2(S₁ + S₂)`; whichever
of `S₁ = Ncount(distinctBox)`, `S₂ = Ncount(degenBox)` dominates, `J ≤ 4·max`.
`vmvt_step_of_transversal_dominant` discharges the degenerate case by
`vmvt_step_degen_branch` and reduces the whole step to the transversal-dominant
premise (`J ≤ 4·S₁`) — the `S₁`/Linnik route (R3 + the `p`-adic assembly). -/

/-- **R4, the step reduced to the transversal route.**  Given the exponent range
`b = k(r+1) ≤ E(k,r+1)` and a handler `htrans` for the transversal-dominant case
(`J ≤ 4·Ncount(distinctBox)`), the full one-step bound `VmvtBound k (r+1) x`
holds.  The degenerate-dominant case is discharged internally by
`vmvt_step_degen_branch`; the only carried input is the `S₁`/Linnik route, whose
transversal count is R3. -/
theorem vmvt_step_of_transversal_dominant {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (hk : 2 ≤ k) (hx : 1 ≤ x) (hinj : Function.Injective e)
    (hrange : ((k * (r + 1) : ℕ) : ℝ) ≤ vmvtExp k (r + 1))
    (htrans : (JkI k (k * (r + 1)) x : ℝ)
                ≤ 4 * (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ)
              → VmvtBound k (r + 1) x) :
    VmvtBound k (r + 1) x := by
  have hsplit : JkI k (k * (r + 1)) x
      ≤ 2 * (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e)
             + Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e)) :=
    JkI_le_two_mul_split x e
  rcases le_total (Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e))
                  (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e)) with hle | hle
  · -- transversal-dominant: `J ≤ 4·S₁`
    apply htrans
    have hnat : JkI k (k * (r + 1)) x
        ≤ 4 * Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) := by omega
    exact_mod_cast hnat
  · -- degenerate-dominant: `J ≤ 4·S₂`, discharged by the landed `S₂` branch
    apply vmvt_step_degen_branch x e hk hx hinj hrange
    have hnat : JkI k (k * (r + 1)) x
        ≤ 4 * Ncount k (k * (r + 1)) 0 (degenBox x e) (degenBox x e) := by omega
    exact_mod_cast hnat


end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Transversal2.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# VMVT node R3 — the transversal count factorization (residue/quotient split)

This file ports the **p-adic reduction** of Vaughan PSU Chapter 24, Theorem 24.5
(the transversal case), following the fresh house design
(`docs/exploration/s3-a3-design.md`, "VMVT-R3 DESIGN").  The whole-tuple
`Ncount`/`sig` frame (`Shifted.lean`) has no block decomposition, so we do not
decompose the *frame* — we decompose the **counting map** on the designated
block.

## The three rungs

* **R3-a — the graded-congruence bridge (`residue_distinctModP`,
  `residue_mem_LinnikSol`).**  For a designated `k`-tuple `m : Fin k → ℤ` with
  entries pairwise distinct modulo `p`, the residue tuple `ρ_q = m_q mod p^k`
  (`ZMod (p^k)`) is `DistinctModP`, and — whenever `m`'s graded power sums match
  a target `h` modulo `p^j` — lies in `LinnikSol p k h`.  This is the
  design's "the graded power-sum system at precision `p^j` depends only on `ρ`"
  (the `μ`-contributions carry `p^k ≥ p^j`, but here we bridge the *integer*
  power sums to the `ZMod (p^k)` power sums directly, and the graded congruence
  is exactly `LinnikSol`'s defining condition).

* **R3-b — the fibre bound (`desigFibre_card_le`).**  For a fixed target `h`,
  the number of designated `k`-tuples in `(0,x]^k`, pairwise distinct modulo
  `p`, whose graded power sums match `h`, is at most
  `k!·p^{k(k−1)/2}·(x/p^k + 1)^k`: the residue tuple `ρ` lands in `LinnikSol`
  (`≤ k!·p^{k(k−1)/2}` by the landed `linnik_lemma`), and each residue class
  lifts to at most `x/p^k + 1` values in `(0,x]` (the `μ`-quotient box).  The
  map `m ↦ (ρ, μ)` (residue, quotient) is injective with `m_q` recovered as
  `ρ_q.val + p^k·μ_q`.

## The R3-c residual (flagged, `docs/blueprints/flags.md`)

The full assembly `Ncount(transBox p) ≤ ...·Jk(·, k(r−1))` is **not** landed
here: the source's transversal count `I(p) = Σ_h R₄(h,p)²` reaches the
`p^{k(k−1)/2}`-savings-and-`x/p`-scale-drop form only through a
**Hölder-over-residues** step (PSU 24.5, `I(p) ≤ p^{2rk−2k}·max_a I₁(p,a)`),
which restricts the rest-block coordinates to a single residue class `a mod p`;
*only then* does the designated congruence `(m_i−a)^j ≡ (n_i−a)^j (mod p^j)`
emerge (from the rest becoming `p·u` after the `−a` translation, so its
`j`-th powers carry `p^j`).  The combinatorial `Ncount` frame has no such
residue-class power-mean on counts (it would need `Finset.inner_le_Lp_mul_Lq`
on a residue-class partition, plus the block projection
`Fin (kr) ≃ Fin k ⊕ Fin (k(r−1))`), so R3-c is a design/Fable-tier residual.
The stones R3-a/R3-b — the graded bridge and the fibre count — are the reusable
heart and are landed here in full.
-/

namespace Salt.Vmvt

open Finset

/-! ## R3-a — the graded-congruence bridge (residue map into `LinnikSol`) -/

/-- **R3-a (distinctness descent).**  If the integer entries `m_q` are pairwise
distinct modulo `p`, then their residue tuple `ρ_q = m_q mod p^k` (as elements
of `ZMod (p^k)`) is `DistinctModP` (pairwise distinct modulo `p` in the `val`
encoding). -/
theorem residue_distinctModP {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k)
    (m : Fin k → ℤ) (hdist : ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (m i - m j)) :
    DistinctModP (fun q => ((m q : ℤ) : ZMod (p ^ k))) := by
  intro i j hval
  by_contra hne
  apply hdist i j hne
  -- rewrite `((ρ q).val : ZMod p)` back to `((m q : ℤ) : ZMod p)` via `castHom`
  have key : ∀ q : Fin k,
      (((((m q : ℤ) : ZMod (p ^ k))).val : ℕ) : ZMod p) = ((m q : ℤ) : ZMod p) := by
    intro q
    rw [← castHom_eq_val_cast hk ((m q : ℤ) : ZMod (p ^ k)), map_intCast]
  simp only [key] at hval
  -- `((m i : ℤ) : ZMod p) = ((m j : ℤ) : ZMod p)` ⟹ `p ∣ (m i − m j)`
  have hz : (((m i - m j : ℤ)) : ZMod p) = 0 := by push_cast; rw [hval]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m i - m j) p).mp hz

/-- **R3-a (the bridge).**  If moreover the graded power sums of `m` match a
target `h` modulo `p^{j+1}` for every `j : Fin k`, then the residue tuple lies
in the Linnik solution set `LinnikSol p k h`.  (The graded congruence is exactly
`LinnikSol`'s defining condition; `residue_distinctModP` supplies distinctness.) -/
theorem residue_mem_LinnikSol {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k)
    (m : Fin k → ℤ) (hdist : ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (m i - m j))
    (h : Fin k → ZMod (p ^ k))
    (hcong : ∀ j : Fin k,
      ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1)))
          (∑ q, ((m q : ℤ) : ZMod (p ^ k)) ^ ((j : ℕ) + 1))
        = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j)) :
    (fun q => ((m q : ℤ) : ZMod (p ^ k))) ∈ LinnikSol p k h := by
  rw [mem_LinnikSol]
  exact ⟨residue_distinctModP hk m hdist, hcong⟩

/-! ## R3-b — the fibre bound (Linnik × lifts) -/

/-- The **designated fibre** at target `h`: designated `k`-tuples in `(0,x]^k`,
pairwise distinct modulo `p`, whose graded power sums match `h` modulo
`p^{j+1}`.  This is the object of R3-b's count (the `ρ`-constrained,
`μ`-free block of a single transversal tuple). -/
noncomputable def desigFibre (p k x : ℕ) [NeZero (p ^ k)] (h : Fin k → ZMod (p ^ k)) :
    Finset (Fin k → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => Finset.Ioc (0 : ℤ) (x : ℤ)).filter
    (fun m => (∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (m i - m j)) ∧
      ∀ j : Fin k, ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1)))
          (∑ q, ((m q : ℤ) : ZMod (p ^ k)) ^ ((j : ℕ) + 1))
        = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j))

theorem mem_desigFibre {p k x : ℕ} [NeZero (p ^ k)] {h : Fin k → ZMod (p ^ k)}
    {m : Fin k → ℤ} :
    m ∈ desigFibre p k x h ↔
      (∀ q, m q ∈ Finset.Ioc (0 : ℤ) (x : ℤ)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (m i - m j)) ∧
      ∀ j : Fin k, ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1)))
          (∑ q, ((m q : ℤ) : ZMod (p ^ k)) ^ ((j : ℕ) + 1))
        = ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j) := by
  classical
  unfold desigFibre
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-- **R3-b — the fibre bound.**  For a prime `p > k`, `k ≥ 1`, and any target
`h`, the designated fibre has at most `k!·p^{k(k−1)/2}·(x/p^k + 1)^k` elements:
`linnik_lemma` bounds the residue tuples `ρ`, and each residue class lifts to at
most `x/p^k + 1` values of the quotient `μ` in `(0,x]`. -/
theorem desigFibre_card_le {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpk : k < p)
    (hk : 0 < k) (x : ℕ) (h : Fin k → ZMod (p ^ k)) :
    (desigFibre p k x h).card
      ≤ k.factorial * p ^ (k * (k - 1) / 2) * (x / p ^ k + 1) ^ k := by
  classical
  set μbox : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun _ : Fin k => Finset.Icc 0 (x / p ^ k) with hμboxdef
  -- the injection into `LinnikSol ×ˢ μbox`
  have hcard : (desigFibre p k x h).card ≤ (LinnikSol p k h ×ˢ μbox).card := by
    apply Finset.card_le_card_of_injOn
      (f := fun m => (fun q => ((m q : ℤ) : ZMod (p ^ k)), fun q => (m q).toNat / p ^ k))
    · -- MapsTo
      intro m hm
      rw [Finset.mem_coe, mem_desigFibre] at hm
      obtain ⟨hbox, hdist, hcong⟩ := hm
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨residue_mem_LinnikSol hk m hdist h hcong, ?_⟩
      rw [hμboxdef, Fintype.mem_piFinset]
      intro q
      rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le _, ?_⟩
      apply Nat.div_le_div_right
      have hq := hbox q
      rw [Finset.mem_Ioc] at hq
      exact (Int.toNat_le).mpr hq.2
    · -- InjOn
      intro m hm m' hm' hφe
      rw [Finset.mem_coe, mem_desigFibre] at hm hm'
      obtain ⟨hbox, _, _⟩ := hm
      obtain ⟨hbox', _, _⟩ := hm'
      funext q
      have hpos : 0 < m q := (Finset.mem_Ioc.mp (hbox q)).1
      have hpos' : 0 < m' q := (Finset.mem_Ioc.mp (hbox' q)).1
      have h1 : ((m q : ℤ) : ZMod (p ^ k)) = ((m' q : ℤ) : ZMod (p ^ k)) :=
        congrFun (congrArg Prod.fst hφe) q
      have h2 : (m q).toNat / p ^ k = (m' q).toNat / p ^ k :=
        congrFun (congrArg Prod.snd hφe) q
      -- residues equal ⟹ `.toNat % p^k` equal
      have hcast : ∀ (a : ℤ), 0 ≤ a → ((a : ZMod (p ^ k))) = ((a.toNat : ℕ) : ZMod (p ^ k)) := by
        intro a ha
        conv_lhs => rw [← Int.toNat_of_nonneg ha]
        rw [Int.cast_natCast]
      rw [hcast _ hpos.le, hcast _ hpos'.le] at h1
      have hmod : (m q).toNat % p ^ k = (m' q).toNat % p ^ k := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      -- reconstruct `.toNat` via `mod + p^k * div`
      have hrec : (m q).toNat = (m' q).toNat := by
        have e1 := Nat.mod_add_div (m q).toNat (p ^ k)
        have e2 := Nat.mod_add_div (m' q).toNat (p ^ k)
        rw [hmod, h2] at e1
        omega
      -- both nonneg ⟹ equal as integers
      have : ((m q).toNat : ℤ) = ((m' q).toNat : ℤ) := by rw [hrec]
      rwa [Int.toNat_of_nonneg hpos.le, Int.toNat_of_nonneg hpos'.le] at this
  -- card of the product target
  have hμcard : μbox.card = (x / p ^ k + 1) ^ k := by
    rw [hμboxdef, Fintype.card_piFinset]
    simp [Nat.card_Icc, Finset.prod_const, Finset.card_univ]
  calc (desigFibre p k x h).card
      ≤ (LinnikSol p k h ×ˢ μbox).card := hcard
    _ = (LinnikSol p k h).card * μbox.card := Finset.card_product _ _
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) * (x / p ^ k + 1) ^ k := by
        rw [hμcard]
        gcongr
        exact linnik_lemma p k hp hpk h

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Transversal3.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# VMVT node R3-c — the Hölder-over-residues transversal count (Vaughan PSU 24.5)

This file closes the last design gap before the VMVT induction assembles: the
transversal count `I(p) = Ncount(transBox)` obeys

  `I(p) ≤ p^{2(kr-k)} · x^k · k! · p^{k(k-1)/2} · J_k(k(r-1), (0, x/p+1])`.

Following catch #78 (the pure combinatorial frame provably *cannot* reach this),
the Hölder step is carried on the **integral side** via the landed Fourier
machinery (`integral_setGen_mul_conj` is fully general in the two boxes).

## The six rungs (see the freeze in `docs/exploration/s3-a3-design.md`)

* **c-1** `powerSumEq_sub_const` — translating the whole system by a constant `a`.
* **c-2** the block factorization `setGen(box) = Gdesig · (rest genFun)^{kr-k}`,
  via the transversal reindex `Fin (kr) ≃ Fin k ⊕ Fin (kr-k)` compatible with `e`.
* **c-3** the residue power-mean + `∫/∑` swap.
* **c-4** the mixed Parseval `∫‖Gdesig‖²‖g_a‖^{2b} = Ncount(mixBox a)`.
* **c-5** the fibration bounding `Ncount(mixBox a)`.
* **c-6** the assembly `transBox_Ncount_le`.
-/

namespace Salt.Vmvt

open Finset MeasureTheory
open scoped ComplexConjugate
open Salt.ExpSum

/-! ## c-1 — the system translation (binomial triangular, from `powerSums_translate`) -/

/-- **c-1.**  Power-sum equality is invariant under translating both tuples by a
constant `a`.  Immediate from the landed binomial `powerSums_translate` (the
`i = 0` term `b·(−a)^j` cancels on both sides). -/
theorem powerSumEq_sub_const (k b : ℕ) (a : ℤ) (m n : Fin b → ℤ) :
    PowerSumEq k b m n ↔
      PowerSumEq k b (fun q => m q - a) (fun q => n q - a) := by
  constructor
  · intro h
    have h2 := powerSums_translate (-a) h
    simpa only [← sub_eq_add_neg] using h2
  · intro h
    have h2 := powerSums_translate a h
    simpa only [sub_add_cancel] using h2

/-! ## The designated and mixed boxes -/

/-- The **designated box** `Ddesig`: `k`-tuples in `(0,x]^k` pairwise distinct
modulo `p`.  Its generating function `setGen k k Ddesig` is Vaughan's `Gdesig`. -/
noncomputable def desigBox (k x p : ℕ) : Finset (Fin k → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => Finset.Ioc (0 : ℤ) (x : ℤ)).filter
    (fun md => ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (md i - md j))

theorem mem_desigBox {k x p : ℕ} {md : Fin k → ℤ} :
    md ∈ desigBox k x p ↔
      (∀ i, md i ∈ Finset.Ioc (0 : ℤ) (x : ℤ)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (md i - md j)) := by
  classical
  unfold desigBox
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-- The **mixed box** `mixBox a`: tuples in `(0,x]^{kr}` whose designated block is
distinct modulo `p` and whose every *rest* coordinate is `≡ a (mod p)`. -/
noncomputable def mixBox {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r)) (p : ℕ) (a : ℤ) :
    Finset (Fin (k * r) → ℤ) := by
  classical
  exact (solBox (k * r) x).filter
    (fun m => blockDistinctMod e p m ∧ ∀ q, q ∉ Set.range e → (p : ℤ) ∣ (m q - a))

theorem mem_mixBox {k r : ℕ} {x : ℕ} {e : Fin k → Fin (k * r)} {p : ℕ} {a : ℤ}
    {m : Fin (k * r) → ℤ} :
    m ∈ mixBox x e p a ↔
      (∀ q, m q ∈ Finset.Ioc (0 : ℤ) (x : ℤ)) ∧
      blockDistinctMod e p m ∧ (∀ q, q ∉ Set.range e → (p : ℤ) ∣ (m q - a)) := by
  classical
  unfold mixBox solBox
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-! ## The `setGen`-as-coordinate-product rewrite -/

/-- Any `setGen` is the sum over its tuples of the coordinate-block product
`∏_q gcoord(m q)` (immediate from `setGen_summand_eq_prod`). -/
theorem setGen_eq_sum_prod_gcoord (k b : ℕ) (D : Finset (Fin b → ℤ)) (α : Deg k → ℝ) :
    setGen k b D α = ∑ m ∈ D, ∏ q : Fin b, gcoord k α (m q) := by
  rw [setGen]
  exact Finset.sum_congr rfl (fun m _ => setGen_summand_eq_prod k b m α)

/-! ## c-2 — the transversal reindex `Fin (kr) ≃ Fin k ⊕ {q ∉ range e}` -/

/-- The generic **transversal box** with an arbitrary rest-predicate `P`: tuples in
`(0,x]^{kr}`, designated block distinct modulo `p`, and every rest coordinate
satisfying `P`.  `transBox = transRestBox (P = ⊤)`, `mixBox a = transRestBox
(P = (p ∣ ·−a))`. -/
noncomputable def transRestBox {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r)) (p : ℕ)
    (P : ℤ → Prop) : Finset (Fin (k * r) → ℤ) := by
  classical
  exact (solBox (k * r) x).filter
    (fun m => blockDistinctMod e p m ∧ ∀ q, q ∉ Set.range e → P (m q))

theorem mem_transRestBox {k r : ℕ} {x : ℕ} {e : Fin k → Fin (k * r)} {p : ℕ}
    {P : ℤ → Prop} {m : Fin (k * r) → ℤ} :
    m ∈ transRestBox x e p P ↔
      (∀ q, m q ∈ Finset.Ioc (0 : ℤ) (x : ℤ)) ∧
      blockDistinctMod e p m ∧ (∀ q, q ∉ Set.range e → P (m q)) := by
  classical
  unfold transRestBox solBox
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-- **c-2 (the combinatorial core).**  Reindexing the coordinate-product sum over
`transRestBox` along the transversal split `Fin (kr) ≃ Fin k ⊕ {q ∉ range e}`
factors it as (designated sum) · (rest sum)^{kr−k}. -/
theorem sum_prod_transRestBox {R : Type*} [CommSemiring R] {k r : ℕ}
    (x : ℕ) (g : ℤ → R) (e : Fin k → Fin (k * r)) (he : Function.Injective e)
    (p : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    (∑ m ∈ transRestBox x e p P, ∏ q : Fin (k * r), g (m q))
      = (∑ md ∈ desigBox k x p, ∏ i : Fin k, g (md i))
        * (∑ v ∈ (Finset.Ioc (0 : ℤ) (x : ℤ)).filter P, g v) ^ (k * r - k) := by
  classical
  set B : Finset ℤ := (Finset.Ioc (0 : ℤ) (x : ℤ)).filter P with hBdef
  -- the reindex equiv σ : Fin (kr) ≃ Fin k ⊕ {q ∉ range e}
  set σ : Fin (k * r) ≃ Fin k ⊕ {q : Fin (k * r) // q ∉ Set.range e} :=
    (Equiv.sumCompl (· ∈ Set.range e)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective e he).symm (Equiv.refl _)) with hσdef
  have hσinl : ∀ a : Fin k, σ.symm (Sum.inl a) = e a := by
    intro a; simp [hσdef]
  have hσinr : ∀ b : {q : Fin (k * r) // q ∉ Set.range e},
      σ.symm (Sum.inr b) = (b : Fin (k * r)) := by
    intro b; simp [hσdef]
  have hσinr_notmem : ∀ b : {q : Fin (k * r) // q ∉ Set.range e},
      σ.symm (Sum.inr b) ∉ Set.range e := by
    intro b; rw [hσinr b]; exact b.2
  have hσe : ∀ a : Fin k, σ (e a) = Sum.inl a := by
    intro a; rw [← hσinl a, Equiv.apply_symm_apply]
  have hσcases : ∀ q, q ∉ Set.range e → ∃ b, σ q = Sum.inr b := by
    intro q hq
    rcases hqe : σ q with a | b
    · exact absurd ⟨a, by rw [← hσinl a, ← hqe, Equiv.symm_apply_apply]⟩ hq
    · exact ⟨b, rfl⟩
  -- cardinality of the rest index
  have hcardRange : Fintype.card {q : Fin (k * r) // q ∈ Set.range e} = k := by
    have h := Fintype.card_congr (Equiv.ofInjective e he)
    rw [Fintype.card_fin] at h
    exact h.symm
  have hcardRest : Fintype.card {q : Fin (k * r) // q ∉ Set.range e} = k * r - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardRange]
  -- the rest power as a piFinset sum
  have hpow : ∑ rest ∈ (Fintype.piFinset fun _ : {q : Fin (k * r) // q ∉ Set.range e} => B),
        ∏ b, g (rest b) = (∑ v ∈ B, g v) ^ (k * r - k) := by
    have h := Finset.sum_prod_piFinset
      (ι := {q : Fin (k * r) // q ∉ Set.range e}) B (fun _ b => g b)
    rw [h, Finset.prod_const, Finset.card_univ, hcardRest]
  -- rewrite the RHS as a single sum over the product finset
  have hRHS : (∑ md ∈ desigBox k x p, ∏ i : Fin k, g (md i)) * (∑ v ∈ B, g v) ^ (k * r - k)
      = ∑ mn ∈ (desigBox k x p ×ˢ
          Fintype.piFinset fun _ : {q : Fin (k * r) // q ∉ Set.range e} => B),
          (∏ a, g (mn.1 a)) * (∏ b, g (mn.2 b)) := by
    rw [← hpow, Finset.sum_mul_sum, Finset.sum_product]
  rw [hRHS]
  refine Finset.sum_nbij'
    (fun m => (fun a => m (e a), fun b => m (σ.symm (Sum.inr b))))
    (fun mn => fun q => Sum.elim mn.1 mn.2 (σ q))
    ?_ ?_ ?_ ?_ ?_
  · -- hi : maps into the product box
    intro m hm
    rw [mem_transRestBox] at hm
    obtain ⟨hbox, hdist, hrest⟩ := hm
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [mem_desigBox]
      exact ⟨fun a => hbox (e a), fun i' j' hij => hdist i' j' hij⟩
    · rw [Fintype.mem_piFinset]
      intro b
      rw [hBdef, Finset.mem_filter]
      exact ⟨hbox (σ.symm (Sum.inr b)), hrest (σ.symm (Sum.inr b)) (hσinr_notmem b)⟩
  · -- hj : maps back into transRestBox
    intro mn hmn
    rw [Finset.mem_product, mem_desigBox, Fintype.mem_piFinset] at hmn
    obtain ⟨⟨hmdbox, hmddist⟩, hrest⟩ := hmn
    rw [mem_transRestBox]
    refine ⟨?_, ?_, ?_⟩
    · intro q
      rcases hq : σ q with a | b
      · simpa only [hq, Sum.elim_inl] using hmdbox a
      · have hb := hrest b
        rw [hBdef, Finset.mem_filter] at hb
        simpa only [hq, Sum.elim_inr] using hb.1
    · intro i' j' hij
      change ¬ (p : ℤ) ∣ (Sum.elim mn.1 mn.2 (σ (e i')) - Sum.elim mn.1 mn.2 (σ (e j')))
      rw [hσe i', hσe j', Sum.elim_inl, Sum.elim_inl]
      exact hmddist i' j' hij
    · intro q hq
      obtain ⟨b, hb⟩ := hσcases q hq
      have hbmem := hrest b
      rw [hBdef, Finset.mem_filter] at hbmem
      simpa only [hb, Sum.elim_inr] using hbmem.2
  · -- left_inv
    intro m _
    funext q
    change Sum.elim (fun a => m (e a)) (fun b => m (σ.symm (Sum.inr b))) (σ q) = m q
    rcases hq : σ q with a | b
    · rw [Sum.elim_inl]
      exact congrArg m (by rw [← hσinl a, ← hq, Equiv.symm_apply_apply])
    · rw [Sum.elim_inr]
      exact congrArg m (by rw [← hq, Equiv.symm_apply_apply])
  · -- right_inv
    intro mn _
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · change Sum.elim mn.1 mn.2 (σ (e a)) = mn.1 a
      rw [hσe a, Sum.elim_inl]
    · change Sum.elim mn.1 mn.2 (σ (σ.symm (Sum.inr b))) = mn.2 b
      rw [Equiv.apply_symm_apply, Sum.elim_inr]
  · -- integrand match
    intro m _
    change (∏ q, g (m q)) = (∏ a, g (m (e a))) * ∏ b, g (m (σ.symm (Sum.inr b)))
    have e1 : (∏ a, g (m (e a))) = ∏ a, g (m (σ.symm (Sum.inl a))) :=
      Finset.prod_congr rfl (fun a _ => by rw [hσinl a])
    rw [e1, ← Fintype.prod_sum_type (fun s => g (m (σ.symm s)))]
    exact Fintype.prod_equiv σ _ _ (fun q => by rw [Equiv.symm_apply_apply])

/-- **c-2 (the `setGen` factorization).**  The transversal generating function
factors as `Gdesig · (rest genFun)^{kr−k}`. -/
theorem setGen_transRestBox_factor {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (p : ℕ) (P : ℤ → Prop) [DecidablePred P] (α : Deg k → ℝ) :
    setGen k (k * r) (transRestBox x e p P) α
      = setGen k k (desigBox k x p) α
        * (genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter P) α) ^ (k * r - k) := by
  rw [setGen_eq_sum_prod_gcoord, sum_prod_transRestBox x (gcoord k α) e he p P,
    ← setGen_eq_sum_prod_gcoord, ← genFun_eq_sum_gcoord]

/-- `transBox` is the `P = ⊤` transversal box. -/
theorem transBox_eq_transRestBox {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r)) (p : ℕ) :
    transBox x e p = transRestBox x e p (fun _ => True) := by
  classical
  ext m
  rw [mem_transRestBox]
  unfold transBox solBox
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h => ⟨h.1, h.2, fun _ _ => trivial⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- `mixBox a` is the `P = (p ∣ ·−a)` transversal box. -/
theorem mixBox_eq_transRestBox {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r)) (p : ℕ) (a : ℤ) :
    mixBox x e p a = transRestBox x e p (fun v => (p : ℤ) ∣ (v - a)) := by
  classical
  ext m
  simp only [mem_mixBox, mem_transRestBox]

/-- **The transBox factorization.**  `setGen(transBox) = Gdesig · f^{kr−k}`, with
`f = genFun k (0,x]`. -/
theorem setGen_transBox_factor {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (p : ℕ) (α : Deg k → ℝ) :
    setGen k (k * r) (transBox x e p) α
      = setGen k k (desigBox k x p) α
        * (genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α) ^ (k * r - k) := by
  classical
  rw [transBox_eq_transRestBox, setGen_transRestBox_factor x e he p _ α,
    Finset.filter_true_of_mem (fun v _ => trivial)]

/-- **The mixBox factorization.**  `setGen(mixBox a) = Gdesig · g_a^{kr−k}`, with
`g_a = genFun` over the residue class `a mod p`. -/
theorem setGen_mixBox_factor {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (p : ℕ) (a : ℤ) (α : Deg k → ℝ) :
    setGen k (k * r) (mixBox x e p a) α
      = setGen k k (desigBox k x p) α
        * (genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter (fun v => (p : ℤ) ∣ (v - a))) α)
            ^ (k * r - k) := by
  classical
  rw [mixBox_eq_transRestBox, setGen_transRestBox_factor x e he p _ α]

/-! ## c-3/c-4 support — continuity, integrability, and the residue partition -/

@[fun_prop]
theorem continuous_setGen (k b : ℕ) (D : Finset (Fin b → ℤ)) :
    Continuous (setGen k b D) := by unfold setGen; fun_prop

/-- `‖F_D‖²` is torus-integrable (continuous, bounded by `|D|²`). -/
theorem integrable_norm_setGen_sq (k b : ℕ) (D : Finset (Fin b → ℤ)) :
    Integrable (fun α => ‖setGen k b D α‖ ^ 2) (torusMeasure k) := by
  refine integrable_cont_bdd ((continuous_setGen k b D).norm.pow 2)
    (C := (D.card : ℝ) ^ 2) (fun α => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_setGen_le k b D α) 2

/-- The residue equivalence: `(v : ZMod p) = a ↔ p ∣ (v − a.val)`. -/
theorem cast_eq_iff_dvd_sub {p : ℕ} [NeZero p] (v : ℤ) (a : ZMod p) :
    (v : ZMod p) = a ↔ (p : ℤ) ∣ (v - ((a.val : ℕ) : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id, sub_eq_zero, eq_comm]

/-- **c-3 (the residue partition).**  `f = ∑_{a : ZMod p} g_a`, where `g_a` is the
generating function over the residue class `a mod p` in `(0, x]`. -/
theorem genFun_eq_sum_residue {k : ℕ} (x p : ℕ) [NeZero p] (α : Deg k → ℝ) :
    genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α
      = ∑ a : ZMod p, genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter
          (fun v => (p : ℤ) ∣ (v - ((a.val : ℕ) : ℤ)))) α := by
  classical
  rw [genFun_eq_sum_gcoord,
    ← Finset.sum_fiberwise (Finset.Ioc (0 : ℤ) (x : ℤ)) (fun v => (v : ZMod p)) (gcoord k α)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [genFun_eq_sum_gcoord]
  refine Finset.sum_congr (Finset.filter_congr (fun v _ => ?_)) (fun v _ => rfl)
  exact cast_eq_iff_dvd_sub v a

/-- **c-3 + c-4 (the residue Hölder step).**  `I(p) = Ncount(transBox) ≤
p^{2b−1}·∑_{a} Ncount(mixBox a)`, `b = kr−k`, `a` over residues mod `p`.
The pointwise residue power-mean `‖f‖^{2b} ≤ p^{2b−1}∑‖g_a‖^{2b}` is integrated
against `‖Gdesig‖²` and each mixed term collapsed by Parseval. -/
theorem transBox_Ncount_le_sum_mixBox {k r : ℕ} (x p : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) [NeZero p] (hb : 1 ≤ k * r - k) :
    (Ncount k (k * r) 0 (transBox x e p) (transBox x e p) : ℝ)
      ≤ (p : ℝ) ^ (2 * (k * r - k) - 1)
        * ∑ a : ZMod p, (Ncount k (k * r) 0 (mixBox x e p ((a.val : ℕ) : ℤ))
              (mixBox x e p ((a.val : ℕ) : ℤ)) : ℝ) := by
  classical
  set b := k * r - k with hbdef
  set μ := torusMeasure k with hμ
  -- the pointwise power-mean after factorization
  have hpt : ∀ α : Deg k → ℝ,
      ‖setGen k (k * r) (transBox x e p) α‖ ^ 2
        ≤ (p : ℝ) ^ (2 * b - 1)
          * ∑ a : ZMod p, ‖setGen k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)) α‖ ^ 2 := by
    intro α
    have hT : ‖setGen k (k * r) (transBox x e p) α‖ ^ 2
        = ‖setGen k k (desigBox k x p) α‖ ^ 2
          * ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖ ^ (2 * b) := by
      rw [setGen_transBox_factor x e he p α, norm_mul, mul_pow, norm_pow, ← pow_mul,
        mul_comm b 2]
    have hM : ∀ a : ZMod p, ‖setGen k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)) α‖ ^ 2
        = ‖setGen k k (desigBox k x p) α‖ ^ 2
          * ‖genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter
              (fun v => (p : ℤ) ∣ (v - ((a.val : ℕ) : ℤ)))) α‖ ^ (2 * b) := by
      intro a
      rw [setGen_mixBox_factor x e he p _ α, norm_mul, mul_pow, norm_pow, ← pow_mul,
        mul_comm b 2]
    rw [hT, Finset.sum_congr rfl (fun a _ => hM a), ← Finset.mul_sum, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    -- the honest power-mean `‖f‖^{2b} ≤ p^{2b−1} ∑ ‖g_a‖^{2b}`
    have hf : ‖genFun k (Finset.Ioc (0 : ℤ) (x : ℤ)) α‖
        ≤ ∑ a : ZMod p, ‖genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter
            (fun v => (p : ℤ) ∣ (v - ((a.val : ℕ) : ℤ)))) α‖ := by
      rw [genFun_eq_sum_residue x p α]
      exact norm_sum_le _ _
    have h1 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (ZMod p)))
      (f := fun a => ‖genFun k ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter
          (fun v => (p : ℤ) ∣ (v - ((a.val : ℕ) : ℤ)))) α‖)
      (fun a _ => norm_nonneg _) (2 * b - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * b), Finset.card_univ, ZMod.card] at h1
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hf (2 * b)) h1
  -- integrate the pointwise bound
  have hφint : Integrable (fun α => ‖setGen k (k * r) (transBox x e p) α‖ ^ 2) μ :=
    integrable_norm_setGen_sq k (k * r) (transBox x e p)
  have hψint : Integrable (fun α => (p : ℝ) ^ (2 * b - 1) *
      ∑ a : ZMod p, ‖setGen k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)) α‖ ^ 2) μ :=
    (MeasureTheory.integrable_finset_sum Finset.univ
      (fun a _ => integrable_norm_setGen_sq k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)))).const_mul _
  calc (Ncount k (k * r) 0 (transBox x e p) (transBox x e p) : ℝ)
      = ∫ α, ‖setGen k (k * r) (transBox x e p) α‖ ^ 2 ∂μ :=
        (integral_setGen_normSq k (k * r) (transBox x e p)).symm
    _ ≤ ∫ α, (p : ℝ) ^ (2 * b - 1) *
          ∑ a : ZMod p, ‖setGen k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)) α‖ ^ 2 ∂μ :=
        integral_mono hφint hψint hpt
    _ = (p : ℝ) ^ (2 * b - 1) * ∑ a : ZMod p,
          ∫ α, ‖setGen k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)) α‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finset_sum Finset.univ
          (fun a _ => integrable_norm_setGen_sq k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)))]
    _ = (p : ℝ) ^ (2 * b - 1) * ∑ a : ZMod p,
          (Ncount k (k * r) 0 (mixBox x e p ((a.val : ℕ) : ℤ))
            (mixBox x e p ((a.val : ℕ) : ℤ)) : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl
          (fun a _ => integral_setGen_normSq k (k * r) (mixBox x e p ((a.val : ℕ) : ℤ)))

/-! ## c-5 (v) — the designated pair count `B(p,a)` via Linnik -/

/-- The graded designated-pair predicate: `p^{j+1} ∣ (∑(md−a)^{j+1} − ∑(nd−a)^{j+1})`
for every degree `1 ≤ j+1 ≤ k`.  This is the source's `B(p,a)` membership condition. -/
def gradedCond {k : ℕ} (p : ℕ) (a : ℤ) (md nd : Fin k → ℤ) : Prop :=
  ∀ j : Fin k, (p : ℤ) ^ ((j : ℕ) + 1) ∣
    ((∑ q, (md q - a) ^ ((j : ℕ) + 1)) - (∑ q, (nd q - a) ^ ((j : ℕ) + 1)))

instance {k : ℕ} (p : ℕ) (a : ℤ) (md nd : Fin k → ℤ) : Decidable (gradedCond p a md nd) := by
  unfold gradedCond; infer_instance

/-- **c-5(v), the `nd`-fibre.**  For fixed `md`, the designated `nd`-tuples in
`(0,x]^k` distinct mod `p` satisfying the graded system number `≤ k!·p^{k(k−1)/2}`.
Under `x < p^k` the residue map `nd ↦ (nd−a mod p^k)` is injective, landing in
`LinnikSol`. -/
theorem ndFibre_card_le {k p : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpk : k < p)
    (hk : 0 < k) (x : ℕ) (a : ℤ) (hpx : x < p ^ k) (md : Fin k → ℤ) :
    ((desigBox k x p).filter (fun nd => gradedCond p a md nd)).card
      ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
  classical
  set h : Fin k → ZMod (p ^ k) := fun j => ∑ q, (((md q - a : ℤ)) : ZMod (p ^ k)) ^ ((j : ℕ) + 1)
    with hh
  have hcast : ∀ (t : Fin k → ℤ) (j : Fin k),
      ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1)))
          (∑ q, (((t q - a : ℤ)) : ZMod (p ^ k)) ^ ((j : ℕ) + 1))
        = ((∑ q, (t q - a) ^ ((j : ℕ) + 1) : ℤ) : ZMod (p ^ ((j : ℕ) + 1))) := by
    intro t j
    rw [map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl (fun q _ => by rw [map_pow, map_intCast, Int.cast_pow])
  refine le_trans (Finset.card_le_card_of_injOn
    (fun nd => fun q => (((nd q - a : ℤ)) : ZMod (p ^ k))) ?_ ?_) (linnik_lemma p k hp hpk h)
  · -- MapsTo into `LinnikSol p k h`
    intro nd hnd
    rw [Finset.mem_coe, Finset.mem_filter, mem_desigBox] at hnd
    obtain ⟨⟨_, hdist⟩, hgrad⟩ := hnd
    have hdist' : ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ ((nd i - a) - (nd j - a)) := by
      intro i j hij hc
      exact hdist i j hij (by have he : (nd i - a) - (nd j - a) = nd i - nd j := by ring
                              rwa [he] at hc)
    refine Finset.mem_coe.mpr (mem_LinnikSol.mpr ⟨residue_distinctModP hk _ hdist', fun j => ?_⟩)
    have hL := hcast nd j
    have hR : ZMod.castHom (pow_dvd_pow p j.2) (ZMod (p ^ ((j : ℕ) + 1))) (h j)
        = ((∑ q, (md q - a) ^ ((j : ℕ) + 1) : ℤ) : ZMod (p ^ ((j : ℕ) + 1))) := by
      rw [hh]; exact hcast md j
    rw [hL, hR, eq_comm, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hgrad j
  · -- InjOn: `x < p^k` makes the residue map injective
    intro nd hnd nd' hnd' heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_desigBox] at hnd hnd'
    obtain ⟨⟨hbox, _⟩, _⟩ := hnd
    obtain ⟨⟨hbox', _⟩, _⟩ := hnd'
    funext q
    have hq : (((nd q - a : ℤ)) : ZMod (p ^ k)) = (((nd' q - a : ℤ)) : ZMod (p ^ k)) :=
      congrFun heq q
    have hdvd : ((p : ℤ) ^ k) ∣ (nd q - nd' q) := by
      have h0 : (((nd q - nd' q : ℤ)) : ZMod (p ^ k)) = 0 := by
        rw [show (nd q - nd' q : ℤ) = (nd q - a) - (nd' q - a) by ring]
        push_cast; push_cast at hq; rw [hq]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (nd q - nd' q) (p ^ k)).mp h0
      exact_mod_cast this
    obtain ⟨hb1a, hb1b⟩ := Finset.mem_Ioc.mp (hbox q)
    obtain ⟨hb2a, hb2b⟩ := Finset.mem_Ioc.mp (hbox' q)
    have hlt : (nd q - nd' q).natAbs < ((p : ℤ) ^ k).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
    omega

/-- The designated-pair set `B(p,a)`: pairs `(md, nd)` both in `(0,x]^k` distinct
mod `p` satisfying the graded system. -/
noncomputable def gradedPairs (k x p : ℕ) (a : ℤ) : Finset ((Fin k → ℤ) × (Fin k → ℤ)) := by
  classical
  exact (desigBox k x p ×ˢ desigBox k x p).filter (fun w => gradedCond p a w.1 w.2)

/-- **c-5(v), the `B(p,a)` count.**  `card B(p,a) ≤ x^k · k! · p^{k(k−1)/2}`
(`md` free `≤ x^k`, each `nd`-fibre `≤ k!·p^{k(k−1)/2}` by `ndFibre_card_le`). -/
theorem gradedPairs_card_le {k p : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpk : k < p)
    (hk : 0 < k) (x : ℕ) (a : ℤ) (hpx : x < p ^ k) :
    (gradedPairs k x p a).card ≤ x ^ k * k.factorial * p ^ (k * (k - 1) / 2) := by
  classical
  have hdcard : (desigBox k x p).card ≤ x ^ k := by
    have hsub : desigBox k x p ⊆ Fintype.piFinset fun _ : Fin k => Finset.Ioc (0 : ℤ) (x : ℤ) := by
      intro md hmd; rw [mem_desigBox] at hmd; rw [Fintype.mem_piFinset]; exact hmd.1
    calc (desigBox k x p).card
        ≤ (Fintype.piFinset fun _ : Fin k => Finset.Ioc (0 : ℤ) (x : ℤ)).card :=
          Finset.card_le_card hsub
      _ = x ^ k := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            card_Ioc_zero]
  rw [gradedPairs, Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (t := desigBox k x p)
      (fun w hw => (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1)]
  calc ∑ md ∈ desigBox k x p,
        (((desigBox k x p ×ˢ desigBox k x p).filter (fun w => gradedCond p a w.1 w.2)).filter
          (fun w => w.1 = md)).card
      ≤ ∑ _md ∈ desigBox k x p, k.factorial * p ^ (k * (k - 1) / 2) := by
        refine Finset.sum_le_sum (fun md _ => ?_)
        refine le_trans (Finset.card_le_card_of_injOn (fun w => w.2) ?_ ?_)
          (ndFibre_card_le hp hpk hk x a hpx md)
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hw
          obtain ⟨⟨⟨_, h2⟩, hg⟩, hfst⟩ := hw
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨h2, hfst ▸ hg⟩
        · intro w hw w' hw' he
          rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
          exact Prod.ext (hw.2.trans hw'.2.symm) he
    _ = (desigBox k x p).card * (k.factorial * p ^ (k * (k - 1) / 2)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ x ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) :=
        Nat.mul_le_mul_right _ hdcard
    _ = x ^ k * k.factorial * p ^ (k * (k - 1) / 2) := by ring

/-! ## c-5 (i)–(iv) — the transversal split equiv and the power-sum decomposition -/

/-- The transversal reindex `Fin (kr) ≃ Fin k ⊕ Fin (kr−k)` sending `e i ↦ inl i`. -/
noncomputable def transEquiv {k r : ℕ} (e : Fin k → Fin (k * r)) (he : Function.Injective e) :
    Fin (k * r) ≃ Fin k ⊕ Fin (k * r - k) := by
  classical
  refine (Equiv.sumCompl (· ∈ Set.range e)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective e he).symm (Fintype.equivFinOfCardEq ?_))
  have hcardRange : Fintype.card {q : Fin (k * r) // q ∈ Set.range e} = k := by
    have h := Fintype.card_congr (Equiv.ofInjective e he)
    rw [Fintype.card_fin] at h; exact h.symm
  rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardRange]

theorem transEquiv_symm_inl {k r : ℕ} (e : Fin k → Fin (k * r)) (he : Function.Injective e)
    (a : Fin k) : (transEquiv e he).symm (Sum.inl a) = e a := by
  simp [transEquiv]

theorem transEquiv_symm_inr_notmem {k r : ℕ} (e : Fin k → Fin (k * r)) (he : Function.Injective e)
    (b : Fin (k * r - k)) : (transEquiv e he).symm (Sum.inr b) ∉ Set.range e := by
  rintro ⟨i, hi⟩
  have h1 : transEquiv e he (e i) = Sum.inl i :=
    ((transEquiv e he).symm_apply_eq.mp (transEquiv_symm_inl e he i)).symm
  have h2 : transEquiv e he (e i) = Sum.inr b := by rw [hi, Equiv.apply_symm_apply]
  rw [h1] at h2
  exact Sum.inl_ne_inr h2

/-- **The power-sum split.**  `∑_q (m q)^j` splits over the designated block and the
rest along `transEquiv`. -/
theorem powerSum_split {k r : ℕ} (e : Fin k → Fin (k * r)) (he : Function.Injective e)
    (m : Fin (k * r) → ℤ) (j : ℕ) :
    ∑ q, (m q) ^ j
      = (∑ i, (m (e i)) ^ j) + ∑ i, (m ((transEquiv e he).symm (Sum.inr i))) ^ j := by
  rw [Fintype.sum_equiv (transEquiv e he) (fun q => (m q) ^ j)
        (fun s => (m ((transEquiv e he).symm s)) ^ j)
        (fun q => by simp only [Equiv.symm_apply_apply]),
      Fintype.sum_sum_type]
  congr 1

/-! ## c-5 — the arithmetic-progression `Jk` bound (the `x → x/p` scale drop) -/

/-- **The residue-class `Jk` bound.**  The residue class `{v ∈ (0,x] : v ≡ a (mod p)}`
is an arithmetic progression `{p·w + a%p}`, so by affine invariance and monotonicity
its `J_k` is dominated by that of the base interval `[1, x/p+1]`. -/
theorem Jk_restSet_le {k b : ℕ} (x p : ℕ) (hp : 0 < p) (a : ℤ) :
    Jk k b ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter (fun v => (p : ℤ) ∣ (v - a)))
      ≤ Jk k b (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
  classical
  set r : ℤ := a % (p : ℤ) with hr
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hrnn : 0 ≤ r := Int.emod_nonneg a (by exact_mod_cast hp.ne')
  have hrlt : r < p := Int.emod_lt_of_pos a hpz
  have hsub : (Finset.Ioc (0 : ℤ) (x : ℤ)).filter (fun v => (p : ℤ) ∣ (v - a))
      ⊆ (Finset.Icc (0 : ℤ) ((x / p : ℕ) : ℤ)).image (fun w => (p : ℤ) * w + r) := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_Ioc] at hv
    obtain ⟨⟨hv0, hvx⟩, hdvd⟩ := hv
    have hdva : (p : ℤ) ∣ (a - r) :=
      ⟨a / p, by have := Int.mul_ediv_add_emod a (p : ℤ); rw [hr]; linarith⟩
    have hdvr : (p : ℤ) ∣ (v - r) := by
      have := dvd_add hdvd hdva; rwa [show (v - a) + (a - r) = v - r by ring] at this
    obtain ⟨w, hw⟩ := hdvr
    have hpw_le : (p : ℤ) * w ≤ x := by omega
    have hpw_gt : -(p : ℤ) < (p : ℤ) * w := by omega
    have hwnn : 0 ≤ w := by
      rcases le_or_gt 0 w with h | h
      · exact h
      · have hw1 : w ≤ -1 := by omega
        have hle : (p : ℤ) * w ≤ -(p : ℤ) := by nlinarith [hpz, hw1]
        omega
    have hwle : w ≤ ((x / p : ℕ) : ℤ) := by
      rw [Int.natCast_div, Int.le_ediv_iff_mul_le hpz, mul_comm]; exact hpw_le
    rw [Finset.mem_image]
    exact ⟨w, Finset.mem_Icc.mpr ⟨hwnn, hwle⟩, by omega⟩
  calc Jk k b ((Finset.Ioc (0 : ℤ) (x : ℤ)).filter (fun v => (p : ℤ) ∣ (v - a)))
      ≤ Jk k b ((Finset.Icc (0 : ℤ) ((x / p : ℕ) : ℤ)).image (fun w => (p : ℤ) * w + r)) :=
        Jk_mono hsub
    _ = Jk k b (Finset.Icc (0 : ℤ) ((x / p : ℕ) : ℤ)) :=
        Jk_image_affine k b _ p r (by exact_mod_cast hp.ne')
    _ = Jk k b (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
        rw [← Jk_image_add k b (Finset.Icc (0 : ℤ) ((x / p : ℕ) : ℤ)) 1]
        congr 1
        ext y
        simp only [Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨w, ⟨hw0, hwN⟩, rfl⟩; omega
        · rintro ⟨hy1, hyN⟩; exact ⟨y - 1, ⟨by omega, by omega⟩, by omega⟩

/-- **c-5 (i)–(iv), the designated-pair fibre.**  For fixed designated pair `(md, nd)`,
the pairs `(m,n) ∈ mixBox²` with `m∘e = md`, `n∘e = nd` and equal power sums inject
(via the rest block) into the shifted rest-count, hence number `≤ J_k(k(r−1), [1,x/p+1])`. -/
theorem mixBox_fibre_le {k r p : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (a : ℤ) (hp : 0 < p) (md nd : Fin k → ℤ) :
    ((solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a)).filter
        (fun mn => (fun i => mn.1 (e i)) = md ∧ (fun i => mn.2 (e i)) = nd)).card
      ≤ Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
  classical
  set S : Finset ℤ := (Finset.Ioc (0 : ℤ) (x : ℤ)).filter (fun v => (p : ℤ) ∣ (v - a)) with hS
  set C : ℕ → ℤ := fun j => (∑ i, (nd i) ^ j) - (∑ i, (md i) ^ j) with hC
  have hrec : ∀ (f f' : Fin (k * r) → ℤ), (∀ i, f (e i) = f' (e i)) →
      (∀ i, f ((transEquiv e he).symm (Sum.inr i)) = f' ((transEquiv e he).symm (Sum.inr i))) →
      f = f' := by
    intro f f' hE hR
    funext q
    rcases hq : transEquiv e he q with i | i
    · have hqi : q = e i :=
        ((transEquiv e he).eq_symm_apply.mpr hq).trans (transEquiv_symm_inl e he i)
      rw [hqi]; exact hE i
    · have hqi : q = (transEquiv e he).symm (Sum.inr i) := (transEquiv e he).eq_symm_apply.mpr hq
      rw [hqi]; exact hR i
  refine le_trans (Finset.card_le_card_of_injOn
    (t := solSetN k (k * r - k) C (Fintype.piFinset fun _ : Fin (k * r - k) => S)
            (Fintype.piFinset fun _ : Fin (k * r - k) => S))
    (fun mn => (fun i => mn.1 ((transEquiv e he).symm (Sum.inr i)),
                fun i => mn.2 ((transEquiv e he).symm (Sum.inr i)))) ?_ ?_) ?_
  · -- MapsTo into `solSetN k (k*r-k) C (S^…) (S^…)`
    intro mn hmn
    rw [Finset.mem_coe, Finset.mem_filter, mem_solSetN] at hmn
    obtain ⟨⟨hm1, hm2, hpse⟩, hproj1, hproj2⟩ := hmn
    rw [mem_mixBox] at hm1 hm2
    have he1 : ∀ i, mn.1 (e i) = md i := fun i => congrFun hproj1 i
    have he2 : ∀ i, mn.2 (e i) = nd i := fun i => congrFun hproj2 i
    rw [Finset.mem_coe, mem_solSetN]
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro i; rw [hS, Finset.mem_filter]
      exact ⟨hm1.1 _, hm1.2.2 _ (transEquiv_symm_inr_notmem e he i)⟩
    · rw [Fintype.mem_piFinset]; intro i; rw [hS, Finset.mem_filter]
      exact ⟨hm2.1 _, hm2.2.2 _ (transEquiv_symm_inr_notmem e he i)⟩
    · intro deg hdeg
      have hsplit1 := powerSum_split e he mn.1 deg
      have hsplit2 := powerSum_split e he mn.2 deg
      have hpd := hpse deg hdeg
      simp only [Pi.zero_apply, add_zero] at hpd
      simp only [he1] at hsplit1
      simp only [he2] at hsplit2
      have key : (∑ i, (mn.1 ((transEquiv e he).symm (Sum.inr i))) ^ deg)
          = (∑ i, (mn.2 ((transEquiv e he).symm (Sum.inr i))) ^ deg)
            + ((∑ i, (nd i) ^ deg) - (∑ i, (md i) ^ deg)) := by
        linarith [hsplit1, hsplit2, hpd]
      simpa only [hC] using key
  · -- InjOn
    intro mn hmn mn' hmn' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hmn hmn'
    obtain ⟨_, hp1, hp2⟩ := hmn
    obtain ⟨_, hp1', hp2'⟩ := hmn'
    have hr1 : ∀ i, mn.1 ((transEquiv e he).symm (Sum.inr i))
        = mn'.1 ((transEquiv e he).symm (Sum.inr i)) := fun i => congrFun (congrArg Prod.fst heq) i
    have hr2 : ∀ i, mn.2 ((transEquiv e he).symm (Sum.inr i))
        = mn'.2 ((transEquiv e he).symm (Sum.inr i)) := fun i => congrFun (congrArg Prod.snd heq) i
    refine Prod.ext (hrec mn.1 mn'.1 (fun i => ?_) hr1) (hrec mn.2 mn'.2 (fun i => ?_) hr2)
    · rw [congrFun hp1 i, congrFun hp1' i]
    · rw [congrFun hp2 i, congrFun hp2' i]
  · -- the count bound
    calc (solSetN k (k * r - k) C (Fintype.piFinset fun _ : Fin (k * r - k) => S)
              (Fintype.piFinset fun _ : Fin (k * r - k) => S)).card
        = Ncount k (k * r - k) C (Fintype.piFinset fun _ : Fin (k * r - k) => S)
            (Fintype.piFinset fun _ : Fin (k * r - k) => S) := rfl
      _ ≤ Ncount k (k * r - k) 0 (Fintype.piFinset fun _ : Fin (k * r - k) => S)
            (Fintype.piFinset fun _ : Fin (k * r - k) => S) := Ncount_shift_le k (k * r - k) C _
      _ = Jk k (k * r - k) S := Ncount_zero_eq_Jk k (k * r - k) S
      _ ≤ Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := Jk_restSet_le x p hp a

/-- The `−a` translated power-sum split (beta-reduced form of `powerSum_split`). -/
theorem powerSum_split_sub {k r : ℕ} (e : Fin k → Fin (k * r)) (he : Function.Injective e)
    (m : Fin (k * r) → ℤ) (a : ℤ) (j : ℕ) :
    ∑ q, (m q - a) ^ j
      = (∑ i, (m (e i) - a) ^ j)
        + ∑ i, (m ((transEquiv e he).symm (Sum.inr i)) - a) ^ j :=
  powerSum_split e he (fun q => m q - a) j

/-- **c-5 (i)/(iii), the graded divisibility.**  Every solution pair projects to a
`B(p,a)` designated pair: the rest coordinates `≡ a (mod p)` force the graded
congruence `p^{j+1} ∣ D_{j+1}`. -/
theorem proj_mem_gradedPairs {k r p : ℕ} (x : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (a : ℤ)
    (mn : (Fin (k * r) → ℤ) × (Fin (k * r) → ℤ))
    (hmn : mn ∈ solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a)) :
    ((fun i => mn.1 (e i)), (fun i => mn.2 (e i))) ∈ gradedPairs k x p a := by
  classical
  rw [mem_solSetN] at hmn
  obtain ⟨hm1, hm2, hpse⟩ := hmn
  rw [mem_mixBox] at hm1 hm2
  rw [gradedPairs, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_desigBox]; exact ⟨fun i => hm1.1 _, fun i j hij => hm1.2.1 i j hij⟩
  · rw [mem_desigBox]; exact ⟨fun i => hm2.1 _, fun i j hij => hm2.2.1 i j hij⟩
  · intro j
    set deg := (j : ℕ) + 1 with hdeg_def
    have hdeg : deg ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpe0 : PowerSumEq k (k * r) mn.1 mn.2 := fun d hd => by
      have := hpse d hd; simpa using this
    have hteq : ∑ q, (mn.1 q - a) ^ deg = ∑ q, (mn.2 q - a) ^ deg := by
      have := (powerSumEq_sub_const k (k * r) a mn.1 mn.2).mp hpe0 deg hdeg; simpa using this
    have hs1 := powerSum_split_sub e he mn.1 a deg
    have hs2 := powerSum_split_sub e he mn.2 a deg
    have hDeq : (∑ i, (mn.1 (e i) - a) ^ deg) - (∑ i, (mn.2 (e i) - a) ^ deg)
        = (∑ i, (mn.2 ((transEquiv e he).symm (Sum.inr i)) - a) ^ deg)
          - (∑ i, (mn.1 ((transEquiv e he).symm (Sum.inr i)) - a) ^ deg) := by
      rw [hs1, hs2] at hteq; linarith [hteq]
    have hdvd1 : (p : ℤ) ^ deg ∣ ∑ i, (mn.1 ((transEquiv e he).symm (Sum.inr i)) - a) ^ deg :=
      Finset.dvd_sum fun i _ =>
        pow_dvd_pow_of_dvd (hm1.2.2 _ (transEquiv_symm_inr_notmem e he i)) deg
    have hdvd2 : (p : ℤ) ^ deg ∣ ∑ i, (mn.2 ((transEquiv e he).symm (Sum.inr i)) - a) ^ deg :=
      Finset.dvd_sum fun i _ =>
        pow_dvd_pow_of_dvd (hm2.2.2 _ (transEquiv_symm_inr_notmem e he i)) deg
    change (p : ℤ) ^ deg ∣
      ((∑ q, (mn.1 (e q) - a) ^ deg) - (∑ q, (mn.2 (e q) - a) ^ deg))
    rw [hDeq]
    exact dvd_sub hdvd2 hdvd1

/-- **c-5 (the fibration assembly).**  `Ncount(mixBox a) ≤ card B(p,a) · J_k`, and
`card B(p,a) ≤ x^k·k!·p^{k(k−1)/2}`, giving the `x → x/p` scale-drop bound. -/
theorem mixBox_Ncount_le {k r p : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpk : k < p) (hk : 0 < k)
    (x : ℕ) (e : Fin k → Fin (k * r)) (he : Function.Injective e) (a : ℤ) (hpx : x < p ^ k) :
    Ncount k (k * r) 0 (mixBox x e p a) (mixBox x e p a)
      ≤ x ^ k * k.factorial * p ^ (k * (k - 1) / 2)
        * Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
  classical
  have hproj : ∀ mn ∈ solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a),
      ((fun i => mn.1 (e i)), (fun i => mn.2 (e i))) ∈ gradedPairs k x p a :=
    fun mn hmn => proj_mem_gradedPairs x e he a mn hmn
  rw [Ncount, Finset.card_eq_sum_card_fiberwise hproj]
  calc ∑ w ∈ gradedPairs k x p a,
        ((solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a)).filter
          (fun mn => ((fun i => mn.1 (e i)), (fun i => mn.2 (e i))) = w)).card
      ≤ ∑ _w ∈ gradedPairs k x p a,
          Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        have heqf : ((solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a)).filter
              (fun mn => ((fun i => mn.1 (e i)), (fun i => mn.2 (e i))) = w))
            = ((solSetN k (k * r) 0 (mixBox x e p a) (mixBox x e p a)).filter
              (fun mn => (fun i => mn.1 (e i)) = w.1 ∧ (fun i => mn.2 (e i)) = w.2)) := by
          ext mn; simp only [Finset.mem_filter, Prod.ext_iff]
        rw [heqf]
        exact mixBox_fibre_le x e he a hp.pos w.1 w.2
    _ = (gradedPairs k x p a).card
          * Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ x ^ k * k.factorial * p ^ (k * (k - 1) / 2)
          * Jk k (k * r - k) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) :=
        Nat.mul_le_mul_right _ (gradedPairs_card_le hp hpk hk x a hpx)

/-! ## c-6 — the frozen assembly (THE INDUCTION UNLOCKS) -/

/-- **c-6 (THE FROZEN TARGET).**  The transversal count `I(p) = Ncount(transBox)`
obeys the VMVT-inductive bound
`I(p) ≤ p^{2(kr)−2k}·x^k·k!·p^{k(k−1)/2}·J_k(k(r−1), [1, x/p+1])`.
Chains c-3/c-4 (`transBox_Ncount_le_sum_mixBox`) with c-5 (`mixBox_Ncount_le`),
the `a`-sum bounded by `p ×` the uniform c-5 bound. -/
theorem transBox_Ncount_le {k r : ℕ} (x p : ℕ) (e : Fin k → Fin (k * r))
    (he : Function.Injective e) (hp : p.Prime) (hkp : k < p) (hk : 0 < k) (hr : 1 ≤ r)
    (hpx : x < p ^ k) :
    Ncount k (k * r) 0 (transBox x e p) (transBox x e p)
      ≤ p ^ (2 * (k * r) - 2 * k) * (x ^ k * k.factorial * p ^ (k * (k - 1) / 2))
        * Jk k (k * (r - 1)) (Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1)) := by
  classical
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  set I : Finset ℤ := Finset.Icc (1 : ℤ) (((x / p : ℕ) : ℤ) + 1) with hI
  have hkrk : k * r - k = k * (r - 1) := by
    cases r with
    | zero => omega
    | succ s => rw [Nat.succ_sub_one, Nat.mul_succ]; omega
  rcases lt_or_ge r 2 with hr2 | hr2
  · -- r = 1: the rest block is empty, `mixBox = transBox`
    have hr1 : r = 1 := by omega
    have hsurj : ∀ q : Fin (k * r), q ∈ Set.range e := by
      intro q
      have hcard : Fintype.card (Fin k) = Fintype.card (Fin (k * r)) := by
        rw [Fintype.card_fin, Fintype.card_fin, hr1, Nat.mul_one]
      exact ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he, hcard⟩).surjective q
    have hmt : mixBox x e p 0 = transBox x e p := by
      ext m; rw [mem_mixBox]; unfold transBox solBox
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun q hq => absurd (hsurj q) hq⟩⟩
    have hmb := mixBox_Ncount_le hp hkp hk x e he 0 hpx
    rw [hmt, ← hI, hkrk] at hmb
    have hE1 : 2 * (k * r) - 2 * k = 0 := by rw [hr1, Nat.mul_one]; omega
    have hE2 : k * (r - 1) = 0 := by simp [hr1]
    rw [hE2] at hmb
    rw [hE1, hE2, pow_zero, one_mul]
    exact hmb
  · -- r ≥ 2: the honest residue-Hölder chain
    have hb : 1 ≤ k * r - k := by rw [hkrk]; exact Nat.mul_pos hk (by omega)
    have hb2 : 1 ≤ 2 * (k * r - k) := by omega
    set B0 : ℕ := x ^ k * k.factorial * p ^ (k * (k - 1) / 2) * Jk k (k * r - k) I with hB0
    have huni : ∀ a : ZMod p,
        (Ncount k (k * r) 0 (mixBox x e p (a.val : ℤ)) (mixBox x e p (a.val : ℤ)) : ℝ)
          ≤ (B0 : ℝ) := by
      intro a; rw [hB0]; exact_mod_cast mixBox_Ncount_le hp hkp hk x e he (a.val : ℤ) hpx
    have hsum : (∑ a : ZMod p,
          (Ncount k (k * r) 0 (mixBox x e p (a.val : ℤ)) (mixBox x e p (a.val : ℤ)) : ℝ))
        ≤ (p : ℝ) * (B0 : ℝ) := by
      calc (∑ a : ZMod p,
              (Ncount k (k * r) 0 (mixBox x e p (a.val : ℤ)) (mixBox x e p (a.val : ℤ)) : ℝ))
          ≤ ∑ _a : ZMod p, (B0 : ℝ) := Finset.sum_le_sum (fun a _ => huni a)
        _ = (p : ℝ) * (B0 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hfin : (Ncount k (k * r) 0 (transBox x e p) (transBox x e p) : ℝ)
        ≤ (p : ℝ) ^ (2 * (k * r - k)) * (B0 : ℝ) := by
      have hR := transBox_Ncount_le_sum_mixBox x p e he hb
      calc (Ncount k (k * r) 0 (transBox x e p) (transBox x e p) : ℝ)
          ≤ (p : ℝ) ^ (2 * (k * r - k) - 1)
              * (∑ a : ZMod p,
                  (Ncount k (k * r) 0 (mixBox x e p (a.val : ℤ))
                    (mixBox x e p (a.val : ℤ)) : ℝ)) := hR
        _ ≤ (p : ℝ) ^ (2 * (k * r - k) - 1) * ((p : ℝ) * (B0 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (p : ℝ) ^ (2 * (k * r - k)) * (B0 : ℝ) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hb2]
    have hnat : Ncount k (k * r) 0 (transBox x e p) (transBox x e p)
        ≤ p ^ (2 * (k * r - k)) * B0 := by exact_mod_cast hfin
    calc Ncount k (k * r) 0 (transBox x e p) (transBox x e p)
        ≤ p ^ (2 * (k * r - k)) * B0 := hnat
      _ = p ^ (2 * (k * r) - 2 * k) * (x ^ k * k.factorial * p ^ (k * (k - 1) / 2))
            * Jk k (k * (r - 1)) I := by
          rw [hB0, show 2 * (k * r - k) = 2 * (k * r) - 2 * k by omega, hkrk, ← mul_assoc]

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/StepFull.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — the transversal-dominant (`S₁`) step (VMVT node R4-`S₁`)

This file closes the transversal branch of the one-step Linnik–Karatsuba
recursion, feeding `vmvt_step_of_transversal_dominant` (`Step.lean`) with the
quantitative bound produced by `transBox_Ncount_le` (`Transversal3.lean`), the
IH, and the prime pigeonhole.

## The collector (the load-bearing exponent bookkeeping — PROVEN here)

One Linnik step at level `r+1` produces, per transversal prime `p`,
`Ncount(D₄(p)) ≤ p^{2kr}·(x^k·k!·p^{k(k−1)/2})·J_k(x/p+1, kr)`
(`transBox_Ncount_le`).  Consuming the IH `J_k(x/p+1, kr) ≤ D(k,r)·(x/p+1)^{E(k,r)}`
and collecting the `p`-powers into `x`-powers, the residual **prime** exponent is
`B(k,r) = 2kr + k(k−1)/2 − E(k,r) = k² − η(k,r) ∈ [½k², k²)` (`vmvtResid_eq`),
and the `x`-exponent lands **exactly** on `E(k,r+1)` (`collector_rpow`, keyed to
the kernel-verified `vmvtExp_succ`):

  `x^k · p^{2kr + k(k−1)/2} · (x/p)^{E(k,r)} = (p/x^{1/k})^{B(k,r)} · x^{E(k,r+1)}`.

The leftover constant `(p/x^{1/k})^{B}` is `≤ 2^{k²}·(1+1/x^{1/k})^{k²}` for
`p ∈ (x^{1/k}, 2·x^{1/k}]`, and in the large-`x` regime `(1+tiny)^{k²} ≤ √3`, so
the per-step constant fits under `C₀(k) = k⁶·k!·2^{k²}·3` (the `#P² ≤ ¼k⁶` prime
count fills the `k⁶`, the two `√3` corrections fill the `3`).
-/

namespace Salt.Vmvt

open Finset

/-! ## The collector arithmetic (pure `ℝ`, keyed to `vmvtExp_succ`) -/

/-- The residual prime exponent `B(k,r) = k² − η(k,r)` produced by one Linnik
step (it lands in `[½k², k²)` since `η(k,r) ∈ (0, ½k²]`). -/
noncomputable def vmvtResidExp (k r : ℕ) : ℝ := (k : ℝ) ^ 2 - vmvtEta k r

/-- **The exponent step-difference.** `E(k,r+1) = E(k,r) + (2k − η(k,r)/k)`. -/
theorem vmvtExp_step_diff (k r : ℕ) (hk : (k : ℝ) ≠ 0) :
    vmvtExp k (r + 1) = vmvtExp k r + (2 * (k : ℝ) - vmvtEta k r / (k : ℝ)) := by
  unfold vmvtExp
  rw [vmvtEta_succ]
  push_cast
  field_simp
  ring

/-- **The residual-exponent identity (the collector's heart).**
`2kr + k(k−1)/2 − E(k,r) = k² − η(k,r) = B(k,r)`. -/
theorem vmvtResid_eq (k r : ℕ) :
    2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 - vmvtExp k r = vmvtResidExp k r := by
  unfold vmvtExp vmvtResidExp
  ring

/-- The collector's `x`-exponent identity: `k + B(k,r)/k + E(k,r) = E(k,r+1)`. -/
theorem vmvt_collect_exp (k r : ℕ) (hk : (k : ℝ) ≠ 0) :
    (k : ℝ) + vmvtResidExp k r / (k : ℝ) + vmvtExp k r = vmvtExp k (r + 1) := by
  rw [vmvtExp_step_diff k r hk]
  unfold vmvtResidExp
  field_simp
  ring

/-- **The collector identity (rpow form).**  The load-bearing exponent
rearrangement of one Linnik step: the `x`-freedom `x^k`, the combined `p`-power
`p^{2kr + k(k−1)/2}`, and the IH box `(x/p)^{E(k,r)}` collect into the residual
constant `(p/x^{1/k})^{B(k,r)}` times exactly `x^{E(k,r+1)}`. -/
theorem collector_rpow (xr pr : ℝ) (hx : 0 < xr) (hp : 0 < pr) (k r : ℕ)
    (hk : (k : ℝ) ≠ 0) :
    xr ^ (k : ℝ) * pr ^ (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2)
        * (xr / pr) ^ (vmvtExp k r)
      = (pr / xr ^ ((1 : ℝ) / (k : ℝ))) ^ (vmvtResidExp k r) * xr ^ (vmvtExp k (r + 1)) := by
  set N : ℝ := 2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 with hN
  set E : ℝ := vmvtExp k r with hE
  set B : ℝ := vmvtResidExp k r with hB
  set t : ℝ := xr ^ ((1 : ℝ) / (k : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx _
  have hNE : N - E = B := vmvtResid_eq k r
  have hexp : (k : ℝ) + E = vmvtExp k (r + 1) - B / (k : ℝ) := by
    have h := vmvt_collect_exp k r hk; rw [← hB] at h; linarith [h]
  have hL : xr ^ (k : ℝ) * pr ^ N * (xr / pr) ^ E = pr ^ B * xr ^ ((k : ℝ) + E) := by
    rw [← hNE, Real.div_rpow hx.le hp.le, Real.rpow_sub hp, Real.rpow_add hx]
    field_simp
  have htB : t ^ B = xr ^ (B / (k : ℝ)) := by
    rw [ht, ← Real.rpow_mul hx.le]; congr 1; ring
  have hR : (pr / t) ^ B * xr ^ (vmvtExp k (r + 1)) = pr ^ B * xr ^ ((k : ℝ) + E) := by
    rw [Real.div_rpow hp.le ht0.le, htB, hexp, Real.rpow_sub hx]
    field_simp
  rw [hL, hR]

/-! ## The IH-consumption bridge (`Jk` on the residue interval `= JkI`) -/

/-- `Finset.Icc (1:ℤ) N = Finset.Ioc (0:ℤ) N` — the residue interval is the
`JkI` interval object. -/
lemma Icc_one_eq_Ioc_zero (N : ℤ) : Finset.Icc (1 : ℤ) N = Finset.Ioc (0 : ℤ) N := by
  ext z; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- **The residue-box `J_k` is the interval `J_k` at scale `x/p+1`.**  The
`transBox_Ncount_le` output `J_k(Icc 1 (⌊x/p⌋+1))` is `JkI k b (⌊x/p⌋+1)`, the
inductive-hypothesis object at the dropped scale. -/
lemma Jk_Icc_eq_JkI (k b : ℕ) (M : ℕ) :
    Jk k b (Finset.Icc (1 : ℤ) ((M : ℤ) + 1)) = JkI k b (M + 1) := by
  unfold JkI
  rw [Icc_one_eq_Ioc_zero]
  norm_num

/-! ## The per-prime transcription (R3 output + IH, faithful) -/

/-- **The per-prime transversal bound, IH consumed.**  `transBox_Ncount_le` at
level `r+1` (rest block `k·r`), with the interval `J_k` rewritten to `JkI` at the
dropped scale `⌊x/p⌋+1` and the inductive hypothesis `hIH` substituted, gives the
per-prime bound in `ℝ`, still carrying the raw `p`-powers and the residue box. -/
theorem transBox_le_ih {k r : ℕ} (x p : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (he : Function.Injective e) (hp : p.Prime) (hkp : k < p) (hk : 0 < k)
    (hpx : x < p ^ k)
    (hIH : (JkI k (k * r) (x / p + 1) : ℝ)
             ≤ vmvtConst k r * ((x / p + 1 : ℕ) : ℝ) ^ (vmvtExp k r)) :
    (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ)
      ≤ (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * ((x : ℝ) ^ k * (k.factorial : ℝ)
          * (p : ℝ) ^ (k * (k - 1) / 2))
        * (vmvtConst k r * ((x / p + 1 : ℕ) : ℝ) ^ (vmvtExp k r)) := by
  have hnat := transBox_Ncount_le (k := k) (r := r + 1) x p e he hp hkp hk (by omega) hpx
  rw [Nat.add_sub_cancel, Jk_Icc_eq_JkI] at hnat
  have hcast : (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ)
      ≤ (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * ((x : ℝ) ^ k * (k.factorial : ℝ)
          * (p : ℝ) ^ (k * (k - 1) / 2)) * (JkI k (k * r) (x / p + 1) : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans ?_
  exact mul_le_mul_of_nonneg_left hIH (by positivity)

/-! ## The scale `y = ⌈x^{1/k}⌉₊` (the transversal-prime interval anchor) -/

/-- The scale `y = ⌈x^{1/k}⌉₊`: the least integer with `y^k ≥ x`. -/
noncomputable def vmvtScale (k x : ℕ) : ℕ := ⌈(x : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌉₊

/-- `x^{1/k} ≤ y` (the ceiling is above). -/
lemma rpow_le_scale {k x : ℕ} : (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (vmvtScale k x : ℝ) :=
  Nat.le_ceil _

/-- `x ≤ y^k`: the scale's `k`-th power dominates `x`. -/
lemma le_scale_pow {k x : ℕ} (hk : 0 < k) : x ≤ (vmvtScale k x) ^ k := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (k : ℕ) ≤ (vmvtScale k x : ℝ) ^ (k : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) rpow_le_scale k
  rw [← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) k, ← Real.rpow_mul hx0,
    one_div_mul_cancel hk0, Real.rpow_one] at h1
  have h2 : (x : ℝ) ≤ ((vmvtScale k x) ^ k : ℕ) := by rw [Nat.cast_pow]; exact h1
  exact_mod_cast h2

/-- `y < x^{1/k} + 1` (the ceiling is within one). -/
lemma scale_lt {k x : ℕ} : (vmvtScale k x : ℝ) < (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + 1 :=
  Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `1 ≤ x^{1/k}` for `x ≥ 1` (the anchor is `≥ 1`). -/
lemma one_le_rpow_scale {k x : ℕ} (hx : 1 ≤ x) : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  apply Real.one_le_rpow (by exact_mod_cast hx)
  positivity

/-! ## Sign facts for the exponent `E(k,r)` -/

/-- `0 ≤ η(k,r)`: the decay term is nonnegative (`1 − 1/k ≥ 0` for `k ≥ 1`). -/
lemma vmvtEta_nonneg {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 0 ≤ vmvtEta k r := by
  unfold vmvtEta
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase0 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hk1
  positivity

/-- **`k ≤ E(k,r)` for `r ≥ 1`.**  The exponent is at least `k` (hence positive):
`E(k,1) = k` and the step-difference `2k − η/k ≥ 0` keeps it non-decreasing. -/
theorem vmvtExp_ge_k {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) : (k : ℝ) ≤ vmvtExp k r := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  induction r, hr using Nat.le_induction with
  | base => rw [vmvtExp_one k hk0]
  | succ n hn ih =>
    rw [vmvtExp_step_diff k n hk0]
    have hη : vmvtEta k n ≤ (1 / 2) * (k : ℝ) * ((k : ℝ) - 1) := vmvtEta_le (by omega) hn
    have hη0 : 0 ≤ vmvtEta k n := vmvtEta_nonneg (by omega) n
    have hstep : 0 ≤ 2 * (k : ℝ) - vmvtEta k n / (k : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hkpos]; nlinarith [hη, hkpos]
    linarith [ih, hstep]

/-- `0 ≤ E(k,r)` for `r ≥ 1`, `k ≥ 2`. -/
lemma vmvtExp_nonneg {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) : 0 ≤ vmvtExp k r := by
  have := vmvtExp_ge_k hk hr
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  linarith

/-! ## The collector applied: the bracket bound and the regime constant -/

lemma cast_choose2 {k : ℕ} (hk : 1 ≤ k) :
    ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hdvd : 2 ∣ k * (k - 1) := by
    have h := Nat.even_mul_succ_self (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    rw [mul_comm]
    exact h.two_dvd
  rw [Nat.cast_div hdvd (by norm_num)]
  rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  norm_num

lemma cast_N1 (k r : ℕ) : ((2 * (k * (r + 1)) - 2 * k : ℕ) : ℝ) = 2 * (k : ℝ) * (r : ℝ) := by
  rw [show 2 * (k * (r + 1)) - 2 * k = 2 * k * r by ring_nf; omega]
  push_cast; ring

/-- **The bracket bound.**  The collector `collector_rpow` applied through the
IH-box `+1` correction: the raw `x^k·p^{2kr+k(k−1)/2}·(⌊x/p⌋+1)^{E(k,r)}` product
is `≤ (p/x^{1/k})^{B}·(1+p/x)^{E(k,r)}·x^{E(k,r+1)}`. -/
theorem bracket_le {k r : ℕ} (x p : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hx1 : 1 ≤ x) (hp1 : 1 ≤ p) :
    (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
        * (((x / p : ℕ) : ℝ) + 1) ^ (vmvtExp k r)
      ≤ ((p : ℝ) / (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (vmvtResidExp k r)
        * (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r) * (x : ℝ) ^ (vmvtExp k (r + 1)) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEr0 : 0 ≤ vmvtExp k r := vmvtExp_nonneg hk hr
  set Er : ℝ := vmvtExp k r with hErdef
  have hcomb : (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
      = (x : ℝ) ^ (k : ℝ)
        * (p : ℝ) ^ (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2) := by
    rw [show (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
          = (x : ℝ) ^ k * ((p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (p : ℝ) ^ (k * (k - 1) / 2))
          by ring, ← pow_add]
    rw [← Real.rpow_natCast (x : ℝ) k, ← Real.rpow_natCast (p : ℝ)
        (2 * (k * (r + 1)) - 2 * k + k * (k - 1) / 2)]
    congr 2
    push_cast [cast_N1 k r, cast_choose2 (by omega : 1 ≤ k)]
    ring
  have hdivle : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) := Nat.cast_div_le
  have hfac : (x : ℝ) / (p : ℝ) + 1 = ((x : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (x : ℝ)) := by
    field_simp
  have hbase0 : (0 : ℝ) ≤ ((x / p : ℕ) : ℝ) + 1 := by positivity
  have hcorr : (((x / p : ℕ) : ℝ) + 1) ^ Er
      ≤ ((x : ℝ) / (p : ℝ)) ^ Er * (1 + (p : ℝ) / (x : ℝ)) ^ Er := by
    calc (((x / p : ℕ) : ℝ) + 1) ^ Er
        ≤ ((x : ℝ) / (p : ℝ) + 1) ^ Er :=
          Real.rpow_le_rpow hbase0 (by linarith [hdivle]) hEr0
      _ = (((x : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (x : ℝ))) ^ Er := by rw [hfac]
      _ = ((x : ℝ) / (p : ℝ)) ^ Er * (1 + (p : ℝ) / (x : ℝ)) ^ Er :=
          Real.mul_rpow (by positivity) (by positivity)
  have hcollect := collector_rpow (x : ℝ) (p : ℝ) hx0 hp0 k r hk0
  calc (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
        * (((x / p : ℕ) : ℝ) + 1) ^ Er
      = ((x : ℝ) ^ (k : ℝ)
          * (p : ℝ) ^ (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2))
          * (((x / p : ℕ) : ℝ) + 1) ^ Er := by rw [hcomb]
    _ ≤ ((x : ℝ) ^ (k : ℝ)
          * (p : ℝ) ^ (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2))
          * (((x : ℝ) / (p : ℝ)) ^ Er * (1 + (p : ℝ) / (x : ℝ)) ^ Er) := by
        apply mul_le_mul_of_nonneg_left hcorr; positivity
    _ = ((x : ℝ) ^ (k : ℝ)
          * (p : ℝ) ^ (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2)
          * ((x : ℝ) / (p : ℝ)) ^ Er) * (1 + (p : ℝ) / (x : ℝ)) ^ Er := by ring
    _ = ((p : ℝ) / (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (vmvtResidExp k r)
          * (x : ℝ) ^ (vmvtExp k (r + 1)) * (1 + (p : ℝ) / (x : ℝ)) ^ Er := by
        rw [hErdef, hcollect]
    _ = ((p : ℝ) / (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (vmvtResidExp k r)
          * (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r) * (x : ℝ) ^ (vmvtExp k (r + 1)) := by
        rw [hErdef]; ring

/-- `(1+u)^E ≤ exp(u·E)` for `u ≥ 0`, `E ≥ 0`.  The regime-correction workhorse. -/
lemma one_add_rpow_le_exp {u E : ℝ} (hu : 0 ≤ u) (hE : 0 ≤ E) :
    (1 + u) ^ E ≤ Real.exp (u * E) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc (1 + u) ^ E ≤ (Real.exp u) ^ E := Real.rpow_le_rpow (by linarith) h1 hE
    _ = Real.exp (u * E) := by rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]

/-- `0 ≤ B(k,r)`: the residual prime exponent is nonnegative (`η ≤ ½k(k−1) < k²`). -/
lemma vmvtResidExp_nonneg {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    0 ≤ vmvtResidExp k r := by
  unfold vmvtResidExp
  have hη := vmvtEta_le (k := k) (r := r) (by omega) hr
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [hη]

/-- `B(k,r) ≤ k²`: the residual prime exponent never exceeds `k²` (`η ≥ 0`). -/
lemma vmvtResidExp_le {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : vmvtResidExp k r ≤ (k : ℝ) ^ 2 := by
  unfold vmvtResidExp
  have := vmvtEta_nonneg (k := k) (by omega) r
  linarith

/-- **The per-step constant bound (the regime analysis).**  In the large-`x`
regime `x^{1/k} ≥ k² + 4·E(k,r)`, with `p ≤ 2y` (`y = ⌈x^{1/k}⌉₊`), the leftover
`(p/x^{1/k})^{B}·(1+p/x)^{E(k,r)}` fits under `2^{k²}·3`.  The `(1+1/t)^{k²}` and
`(1+p/x)^{E}` corrections combine to `exp((k²+4E)/t) ≤ e < 3`. -/
theorem correction_le {k r : ℕ} (x p : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hx1 : 1 ≤ x)
    (hp1 : 1 ≤ p) (hp_le : (p : ℝ) ≤ 2 * (vmvtScale k x : ℝ))
    (hreg : (k : ℝ) ^ 2 + 4 * vmvtExp k r ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :
    ((p : ℝ) / (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (vmvtResidExp k r)
        * (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r)
      ≤ (2 : ℝ) ^ (k ^ 2) * 3 := by
  set t : ℝ := (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) with htdef
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (1 : ℝ) ≤ t := one_le_rpow_scale hx1
  have ht0 : (0 : ℝ) < t := by linarith
  have hEr0 : 0 ≤ vmvtExp k r := vmvtExp_nonneg hk hr
  have hB0 : 0 ≤ vmvtResidExp k r := vmvtResidExp_nonneg hk hr
  have hBk : vmvtResidExp k r ≤ (k : ℝ) ^ 2 := vmvtResidExp_le hk r
  have htk : t ^ (k : ℕ) = (x : ℝ) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hk0, Real.rpow_one]
  have hscale : (vmvtScale k x : ℝ) < t + 1 := scale_lt
  have hpb : (p : ℝ) ≤ 2 * (t + 1) := by nlinarith [hp_le, hscale]
  have hpt : (p : ℝ) / t ≤ 2 + 2 / t := by
    rw [div_le_iff₀ ht0]
    have he : (2 + 2 / t) * t = 2 * t + 2 := by field_simp
    rw [he]; linarith [hpb]
  have h1le : (1 : ℝ) ≤ 2 + 2 / t := by
    have h2t : (0 : ℝ) ≤ 2 / t := by positivity
    linarith
  have hF1 : ((p : ℝ) / t) ^ (vmvtResidExp k r)
      ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2) * Real.exp ((k : ℝ) ^ 2 / t) := by
    calc ((p : ℝ) / t) ^ (vmvtResidExp k r)
        ≤ (2 + 2 / t) ^ (vmvtResidExp k r) := Real.rpow_le_rpow (by positivity) hpt hB0
      _ ≤ (2 + 2 / t) ^ ((k : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le h1le hBk
      _ = (2 : ℝ) ^ ((k : ℝ) ^ 2) * (1 + 1 / t) ^ ((k : ℝ) ^ 2) := by
          rw [show (2 : ℝ) + 2 / t = 2 * (1 + 1 / t) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2) * Real.exp ((1 / t) * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_add_rpow_le_exp (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) ^ 2) * Real.exp ((k : ℝ) ^ 2 / t) := by
          rw [div_mul_eq_mul_div, one_mul]
  have hpx4 : (p : ℝ) / (x : ℝ) ≤ 4 / t := by
    rw [div_le_div_iff₀ hx0 ht0]
    have hp4t : (p : ℝ) ≤ 4 * t := by nlinarith [hp_le, hscale, ht1]
    have htt : t ^ 2 ≤ t ^ (k : ℕ) := pow_le_pow_right₀ ht1 hk
    rw [pow_two] at htt
    nlinarith [hp4t, htt, htk, ht0]
  have hF2 : (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r) ≤ Real.exp (4 * vmvtExp k r / t) := by
    calc (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r)
        ≤ Real.exp (((p : ℝ) / (x : ℝ)) * vmvtExp k r) := one_add_rpow_le_exp (by positivity) hEr0
      _ ≤ Real.exp ((4 / t) * vmvtExp k r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpx4 hEr0)
      _ = Real.exp (4 * vmvtExp k r / t) := by rw [div_mul_eq_mul_div]
  have hkey : Real.exp ((k : ℝ) ^ 2 / t) * Real.exp (4 * vmvtExp k r / t) ≤ 3 := by
    rw [← Real.exp_add]
    have hsum : (k : ℝ) ^ 2 / t + 4 * vmvtExp k r / t ≤ 1 := by
      rw [← add_div, div_le_one ht0]; linarith [hreg]
    calc Real.exp ((k : ℝ) ^ 2 / t + 4 * vmvtExp k r / t) ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum
      _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h2cast : (2 : ℝ) ^ ((k : ℝ) ^ 2) = (2 : ℝ) ^ (k ^ 2) := by
    rw [show ((k : ℝ) ^ 2) = ((k ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  calc ((p : ℝ) / t) ^ (vmvtResidExp k r) * (1 + (p : ℝ) / (x : ℝ)) ^ (vmvtExp k r)
      ≤ ((2 : ℝ) ^ ((k : ℝ) ^ 2) * Real.exp ((k : ℝ) ^ 2 / t)) * Real.exp (4 * vmvtExp k r / t) :=
        mul_le_mul hF1 hF2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (2 : ℝ) ^ ((k : ℝ) ^ 2)
          * (Real.exp ((k : ℝ) ^ 2 / t) * Real.exp (4 * vmvtExp k r / t)) := by ring
    _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2) * 3 := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (2 : ℝ) ^ (k ^ 2) * 3 := by rw [h2cast]

/-! ## The per-prime regime bound (R3 + IH + collector + constant, glued) -/

/-- `0 ≤ D(k,r)`. -/
lemma vmvtConst_nonneg (k r : ℕ) : 0 ≤ vmvtConst k r := by
  unfold vmvtConst vmvtC0; positivity

/-- **The per-prime transversal bound, closed.**  Combining `transBox_le_ih`
(R3 + IH), `bracket_le` (the collector), and `correction_le` (the regime
constant), each transversal prime `p ∈ (y, 2y]` contributes
`Ncount(D₄(p)) ≤ k!·D(k,r)·(2^{k²}·3)·x^{E(k,r+1)}` in the large-`x` regime. -/
theorem transBox_le_const {k r : ℕ} (x p : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (he : Function.Injective e) (hp : p.Prime) (hkp : k < p) (hk : 2 ≤ k)
    (hpx : x < p ^ k) (hx1 : 1 ≤ x) (hr : 1 ≤ r)
    (hp_le : (p : ℝ) ≤ 2 * (vmvtScale k x : ℝ))
    (hreg : (k : ℝ) ^ 2 + 4 * vmvtExp k r ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    (hIH : (JkI k (k * r) (x / p + 1) : ℝ)
             ≤ vmvtConst k r * ((x / p + 1 : ℕ) : ℝ) ^ (vmvtExp k r)) :
    (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ)
      ≤ (k.factorial : ℝ) * vmvtConst k r * ((2 : ℝ) ^ (k ^ 2) * 3)
        * (x : ℝ) ^ (vmvtExp k (r + 1)) := by
  have hp1 : 1 ≤ p := hp.pos
  have h1 := transBox_le_ih x p e he hp hkp (by omega) hpx hIH
  have hcast_xp : ((x / p + 1 : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast_xp] at h1
  refine h1.trans ?_
  have hbr := bracket_le (k := k) (r := r) x p hk hr hx1 hp1
  have hcorr := correction_le (k := k) (r := r) x p hk hr hx1 hp1 hp_le hreg
  have hxE : (0 : ℝ) ≤ (x : ℝ) ^ (vmvtExp k (r + 1)) := Real.rpow_nonneg (by positivity) _
  have hbracket_bound :
      (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
          * (((x / p : ℕ) : ℝ) + 1) ^ (vmvtExp k r)
        ≤ ((2 : ℝ) ^ (k ^ 2) * 3) * (x : ℝ) ^ (vmvtExp k (r + 1)) :=
    hbr.trans (mul_le_mul_of_nonneg_right hcorr hxE)
  have hfacnn : (0 : ℝ) ≤ (k.factorial : ℝ) * vmvtConst k r := by
    have := vmvtConst_nonneg k r; positivity
  calc (p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k)
          * ((x : ℝ) ^ k * (k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2))
          * (vmvtConst k r * (((x / p : ℕ) : ℝ) + 1) ^ (vmvtExp k r))
      = (k.factorial : ℝ) * vmvtConst k r
          * ((p : ℝ) ^ (2 * (k * (r + 1)) - 2 * k) * (x : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)
              * (((x / p : ℕ) : ℝ) + 1) ^ (vmvtExp k r)) := by ring
    _ ≤ (k.factorial : ℝ) * vmvtConst k r
          * (((2 : ℝ) ^ (k ^ 2) * 3) * (x : ℝ) ^ (vmvtExp k (r + 1))) :=
        mul_le_mul_of_nonneg_left hbracket_bound hfacnn
    _ = (k.factorial : ℝ) * vmvtConst k r * ((2 : ℝ) ^ (k ^ 2) * 3)
          * (x : ℝ) ^ (vmvtExp k (r + 1)) := by ring

/-! ## The large-`x` transversal step (sum over the pigeonhole prime set)

The transversal branch: select a **`k`-bounded** prime subset
`P₀ ⊆ {p ∈ (y, 2y] : prime}` of size `n₀ = ⌊k²(k−1)/2⌋+1` (just over the
pigeonhole threshold), so `#P₀² ≤ ¼k⁶` fits under `C₀`'s `k⁶`.  The pigeonhole
`distinctBox_le_card_mul_sum` gives `S₁ ≤ #P₀·∑_p Ncount(D₄(p))`, each term is
`transBox_le_const`, and the double `#P₀` folds into `k⁶`. -/

/-- The prime-count budget for the `k`-bounded transversal set:
`k²(k−1) < 2n₀` (pigeonhole surplus) and `4n₀² ≤ k⁶` (fits under `C₀`). -/
lemma n0_bounds {k : ℕ} (hk : 2 ≤ k) :
    k * k * (k - 1) < 2 * (k * k * (k - 1) / 2 + 1) ∧
    4 * (k * k * (k - 1) / 2 + 1) ^ 2 ≤ k ^ 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have he : (j + 2) - 1 = j + 1 := by omega
  rw [he]
  refine ⟨by omega, ?_⟩
  have hm : (j + 2) * (j + 2) * (j + 1) + 2 ≤ (j + 2) ^ 3 := by nlinarith [Nat.zero_le j]
  have hle : 2 * ((j + 2) * (j + 2) * (j + 1) / 2 + 1) ≤ (j + 2) ^ 3 := by omega
  calc 4 * ((j + 2) * (j + 2) * (j + 1) / 2 + 1) ^ 2
      = (2 * ((j + 2) * (j + 2) * (j + 1) / 2 + 1)) ^ 2 := by ring
    _ ≤ ((j + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = (j + 2) ^ 6 := by ring

/-- `m < 2C ⟹ ⌊m/2⌋+1 ≤ C` (the pigeonhole subset-size arithmetic). -/
lemma card_ge_of_pig {m C : ℕ} (h : m < 2 * C) : m / 2 + 1 ≤ C := by omega

/-- **The large-`x` transversal step.**  Given the pigeonhole prime supply in
`(y, 2y]` (`y = ⌈x^{1/k}⌉₊`), the large-`x` regime `x^{1/k} ≥ k²+4E(k,r)`, and the
inductive hypothesis at every dropped scale, one Linnik–Karatsuba step lands
`VmvtBound k (r+1) x`.  The degenerate `S₂` case is handled internally by
`vmvt_step_of_transversal_dominant`; the transversal `S₁` case is closed by the
per-prime `transBox_le_const` summed over the `k`-bounded set `P₀`, whose `#P₀²`
folds into `C₀`'s `k⁶`. -/
theorem vmvt_step_transversal_large {k r : ℕ} (x : ℕ) (e : Fin k → Fin (k * (r + 1)))
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hinj : Function.Injective e)
    (hrange : ((k * (r + 1) : ℕ) : ℝ) ≤ vmvtExp k (r + 1)) (hx1 : 1 ≤ x)
    (hyk : k ≤ vmvtScale k x) (hy2 : 2 ≤ vmvtScale k x)
    (hpig : k * k * (k - 1)
      < 2 * ((Finset.Ioc (vmvtScale k x) (2 * vmvtScale k x)).filter Nat.Prime).card)
    (hreg : (k : ℝ) ^ 2 + 4 * vmvtExp k r ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    (hIH : ∀ x', 1 ≤ x' → VmvtBound k r x') :
    VmvtBound k (r + 1) x := by
  classical
  refine vmvt_step_of_transversal_dominant x e hk hx1 hinj hrange (fun htransdom => ?_)
  set y := vmvtScale k x with hy
  obtain ⟨n0lt, n0sq⟩ := n0_bounds hk
  have hpigy : k * k * (k - 1)
      < 2 * ((Finset.Ioc y (2 * y)).filter Nat.Prime).card := by rw [hy]; exact hpig
  have hn0card : k * k * (k - 1) / 2 + 1
      ≤ ((Finset.Ioc y (2 * y)).filter Nat.Prime).card := card_ge_of_pig hpigy
  obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq hn0card
  have hP0prime : ∀ p ∈ P0, p.Prime := fun p hp => (Finset.mem_filter.mp (hP0sub hp)).2
  have hP0mem : ∀ p ∈ P0, p ∈ Finset.Ioc y (2 * y) :=
    fun p hp => (Finset.mem_filter.mp (hP0sub hp)).1
  have hP0gt : ∀ p ∈ P0, y < p := fun p hp => (Finset.mem_Ioc.mp (hP0mem p hp)).1
  have hP0le : ∀ p ∈ P0, p ≤ 2 * y := fun p hp => (Finset.mem_Ioc.mp (hP0mem p hp)).2
  have hP0pig : k * k * (k - 1) < 2 * P0.card := by rw [hP0card]; exact n0lt
  have hyx : x ≤ y ^ k := le_scale_pow (by omega)
  -- the pigeonhole covering (nat), cast to ℝ
  have hcov := distinctBox_le_card_mul_sum (k := k) (r := r + 1) x y e hy2 hyx P0
    hP0prime hP0gt hP0pig
  -- the uniform per-prime constant K
  set D : ℝ := vmvtConst k r with hDdef
  set K : ℝ := (k.factorial : ℝ) * D * ((2 : ℝ) ^ (k ^ 2) * 3) * (x : ℝ) ^ (vmvtExp k (r + 1))
    with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef, hDdef]
    have := vmvtConst_nonneg k r
    positivity
  have hper : ∀ p ∈ P0, (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ) ≤ K := by
    intro p hp
    have hpp := hP0prime p hp
    have hkp : k < p := lt_of_le_of_lt hyk (hP0gt p hp)
    have hxp : x < p ^ k := by
      have h1 : y ^ k < p ^ k := Nat.pow_lt_pow_left (hP0gt p hp) (by omega)
      omega
    have hp_le : (p : ℝ) ≤ 2 * (vmvtScale k x : ℝ) := by
      have := hP0le p hp; rw [← hy]; exact_mod_cast this
    have hIHp := hIH (x / p + 1) (Nat.le_add_left 1 (x / p))
    rw [VmvtBound] at hIHp
    exact transBox_le_const x p e hinj hpp hkp hk hxp hx1 hr hp_le hreg hIHp
  -- sum bound: ∑_p Ncount ≤ #P₀·K
  have hsum : (∑ p ∈ P0, (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ))
      ≤ (P0.card : ℝ) * K := by
    calc (∑ p ∈ P0, (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ))
        ≤ ∑ _p ∈ P0, K := Finset.sum_le_sum hper
      _ = (P0.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
  -- S₁ ≤ #P₀²·K
  have hS1 : (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ)
      ≤ (P0.card : ℝ) ^ 2 * K := by
    have hcovR : (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ)
        ≤ (P0.card : ℝ) * ∑ p ∈ P0,
            (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ) := by
      calc (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ)
          ≤ ((P0.card * ∑ p ∈ P0,
              Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℕ) : ℝ) := by
            exact_mod_cast hcov
        _ = (P0.card : ℝ) * ∑ p ∈ P0,
              (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ) := by push_cast; ring
    calc (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ)
        ≤ (P0.card : ℝ) * ∑ p ∈ P0,
            (Ncount k (k * (r + 1)) 0 (transBox x e p) (transBox x e p) : ℝ) := hcovR
      _ ≤ (P0.card : ℝ) * ((P0.card : ℝ) * K) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (P0.card : ℝ) ^ 2 * K := by ring
  -- fold #P₀² into k⁶ and conclude
  have h4sq : (4 : ℝ) * (P0.card : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := by
    rw [hP0card]
    have : (4 : ℝ) * ((k * k * (k - 1) / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ ((k ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast n0sq
    push_cast at this ⊢; linarith [this]
  rw [VmvtBound, vmvtConst_succ, ← hDdef]
  calc (JkI k (k * (r + 1)) x : ℝ)
      ≤ 4 * (Ncount k (k * (r + 1)) 0 (distinctBox x e) (distinctBox x e) : ℝ) := htransdom
    _ ≤ 4 * ((P0.card : ℝ) ^ 2 * K) := by linarith [hS1]
    _ = (4 * (P0.card : ℝ) ^ 2) * ((k.factorial : ℝ) * ((2 : ℝ) ^ (k ^ 2) * 3))
          * (D * (x : ℝ) ^ (vmvtExp k (r + 1))) := by rw [hKdef]; ring
    _ ≤ (k : ℝ) ^ 6 * ((k.factorial : ℝ) * ((2 : ℝ) ^ (k ^ 2) * 3))
          * (D * (x : ℝ) ^ (vmvtExp k (r + 1))) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4sq (by positivity))
        rw [hDdef]; have := vmvtConst_nonneg k r; positivity
    -- re-grade: the old fixed value `k⁶·k!·2^{k²}·3` fits under `vmvtC0 = k^{8k²}`
    _ ≤ vmvtC0 k * (D * (x : ℝ) ^ (vmvtExp k (r + 1))) := by
        have hbridge := old_c0_le hk
        have hDx : (0 : ℝ) ≤ D * (x : ℝ) ^ (vmvtExp k (r + 1)) := by
          rw [hDdef]; have := vmvtConst_nonneg k r; positivity
        have hrw : (k : ℝ) ^ 6 * ((k.factorial : ℝ) * ((2 : ℝ) ^ (k ^ 2) * 3))
            = (k : ℝ) ^ 6 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) * 3 := by ring
        rw [hrw]
        exact mul_le_mul_of_nonneg_right hbridge hDx
    _ = vmvtC0 k * D * (x : ℝ) ^ (vmvtExp k (r + 1)) := by ring

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Summit.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — THE SUMMIT (VMVT-R5b)

The medium-`x` trivial branch and the induction scaffolding for the full
Vinogradov Mean Value Theorem, atop the re-graded constant `vmvtC0 k = k^{24k²}`
(`MeanValue.lean`, VMVT-R5b re-grade) and the large-`x` transversal step
`vmvt_step_transversal_large` (`StepFull.lean`).

## Contents

* `JkI_crude` — the crude count `J_k(x, b) ≤ x^{2b}` (solutions ⊆ box × box).
* `vmvtEta_ge` — the Bernoulli lower bound `η(k,r) ≥ ½k² − ½kr`
  (`one_add_mul_le_pow` at `a = −1/k`).
* `b_le_vmvtExp` — the range side lemma `k·r ≤ E(k,r)` (discrete induction,
  `f(r+1) − f(r) = k − η/k ≥ 0`).
* `vmvt_trivial_branch` — the medium-`x` branch: for `x ≤ Xmed k r = k^{24·max(k,r)}`,
  the crude `x^{2kr}` bound already gives `VmvtBound k r x` under the re-graded
  `C₀`, via the deficit split `½k(k+1) − η ≤ min(k², kr)` and
  `max(k,r)·min(k²,kr) ≤ r·k²`.

## Stone 3 (`vmvt`, THE SUMMIT INDUCTION): CLOSED in `Summit2.lean` (VMVT-SUMMIT-2)

The R5b flag (the `k`-independent, non-explicit prime-supply threshold
`y₀ = max(⌈e^{6K}⌉, 1280000)` of `primes_in_Ioc_ge`) is repaired by the effective
interval count `primes_in_Ioc_eff` (`PrimeEff.lean`, Erdős/Bertrand central-binomial
route, threshold `y₁ ≤ 2²⁴`) and the SUMMIT-2 re-grade to `C₀ = k^{24k²}` above.
The induction `vmvt` and its pigeonhole re-supply `exists_transversal_prime_set'`
live in `Summit2.lean`; the two-arm bridge `Xmed = k^{24·max(k,r)} ≥ Y'(k)^k` clears
at `k ≥ 2`. -/

namespace Salt.Vmvt

open Finset

/-! ## The re-graded constant in closed power form -/

/-- `D(k,r) = (C₀ k)^r = k^{24k²r}` with the re-graded `vmvtC0 k = k^{24k²}`. -/
lemma vmvtConst_eq (k r : ℕ) : vmvtConst k r = (k : ℝ) ^ (24 * k ^ 2 * r) := by
  unfold vmvtConst vmvtC0
  rw [← pow_mul]

/-! ## The crude count `J_k(x, b) ≤ x^{2b}` -/

/-- **The crude count.**  `J_k(x, b) ≤ x^{2b}`: the solution set is a subset of
`box^b × box^b` with `|box| = |(0,x]| = x`, so its cardinality is `≤ x^b·x^b`. -/
theorem JkI_crude (k b x : ℕ) : JkI k b x ≤ x ^ (2 * b) := by
  have hAcard : (Finset.Ioc (0 : ℤ) (x : ℤ)).card = x := card_Ioc_zero x
  have hle : JkI k b x
      ≤ (Fintype.piFinset fun _ : Fin b => Finset.Ioc (0 : ℤ) (x : ℤ)).card
        * (Fintype.piFinset fun _ : Fin b => Finset.Ioc (0 : ℤ) (x : ℤ)).card := by
    unfold JkI Jk solSet
    rw [← Finset.card_product]
    exact Finset.card_filter_le _ _
  refine hle.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset_const, hAcard, ← pow_add, ← two_mul]

/-! ## The Bernoulli lower bound on `η` -/

/-- **The Bernoulli lower bound.**  `η(k,r) = ½k²(1−1/k)^r ≥ ½k² − ½kr`, from
`(1 − 1/k)^r ≥ 1 − r/k` (`one_add_mul_le_pow` at `a = −1/k`). -/
theorem vmvtEta_ge {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (1 / 2) * (k : ℝ) ^ 2 - (1 / 2) * (k : ℝ) * (r : ℝ) ≤ vmvtEta k r := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk0
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hH : (-2 : ℝ) ≤ -1 / (k : ℝ) := by
    rw [neg_div]
    have h1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hkR
    linarith
  have hber := one_add_mul_le_pow hH r
  have he1 : (1 : ℝ) + (-1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by ring
  have he2 : (1 : ℝ) + (r : ℝ) * (-1 / (k : ℝ)) = 1 - (r : ℝ) / (k : ℝ) := by
    ring
  rw [he1, he2] at hber
  unfold vmvtEta
  have hk2 : (0 : ℝ) ≤ (1 / 2) * (k : ℝ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hber hk2
  have heq : (1 / 2) * (k : ℝ) ^ 2 - (1 / 2) * (k : ℝ) * (r : ℝ)
      = (1 / 2) * (k : ℝ) ^ 2 * (1 - (r : ℝ) / (k : ℝ)) := by
    field_simp
  rw [heq]
  exact hmul

/-! ## The range side lemma `k·r ≤ E(k,r)` (the `hrange` input) -/

/-- **The range bound.**  `k·r ≤ E(k,r)` for `k ≥ 2`, `r ≥ 1` (equality at `r = 1`).
Discrete induction: `f(r) = E(k,r) − k·r` has `f(1) = 0` and step-difference
`f(r+1) − f(r) = k − η(k,r)/k ≥ 0` (since `η(k,r) ≤ ½k(k−1) < k²`). -/
theorem b_le_vmvtExp {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    ((k * r : ℕ) : ℝ) ≤ vmvtExp k r := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  induction r, hr using Nat.le_induction with
  | base =>
    rw [vmvtExp_one k hk0]
    exact le_of_eq (by push_cast; ring)
  | succ n hn ih =>
    rw [vmvtExp_step_diff k n hk0]
    have hη : vmvtEta k n ≤ (1 / 2) * (k : ℝ) * ((k : ℝ) - 1) :=
      vmvtEta_le (k := k) (r := n) (by omega) hn
    have hstep : (k : ℝ) ≤ 2 * (k : ℝ) - vmvtEta k n / (k : ℝ) := by
      have hηk : vmvtEta k n / (k : ℝ) ≤ (k : ℝ) := by
        rw [div_le_iff₀ hkpos]; nlinarith [hη, hkpos]
      linarith [hηk]
    have hcast : ((k * (n + 1) : ℕ) : ℝ) = ((k * n : ℕ) : ℝ) + (k : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith [ih, hstep]

/-! ## The medium-`x` threshold and the trivial branch -/

/-- The medium-`x` threshold `Xmed k r = k^{24·max(k,r)}`.  Below it the crude count
already gives `VmvtBound` under the re-graded `C₀ = k^{24k²}`. -/
noncomputable def Xmed (k r : ℕ) : ℕ := k ^ (24 * max k r)

/-- **The trivial (medium-`x`) branch.**  For `x ≤ Xmed k r = k^{24·max(k,r)}` the
crude count `J_k(x, kr) ≤ x^{2kr}` already lands `VmvtBound k r x`.  The deficit
`2kr − E(k,r) = ½k(k+1) − η(k,r)` is `≤ min(k², kr)` (from `η ≥ 0` and the
Bernoulli `η ≥ ½k² − ½kr`), and `max(k,r)·min(k²,kr) ≤ r·k²` (case split), so
`x^{deficit} ≤ k^{24·max(k,r)·deficit} ≤ k^{24rk²} = D(k,r)`. -/
theorem vmvt_trivial_branch {k r x : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hxmed : x ≤ Xmed k r) : VmvtBound k r x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hxR1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxR0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hxmed' : x ≤ k ^ (24 * max k r) := hxmed
  -- the crude count, in ℝ, as an rpow
  have hcrudeN : JkI k (k * r) x ≤ x ^ (2 * (k * r)) := JkI_crude k (k * r) x
  have hcrude : (JkI k (k * r) x : ℝ) ≤ (x : ℝ) ^ ((2 * (k * r) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hcrudeN
  set E : ℝ := vmvtExp k r with hEdef
  set D : ℝ := ((2 * (k * r) : ℕ) : ℝ) - E with hDdef
  have hDform : D = (1 / 2) * (k : ℝ) * ((k : ℝ) + 1) - vmvtEta k r := by
    rw [hDdef, hEdef]; unfold vmvtExp; push_cast; ring
  have hη0 : 0 ≤ vmvtEta k r := vmvtEta_nonneg (k := k) (by omega) r
  have hηle : vmvtEta k r ≤ (1 / 2) * (k : ℝ) * ((k : ℝ) - 1) :=
    vmvtEta_le (k := k) (r := r) (by omega) hr
  have hηge : (1 / 2) * (k : ℝ) ^ 2 - (1 / 2) * (k : ℝ) * (r : ℝ) ≤ vmvtEta k r :=
    vmvtEta_ge (k := k) (by omega) r
  have hD0 : 0 ≤ D := by rw [hDform]; nlinarith [hηle, hk1R]
  have hDksq : D ≤ (k : ℝ) ^ 2 := by rw [hDform]; nlinarith [hη0, hk1R, hkpos]
  have hDkr : D ≤ (k : ℝ) * (r : ℝ) := by
    rw [hDform]; nlinarith [hηge, hkpos, hrR1]
  have hxmedR : (x : ℝ) ≤ (k : ℝ) ^ ((24 * max k r : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc (x : ℝ) ≤ ((k ^ (24 * max k r) : ℕ) : ℝ) := by exact_mod_cast hxmed'
      _ = (k : ℝ) ^ (24 * max k r) := by push_cast; ring
  -- x^deficit ≤ D(k,r)
  have hkey : (x : ℝ) ^ D ≤ vmvtConst k r := by
    have h1 : (x : ℝ) ^ D ≤ ((k : ℝ) ^ ((24 * max k r : ℕ) : ℝ)) ^ D :=
      Real.rpow_le_rpow (by positivity) hxmedR hD0
    have h2 : ((k : ℝ) ^ ((24 * max k r : ℕ) : ℝ)) ^ D
        = (k : ℝ) ^ (((24 * max k r : ℕ) : ℝ) * D) := by
      rw [← Real.rpow_mul (by positivity)]
    rw [h2] at h1
    refine h1.trans ?_
    rw [vmvtConst_eq, ← Real.rpow_natCast (k : ℝ) (24 * k ^ 2 * r)]
    apply Real.rpow_le_rpow_of_exponent_le hk1R
    rw [show ((24 * max k r : ℕ) : ℝ) = 24 * ((max k r : ℕ) : ℝ) by push_cast; ring,
      show ((24 * k ^ 2 * r : ℕ) : ℝ) = 24 * (k : ℝ) ^ 2 * (r : ℝ) by push_cast; ring]
    rcases le_total r k with hrk | hkr
    · have hmax : (max k r : ℕ) = k := by omega
      rw [hmax]; nlinarith [hDkr, hkpos]
    · have hmax : (max k r : ℕ) = r := by omega
      rw [hmax]; nlinarith [hDksq, hrR1]
  -- assemble
  unfold VmvtBound
  rw [← hEdef]
  calc (JkI k (k * r) x : ℝ)
      ≤ (x : ℝ) ^ ((2 * (k * r) : ℕ) : ℝ) := hcrude
    _ = (x : ℝ) ^ (E + D) := by congr 1; rw [hDdef]; ring
    _ = (x : ℝ) ^ E * (x : ℝ) ^ D := Real.rpow_add hxR0 E D
    _ ≤ (x : ℝ) ^ E * vmvtConst k r :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg (le_of_lt hxR0) E)
    _ = vmvtConst k r * (x : ℝ) ^ E := by ring

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/PrimeEff.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The effective interval prime count (Erdős/Bertrand central-binomial route)

`primes_in_Ioc_eff` : there is an EXPLICIT threshold `y₁ ≤ 2^24` with
`y / (8 log y) ≤ #{p prime : y < p ≤ 2y}` for all `y ≥ y₁`.

This is the VMVT-SUMMIT-2 repair of catch #102: `primes_in_Ioc_ge`
(`PrimeCount.lean`) proves the same shape but only above a `k`-INDEPENDENT,
NON-EXPLICIT threshold `y₀ = max(⌈e^{6K}⌉, 1280000)` (`K` the unbounded SW/PNT
error constant), so no fixed-power trivial branch can bridge to it.  Here the
threshold is a pure explicit number (`2^22`), with no `e^{6K}` term.

## Route (the elementary Erdős argument)

Let `P = ∏_{y < p ≤ 2y} p`.  The central binomial `C(2y, y) = centralBinom y`
factors into three prime blocks:
* primes `p ≤ √(2y)`: each `p^{e_p} ≤ 2y`, count `≤ √(2y)`, block `≤ (2y)^{√(2y)}`;
* primes `√(2y) < p ≤ 2y/3`: `e_p ≤ 1`, block `≤ primorial(2y/3) ≤ 4^{2y/3}`;
* primes `2y/3 < p ≤ y`: `e_p = 0`; primes `y < p ≤ 2y`: `e_p ≤ 1`, block `≤ P`.

So `centralBinom y ≤ (2y)^{√(2y)}·4^{2y/3}·P`, while `P ≤ (2y)^{count}` and
`4^y < y·centralBinom y` (`four_pow_lt_mul_centralBinom`).  Taking logs and using
`log(2y) ≤ 1.1 log y` (`y ≥ 2^10`) and `10 log(2y) ≤ √(2y)` (`2y ≥ 2560000`)
yields `count ≥ y/(8 log y)` with comfortable margin.

No `sorry`, no `native_decide`, no new axioms.
-/

open Nat Finset

namespace Salt.Vmvt

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsx
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-! ## The nested-sqrt log bound (explicit, no PNT constant) -/

/-- **`10·log u ≤ √u` for `u ≥ 2560000`.**  Nested square roots: with `s₁ = √u`,
`s₂ = √s₁`, one has `log u = 2 log s₁ ≤ 4 s₂` (`log_le_two_sqrt`) and `√u = s₂²`,
reducing to `40 ≤ s₂ = u^{1/4}`, i.e. `u ≥ 40⁴ = 2560000`.  This is the sole
analytic input and it carries NO existential constant. -/
lemma ten_log_le_sqrt {u : ℝ} (hu : 2560000 ≤ u) : 10 * Real.log u ≤ Real.sqrt u := by
  have hu0 : (0 : ℝ) < u := by linarith
  set s1 := Real.sqrt u with hs1
  set s2 := Real.sqrt s1 with hs2
  have hs1nn : 0 ≤ s1 := Real.sqrt_nonneg u
  have hs2nn : 0 ≤ s2 := Real.sqrt_nonneg s1
  have hs2sq : s2 * s2 = s1 := Real.mul_self_sqrt hs1nn
  have hs1sq : s1 * s1 = u := Real.mul_self_sqrt hu0.le
  have hs1ge : (1600 : ℝ) ≤ s1 := by
    have h2 : Real.sqrt (2560000 : ℝ) = 1600 := by
      rw [show (2560000 : ℝ) = 1600 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    calc (1600 : ℝ) = Real.sqrt 2560000 := h2.symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
      _ = s1 := hs1.symm
  have hs2ge : (40 : ℝ) ≤ s2 := by
    have h2 : Real.sqrt (1600 : ℝ) = 40 := by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    calc (40 : ℝ) = Real.sqrt 1600 := h2.symm
      _ ≤ Real.sqrt s1 := Real.sqrt_le_sqrt hs1ge
      _ = s2 := hs2.symm
  have hs1pos : 0 < s1 := by linarith
  have hlogs1 : Real.log s1 ≤ 2 * s2 := by
    have h := log_le_two_sqrt hs1pos; rw [← hs2] at h; linarith
  have hlogu : Real.log u ≤ 4 * s2 := by
    have hlt : Real.log u = 2 * Real.log s1 := by
      rw [← hs1sq, Real.log_mul (ne_of_gt hs1pos) (ne_of_gt hs1pos)]; ring
    rw [hlt]; linarith
  calc 10 * Real.log u ≤ 10 * (4 * s2) := by linarith
    _ = 40 * s2 := by ring
    _ ≤ s2 * s2 := by nlinarith only [hs2nn, hs2ge]
    _ = s1 := hs2sq

/-! ## The three-block decomposition of the central binomial coefficient -/

/-- **Small + middle blocks.**  The prime factors `p ≤ 2n/3` of `centralBinom n`
contribute `≤ (2n)^{√(2n)}·4^{2n/3}` (Erdős: primes `≤ √(2n)` each `≤ 2n` and are
`≤ √(2n)` in number; primes `√(2n) < p ≤ 2n/3` appear to the first power, product
`≤ primorial(2n/3) ≤ 4^{2n/3}`).  This mirrors the no-prime-free part of
`Nat.centralBinom_le_of_no_bertrand_prime`. -/
lemma centralBinom_small_block (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := by omega
  rw [← Finset.prod_filter_of_ne (p := Nat.Prime)
        (fun q _ hne => by
          by_contra hnp
          exact hne (by rw [Nat.factorization_eq_zero_of_not_prime _ hnp, Nat.pow_zero]))]
  rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.filter Nat.Prime (Finset.range (2 * n / 3 + 1))) (· ≤ Nat.sqrt (2 * n))]
  apply Nat.mul_le_mul
  · -- small primes: each `p^{e_p} ≤ 2n`, and there are `≤ √(2n)` of them
    refine (Finset.prod_le_prod' (g := fun _ => 2 * n) (fun p _ => ?_)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    apply Nat.pow_le_pow_right n2_pos
    calc ((Finset.filter Nat.Prime (Finset.range (2 * n / 3 + 1))).filter
            (· ≤ Nat.sqrt (2 * n))).card
        ≤ (Finset.Icc 1 (Nat.sqrt (2 * n))).card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq
          obtain ⟨hq1, hq2⟩ := hq
          rw [Finset.mem_filter] at hq1
          rw [Finset.mem_Icc]
          exact ⟨hq1.2.one_lt.le, hq2⟩
      _ = Nat.sqrt (2 * n) := by rw [Nat.card_Icc]; omega
  · -- middle primes: `e_p ≤ 1`, product `≤ primorial(2n/3) ≤ 4^{2n/3}`
    refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    unfold primorial
    refine (Finset.prod_le_prod' (g := fun p => p) (fun q hq => ?_)).trans ?_
    · rw [Finset.mem_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      rw [Finset.mem_filter] at hq1
      calc q ^ (Nat.centralBinom n).factorization q ≤ q ^ 1 := by
            apply Nat.pow_le_pow_right hq1.2.pos
            exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.1 hq2))
        _ = q := pow_one q
    · refine Finset.prod_le_prod_of_subset_of_one_le' (fun q hq => ?_) (fun q hq _ => ?_)
      · rw [Finset.mem_filter] at hq ⊢
        exact ⟨(Finset.mem_filter.mp hq.1).1, (Finset.mem_filter.mp hq.1).2⟩
      · rw [Finset.mem_filter] at hq; exact hq.2.one_lt.le

/-- **Bertrand block.**  The prime factors `2n/3 < p ≤ 2n` of `centralBinom n`
contribute `≤ ∏_{n < p ≤ 2n} p`: primes `2n/3 < p ≤ n` have `e_p = 0`, primes
`n < p ≤ 2n` have `e_p ≤ 1`. -/
lemma centralBinom_bertrand_block (n : ℕ) (hn : 2 < n) :
    ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (Nat.centralBinom n).factorization p
      ≤ ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.Ico (2 * n / 3 + 1) (2 * n + 1)) (fun p => n < p ∧ p.Prime)]
  have hnot : ∏ p ∈ (Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter
      (fun p => ¬(n < p ∧ p.Prime)), p ^ (Nat.centralBinom n).factorization p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp1, _⟩, hp3⟩ := hp
    rw [not_and_or] at hp3
    rcases hp3 with hpn | hpnp
    · rw [not_lt] at hpn
      by_cases hpp : p.Prime
      · have h0 : (Nat.centralBinom n).factorization p = 0 :=
          Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega)
        rw [h0, Nat.pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, Nat.pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpnp, Nat.pow_zero]
  rw [hnot, mul_one]
  have hset : (Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter (fun p => n < p ∧ p.Prime)
      = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨⟨h3, by omega⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h1, h3⟩
  rw [hset]
  refine Finset.prod_le_prod' (fun p hp => ?_)
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hpn, _⟩, hpp⟩ := hp
  calc p ^ (Nat.centralBinom n).factorization p ≤ p ^ 1 := by
        apply Nat.pow_le_pow_right hpp.pos
        apply Nat.factorization_choose_le_one
        have hle : n + 1 ≤ p := hpn
        nlinarith [Nat.pow_le_pow_left hle 2]
    _ = p := pow_one p

/-- **The full central-binomial upper bound.**  `centralBinom n ≤
(2n)^{√(2n)}·4^{2n/3}·∏_{n<p≤2n} p`, splitting `∏_{p ≤ 2n} p^{e_p}` at `2n/3`. -/
lemma centralBinom_le_blocks (n : ℕ) (hn : 2 < n) :
    Nat.centralBinom n
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
        * ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have hsplit : Nat.centralBinom n
      = (∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p)
        * ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
            p ^ (Nat.centralBinom n).factorization p := by
    rw [Finset.prod_range_mul_prod_Ico _ (show 2 * n / 3 + 1 ≤ 2 * n + 1 by omega)]
    exact (Nat.prod_pow_factorization_centralBinom n).symm
  rw [hsplit]
  exact Nat.mul_le_mul (centralBinom_small_block n (by omega)) (centralBinom_bertrand_block n hn)

/-- The Bertrand prime product is `≤ (2n)^{count}` (each prime `≤ 2n`). -/
lemma bertrand_prod_le_pow (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p)
      ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  apply Finset.prod_le_pow_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact hp.1.2

/-! ## The effective interval prime count -/

/-- The nat backbone: `4^y ≤ y·(2y)^{√(2y)}·4^{2y/3}·(2y)^{count}`, from
`four_pow_lt_mul_centralBinom` and the three-block decomposition. -/
lemma four_pow_le_count_prod (y : ℕ) (hy2 : 2 < y) (hy4 : 4 ≤ y) :
    4 ^ y ≤ y * ((2 * y) ^ Nat.sqrt (2 * y) * 4 ^ (2 * y / 3)
      * (2 * y) ^ ((Finset.Ioc y (2 * y)).filter Nat.Prime).card) := by
  have h1 : 4 ^ y < y * Nat.centralBinom y := Nat.four_pow_lt_mul_centralBinom y hy4
  have h2 : Nat.centralBinom y
      ≤ (2 * y) ^ Nat.sqrt (2 * y) * 4 ^ (2 * y / 3)
        * (2 * y) ^ ((Finset.Ioc y (2 * y)).filter Nat.Prime).card :=
    le_trans (centralBinom_le_blocks y hy2)
      (Nat.mul_le_mul (le_refl _) (bertrand_prod_le_pow y))
  exact le_of_lt (lt_of_lt_of_le h1 (Nat.mul_le_mul (le_refl y) h2))

/-- **The effective interval prime count.**  There is an EXPLICIT threshold
`y₁ = 4194304 = 2²² ≤ 2²⁴` with `y/(8 log y) ≤ #{p prime : y < p ≤ 2y}` for all
`y ≥ y₁`.  This is the VMVT-SUMMIT-2 repair of catch #102: unlike
`primes_in_Ioc_ge`, the threshold is a pure number — no `e^{6K}` PNT existential. -/
theorem primes_in_Ioc_eff :
    ∃ y₁ : ℕ, y₁ ≤ 2 ^ 24 ∧ ∀ y : ℕ, y₁ ≤ y →
      (y : ℝ) / (8 * Real.log y)
        ≤ (((Finset.Ioc y (2 * y)).filter Nat.Prime).card : ℝ) := by
  refine ⟨4194304, by norm_num, fun y hy => ?_⟩
  have hy2 : 2 < y := by omega
  have hy4 : 4 ≤ y := by omega
  have hnat := four_pow_le_count_prod y hy2 hy4
  set c : ℕ := ((Finset.Ioc y (2 * y)).filter Nat.Prime).card with hc
  -- real casts and positivity
  have hy0R : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hyge : (2560000 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2560000 ≤ y)
  have h2yge : (2560000 : ℝ) ≤ 2 * (y : ℝ) := by
    have h : (2560000 : ℕ) ≤ 2 * y := by omega
    have := (Nat.cast_le (α := ℝ)).mpr h; push_cast at this; linarith
  have h2y0 : (0 : ℝ) < 2 * (y : ℝ) := by linarith
  have hLypos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hL2ynn : 0 ≤ Real.log (2 * (y : ℝ)) := le_of_lt (Real.log_pos (by linarith))
  have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- the log inequality from `hnat`
  have hnatR : (4 : ℝ) ^ y
      ≤ (y : ℝ) * ((2 * (y : ℝ)) ^ Nat.sqrt (2 * y) * (4 : ℝ) ^ (2 * y / 3)
          * (2 * (y : ℝ)) ^ c) := by exact_mod_cast hnat
  have hlogle : (y : ℝ) * Real.log 4
      ≤ Real.log (y : ℝ) + (Nat.sqrt (2 * y) : ℝ) * Real.log (2 * (y : ℝ))
        + ((2 * y / 3 : ℕ) : ℝ) * Real.log 4 + (c : ℝ) * Real.log (2 * (y : ℝ)) := by
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (by positivity) hnatR) (le_of_eq ?_)
    rw [Real.log_mul (ne_of_gt hy0R) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  -- relax `Nat.sqrt(2y) ≤ √(2y)` and `⌊2y/3⌋ ≤ 2y/3`
  have hsN : (Nat.sqrt (2 * y) : ℝ) * Real.log (2 * (y : ℝ))
      ≤ Real.sqrt (2 * (y : ℝ)) * Real.log (2 * (y : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hL2ynn
    calc (Nat.sqrt (2 * y) : ℝ) ≤ Real.sqrt ((2 * y : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt (2 * (y : ℝ)) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hm : ((2 * y / 3 : ℕ) : ℝ) * Real.log 4 ≤ 2 / 3 * ((y : ℝ) * Real.log 4) := by
    have hfloor : ((2 * y / 3 : ℕ) : ℝ) ≤ 2 / 3 * (y : ℝ) := by
      have h := Nat.div_mul_le_self (2 * y) 3
      have hc' := (Nat.cast_le (α := ℝ)).mpr h; push_cast at hc'; linarith
    nlinarith only [hlog4nn, hfloor]
  -- (C): the count lower bound, grouping `y·log4` as one atom
  have hC : 1 / 3 * ((y : ℝ) * Real.log 4) - Real.log (y : ℝ)
        - Real.sqrt (2 * (y : ℝ)) * Real.log (2 * (y : ℝ))
      ≤ (c : ℝ) * Real.log (2 * (y : ℝ)) := by linarith [hlogle, hsN, hm]
  -- numeric bounds on the terms
  have hbig : (462 / 1000 : ℝ) * (y : ℝ) ≤ 1 / 3 * ((y : ℝ) * Real.log 4) := by
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    nlinarith [Real.log_two_gt_d9, hy0R, h42]
  have hsqrtlog : Real.sqrt (2 * (y : ℝ)) * Real.log (2 * (y : ℝ))
      ≤ (2 * (y : ℝ)) / 10 := by
    have hten := ten_log_le_sqrt h2yge
    nlinarith only [hten, hL2ynn, Real.mul_self_sqrt h2y0.le]
  have hlogy_small : Real.log (y : ℝ) ≤ (y : ℝ) / 100 := by
    have hteny := ten_log_le_sqrt hyge
    have hsqy : Real.sqrt (y : ℝ) ≤ (y : ℝ) / 10 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (y : ℝ) / 10 by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hyge, (Nat.cast_nonneg _ : 0 ≤ ↑y)])
    linarith
  -- `c·log(2y) ≥ 0.252 y`, then `log(2y) ≤ 1.5 log y`, then `8 c log y ≥ y`
  have hClow : (252 / 1000 : ℝ) * (y : ℝ) ≤ (c : ℝ) * Real.log (2 * (y : ℝ)) := by
    linarith [hC, hbig, hsqrtlog, hlogy_small]
  have hL2y_le : Real.log (2 * (y : ℝ)) ≤ 3 / 2 * Real.log (y : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hy0R)]
    have hy4R : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : (4 : ℕ) ≤ y)
    have h4 : Real.log 4 ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) hy4R
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    linarith
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hcL : (c : ℝ) * Real.log (2 * (y : ℝ)) ≤ 3 / 2 * ((c : ℝ) * Real.log (y : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hL2y_le hc0]
  have hfinal : (y : ℝ) ≤ 8 * ((c : ℝ) * Real.log (y : ℝ)) := by linarith [hClow, hcL]
  rw [div_le_iff₀ (mul_pos (by norm_num) hLypos)]
  calc (y : ℝ) ≤ 8 * ((c : ℝ) * Real.log (y : ℝ)) := hfinal
    _ = (c : ℝ) * (8 * Real.log y) := by ring

end Salt.Vmvt

/- SOURCE: .workspace/tmp/nt0374-salt/Salt/Vmvt/Summit2.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Theorem 24.5 — THE SUMMIT INDUCTION (VMVT-SUMMIT-2)

The full Vinogradov Mean Value Theorem `vmvt`, assembled by induction on `r`:
the medium-`x` trivial branch (`vmvt_trivial_branch`) below `Xmed = k^{24·max(k,r)}`
and the large-`x` transversal step (`vmvt_step_transversal_large`) above it, whose
prime pigeonhole is supplied by `exists_transversal_prime_set'` — the effective
re-supply of `PrimeEff.primes_in_Ioc_eff`.

The bridge is the two-arm check (both arms clear at `k ≥ 2`): from `x > Xmed` and
`x ≤ y^k` (`y = vmvtScale k x`) one gets `y^k > Xmed ≥ Y'(k)^k`, hence `y > Y'(k)`,
so the pigeonhole applies; and `hreg` follows from `(k²+4E)^k ≤ k^{8·max} ≤ Xmed`.
The re-grade to `k^{24k²}` (`MeanValue.vmvtC0`) is exactly what makes both arms clear.
-/

open Finset

namespace Salt.Vmvt

/-! ## Arithmetic helpers: `n^k ≤ k^{2n}` for `2 ≤ k ≤ n` -/

/-- `(a+1)^b ≤ b²·a^b` for `2 ≤ b ≤ a`.  Real route: `((a+1)/a)^b = (1+1/a)^b ≤
(1+1/a)^a ≤ e < 4 ≤ b²` (`add_one_le_exp` + `exp_one_lt_d9`). -/
lemma succ_pow_le_sq_mul {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    (a + 1) ^ b ≤ b ^ 2 * a ^ b := by
  have ha1 : 1 ≤ a := le_trans (by omega) hab
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have key : ((a : ℝ) + 1) ^ b ≤ (b : ℝ) ^ 2 * (a : ℝ) ^ b := by
    have hfac : ((a : ℝ) + 1) ^ b = (a : ℝ) ^ b * (1 + 1 / (a : ℝ)) ^ b := by
      rw [← mul_pow]; congr 1; field_simp
    rw [hfac]
    have h1 : (1 : ℝ) + 1 / (a : ℝ) ≤ Real.exp (1 / (a : ℝ)) := by
      have := Real.add_one_le_exp (1 / (a : ℝ)); linarith
    have hexp : (1 + 1 / (a : ℝ)) ^ b ≤ Real.exp 1 := by
      calc (1 + 1 / (a : ℝ)) ^ b ≤ (Real.exp (1 / (a : ℝ))) ^ b := by
            gcongr
        _ = Real.exp ((b : ℝ) * (1 / (a : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.mpr
            rw [mul_one_div, div_le_one haR]; exact_mod_cast hab
    have hb24 : Real.exp 1 ≤ (b : ℝ) ^ 2 := by
      nlinarith only [hbR, Real.exp_one_lt_d9, (Nat.cast_nonneg _ : 0 ≤ ↑b)]
    have hh := mul_le_mul_of_nonneg_left (le_trans hexp hb24) (pow_nonneg haR.le b)
    linarith only [hh]
  exact_mod_cast key

/-- `n^k ≤ k^{2n}` for `2 ≤ k ≤ n` (the tight base-vs-exponent trade). -/
lemma pow_le_pow_base {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) : a ^ b ≤ b ^ (2 * a) := by
  induction a, hab using Nat.le_induction with
  | base => exact Nat.pow_le_pow_right (by omega) (by omega)
  | succ n hn ih =>
    calc (n + 1) ^ b ≤ b ^ 2 * n ^ b := succ_pow_le_sq_mul hb hn
      _ ≤ b ^ 2 * b ^ (2 * n) := Nat.mul_le_mul (le_refl _) ih
      _ = b ^ (2 * (n + 1)) := by rw [← pow_add]; congr 1; omega

/-- `(9k²r)^k ≤ k^{8·max(k,r)}` for `2 ≤ k`, `1 ≤ r` (the medium-`x` regularity fuel). -/
lemma nine_ksq_r_pow_le {k r : ℕ} (hk : 2 ≤ k) :
    (9 * k ^ 2 * r) ^ k ≤ k ^ (8 * max k r) := by
  have hkpos : 1 ≤ k := by omega
  have h9 : (9 : ℕ) ≤ k ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 4)
  have hrpow : r ^ k ≤ k ^ (2 * max k r) := by
    rcases le_total r k with hrk | hkr
    · calc r ^ k ≤ k ^ k := Nat.pow_le_pow_left hrk k
        _ ≤ k ^ (2 * max k r) := Nat.pow_le_pow_right hkpos (by omega)
    · calc r ^ k ≤ k ^ (2 * r) := pow_le_pow_base hk hkr
        _ ≤ k ^ (2 * max k r) := Nat.pow_le_pow_right hkpos (by omega)
  calc (9 * k ^ 2 * r) ^ k = 9 ^ k * (k ^ 2) ^ k * r ^ k := by rw [mul_pow, mul_pow]
    _ ≤ (k ^ 4) ^ k * (k ^ 2) ^ k * k ^ (2 * max k r) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h9 k) (le_refl _)) hrpow
    _ = k ^ (4 * k) * k ^ (2 * k) * k ^ (2 * max k r) := by rw [← pow_mul, ← pow_mul]
    _ = k ^ (4 * k + 2 * k + 2 * max k r) := by rw [← pow_add, ← pow_add]
    _ ≤ k ^ (8 * max k r) := Nat.pow_le_pow_right hkpos (by
        have : k ≤ max k r := le_max_left k r; omega)

/-! ## The effective pigeonhole prime set (Stone A2) -/

/-- **The pigeonhole prime set, effectively.**  The re-supply of the landed
`exists_transversal_prime_set` with the effective count `primes_in_Ioc_eff`: for
`k ≥ 2` there is a threshold `Y ≤ 2²⁴ ⊔ 64k⁶` such that for every `y ≥ Y`, the
interval `(y, 2y]` holds more than `½k²(k−1)` primes (`k·k·(k−1) < 2·#P`). -/
theorem exists_transversal_prime_set' {k : ℕ} (hk : 2 ≤ k) :
    ∃ Y : ℕ, Y ≤ 2 ^ 24 ⊔ (64 * k ^ 6) ∧ 2 ≤ Y ∧ ∀ y : ℕ, Y ≤ y →
      k * k * (k - 1) < 2 * ((Finset.Ioc y (2 * y)).filter Nat.Prime).card := by
  obtain ⟨y₁, hy1cap, hy1⟩ := primes_in_Ioc_eff
  set M : ℝ := ((k * k * (k - 1) : ℕ) : ℝ) with hMdef
  refine ⟨max (max y₁ (64 * k ^ 6)) 2, ?_, le_max_right _ _, fun y hy => ?_⟩
  · refine max_le (max_le ?_ (le_max_right _ _)) (le_trans (by norm_num) (le_max_left _ _))
    exact le_trans hy1cap (le_max_left _ _)
  have hy1y : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hNy : 64 * k ^ 6 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy2 : 2 ≤ y := le_trans (le_max_right _ _) hy
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogpos : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (y : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := log_le_two_sqrt hypos
  set P : ℕ := ((Finset.Ioc y (2 * y)).filter Nat.Prime).card with hPdef
  have hPge : (y : ℝ) / (8 * Real.log (y : ℝ)) ≤ (P : ℝ) := hy1 y hy1y
  -- `√y / 16 ≤ P`
  have hcross : Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ 2 * (y : ℝ) := by
    have h1 : Real.sqrt (y : ℝ) * Real.log (y : ℝ)
        ≤ Real.sqrt (y : ℝ) * (2 * Real.sqrt (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
    linarith only [h1, Real.mul_self_sqrt hypos.le]
  have hstep1 : Real.sqrt (y : ℝ) / 16 ≤ (P : ℝ) := by
    have hle : Real.sqrt (y : ℝ) / 16 ≤ (y : ℝ) / (8 * Real.log (y : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hcross]
    linarith [hle, hPge]
  -- `8(M+1) ≤ √y`, from `y ≥ 64k⁶` and `k·k·(k−1)+1 ≤ k³`
  have hnat3 : k * k * (k - 1) + 1 ≤ k ^ 3 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith [Nat.zero_le m]
  have hMval : M + 1 = ((k * k * (k - 1) + 1 : ℕ) : ℝ) := by
    rw [hMdef, Nat.cast_add, Nat.cast_one]
  have h8k3 : (8 : ℝ) * (k : ℝ) ^ 3 ≤ Real.sqrt (y : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 8 * (k : ℝ) ^ 3 by positivity)]
    apply Real.sqrt_le_sqrt
    have hcast : (8 * (k : ℝ) ^ 3) ^ 2 = ((64 * k ^ 6 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; exact_mod_cast hNy
  have hMk3 : M + 1 ≤ (k : ℝ) ^ 3 := by
    rw [hMval]
    calc ((k * k * (k - 1) + 1 : ℕ) : ℝ) ≤ ((k ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat3
      _ = (k : ℝ) ^ 3 := by push_cast; ring
  have h8M : 8 * (M + 1) ≤ Real.sqrt (y : ℝ) := by linarith [hMk3, h8k3]
  -- assemble: `M + 1 ≤ 2P`, hence `M < 2P`
  have hfinalR : M < 2 * (P : ℝ) := by
    have h1 : M + 1 ≤ Real.sqrt (y : ℝ) / 8 := by linarith [h8M]
    have h2 : Real.sqrt (y : ℝ) / 8 ≤ 2 * (P : ℝ) := by linarith [hstep1]
    linarith
  rw [hMdef] at hfinalR
  exact_mod_cast hfinalR

/-! ## THE SUMMIT: the Vinogradov Mean Value Theorem -/

/-- **THE VINOGRADOV MEAN VALUE THEOREM (Theorem 24.5).**  For `k ≥ 2`, `r ≥ 1`,
`x ≥ 1`, `J_k(x, kr) ≤ D(k,r)·x^{E(k,r)}` (`VmvtBound k r x`), with the exponent
`E(k,r) = 2rk − ½k(k+1) + η(k,r)` source-EXACT and the constant `D(k,r) = k^{24k²r}`
free.  Induction on `r`: base `r = 1` = `vmvt_base`; the step splits at
`Xmed = k^{24·max(k,r+1)}` — below, the trivial branch; above, the transversal
step, whose pigeonhole is the effective supply `exists_transversal_prime_set'`
reached because `x > Xmed ≥ Y'(k)^k` forces `vmvtScale k x > Y'(k)`, and whose
regularity `k²+4E(k,r) ≤ x^{1/k}` follows from `(k²+4E)^k ≤ k^{8·max} ≤ Xmed < x`. -/
theorem vmvt (k r x : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hx : 1 ≤ x) : VmvtBound k r x := by
  suffices H : ∀ r', 1 ≤ r' → ∀ x', 1 ≤ x' → VmvtBound k r' x' from H r hr x hx
  intro r' hr'
  induction r', hr' using Nat.le_induction with
  | base => intro x' hx'; exact vmvt_base hk hx'
  | succ n hn ih =>
    intro x' hx'
    by_cases hmed : x' ≤ Xmed k (n + 1)
    · exact vmvt_trivial_branch hk (by omega) hx' hmed
    · rw [not_le] at hmed
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hxlarge : k ^ (24 * max k (n + 1)) < x' := hmed
      have hyx : x' ≤ (vmvtScale k x') ^ k := le_scale_pow (by omega)
      set y := vmvtScale k x' with hy
      have hylt : k ^ (24 * max k (n + 1)) < y ^ k := lt_of_lt_of_le hxlarge hyx
      have hkm : k ≤ max k (n + 1) := le_max_left _ _
      -- `k < y`, hence `hyk`, `hy2`
      have hky : k < y := by
        by_contra h; rw [not_lt] at h
        have h1 : y ^ k ≤ k ^ k := Nat.pow_le_pow_left h k
        have h2 : k ^ k ≤ k ^ (24 * max k (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hyk : k ≤ y := le_of_lt hky
      have hy2 : 2 ≤ y := by omega
      -- `hpig` via the effective supply (pure-nat bridge `y^k > Xmed ≥ Y'^k`)
      obtain ⟨Y, hYbound, _hY2, hYcount⟩ := exists_transversal_prime_set' hk
      have hYk24 : Y ≤ k ^ 24 := by
        refine le_trans hYbound (max_le (Nat.pow_le_pow_left hk 24) ?_)
        calc 64 * k ^ 6 ≤ k ^ 6 * k ^ 6 :=
              Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hk 6)) (le_refl _)
          _ = k ^ 12 := by rw [← pow_add]
          _ ≤ k ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
      have hYpow : Y ^ k ≤ k ^ (24 * max k (n + 1)) := by
        calc Y ^ k ≤ (k ^ 24) ^ k := Nat.pow_le_pow_left hYk24 k
          _ = k ^ (24 * k) := by rw [← pow_mul]
          _ ≤ k ^ (24 * max k (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      have hyY : Y < y := by
        by_contra h; rw [not_lt] at h
        have h1 : y ^ k ≤ Y ^ k := Nat.pow_le_pow_left h k
        omega
      have hpig : k * k * (k - 1)
          < 2 * ((Finset.Ioc y (2 * y)).filter Nat.Prime).card := hYcount y (le_of_lt hyY)
      -- `hreg` from `(k²+4E)^k ≤ k^{8·max} ≤ Xmed < x'`
      have hEnn : 0 ≤ vmvtExp k n := vmvtExp_nonneg hk hn
      have hEle : vmvtExp k n ≤ 2 * (n : ℝ) * (k : ℝ) := by
        have hη := vmvtEta_le (k := k) (r := n) (by omega) hn
        unfold vmvtExp; linarith only [hη, hk1R]
      have hbase_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 + 4 * vmvtExp k n := by
        nlinarith only [hEnn, sq_nonneg ↑k]
      have hklin : (k : ℝ) ^ 2 + 4 * vmvtExp k n ≤ 9 * (k : ℝ) ^ 2 * (n : ℝ) := by
        nlinarith only [hk1R, hEnn, hEle, hn1R, (Nat.cast_nonneg _ : 0 ≤ ↑k), sq_nonneg ↑k]
      have hcube : ((k : ℝ) ^ 2 + 4 * vmvtExp k n) ^ k ≤ (x' : ℝ) := by
        have hexp_le : 8 * max k n ≤ 24 * max k (n + 1) := by
          have : max k n ≤ max k (n + 1) := by omega
          omega
        have h4 : k ^ (8 * max k n) ≤ x' :=
          le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp_le) hxlarge)
        calc ((k : ℝ) ^ 2 + 4 * vmvtExp k n) ^ k
            ≤ (9 * (k : ℝ) ^ 2 * (n : ℝ)) ^ k := pow_le_pow_left₀ hbase_nn hklin k
          _ = (((9 * k ^ 2 * n) ^ k : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((k ^ (8 * max k n) : ℕ) : ℝ) := by exact_mod_cast nine_ksq_r_pow_le hk
          _ ≤ (x' : ℝ) := by exact_mod_cast h4
      have hreg : (k : ℝ) ^ 2 + 4 * vmvtExp k n ≤ (x' : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [one_div]
        calc (k : ℝ) ^ 2 + 4 * vmvtExp k n
            = (((k : ℝ) ^ 2 + 4 * vmvtExp k n) ^ k) ^ ((k : ℝ)⁻¹) :=
              (Real.pow_rpow_inv_natCast hbase_nn (by omega)).symm
          _ ≤ (x' : ℝ) ^ ((k : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) hcube (by positivity)
      -- assemble the transversal step
      have hkle : k ≤ k * (n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos n)
      have hrange : ((k * (n + 1) : ℕ) : ℝ) ≤ vmvtExp k (n + 1) := b_le_vmvtExp hk (by omega)
      exact vmvt_step_transversal_large x' (Fin.castLE hkle) hk hn (Fin.castLE_injective hkle)
        hrange hx' hyk hy2 hpig hreg ih

end Salt.Vmvt

end

/- Source: .workspace/tmp/NT0374R1LargeSieveBase.lean -/
section

/-! Salt analytic large sieve, recovered commit 64d4770765f318fca91bdf686c0fa6e05535bc68.
Attribution is preserved in each inlined source. Compatibility edits are local. -/

/- Source: Salt/LS/Defs.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, node L0.1: the frozen carriers `e` and `expSum`

Blueprint: `docs/blueprints/largesieve.md` (Rung 5 opener). This file freezes
the two carriers the whole track is built on:

* `e x = exp (2πi x)`, the additive character on `ℝ`;
* `expSum N a α = ∑ n < N, a n · e (n α)`, the exponential (trig) polynomial.

Together with the elementary trivia the analytic large sieve needs: `‖e x‖ = 1`,
1-periodicity, additivity, `e 0 = 1`, the conjugate identity
`conj (e x) = e (−x)`, and continuity of both `e` and `expSum` (the derivative
identities are deferred to W2). Continuity is registered with `@[fun_prop]` so
downstream integrability side goals discharge automatically — per the blueprint
docstring note, `expSum` is a finite sum of smooth terms and needs no
measurability nodes.
-/

namespace Salt.LS

open scoped BigOperators

/-- **L0.1 carrier.** The additive character `e(x) = exp(2πi·x)` on `ℝ`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- **L0.1 carrier.** The exponential polynomial `∑_{n<N} a n · e(nα)`. -/
noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)

/-- `e` has unit modulus: `‖e x‖ = 1`. -/
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- `e 0 = 1`. -/
@[simp] lemma e_zero : e 0 = 1 := by
  unfold e; simp

/-- Additivity of `e`: `e (x + y) = e x * e y`. -/
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- `e 1 = 1`. -/
@[simp] lemma e_one : e 1 = 1 := by
  have : e 1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

/-- `e` is 1-periodic: `e (x + 1) = e x`. -/
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e_add, e_one, mul_one]

/-- The conjugate identity `conj (e x) = e (−x)`. -/
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- `e` is continuous. Registered with `@[fun_prop]`/`@[continuity]` so
integrability side goals in the track discharge by `fun_prop`. -/
@[continuity, fun_prop]
lemma continuous_e : Continuous e := by
  unfold e; fun_prop

/-- `expSum N a` is continuous (finite sum of smooth terms). -/
@[continuity, fun_prop]
lemma continuous_expSum (N : ℕ) (a : ℕ → ℂ) : Continuous (expSum N a) := by
  unfold expSum
  fun_prop

end Salt.LS

/- Source: Salt/LS/Dist.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# L0.2 — the mod-1 circle distance `dist₁`

Design: `docs/blueprints/largesieve.md`, "Carrier choices" and node `L0.2`.

`dist₁ x y` is the distance from `x - y` to the nearest integer, i.e. the
distance between `x` and `y` on the circle `ℝ / ℤ`. We implement it via
mathlib's `round` function rather than the `AddCircle` norm: `AddCircle`
carries its own quotient-type coercions (`UnitAddCircle.norm_eq` unfolds to
exactly `|x - round x|`, but only after passing through `(· : UnitAddCircle)`),
whereas the spec lemmas below all consume `x y : ℝ` directly, so the bare
`round`-based definition avoids coercion overhead. The key mathlib facts
driving every lemma here are `abs_sub_round` (`|t - round t| ≤ 1/2`) and
`round_le` (`round` minimizes `|t - m|` over `m : ℤ`, i.e.
`|t - round t| ≤ |t - m|` for every integer `m`).
-/

namespace Salt.LS

/-- The mod-1 circle distance: the distance from `x - y` to the nearest
integer. -/
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|

@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]

theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _

theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)

theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0

theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2

theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring

theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]

theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _

theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]

end Salt.LS

/- Source: Salt/LS/Parseval.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, nodes L1.1 + L1.2: orthogonality and finite Parseval

Blueprint: `docs/blueprints/largesieve.md`.

* **L1.1** (`integral_e_int`): orthogonality of the characters,
  `∫₀¹ e(kα) dα = [k = 0]` for `k : ℤ`, with the `(n,m)`-form corollary
  `integral_e_mul_conj` used by Parseval.
* **L1.2** (`parseval`): the frozen finite Parseval identity
  `∫₀¹ ‖expSum N a α‖² dα = ∑_{n<N} ‖a n‖²`.

Integrability throughout is `Continuous.intervalIntegrable` on the smooth
carriers (`continuous_e`, `continuous_expSum`); no measurability nodes.
-/

namespace Salt.LS

open scoped BigOperators
open intervalIntegral MeasureTheory

/-- **L1.1 — orthogonality.** `∫₀¹ e(kα) dα = 1` if `k = 0`, else `0`
(exponent cast from `ℤ`). -/
theorem integral_e_int (k : ℤ) :
    (∫ α in (0:ℝ)..1, e ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero) h2
    have hrw : (∫ α in (0:ℝ)..1, e ((k : ℝ) * α))
        = ∫ α in (0:ℝ)..1, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * α) := by
      apply intervalIntegral.integral_congr
      intro α _
      unfold e
      exact congrArg Complex.exp (by push_cast; ring)
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hrw, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp,
      sub_self, zero_div]

/-- **L1.1 corollary — the `(n,m)` form.** For `n m : ℕ`,
`∫₀¹ e(nα) · conj (e(mα)) dα = [n = m]`. This is the shape Parseval consumes. -/
theorem integral_e_mul_conj (n m : ℕ) :
    (∫ α in (0:ℝ)..1, e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))
      = if n = m then 1 else 0 := by
  have step : ∀ α : ℝ,
      e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))
        = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [conj_e, ← e_add]
    congr 1
    push_cast; ring
  have hcongr : (∫ α in (0:ℝ)..1, e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))
      = ∫ α in (0:ℝ)..1, e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) :=
    intervalIntegral.integral_congr (fun α _ => step α)
  rw [hcongr, integral_e_int]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hne : ((n : ℤ) - (m : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    rw [if_neg hne, if_neg hnm]

/-- **L1.2 — finite Parseval (FROZEN).**
`∫₀¹ ‖expSum N a α‖² dα = ∑_{n<N} ‖a n‖²`. -/
theorem parseval (N : ℕ) (a : ℕ → ℂ) :
    (∫ α in (0:ℝ)..1, ‖expSum N a α‖ ^ 2) = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  -- Pointwise: ‖z‖² (as a complex) is `z * conj z`.
  have pt : ∀ α : ℝ, ((‖expSum N a α‖ ^ 2 : ℝ) : ℂ)
      = expSum N a α * (starRingEnd ℂ) (expSum N a α) := by
    intro α
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Pointwise: expand the square of the sum into the double sum.
  have expand : ∀ α : ℝ, expSum N a α * (starRingEnd ℂ) (expSum N a α)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (a n * (starRingEnd ℂ) (a m))
            * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
    intro α
    unfold expSum
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    rw [map_mul]; ring
  -- Continuity of the individual and inner-summed terms (for integrability).
  have cont2 : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N,
      Continuous (fun α : ℝ => (a n * (starRingEnd ℂ) (a m))
        * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))) := by
    intro n _ m _; fun_prop
  have cont1 : ∀ n ∈ Finset.range N,
      Continuous (fun α : ℝ => ∑ m ∈ Finset.range N,
        (a n * (starRingEnd ℂ) (a m))
          * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))) := by
    intro n hn
    apply continuous_finset_sum
    intro m hm
    exact cont2 n hn m hm
  -- Prove the ℂ-cast identity, then descend to ℝ.
  have key : ((∫ α in (0:ℝ)..1, ‖expSum N a α‖ ^ 2 : ℝ) : ℂ)
      = ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    calc (∫ α in (0:ℝ)..1, ((‖expSum N a α‖ ^ 2 : ℝ) : ℂ))
        = ∫ α in (0:ℝ)..1, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          simp_rw [pt, expand]
      _ = ∑ n ∈ Finset.range N, ∫ α in (0:ℝ)..1, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          rw [intervalIntegral.integral_finset_sum]
          intro n hn; exact (cont1 n hn).intervalIntegrable 0 1
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ∫ α in (0:ℝ)..1,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          apply Finset.sum_congr rfl; intro n _
          rw [intervalIntegral.integral_finset_sum]
          intro m hm; exact (cont2 n (by assumption) m hm).intervalIntegrable 0 1
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m)) * (if n = m then 1 else 0) := by
          apply Finset.sum_congr rfl; intro n _
          apply Finset.sum_congr rfl; intro m _
          calc
            _ = (a n * (starRingEnd ℂ) (a m)) *
                (∫ α in (0 : ℝ)..1, e ((n : ℝ) * α) *
                  (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
              exact intervalIntegral.integral_const_mul _ _
            _ = _ := by rw [integral_e_mul_conj]
      _ = ∑ n ∈ Finset.range N, a n * (starRingEnd ℂ) (a n) := by
          apply Finset.sum_congr rfl; intro n hn
          rw [Finset.sum_eq_single n]
          · rw [if_pos rfl, mul_one]
          · intro m _ hmn; rw [if_neg (fun h => hmn h.symm), mul_zero]
          · intro hn'; exact absurd hn hn'
      _ = ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast key

end Salt.LS

/- Source: Salt/LS/Deriv.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, nodes L2.1 + L2.2: the derivative of `expSum` and its Parseval bound

Blueprint: `docs/blueprints/largesieve.md`.

* **L2.1** — the derivative of the exponential polynomial is again an exponential
  polynomial, with the frequency `n` folded into the coefficient:
  `deriv (expSum N a) α = expSum N (fun n => 2πi·n · a n) α`
  (`deriv_expSum`), packaged as a global `HasDerivAt` (`hasDerivAt_expSum`) and a
  global `ContDiff ℝ 1` statement (`contDiff_expSum`) for feeding
  `gallagher_pointwise`.
* **L2.2** — the derivative Parseval + crude `n ≤ N` bound:
  `∫₀¹ ‖deriv (expSum N a)‖² ≤ (2πN)² · Σ ‖aₙ‖²` (`integral_norm_deriv_sq_le`).

The derivative identity is obtained termwise: each summand
`a n · e(nα) = a n · exp((2πi·n)·α)` has derivative `2πi·n · a n · e(nα)` by the
chain rule (`HasDerivAt.cexp`); `HasDerivAt.sum` assembles the finite sum. The
L2.2 bound then rewrites the derivative back into `expSum` form, applies the
landed `parseval`, and estimates `‖2πi·n·aₙ‖² = 4π²n²‖aₙ‖² ≤ 4π²N²‖aₙ‖²`.
-/

namespace Salt.LS

open scoped BigOperators
open Complex MeasureTheory

/-- The frequency-twisted coefficient sequence `n ↦ 2πi·n · a n`; `deriv (expSum N a)`
is `expSum N` of this sequence (L2.1). -/
noncomputable def twist (a : ℕ → ℂ) (n : ℕ) : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) * a n

/-- Termwise derivative: `d/dα [a n · e(nα)] = (2πi·n · a n) · e(nα)`. -/
lemma hasDerivAt_expSum_term (a : ℕ → ℂ) (n : ℕ) (α : ℝ) :
    HasDerivAt (fun α : ℝ => a n * e ((n : ℝ) * α)) (twist a n * e ((n : ℝ) * α)) α := by
  set C : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) with hCdef
  have hval : e ((n : ℝ) * α) = Complex.exp (C * (α : ℂ)) := by
    unfold e; rw [hCdef]; push_cast; ring_nf
  have hfun : (fun α : ℝ => e ((n : ℝ) * α)) = fun α : ℝ => Complex.exp (C * (α : ℂ)) := by
    funext β; unfold e; rw [hCdef]; push_cast; ring_nf
  have h1 : HasDerivAt (fun α : ℝ => ((α : ℂ))) 1 α := by
    simpa using (hasDerivAt_id α).ofReal_comp
  have h2 : HasDerivAt (fun α : ℝ => C * (α : ℂ)) (C * 1) α := h1.const_mul _
  have h3 : HasDerivAt (fun α : ℝ => Complex.exp (C * (α : ℂ)))
      (Complex.exp (C * (α : ℂ)) * (C * 1)) α := h2.cexp
  have he : HasDerivAt (fun α : ℝ => e ((n : ℝ) * α)) (C * e ((n : ℝ) * α)) α := by
    rw [hfun, hval]; convert h3 using 1; ring
  have hmul := he.const_mul (a n)
  have hval2 : a n * (C * e ((n : ℝ) * α)) = twist a n * e ((n : ℝ) * α) := by
    rw [hCdef, twist]; ring
  rw [hval2] at hmul
  exact hmul

/-- **L2.1 (HasDerivAt form).** `expSum N a` is differentiable with derivative the
frequency-twisted exponential polynomial `expSum N (twist a)`. -/
theorem hasDerivAt_expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    HasDerivAt (expSum N a) (expSum N (twist a) α) α := by
  have h := HasDerivAt.sum (u := Finset.range N)
    (A := fun n => fun α : ℝ => a n * e ((n : ℝ) * α))
    (A' := fun n => twist a n * e ((n : ℝ) * α))
    (fun n _ => hasDerivAt_expSum_term a n α)
  have hfun : expSum N a = ∑ n ∈ Finset.range N, fun α : ℝ => a n * e ((n : ℝ) * α) := by
    funext α; rw [Finset.sum_apply]; rfl
  rw [hfun]
  exact h

/-- **L2.1 (deriv form).** The pointwise derivative identity. -/
theorem deriv_expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    deriv (expSum N a) α = expSum N (twist a) α :=
  (hasDerivAt_expSum N a α).deriv

/-- Each summand `a n · e(nα)` is `C¹` (indeed smooth). -/
lemma contDiff_expSum_term (a : ℕ → ℂ) (n : ℕ) :
    ContDiff ℝ 1 (fun α : ℝ => a n * e ((n : ℝ) * α)) := by
  have hfun : (fun α : ℝ => a n * e ((n : ℝ) * α))
      = fun α : ℝ => a n * Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ)) := by
    funext β; unfold e; push_cast; ring_nf
  rw [hfun]
  have hof : ContDiff ℝ 1 (fun α : ℝ => (α : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul ((Complex.contDiff_exp).comp (contDiff_const.mul hof))

/-- **L2.1 (ContDiff form).** `expSum N a` is globally `C¹` — the hypothesis
`gallagher_pointwise` consumes. -/
theorem contDiff_expSum (N : ℕ) (a : ℕ → ℂ) : ContDiff ℝ 1 (expSum N a) := by
  unfold expSum
  exact ContDiff.sum (fun n _ => contDiff_expSum_term a n)

/-- `deriv (expSum N a)` is continuous (it is again an `expSum`). -/
lemma continuous_deriv_expSum (N : ℕ) (a : ℕ → ℂ) :
    Continuous (deriv (expSum N a)) := by
  have : deriv (expSum N a) = expSum N (twist a) := by
    funext α; exact deriv_expSum N a α
  rw [this]; exact continuous_expSum N (twist a)

/-- `‖twist a n‖² = 4π²·n²·‖a n‖²`. -/
lemma norm_twist_sq (a : ℕ → ℂ) (n : ℕ) :
    ‖twist a n‖ ^ 2 = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖a n‖ ^ 2 := by
  unfold twist
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  rw [show ‖(2 : ℂ)‖ = 2 from by norm_num, Complex.norm_real, Complex.norm_I,
    Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le]
  ring

/-- **L2.2 — derivative Parseval + crude `n ≤ N` bound (FROZEN shape).**
`∫₀¹ ‖deriv (expSum N a)‖² ≤ (2πN)² · Σ ‖aₙ‖²`. -/
theorem integral_norm_deriv_sq_le (N : ℕ) (a : ℕ → ℂ) :
    (∫ α in (0:ℝ)..1, ‖deriv (expSum N a) α‖ ^ 2)
      ≤ (2 * Real.pi * N) ^ 2 * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hrw : (∫ α in (0:ℝ)..1, ‖deriv (expSum N a) α‖ ^ 2)
      = ∑ n ∈ Finset.range N, ‖twist a n‖ ^ 2 := by
    rw [show (fun α => ‖deriv (expSum N a) α‖ ^ 2)
          = (fun α => ‖expSum N (twist a) α‖ ^ 2) from by
        funext α; rw [deriv_expSum]]
    exact parseval N (twist a)
  rw [hrw]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_twist_sq]
  have hnN : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.mem_range.mp hn).le
  have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith [hnN, Nat.cast_nonneg (α := ℝ) n]
  have hcoef : 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 ≤ (2 * Real.pi * N) ^ 2 := by
    have hexp : (2 * Real.pi * N) ^ 2 = 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by ring
    rw [hexp]
    nlinarith [hsq, Real.pi_pos, sq_nonneg Real.pi]
  calc 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖a n‖ ^ 2
      ≤ (2 * Real.pi * N) ^ 2 * ‖a n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right hcoef (by positivity)

end Salt.LS

/- Source: Salt/LS/Spacing.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, nodes L5.1 + L5.2 (fused): periodic unfolding of δ-spaced windows

Blueprint: `docs/blueprints/largesieve.md`.

* `Spaced δ α` — the frozen carrier: the points `α : Fin R → ℝ` are `δ`-separated
  on the circle `ℝ/ℤ` (`∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)`).
* **L5.1 + L5.2** (`sum_integral_le_period`): for a nonnegative, continuous,
  1-periodic `g : ℝ → ℝ` and a `δ`-spaced system with `0 < δ ≤ 1/2`,
  `∑ r, ∫_{α r − δ/2}^{α r + δ/2} g ≤ ∫₀¹ g`.

Route (no sorting): reduce each center to `β r = Int.fract (α r) ∈ [0,1)` (the
integral is unchanged by the integer shift, since `g` is 1-periodic). The reduced
half-open intervals `Ioc (β r − δ/2) (β r + δ/2)` are **pairwise disjoint** (an
overlap forces `|β r − β s| < δ` hence `dist₁ (β r) (β s) < δ`, contradicting
spacing) and all sit inside the length-1 window `Ioc a (a+1)` where
`a = (min_r β r) − δ/2` (the left ends dominate `a`; the right ends are bounded by
`a+1` via the wraparound gap `dist₁ ≤ |β r − β_min − 1|`). A disjoint-union
integral plus monotonicity (`g ≥ 0`) and one periodic window shift finish it.
-/

namespace Salt.LS

open scoped BigOperators
open MeasureTheory intervalIntegral Set

/-- **Carrier (Fable-frozen).** `α : Fin R → ℝ` is `δ`-spaced on the circle. -/
def Spaced {R : ℕ} (δ : ℝ) (α : Fin R → ℝ) : Prop :=
  ∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)

/-- `g (t + n) = g t` for integer `n`, from 1-periodicity. -/
theorem periodic_add_int {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x) (n : ℤ) (t : ℝ) :
    g (t + (n : ℝ)) = g t := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro k ih
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) = (t + (k : ℝ)) + 1 by ring, hper]
    exact ih
  · intro k ih
    push_cast at ih ⊢
    have hh := hper (t + (-(k : ℝ)) - 1)
    rw [show t + (-(k : ℝ)) - 1 + 1 = t + (-(k : ℝ)) by ring] at hh
    rw [show t + (-(k : ℝ) - 1) = t + (-(k : ℝ)) - 1 by ring, ← hh]
    exact ih

/-- Interval integral of a 1-periodic function is invariant under an integer shift
of both endpoints. -/
theorem intervalIntegral_add_intCast {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x)
    (n : ℤ) (x y : ℝ) :
    (∫ t in (x + (n : ℝ))..(y + (n : ℝ)), g t) = ∫ t in x..y, g t := by
  rw [← intervalIntegral.integral_comp_add_right g (n : ℝ)]
  exact intervalIntegral.integral_congr (fun t _ => periodic_add_int hper n t)

/-- `dist₁` is invariant under reducing both arguments mod 1 via `Int.fract`. -/
theorem dist₁_fract (x y : ℝ) : dist₁ (Int.fract x) (Int.fract y) = dist₁ x y := by
  have hx : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by
    have h := Int.fract_add_floor x; push_cast; linarith
  have hy : Int.fract y = y + ((-⌊y⌋ : ℤ) : ℝ) := by
    have h := Int.fract_add_floor y; push_cast; linarith
  rw [hx, hy, dist₁_add_int_left, dist₁_add_int_right]

/-- `dist₁ x y` underestimates the distance from `x − y` to any integer. -/
theorem dist₁_le_sub_int (x y : ℝ) (k : ℤ) : dist₁ x y ≤ |x - y - (k : ℝ)| := by
  unfold dist₁
  exact round_le (x - y) k

/-- **L5.1 + L5.2 (fused) — periodic unfolding (CONSUMER-FROZEN).** -/
theorem sum_integral_le_period {R : ℕ} {δ : ℝ} {α : Fin R → ℝ} (g : ℝ → ℝ)
    (hper : ∀ x, g (x + 1) = g x) (hg : ∀ x, 0 ≤ g x) (hcont : Continuous g)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), g t ≤ ∫ t in (0:ℝ)..1, g t := by
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hg t)
  -- The reduced centers.
  set β : Fin R → ℝ := fun r => Int.fract (α r) with hβ
  have hβr : ∀ r, β r = Int.fract (α r) := fun r => rfl
  have hβ_nonneg : ∀ r, 0 ≤ β r := fun r => by rw [hβr]; exact Int.fract_nonneg _
  have hβ_lt : ∀ r, β r < 1 := fun r => by rw [hβr]; exact Int.fract_lt_one _
  -- The window base point `a = (min β) − δ/2`.
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hm0⟩ := Finset.exists_mem_eq_inf' hne β
  set m : ℝ := Finset.univ.inf' hne β with hm
  set a : ℝ := m - δ / 2 with ha
  have hm_le : ∀ r, m ≤ β r := fun r => Finset.inf'_le β (Finset.mem_univ r)
  have hm_nonneg : 0 ≤ m := by rw [hm0]; exact hβ_nonneg r₀
  -- Step 1: reduce each interval to the β-window.
  have hstep1 : ∀ r, (∫ t in (α r - δ / 2)..(α r + δ / 2), g t)
      = ∫ t in (β r - δ / 2)..(β r + δ / 2), g t := by
    intro r
    have hfr := Int.fract_add_floor (α r)
    have e1 : α r - δ / 2 = (β r - δ / 2) + ((⌊α r⌋ : ℤ) : ℝ) := by rw [hβr]; linarith
    have e2 : α r + δ / 2 = (β r + δ / 2) + ((⌊α r⌋ : ℤ) : ℝ) := by rw [hβr]; linarith
    rw [e1, e2, intervalIntegral_add_intCast hper ⌊α r⌋]
  -- Step 2: interval integral = set integral over Ioc.
  have hle_int : ∀ r, β r - δ / 2 ≤ β r + δ / 2 := fun r => by linarith
  have hstep2 : ∀ r, (∫ t in (β r - δ / 2)..(β r + δ / 2), g t)
      = ∫ t in Ioc (β r - δ / 2) (β r + δ / 2), g t := fun r =>
    intervalIntegral.integral_of_le (hle_int r)
  -- Disjointness of the reduced intervals.
  have hdisj : Pairwise (Function.onFun Disjoint (fun r => Ioc (β r - δ / 2) (β r + δ / 2))) := by
    intro r s hrs
    rw [Function.onFun, Set.disjoint_left]
    intro x hxr hxs
    have habs : |β r - β s| < δ := by
      rw [abs_lt]
      exact ⟨by have := hxs.1; have := hxr.2; linarith,
             by have := hxr.1; have := hxs.2; linarith⟩
    have hd1 : dist₁ (β r) (β s) < δ := lt_of_le_of_lt (dist₁_le_abs _ _) habs
    have heq : dist₁ (β r) (β s) = dist₁ (α r) (α s) := by rw [hβr, hβr]; exact dist₁_fract _ _
    have := hsp r s hrs
    linarith [heq ▸ hd1]
  -- Containment: each reduced interval sits inside `Ioc a (a+1)`.
  have hsub : ∀ r, Ioc (β r - δ / 2) (β r + δ / 2) ⊆ Ioc a (a + 1) := by
    intro r
    have hbr : β r ≤ m + 1 - δ := by
      by_cases hr : r = r₀
      · subst hr; rw [← hm0]; linarith
      · have hβr0 : β r₀ = m := hm0.symm
        have hd : δ ≤ dist₁ (β r) (β r₀) := by
          rw [hβr, hβr, dist₁_fract]; exact hsp r r₀ hr
        have hle : dist₁ (β r) (β r₀) ≤ |β r - β r₀ - 1| := by
          simpa using dist₁_le_sub_int (β r) (β r₀) 1
        have hneg : β r - β r₀ - 1 ≤ 0 := by
          rw [hβr0]; have := hβ_lt r; linarith [hm_nonneg]
        rw [abs_of_nonpos hneg] at hle
        have hcomb : δ ≤ -(β r - β r₀ - 1) := le_trans hd hle
        rw [hβr0] at hcomb
        linarith
    apply Set.Ioc_subset_Ioc
    · rw [ha]; linarith [hm_le r]
    · rw [ha]; linarith
  -- Integrability of `g` on the window and its subunion.
  have hint_win : IntegrableOn g (Ioc a (a + 1)) := hcont.integrableOn_Ioc
  have hint_union : IntegrableOn g (⋃ r, Ioc (β r - δ / 2) (β r + δ / 2)) :=
    hint_win.mono_set (iUnion_subset hsub)
  -- Assemble.
  calc ∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), g t
      = ∑ r, ∫ t in Ioc (β r - δ / 2) (β r + δ / 2), g t := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hstep1 r, hstep2 r]
    _ = ∫ t in ⋃ r, Ioc (β r - δ / 2) (β r + δ / 2), g t := by
        rw [MeasureTheory.integral_iUnion (fun r => measurableSet_Ioc) hdisj hint_union,
          tsum_fintype]
    _ ≤ ∫ t in Ioc a (a + 1), g t := by
        refine setIntegral_mono_set hint_win ?_ (iUnion_subset hsub).eventuallyLE
        exact Filter.Eventually.of_forall (fun t => hg t)
    _ = ∫ t in a..(a + 1), g t := (intervalIntegral.integral_of_le (by linarith)).symm
    _ = ∫ t in (0:ℝ)..1, g t := by
        have hp : Function.Periodic g 1 := hper
        simpa using hp.intervalIntegral_add_eq a 0

end Salt.LS

/- Source: Salt/LS/Gallagher.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, node L4.1: the Sobolev/Gallagher pointwise lemma

Blueprint: `docs/blueprints/largesieve.md`.

**L4.1** (`gallagher_pointwise`): for `f : ℝ → ℂ` with a continuous derivative
and `0 < δ`, the pointwise Sobolev bound
`‖f t₀‖² ≤ δ⁻¹ · ∫_I ‖f‖² + 2 · ∫_I ‖f‖·‖f'‖`,
where `I = [t₀ − δ/2, t₀ + δ/2]`. The constant `2` is frozen (doctrine: a
constant-factor bound is all the large sieve consumes).

Hypothesis-form choice (per blueprint latitude): `ContDiff ℝ 1 f` **globally**,
rather than the interval-local `HasDerivAt` hypotheses. Doctrine ratifies this
because the W2 consumer (`expSum`) is entire, so a global `C¹` hypothesis costs
nothing downstream and keeps this proof free of `…WithinAt` bookkeeping.

Proof: with `g s = ‖f s‖²`, `HasDerivAt.norm_sq` gives `g' s = 2⟪f s, f' s⟫`
and Cauchy–Schwarz gives `|g' s| ≤ 2‖f s‖‖f' s‖`. FTC-2 turns `g t₀ − g u` into
`∫_u^{t₀} g'`, which is `≤ ∫_I 2‖f‖‖f'‖` for every `u ∈ I` (bound the interval
integral by the norm integral over `Ι u t₀ ⊆ I`). Integrating
`g t₀ ≤ g u + ∫_I 2‖f‖‖f'‖` over `u ∈ I` (length `δ`) and dividing by `δ` closes it.
-/

namespace Salt.LS

open MeasureTheory intervalIntegral Set

/-- **L4.1 — Gallagher pointwise lemma (FROZEN).** For a globally `C¹` function
`f : ℝ → ℂ` and `0 < δ`, writing `I = [t₀ − δ/2, t₀ + δ/2]`,
`‖f t₀‖² ≤ δ⁻¹ · ∫_I ‖f‖² + 2 · ∫_I ‖f‖·‖f'‖`. -/
theorem gallagher_pointwise {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    (t₀ : ℝ) :
    ‖f t₀‖ ^ 2
      ≤ δ⁻¹ * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2)
        + 2 * ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ * ‖deriv f t‖ := by
  set c := t₀ - δ / 2 with hc_def
  set d := t₀ + δ / 2 with hd_def
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hcd : c ≤ d := by rw [hc_def, hd_def]; linarith
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv_one
  -- derivative of `‖f ·‖²` and continuity of the two integrands
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * inner ℝ (f s) (deriv f s)) s :=
    fun s => (hdiff s).hasDerivAt.norm_sq
  have hcont_g : Continuous (fun s : ℝ => 2 * inner ℝ (f s) (deriv f s)) := by fun_prop
  have hcont_k : Continuous (fun s : ℝ => 2 * (‖f s‖ * ‖deriv f s‖)) := by fun_prop
  -- Cauchy–Schwarz: `‖g' s‖ ≤ 2‖f s‖‖f' s‖`.
  have hCS : ∀ s : ℝ, ‖2 * inner ℝ (f s) (deriv f s)‖ ≤ 2 * (‖f s‖ * ‖deriv f s‖) := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
    have := abs_real_inner_le_norm (f s) (deriv f s)
    linarith
  set K := ∫ s in c..d, 2 * (‖f s‖ * ‖deriv f s‖) with hK_def
  -- The core one-sided bound for each `u ∈ I`.
  have core : ∀ u ∈ Icc c d, ‖f t₀‖ ^ 2 - ‖f u‖ ^ 2 ≤ K := by
    intro u hu
    have ht₀ : t₀ ∈ Icc c d := ⟨by rw [hc_def]; linarith, by rw [hd_def]; linarith⟩
    have hFTC : (∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s)) = ‖f t₀‖ ^ 2 - ‖f u‖ ^ 2 :=
      integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont_g.intervalIntegrable u t₀)
    have hsub : Set.uIoc u t₀ ⊆ Icc c d :=
      Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (le_inf hu.1 ht₀.1) (sup_le hu.2 ht₀.2))
    rw [← hFTC]
    calc (∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s))
        ≤ ‖∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s)‖ := Real.le_norm_self _
      _ ≤ ∫ s in Set.uIoc u t₀, ‖2 * inner ℝ (f s) (deriv f s)‖ :=
          norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc u t₀, 2 * (‖f s‖ * ‖deriv f s‖) :=
          setIntegral_mono_on hcont_g.norm.integrableOn_uIoc hcont_k.integrableOn_uIoc
            measurableSet_uIoc (fun s _ => hCS s)
      _ ≤ ∫ s in Icc c d, 2 * (‖f s‖ * ‖deriv f s‖) :=
          setIntegral_mono_set hcont_k.integrableOn_Icc
            (Filter.Eventually.of_forall (fun s => by positivity)) hsub.eventuallyLE
      _ = K := by
          rw [hK_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hcd]
  -- Integrate `‖f t₀‖² ≤ ‖f u‖² + K` over `u ∈ I` (length `δ`).
  have hintegrated : δ * ‖f t₀‖ ^ 2 ≤ (∫ u in c..d, ‖f u‖ ^ 2) + δ * K := by
    have hii : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume c d :=
      (hcont_f.norm.pow 2).intervalIntegrable c d
    have hle : (∫ _u in c..d, ‖f t₀‖ ^ 2) ≤ ∫ u in c..d, (‖f u‖ ^ 2 + K) :=
      intervalIntegral.integral_mono_on hcd intervalIntegral.intervalIntegrable_const
        (hii.add intervalIntegral.intervalIntegrable_const)
        (fun u hu => by have := core u hu; linarith)
    rw [intervalIntegral.integral_add hii intervalIntegral.intervalIntegrable_const] at hle
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [show d - c = δ from by rw [hc_def, hd_def]; ring] at hle
    exact hle
  -- `K = 2 · ∫_I ‖f‖·‖f'‖`, then divide the integrated bound by `δ`.
  have hK : K = 2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖ := by
    rw [hK_def, intervalIntegral.integral_const_mul]
  rw [hK] at hintegrated
  have hinv : (0 : ℝ) < δ⁻¹ := inv_pos.mpr hδ
  have key2 : ‖f t₀‖ ^ 2 ≤ δ⁻¹ * (δ * ‖f t₀‖ ^ 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hδ0, one_mul]
  refine key2.trans ?_
  calc δ⁻¹ * (δ * ‖f t₀‖ ^ 2)
      ≤ δ⁻¹ * ((∫ u in c..d, ‖f u‖ ^ 2) + δ * (2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_left hintegrated (le_of_lt hinv)
    _ = δ⁻¹ * (∫ t in c..d, ‖f t‖ ^ 2) + 2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖ := by
        rw [mul_add]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hδ0, one_mul]

end Salt.LS

/- Source: Salt/LS/AnalyticLS.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# Large sieve track, node L3.1: the analytic large sieve

Blueprint: `docs/blueprints/largesieve.md`.

**L3.1** (`analytic_LS`, FROZEN): for a `δ`-spaced system `α : Fin R → ℝ` with
`0 < δ ≤ 1/2`,
`∑ r, ‖expSum N a (α r)‖² ≤ (δ⁻¹ + 13·N) · ∑_{n<N} ‖aₙ‖²`.

Assembly (all inputs are landed W1/W2 nodes):
* `gallagher_pointwise` (L4.1) at `f := expSum N a` for each `r`, using
  `contDiff_expSum` (L2.1);
* sum over `r` and push the two integral families through
  `sum_integral_le_period` (L5) — both `‖expSum·‖²` and `‖expSum·‖·‖deriv·‖`
  are 1-periodic (from `expSum_add_one`), nonnegative, continuous;
* `parseval` (L1.2) evaluates `∫₀¹ ‖expSum‖² = P`;
* the cross term is closed with an **elementary Young inequality**
  `2xy ≤ 5N·x² + y²/(5N)` (integrated form `10N·∫xy ≤ 25N²·∫x² + ∫y²`), the
  derivative Parseval bound `∫₀¹ ‖deriv‖² ≤ (2πN)²P` (L2.2), and `π² ≤ 10`
  (`Real.pi_lt_d2`), giving `2·∫₀¹ ‖expSum‖·‖deriv‖ ≤ 13N·P` (`25 + 4π² ≤ 65`).
No Cauchy–Schwarz/`rpow` needed; the frozen constant `13 ≥ 4π` absorbs the slack.
-/

namespace Salt.LS

open scoped BigOperators
open MeasureTheory intervalIntegral Complex

/-- `e(n) = 1` for a natural number `n`. -/
lemma e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have h : e ((n : ℝ)) = Complex.exp (((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    unfold e; push_cast; ring_nf
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- `expSum N a` is 1-periodic. -/
lemma expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    expSum N a (α + 1) = expSum N a α := by
  unfold expSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) from by ring, e_add, e_natCast, mul_one]

/-- `deriv (expSum N a)` is 1-periodic. -/
lemma deriv_expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    deriv (expSum N a) (α + 1) = deriv (expSum N a) α := by
  rw [deriv_expSum, deriv_expSum]
  exact expSum_add_one N (twist a) α

/-- **L3.1 — analytic large sieve (FROZEN).** -/
theorem analytic_LS {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖expSum N a (α r)‖ ^ 2 ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [expSum]
  -- N ≥ 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set P : ℝ := ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 with hP
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  set S : ℝ → ℂ := expSum N a with hS
  have hcontS : Continuous S := continuous_expSum N a
  have hcontDS : Continuous (deriv S) := continuous_deriv_expSum N a
  have hC1 : ContDiff ℝ 1 S := contDiff_expSum N a
  -- periodicity / nonnegativity / continuity of the two integrand families
  have hg1_per : ∀ x, ‖S (x + 1)‖ ^ 2 = ‖S x‖ ^ 2 := by
    intro x; simp only [hS, expSum_add_one]
  have hg1_nonneg : ∀ x, 0 ≤ ‖S x‖ ^ 2 := fun x => sq_nonneg _
  have hg1_cont : Continuous (fun t => ‖S t‖ ^ 2) := hcontS.norm.pow 2
  have hg2_per : ∀ x, ‖S (x + 1)‖ * ‖deriv S (x + 1)‖ = ‖S x‖ * ‖deriv S x‖ := by
    intro x; simp only [hS]; rw [expSum_add_one, deriv_expSum_add_one]
  have hg2_nonneg : ∀ x, 0 ≤ ‖S x‖ * ‖deriv S x‖ := fun x => by positivity
  have hg2_cont : Continuous (fun t => ‖S t‖ * ‖deriv S t‖) := hcontS.norm.mul hcontDS.norm
  -- Gallagher, summed
  have hgall : ∀ r, ‖S (α r)‖ ^ 2 ≤
      δ⁻¹ * (∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
        + 2 * ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖ :=
    fun r => gallagher_pointwise hC1 hδ (α r)
  -- periodic unfolding (L5), twice
  have hper1 : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
      ≤ ∫ t in (0:ℝ)..1, ‖S t‖ ^ 2 :=
    sum_integral_le_period (fun t => ‖S t‖ ^ 2) hg1_per hg1_nonneg hg1_cont hsp hδ hδ2
  set G : ℝ := ∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖ with hG
  have hper2 : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) ≤ G :=
    sum_integral_le_period (fun t => ‖S t‖ * ‖deriv S t‖) hg2_per hg2_nonneg hg2_cont hsp hδ hδ2
  -- Parseval and derivative Parseval
  have hparse : (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) = P := by rw [hS, hP]; exact parseval N a
  have hL22 : (∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2) ≤ (2 * Real.pi * N) ^ 2 * P := by
    rw [hS, hP]; exact integral_norm_deriv_sq_le N a
  -- Young inequality, integrated
  have hcont_x2 : Continuous (fun t => ‖S t‖ ^ 2) := hg1_cont
  have hcont_y2 : Continuous (fun t => ‖deriv S t‖ ^ 2) := hcontDS.norm.pow 2
  have hint_lhs : IntervalIntegrable (fun t => 10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖)) volume 0 1 :=
    (continuous_const.mul hg2_cont).intervalIntegrable 0 1
  have hint_x2 : IntervalIntegrable (fun t => 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hcont_x2).intervalIntegrable 0 1
  have hint_y2 : IntervalIntegrable (fun t => ‖deriv S t‖ ^ 2) volume 0 1 :=
    hcont_y2.intervalIntegrable 0 1
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) 1,
      10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖) ≤ 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2 + ‖deriv S t‖ ^ 2 := by
    intro t _
    nlinarith [sq_nonneg (5 * (N : ℝ) * ‖S t‖ - ‖deriv S t‖), norm_nonneg (S t),
      norm_nonneg (deriv S t), hNpos.le]
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hint_lhs
    (hint_x2.add hint_y2) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_x2 hint_y2,
    intervalIntegral.integral_const_mul, ← hG] at hmono
  -- hmono : 10*N*G ≤ 25*N²*(∫‖S‖²) + ∫‖deriv S‖²
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hyoung : 10 * (N : ℝ) * G ≤ 65 * (N : ℝ) ^ 2 * P := by
    have hNP : (0 : ℝ) ≤ (N : ℝ) ^ 2 * P := mul_nonneg (sq_nonneg _) hP_nonneg
    have hkey : (0 : ℝ) ≤ ((N : ℝ) ^ 2 * P) * (10 - Real.pi ^ 2) :=
      mul_nonneg hNP (by linarith [hpi])
    have hb : 25 * (N : ℝ) ^ 2 * (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2)
        + (∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2) ≤ 65 * (N : ℝ) ^ 2 * P := by
      rw [hparse]
      nlinarith [hL22, hkey]
    linarith [hmono, hb]
  have h5N : (0 : ℝ) < 5 * (N : ℝ) := by linarith
  have hfin : 2 * G ≤ 13 * (N : ℝ) * P := by nlinarith [hyoung, h5N]
  -- combine
  have hδinv : (0 : ℝ) ≤ δ⁻¹ := by positivity
  have hA : δ⁻¹ * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2) ≤ δ⁻¹ * P := by
    apply mul_le_mul_of_nonneg_left _ hδinv
    calc (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
        ≤ ∫ t in (0:ℝ)..1, ‖S t‖ ^ 2 := hper1
      _ = P := hparse
  have hB : 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖)
      ≤ 13 * (N : ℝ) * P := by
    have : 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) ≤ 2 * G :=
      mul_le_mul_of_nonneg_left hper2 (by norm_num)
    linarith [this, hfin]
  calc ∑ r, ‖S (α r)‖ ^ 2
      ≤ δ⁻¹ * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
          + 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun r _ => hgall r)
    _ ≤ δ⁻¹ * P + 13 * (N : ℝ) * P := by linarith [hA, hB]
    _ = (δ⁻¹ + 13 * N) * P := by ring

end Salt.LS

end

/- Source: .workspace/tmp/NT0374R1DoubleHolder.lean -/
section

/-! Finite double-Hölder reduction for the Korobov bilinear method.
This is an unconditional identity/inequality for the actual complex kernel.
It has no hypothesis assuming a cancellation estimate.
-/
namespace NT0374R1DoubleHolder
open scoped BigOperators ComplexConjugate

lemma sum_pow_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i, f i) ^ p ≤ (Fintype.card ι : ℝ) ^ (p - 1) * ∑ i, f i ^ p := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := f) hpR (fun i _ => hf i)
  have he : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  rw [he] at h
  simpa only [Finset.card_univ, Real.rpow_natCast] using h

lemma norm_sum_pow_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℂ)
    {p : ℕ} (hp : 1 ≤ p) :
    ‖∑ i, f i‖ ^ p ≤ (Fintype.card ι : ℝ) ^ (p - 1) * ∑ i, ‖f i‖ ^ p := by
  calc
    ‖∑ i, f i‖ ^ p ≤ (∑ i, ‖f i‖) ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) p
    _ ≤ _ := sum_pow_le_card_mul _ (fun i => norm_nonneg _) hp

/-- The exact signed-pair moment kernel. -/
noncomputable def pairKernel {X Y : Type*} [Fintype Y]
    (K : X → Y → ℂ) (b : ℕ) (x : X) (uv : (Fin b → Y) × (Fin b → Y)) : ℂ :=
  (∏ i, K x (uv.1 i)) * conj (∏ i, K x (uv.2 i))

/-- Expanding a complex even moment produces the actual signed-pair kernel. -/
theorem even_moment_expansion {X Y : Type*} [Fintype Y]
    (K : X → Y → ℂ) (b : ℕ) (x : X) :
    ((‖∑ y, K x y‖ ^ (2 * b) : ℝ) : ℂ) =
      ∑ uv : (Fin b → Y) × (Fin b → Y), pairKernel K b x uv := by
  have hnorm : ((‖∑ y, K x y‖ ^ (2 * b) : ℝ) : ℂ) =
      (∑ y, K x y) ^ b * conj ((∑ y, K x y) ^ b) := by
    rw [Complex.mul_conj', norm_pow]
    simp only [Complex.ofReal_pow]
    rw [← pow_mul, mul_comm b 2]
  rw [hnorm, Fintype.sum_pow, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  rfl

/-- The first Hölder step after exact moment expansion. -/
theorem first_holder {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℂ) {b : ℕ} (hb : 1 ≤ b) :
    ‖∑ x, ∑ y, K x y‖ ^ (2 * b) ≤
      (Fintype.card X : ℝ) ^ (2 * b - 1) *
        ∑ uv : (Fin b → Y) × (Fin b → Y), ‖∑ x, pairKernel K b x uv‖ := by
  have h1 := norm_sum_pow_le_card_mul (fun x => ∑ y, K x y)
    (show 1 ≤ 2 * b by omega)
  have hnonneg : 0 ≤ ∑ x, ‖∑ y, K x y‖ ^ (2 * b) := by positivity
  have hexp : ((∑ x, ‖∑ y, K x y‖ ^ (2 * b) : ℝ) : ℂ) =
      ∑ uv : (Fin b → Y) × (Fin b → Y), ∑ x, pairKernel K b x uv := by
    rw [Complex.ofReal_sum]
    simp_rw [even_moment_expansion]
    rw [Finset.sum_comm]
  have h2 : (∑ x, ‖∑ y, K x y‖ ^ (2 * b)) ≤
      ∑ uv : (Fin b → Y) × (Fin b → Y), ‖∑ x, pairKernel K b x uv‖ := by
    calc
      _ = ‖((∑ x, ‖∑ y, K x y‖ ^ (2 * b) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ _ := by rw [hexp]; exact norm_sum_le _ _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The actual finite double-Hölder inequality. The exponent is quadratic in
the moment order, and both sides retain the original kernel. -/
theorem double_holder {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℂ) {b : ℕ} (hb : 1 ≤ b) :
    ‖∑ x, ∑ y, K x y‖ ^ ((2 * b) * (2 * b)) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ ((2 * b) * (2 * b - 1)) *
        ∑ uv : (Fin b → Y) × (Fin b → Y),
          ‖∑ x, pairKernel K b x uv‖ ^ (2 * b) := by
  have h1 := pow_le_pow_left₀ (by positivity) (first_holder K hb) (2 * b)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h1
  have h2 := sum_pow_le_card_mul
    (fun uv : (Fin b → Y) × (Fin b → Y) => ‖∑ x, pairKernel K b x uv‖)
    (fun _ => norm_nonneg _) (show 1 ≤ 2 * b by omega)
  have hcard : Fintype.card ((Fin b → Y) × (Fin b → Y)) = (Fintype.card Y) ^ (2 * b) := by
    simp [Fintype.card_fun, ← pow_add, two_mul]
  have hcardR : (Fintype.card ((Fin b → Y) × (Fin b → Y)) : ℝ) =
      (Fintype.card Y : ℝ) ^ (2 * b) := by exact_mod_cast hcard
  rw [hcardR, ← pow_mul] at h2
  calc
    _ ≤ (Fintype.card X : ℝ) ^ ((2 * b - 1) * (2 * b)) *
        (∑ uv : (Fin b → Y) × (Fin b → Y), ‖∑ x, pairKernel K b x uv‖) ^ (2 * b) := h1
    _ ≤ (Fintype.card X : ℝ) ^ ((2 * b - 1) * (2 * b)) *
        ((Fintype.card Y : ℝ) ^ ((2 * b) * (2 * b - 1)) *
          ∑ uv : (Fin b → Y) × (Fin b → Y), ‖∑ x, pairKernel K b x uv‖ ^ (2 * b)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [mul_pow, mul_comm (2 * b - 1)]; ring

end NT0374R1DoubleHolder
end

/- Source: .workspace/tmp/NT0374R1DoubleMomentWork.lean -/
section

namespace NT0374R1DoubleMoment
open scoped BigOperators ComplexConjugate Classical
open NT0374R1DoubleHolder

/-- Exact grouping by a finite signature, including multiplicity. -/
lemma sum_by_fibers {I D R : Type*} [Fintype I] [Fintype D]
    [CommSemiring R] (f : I → D) (v : D → R) :
    ∑ i, v (f i) = ∑ d, ((Finset.univ.filter (fun i => f i = d)).card : R) * v d := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f v]
  simp only [Finset.sum_const, nsmul_eq_mul]

lemma sum_by_fibers_le {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D) (v : D → ℝ) (hv : ∀ d, 0 ≤ v d) (J : ℝ)
    (hJ : ∀ d, ((Finset.univ.filter (fun i => f i = d)).card : ℝ) ≤ J) :
    ∑ i, v (f i) ≤ J * ∑ d, v d := by
  rw [sum_by_fibers, Finset.mul_sum]
  exact Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right (hJ d) (hv d))

/-- Summing the expanded second moment costs the maximum signature
multiplicity, followed by the rectangular Fourier kernel. -/
theorem second_moment_sum {X D G : Type*} [Fintype X] [Fintype D] [Fintype G]
    (L : X → D → ℂ) {b : ℕ}
    (sigX : ((Fin b → X) × (Fin b → X)) → G)
    (χ : D → G → ℂ) (JX : ℝ)
    (hpair : ∀ d uv, pairKernel (fun d x => L x d) b d uv = χ d (sigX uv))
    (hJ : ∀ g, ((Finset.univ.filter (fun uv => sigX uv = g)).card : ℝ) ≤ JX) :
    ∑ d, ‖∑ x, L x d‖ ^ (2 * b) ≤ JX * ∑ g, ‖∑ d, χ d g‖ := by
  classical
  have hnonneg : 0 ≤ ∑ d, ‖∑ x, L x d‖ ^ (2 * b) := by positivity
  have hexp : ((∑ d, ‖∑ x, L x d‖ ^ (2 * b) : ℝ) : ℂ) =
      ∑ g, ((Finset.univ.filter (fun uv => sigX uv = g)).card : ℂ) * ∑ d, χ d g := by
    rw [Complex.ofReal_sum]
    simp_rw [even_moment_expansion (fun d x => L x d), hpair]
    rw [Finset.sum_comm]
    exact sum_by_fibers sigX (fun g => ∑ d, χ d g)
  calc
    _ = ‖((∑ d, ‖∑ x, L x d‖ ^ (2 * b) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ∑ g, ‖((Finset.univ.filter (fun uv => sigX uv = g)).card : ℂ) *
        ∑ d, χ d g‖ := by rw [hexp]; exact norm_sum_le _ _
    _ = ∑ g, ((Finset.univ.filter (fun uv => sigX uv = g)).card : ℝ) *
        ‖∑ d, χ d g‖ := by simp only [norm_mul, Complex.norm_natCast]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_right (hJ g) (norm_nonneg _))

/-- Double-Hölder plus two exact signed-signature moment expansions.
All hypotheses concern algebraic identities or fiber cardinalities. The
remaining factor is a finite Fourier kernel, not an assumed sum bound. -/
theorem bilinear_two_moments
    {X Y D G : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype G]
    (K : X → Y → ℂ) (L : X → D → ℂ) {b : ℕ} (hb : 1 ≤ b)
    (sigY : ((Fin b → Y) × (Fin b → Y)) → D)
    (sigX : ((Fin b → X) × (Fin b → X)) → G)
    (χ : D → G → ℂ) (JX JY : ℝ) (hJY0 : 0 ≤ JY)
    (hpairY : ∀ x uv, pairKernel K b x uv = L x (sigY uv))
    (hpairX : ∀ d uv, pairKernel (fun d x => L x d) b d uv = χ d (sigX uv))
    (hJX : ∀ g, ((Finset.univ.filter (fun uv => sigX uv = g)).card : ℝ) ≤ JX)
    (hJY : ∀ d, ((Finset.univ.filter (fun uv => sigY uv = d)).card : ℝ) ≤ JY) :
    ‖∑ x, ∑ y, K x y‖ ^ ((2 * b) * (2 * b)) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ ((2 * b) * (2 * b - 1)) *
        JY * JX * ∑ g, ‖∑ d, χ d g‖ := by
  have hgroup : ∑ uv : (Fin b → Y) × (Fin b → Y),
      ‖∑ x, pairKernel K b x uv‖ ^ (2 * b) ≤ JY * ∑ d, ‖∑ x, L x d‖ ^ (2 * b) := by
    simp_rw [hpairY]
    exact sum_by_fibers_le sigY (fun d => ‖∑ x, L x d‖ ^ (2 * b))
      (fun _ => by positivity) JY hJY
  have hsecond := second_moment_sum L sigX χ JX hpairX hJX
  calc
    _ ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ ((2 * b) * (2 * b - 1)) *
        (JY * ∑ d, ‖∑ x, L x d‖ ^ (2 * b)) :=
      (double_holder K hb).trans (mul_le_mul_of_nonneg_left hgroup (by positivity))
    _ ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ ((2 * b) * (2 * b - 1)) *
        (JY * (JX * ∑ g, ‖∑ d, χ d g‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsecond hJY0) (by positivity)
    _ = _ := by ring

end NT0374R1DoubleMoment
end

/- Source: .workspace/tmp/NT0374R1BilinearCharacterWork.lean -/
section

/-! Bilinear character specialization of the exact double-moment reduction.
The character API below follows Salt/ExpSum/Basic.lean, copyright 2026
Jason Hickey, authors Jason Hickey and Claude, Apache 2.0 license.
-/
namespace NT0374R1BilinearCharacter
open scoped BigOperators ComplexConjugate Classical
open NT0374R1DoubleHolder NT0374R1DoubleMoment

noncomputable def eR (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

@[simp] lemma norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  have h : eR x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [eR]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  rw [eR, eR, eR, ← Complex.exp_add]; congr 1; push_cast; ring

lemma eR_neg (x : ℝ) : eR (-x) = (eR x)⁻¹ := by
  rw [eR, eR, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma conj_eR (x : ℝ) : conj (eR x) = eR (-x) := by
  rw [eR_neg]; exact (Complex.inv_eq_conj (norm_eR x)).symm

lemma eR_mul_conj (x y : ℝ) : eR x * conj (eR y) = eR (x - y) := by
  rw [conj_eR, ← eR_add, ← sub_eq_add_neg]

lemma eR_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  induction s using Finset.induction with
  | empty => simp [eR]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eR_add, ih]

noncomputable def charKernel {X Y J : Type*} [Fintype J]
    (α : J → ℝ) (u : X → J → ℝ) (v : Y → J → ℝ) (x : X) (y : Y) : ℂ :=
  eR (∑ j, α j * u x j * v y j)

noncomputable def signedSignature {X J : Type*} (u : X → J → ℝ) (b : ℕ)
    (uv : (Fin b → X) × (Fin b → X)) (j : J) : ℝ :=
  (∑ i, u (uv.1 i) j) - ∑ i, u (uv.2 i) j

lemma charKernel_symm {X Y J : Type*} [Fintype J]
    (α : J → ℝ) (u : X → J → ℝ) (v : Y → J → ℝ) (x : X) (y : Y) :
    charKernel α u v x y = charKernel α v u y x := by
  unfold charKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The signed-pair moment of the original bilinear character is the character
at the exact signed signature. -/
theorem pairKernel_charKernel {X Y J : Type*} [Fintype Y] [Fintype J]
    (α : J → ℝ) (u : X → J → ℝ) (v : Y → J → ℝ) (b : ℕ)
    (x : X) (uv : (Fin b → Y) × (Fin b → Y)) :
    pairKernel (charKernel α u v) b x uv =
      eR (∑ j, α j * u x j * signedSignature v b uv j) := by
  have hprod (t : Fin b → Y) : (∏ i, charKernel α u v x (t i)) =
      eR (∑ j, α j * u x j * ∑ i, v (t i) j) := by
    unfold charKernel
    rw [← eR_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [pairKernel, hprod, hprod, eR_mul_conj]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [signedSignature]
  ring

/-- Exact specialization to a polynomial in the product `x*y`. -/
lemma charKernel_power {X Y : Type*} {k : ℕ}
    (α : Fin k → ℝ) (x : X → ℝ) (y : Y → ℝ) (a : X) (b : Y) :
    charKernel α (fun a j => x a ^ ((j : ℕ) + 1))
      (fun b j => y b ^ ((j : ℕ) + 1)) a b =
        eR (∑ j : Fin k, α j * (x a * y b) ^ ((j : ℕ) + 1)) := by
  unfold charKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

/-- A bilinear polynomial character is controlled by two exact signature
multiplicities and a finite Fourier kernel. No cancellation hypothesis for the
original sum is used. -/
theorem bilinear_character_two_moments
    {X Y D G J : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype G] [Fintype J]
    (α : J → ℝ) (u : X → J → ℝ) (v : Y → J → ℝ) {b : ℕ} (hb : 1 ≤ b)
    (sigY : ((Fin b → Y) × (Fin b → Y)) → D)
    (sigX : ((Fin b → X) × (Fin b → X)) → G)
    (dvec : D → J → ℝ) (gvec : G → J → ℝ)
    (hYvec : ∀ uv j, dvec (sigY uv) j = signedSignature v b uv j)
    (hXvec : ∀ uv j, gvec (sigX uv) j = signedSignature u b uv j)
    (JX JY : ℝ) (hJY0 : 0 ≤ JY)
    (hJX : ∀ g, ((Finset.univ.filter (fun uv => sigX uv = g)).card : ℝ) ≤ JX)
    (hJY : ∀ d, ((Finset.univ.filter (fun uv => sigY uv = d)).card : ℝ) ≤ JY) :
    ‖∑ x, ∑ y, charKernel α u v x y‖ ^ ((2 * b) * (2 * b)) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ ((2 * b) * (2 * b - 1)) *
        JY * JX * ∑ g, ‖∑ d, charKernel α dvec gvec d g‖ := by
  apply bilinear_two_moments (charKernel α u v) (charKernel α u dvec) hb
    sigY sigX (charKernel α dvec gvec) JX JY hJY0 _ _ hJX hJY
  · intro x uv
    rw [pairKernel_charKernel]
    simp only [charKernel, hYvec]
  · intro d uv
    have hfun : (fun d x => charKernel α u dvec x d) = charKernel α dvec u := by
      funext d x
      exact charKernel_symm α u dvec x d
    rw [hfun, pairKernel_charKernel]
    simp only [charKernel, hXvec]

end NT0374R1BilinearCharacter
end

/- Source: .workspace/tmp/NT0374R1ProgressionSieveWork.lean -/
section

namespace NT0374R1ProgressionSieve
open Salt.LS
open scoped BigOperators

lemma dist_one_eq_abs_of_le_half {x y : ℝ} (h : |x - y| ≤ 1 / 2) :
    dist₁ x y = |x - y| := by
  apply le_antisymm (dist₁_le_abs x y)
  unfold dist₁
  by_cases hn : round (x - y) = 0
  · simp [hn]
  · have hni : (1 : ℤ) ≤ |round (x - y)| := Int.one_le_abs hn
    have hnR : (1 : ℝ) ≤ |(round (x - y) : ℝ)| := by exact_mod_cast hni
    have htri := abs_add_le ((round (x - y) : ℝ) - (x - y)) (x - y)
    rw [sub_add_cancel, abs_sub_comm] at htri
    linarith

lemma progression_spaced {L : ℕ} {α θ : ℝ} (hα : 0 < α)
    (hspan : α * (L : ℝ) ≤ 1 / 2) :
    Spaced α (fun i : Fin L => α * (i : ℝ) + θ) := by
  intro i j hij
  have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by
    intro h
    have heq : i.val = j.val := by exact_mod_cast sub_eq_zero.mp h
    exact hij (Fin.ext heq)
  have hdiff : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    exact_mod_cast Int.one_le_abs hne
  have hib : (i : ℝ) < L := by exact_mod_cast i.isLt
  have hjb : (j : ℝ) < L := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hmax : |(i : ℝ) - j| ≤ L := by rw [abs_le]; constructor <;> linarith
  have hid : |α * (i : ℝ) + θ - (α * (j : ℝ) + θ)| = α * |(i : ℝ) - j| := by
    rw [show α * (i : ℝ) + θ - (α * (j : ℝ) + θ) = α * ((i : ℝ) - j) by ring,
      abs_mul, abs_of_pos hα]
  have hhalf : |α * (i : ℝ) + θ - (α * (j : ℝ) + θ)| ≤ 1 / 2 := by
    rw [hid]
    exact (mul_le_mul_of_nonneg_left hmax hα.le).trans hspan
  rw [dist_one_eq_abs_of_le_half hhalf, hid]
  nlinarith

lemma progression_block_sieve {L N : ℕ} {α θ : ℝ}
    (hα : 0 < α) (hαhalf : α ≤ 1 / 2) (hspan : α * (L : ℝ) ≤ 1 / 2)
    (a : ℕ → ℂ) :
    ∑ i ∈ Finset.range L, ‖expSum N a (α * (i : ℝ) + θ)‖ ^ 2 ≤
      (α⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖expSum N a (α * (i : ℝ) + θ)‖ ^ 2) L]
  exact analytic_LS (N := N) a (progression_spaced (θ := θ) hα hspan) hα hαhalf

lemma sum_range_blocks (f : ℕ → ℝ) (B L : ℕ) :
    ∑ i ∈ Finset.range (B * L), f i =
      ∑ q ∈ Finset.range B, ∑ r ∈ Finset.range L, f (q * L + r) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Progressions of arbitrary length are split into short spaced pieces.
The sampling coefficients and translation remain completely arbitrary. -/
theorem progression_sieve {M L N : ℕ} {α θ : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hspan : α * (L : ℝ) ≤ 1 / 2) (a : ℕ → ℂ) :
    ∑ i ∈ Finset.range M, ‖expSum N a (α * (i : ℝ) + θ)‖ ^ 2 ≤
      ((M / L + 1 : ℕ) : ℝ) *
        ((α⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) := by
  have hML : M ≤ (M / L + 1) * L := by
    have hmod := Nat.mod_lt M hL
    have heq := Nat.div_add_mod M L
    simp only [Nat.add_mul, one_mul]
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range ((M / L + 1) * L),
        ‖expSum N a (α * (i : ℝ) + θ)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hML)
        (fun _ _ _ => sq_nonneg _)
    _ = ∑ q ∈ Finset.range (M / L + 1), ∑ r ∈ Finset.range L,
        ‖expSum N a (α * ((q * L + r : ℕ) : ℝ) + θ)‖ ^ 2 :=
      sum_range_blocks _ _ _
    _ ≤ ∑ _q ∈ Finset.range (M / L + 1),
        (α⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have h := progression_block_sieve (L := L) (N := N)
        (θ := α * ((q * L : ℕ) : ℝ) + θ) hα hαhalf hspan a
      convert h using 1
      apply Finset.sum_congr rfl
      intro r hr
      congr 3
      push_cast
      ring
    _ = _ := by simp

end NT0374R1ProgressionSieve

namespace NT0374R1ProgressionSieve
open Salt.LS
open scoped BigOperators

/-- Explicit second-moment packing for a real arithmetic progression. -/
theorem small_step_sieve {M N : ℕ} {α θ : ℝ}
    (hα : 0 < α) (hαquarter : α ≤ 1 / 4) (a : ℕ → ℂ) :
    ∑ i ∈ Finset.range M, ‖expSum N a (α * (i : ℝ) + θ)‖ ^ 2 ≤
      (4 * (M : ℝ) * α + 1) *
        ((α⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) := by
  let L : ℕ := ⌊1 / (2 * α)⌋₊
  have hinv : (2 : ℝ) ≤ 1 / (2 * α) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α)).2
    linarith
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa only [Nat.cast_one] using
    ((by norm_num : (1 : ℝ) ≤ 2).trans hinv))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hfloor : (L : ℝ) ≤ 1 / (2 * α) := Nat.floor_le (by positivity)
  have hfloorlo : 1 / (2 * α) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLlo : 1 / (4 * α) ≤ (L : ℝ) := by
    have heq : 1 / (4 * α) = (1 / (2 * α)) / 2 := by ring
    rw [heq]
    linarith
  have hLspan : α * (L : ℝ) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α)).mp hfloor
    nlinarith
  have hcount : ((M / L + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) * α + 1 := by
    have hquot : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := Nat.cast_div_le
    have hLprod := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)).mp hLlo
    have hdiv : (M : ℝ) / (L : ℝ) ≤ 4 * (M : ℝ) * α := by
      apply (div_le_iff₀ hL0).2
      have h := mul_le_mul_of_nonneg_left hLprod (show (0 : ℝ) ≤ M by positivity)
      nlinarith
    push_cast
    linarith
  exact (progression_sieve (Nat.lt_of_lt_of_le (by decide : 0 < 1) hL1)
    hα (by linarith) hLspan a).trans
      (mul_le_mul_of_nonneg_right hcount (by positivity))

/-- A first-moment Fourier-kernel bound obtained from the progression large
sieve and Cauchy--Schwarz. There is no hidden degree-dependent constant. -/
theorem small_step_first_moment {M N : ℕ} {α θ : ℝ}
    (hα : 0 < α) (hαquarter : α ≤ 1 / 4) :
    (∑ i ∈ Finset.range M, ‖expSum N (fun _ => 1) (α * (i : ℝ) + θ)‖) ^ 2 ≤
      (M : ℝ) * (4 * (M : ℝ) * α + 1) * (α⁻¹ + 13 * N) * N := by
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range M)
    (f := fun i => ‖expSum N (fun _ => 1) (α * (i : ℝ) + θ)‖)
  have hs := small_step_sieve (M := M) (N := N) (θ := θ) hα hαquarter (fun _ => 1)
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hs hCS
  exact hCS.trans (by nlinarith [mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ M by positivity)])

end NT0374R1ProgressionSieve
end

/- Source: .workspace/tmp/NT0374R1RectangularKernelWork.lean -/
section

namespace NT0374R1RectangularKernel
open scoped BigOperators ComplexConjugate Classical
open NT0374R1BilinearCharacter NT0374R1ProgressionSieve

/-- Shifting the inner integer interval changes only a unit-modulus factor. -/
lemma shifted_geometric_norm (N : ℕ) (s ω : ℝ) :
    ‖∑ h : Fin N, eR (((h : ℝ) - s) * ω)‖ =
      ‖Salt.LS.expSum N (fun _ => 1) ω‖ := by
  have hterm (h : Fin N) : eR (((h : ℝ) - s) * ω) =
      eR (-s * ω) * eR ((h : ℝ) * ω) := by
    rw [← eR_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, norm_mul, norm_eR, one_mul]
  congr 1
  rw [Salt.LS.expSum, ← Fin.sum_univ_eq_sum_range
    (fun h : ℕ => (1 : ℂ) * Salt.LS.e ((h : ℝ) * ω)) N]
  simp only [one_mul, eR, Salt.LS.e]

/-- The scalar Fourier kernel over two independently shifted intervals. -/
theorem scalar_kernel_sq (M N : ℕ) {α : ℝ} (s t : ℝ)
    (hα : 0 < α) (hαquarter : α ≤ 1 / 4) :
    (∑ g : Fin M, ‖∑ h : Fin N,
      eR (α * ((h : ℝ) - s) * ((g : ℝ) - t))‖) ^ 2 ≤
      (M : ℝ) * (4 * (M : ℝ) * α + 1) * (α⁻¹ + 13 * N) * N := by
  have hnorm (g : Fin M) :
      ‖∑ h : Fin N, eR (α * ((h : ℝ) - s) * ((g : ℝ) - t))‖ =
        ‖Salt.LS.expSum N (fun _ => 1) (α * (g : ℝ) - α * t)‖ := by
    convert shifted_geometric_norm N s (α * (g : ℝ) - α * t) using 2
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    ring
  simp_rw [hnorm]
  have h := small_step_first_moment (M := M) (N := N) (θ := -α * t) hα hαquarter
  rw [← Fin.sum_univ_eq_sum_range
    (fun g : ℕ => ‖Salt.LS.expSum N (fun _ => 1) (α * (g : ℝ) + (-α * t))‖) M] at h
  simpa only [sub_eq_add_neg, neg_mul] using h

/-- Exact factorization of the rectangular multivariate kernel. -/
theorem rectangular_kernel_eq_product {J : Type*} [Fintype J]
    (M N : J → ℕ) (α s t : J → ℝ) :
    ∑ g : (j : J) → Fin (M j),
      ‖∑ d : (j : J) → Fin (N j),
        eR (∑ j, α j * ((d j : ℝ) - s j) * ((g j : ℝ) - t j))‖ =
      ∏ j, ∑ g : Fin (M j), ‖∑ d : Fin (N j),
        eR (α j * ((d : ℝ) - s j) * ((g : ℝ) - t j))‖ := by
  have hinner (g : (j : J) → Fin (M j)) :
      (∑ d : (j : J) → Fin (N j),
        eR (∑ j, α j * ((d j : ℝ) - s j) * ((g j : ℝ) - t j))) =
        ∏ j, ∑ d : Fin (N j), eR (α j * ((d : ℝ) - s j) * ((g j : ℝ) - t j)) := by
    simp_rw [eR_sum]
    exact (Fintype.prod_sum (fun (j : J) (d : Fin (N j)) =>
      eR (α j * ((d : ℝ) - s j) * ((g j : ℝ) - t j)))).symm
  simp_rw [hinner, norm_prod]
  exact (Fintype.prod_sum (fun (j : J) (g : Fin (M j)) =>
    ‖∑ d : Fin (N j), eR (α j * ((d : ℝ) - s j) * ((g : ℝ) - t j))‖)).symm

/-- Rectangular kernel bound with an absolute, explicit scalar constant.
This is the missing multidimensional packing factor in the two-moment method. -/
theorem rectangular_kernel_sq {J : Type*} [Fintype J]
    (M N : J → ℕ) (α s t : J → ℝ)
    (hα : ∀ j, 0 < α j) (hαquarter : ∀ j, α j ≤ 1 / 4) :
    (∑ g : (j : J) → Fin (M j),
      ‖∑ d : (j : J) → Fin (N j),
        eR (∑ j, α j * ((d j : ℝ) - s j) * ((g j : ℝ) - t j))‖) ^ 2 ≤
      ∏ j, (M j : ℝ) * (4 * (M j : ℝ) * α j + 1) *
        ((α j)⁻¹ + 13 * N j) * N j := by
  rw [rectangular_kernel_eq_product, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro j _
    positivity
  · intro j _
    exact scalar_kernel_sq (M j) (N j) (s j) (t j) (hα j) (hαquarter j)

end NT0374R1RectangularKernel

namespace NT0374R1RectangularKernel
open scoped BigOperators Classical
open NT0374R1BilinearCharacter

lemma scalar_kernel_trivial (M N : ℕ) (α s t : ℝ) :
    ∑ g : Fin M, ‖∑ h : Fin N,
      eR (α * ((h : ℝ) - s) * ((g : ℝ) - t))‖ ≤ (M : ℝ) * N := by
  calc
    _ ≤ ∑ _g : Fin M, (N : ℝ) := by
      apply Finset.sum_le_sum
      intro g _
      exact (norm_sum_le _ _).trans_eq (by simp)
    _ = _ := by simp

/-- Coordinates without a small coefficient use only the trivial bound.
Only the selected coefficient band needs the large-sieve hypotheses. -/
theorem rectangular_kernel_sq_mixed {J : Type*} [Fintype J]
    (M N : J → ℕ) (α s t : J → ℝ) (good : Finset J)
    (hα : ∀ j ∈ good, 0 < α j) (hαquarter : ∀ j ∈ good, α j ≤ 1 / 4) :
    (∑ g : (j : J) → Fin (M j),
      ‖∑ d : (j : J) → Fin (N j),
        eR (∑ j, α j * ((d j : ℝ) - s j) * ((g j : ℝ) - t j))‖) ^ 2 ≤
      ∏ j, if j ∈ good then
          (M j : ℝ) * (4 * (M j : ℝ) * α j + 1) * ((α j)⁻¹ + 13 * N j) * N j
        else ((M j : ℝ) * N j) ^ 2 := by
  rw [rectangular_kernel_eq_product, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro j _
    positivity
  · intro j _
    by_cases hj : j ∈ good
    · rw [if_pos hj]
      exact scalar_kernel_sq (M j) (N j) (s j) (t j) (hα j hj) (hαquarter j hj)
    · rw [if_neg hj]
      exact pow_le_pow_left₀ (by positivity) (scalar_kernel_trivial (M j) (N j) (α j) (s j) (t j)) 2

end NT0374R1RectangularKernel
end

/- Source: .workspace/tmp/NT0374R1ActualSignatureCountWork.lean -/
section

namespace NT0374R1ActualSignatureCount
open Salt.Vmvt
open scoped BigOperators Classical

/-- Shifted power-sum fibers of actual interval tuples are bounded by the
unshifted VMVT count. This is the multiplicity input to the bilinear method. -/
theorem signature_fiber_le_JkI {k b Q : ℕ} {D : Type*} [Fintype D]
    (sig : ((Fin b → Fin Q) × (Fin b → Fin Q)) → D)
    (offset : D → ℕ → ℤ)
    (hsig : ∀ uv j, j ∈ Finset.Icc 1 k →
      (∑ i, (((uv.1 i : ℕ) : ℤ) + 1) ^ j) =
        (∑ i, (((uv.2 i : ℕ) : ℤ) + 1) ^ j) + offset (sig uv) j)
    (d : D) :
    (Finset.univ.filter (fun uv => sig uv = d)).card ≤ JkI k b Q := by
  let f : ((Fin b → Fin Q) × (Fin b → Fin Q)) →
      ((Fin b → ℤ) × (Fin b → ℤ)) := fun uv =>
    (fun i => ((uv.1 i : ℕ) : ℤ) + 1, fun i => ((uv.2 i : ℕ) : ℤ) + 1)
  have hcount : (Finset.univ.filter (fun uv => sig uv = d)).card ≤
      JkShift k b (Finset.Ioc (0 : ℤ) (Q : ℤ)) (offset d) := by
    apply Finset.card_le_card_of_injOn f
    · intro uv huv
      have heq := (Finset.mem_filter.mp huv).2
      change f uv ∈ solSetN k b (offset d)
        (Fintype.piFinset fun _ : Fin b => Finset.Ioc (0 : ℤ) (Q : ℤ))
        (Fintype.piFinset fun _ : Fin b => Finset.Ioc (0 : ℤ) (Q : ℤ))
      rw [mem_solSetN]
      refine ⟨?_, ?_, ?_⟩
      · apply Fintype.mem_piFinset.mpr
        intro i
        change ((uv.1 i : ℕ) : ℤ) + 1 ∈ Finset.Ioc (0 : ℤ) (Q : ℤ)
        rw [Finset.mem_Ioc]
        have hi : ((uv.1 i : ℕ) : ℤ) < Q := by exact_mod_cast (uv.1 i).isLt
        have hi0 : (0 : ℤ) ≤ ((uv.1 i : ℕ) : ℤ) := by positivity
        omega
      · apply Fintype.mem_piFinset.mpr
        intro i
        change ((uv.2 i : ℕ) : ℤ) + 1 ∈ Finset.Ioc (0 : ℤ) (Q : ℤ)
        rw [Finset.mem_Ioc]
        have hi : ((uv.2 i : ℕ) : ℤ) < Q := by exact_mod_cast (uv.2 i).isLt
        have hi0 : (0 : ℤ) ≤ ((uv.2 i : ℕ) : ℤ) := by positivity
        omega
      · intro j hj
        simpa only [f, heq] using hsig uv j hj
    · intro uv huv uv' huv' h
      apply Prod.ext
      · funext i
        have hi := congrFun (congrArg Prod.fst h) i
        change ((uv.1 i : ℕ) : ℤ) + 1 = ((uv'.1 i : ℕ) : ℤ) + 1 at hi
        apply Fin.ext
        exact_mod_cast add_right_cancel hi
      · funext i
        have hi := congrFun (congrArg Prod.snd h) i
        change ((uv.2 i : ℕ) : ℤ) + 1 = ((uv'.2 i : ℕ) : ℤ) + 1 at hi
        apply Fin.ext
        exact_mod_cast add_right_cancel hi
  exact hcount.trans (Jk_shift_le k b (offset d) (Finset.Ioc (0 : ℤ) (Q : ℤ)))

/-- The actual fiber count is controlled by the genuine Salt VMVT, with its
explicit constant and its original classical residual. -/
theorem signature_fiber_vmvt {k r Q : ℕ} {D : Type*} [Fintype D]
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hQ : 1 ≤ Q)
    (sig : ((Fin (k * r) → Fin Q) × (Fin (k * r) → Fin Q)) → D)
    (offset : D → ℕ → ℤ)
    (hsig : ∀ uv j, j ∈ Finset.Icc 1 k →
      (∑ i, (((uv.1 i : ℕ) : ℤ) + 1) ^ j) =
        (∑ i, (((uv.2 i : ℕ) : ℤ) + 1) ^ j) + offset (sig uv) j)
    (d : D) :
    ((Finset.univ.filter (fun uv => sig uv = d)).card : ℝ) ≤
      vmvtConst k r * (Q : ℝ) ^ (vmvtExp k r) := by
  exact (show ((Finset.univ.filter (fun uv => sig uv = d)).card : ℝ) ≤
      (JkI k (k * r) Q : ℝ) by exact_mod_cast signature_fiber_le_JkI sig offset hsig d).trans
    (vmvt k r Q hk hr hQ)

end NT0374R1ActualSignatureCount
end

/- Source: .workspace/tmp/NT0374R1IntervalSignaturesWork.lean -/
section

namespace NT0374R1IntervalSignatures
open Salt.Vmvt
open scoped BigOperators Classical

abbrev Radius (b Q : ℕ) (j : ℕ) : ℕ := b * Q ^ j
abbrev Rect (k b Q : ℕ) := (j : Deg k) → Fin (2 * Radius b Q j + 1)

noncomputable def moment {b Q : ℕ}
    (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) (j : ℕ) : ℤ :=
  (∑ i, (((uv.1 i : ℕ) : ℤ) + 1) ^ j) -
    ∑ i, (((uv.2 i : ℕ) : ℤ) + 1) ^ j

lemma moment_bounds {b Q : ℕ} (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) (j : ℕ) :
    -(Radius b Q j : ℤ) ≤ moment uv j ∧ moment uv j ≤ Radius b Q j := by
  have hbds (t : Fin b → Fin Q) :
      (0 : ℤ) ≤ ∑ i, (((t i : ℕ) : ℤ) + 1) ^ j ∧
        (∑ i, (((t i : ℕ) : ℤ) + 1) ^ j) ≤ Radius b Q j := by
    constructor
    · apply Finset.sum_nonneg
      intro i _
      positivity
    · calc
        _ ≤ ∑ _i : Fin b, (Q : ℤ) ^ j := by
          apply Finset.sum_le_sum
          intro i _
          apply pow_le_pow_left₀ (by positivity)
          have h : ((t i : ℕ) : ℤ) < Q := by exact_mod_cast (t i).isLt
          omega
        _ = _ := by simp [Radius]
  have h1 := hbds uv.1
  have h2 := hbds uv.2
  unfold moment
  omega

noncomputable def signature {k b Q : ℕ}
    (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) : Rect k b Q := fun j =>
  ⟨(moment uv j + (Radius b Q j : ℤ)).toNat, by
    have h := moment_bounds uv (j : ℕ)
    have h0 : 0 ≤ moment uv j + (Radius b Q j : ℤ) := by omega
    have hnat : ((moment uv j + (Radius b Q j : ℤ)).toNat : ℤ) =
        moment uv j + Radius b Q j := Int.toNat_of_nonneg h0
    omega⟩

noncomputable def coord {k b Q : ℕ} (d : Rect k b Q) (j : Deg k) : ℤ :=
  ((d j : ℕ) : ℤ) - Radius b Q j

lemma coord_signature {k b Q : ℕ}
    (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) (j : Deg k) :
    coord (signature (k := k) uv) j = moment uv j := by
  unfold coord signature
  dsimp
  change ((moment uv j + (Radius b Q j : ℤ)).toNat : ℤ) - (Radius b Q j : ℤ) = moment uv j
  have h0 : 0 ≤ moment uv j + (Radius b Q j : ℤ) := by
    have h := moment_bounds uv (j : ℕ)
    omega
  rw [Int.toNat_of_nonneg h0]
  ring

noncomputable def offset {k b Q : ℕ} (d : Rect k b Q) (j : ℕ) : ℤ :=
  if hj : j ∈ Finset.Icc 1 k then coord d ⟨j, hj⟩ else 0

theorem signature_fiber_bound {k b Q : ℕ} (d : Rect k b Q) :
    (Finset.univ.filter (fun uv : (Fin b → Fin Q) × (Fin b → Fin Q) =>
      signature (k := k) uv = d)).card ≤ JkI k b Q := by
  classical
  have hsig : ∀ (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) j, j ∈ Finset.Icc 1 k →
      (∑ i, (((uv.1 i : ℕ) : ℤ) + 1) ^ j) =
        (∑ i, (((uv.2 i : ℕ) : ℤ) + 1) ^ j) +
          offset (k := k) (b := b) (Q := Q) (signature uv) j := by
    intro uv j hj
    rw [offset, dif_pos hj, coord_signature]
    unfold moment
    ring
  convert NT0374R1ActualSignatureCount.signature_fiber_le_JkI (k := k) (b := b) (Q := Q)
    (signature (k := k)) (offset (k := k) (b := b) (Q := Q)) hsig d using 1
  congr 1
  ext uv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def realCoord {k b Q : ℕ} (d : Rect k b Q) (j : Deg k) : ℝ :=
  (d j : ℝ) - (Radius b Q j : ℝ)

lemma realCoord_signature {k b Q : ℕ}
    (uv : (Fin b → Fin Q) × (Fin b → Fin Q)) (j : Deg k) :
    realCoord (signature uv) j =
      NT0374R1BilinearCharacter.signedSignature
        (fun (x : Fin Q) (j : Deg k) => ((x : ℝ) + 1) ^ (j : ℕ)) b uv j := by
  have h := coord_signature (k := k) uv j
  have hr : ((coord (signature uv) j : ℤ) : ℝ) = (moment uv j : ℝ) := by exact_mod_cast h
  simpa only [coord, realCoord, moment, NT0374R1BilinearCharacter.signedSignature,
    Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one] using hr

end NT0374R1IntervalSignatures
end

/- Source: .workspace/tmp/NT0374R1PolynomialBilinearWork.lean -/
section

set_option maxHeartbeats 400000

namespace NT0374R1PolynomialBilinear
open Salt.Vmvt NT0374R1IntervalSignatures
open NT0374R1BilinearCharacter NT0374R1RectangularKernel
open scoped BigOperators Classical

noncomputable def polySum {k : ℕ} (Q : ℕ) (α : Deg k → ℝ) : ℂ :=
  ∑ x : Fin Q, ∑ y : Fin Q,
    eR (∑ j : Deg k, α j * (((x : ℝ) + 1) * ((y : ℝ) + 1)) ^ (j : ℕ))

noncomputable def kernelCost {k : ℕ} (b Q : ℕ) (α : Deg k → ℝ)
    (good : Finset (Deg k)) : ℝ :=
  ∏ j : Deg k, let M : ℝ := 2 * (Radius b Q j : ℝ) + 1
    if j ∈ good then M * (4 * M * α j + 1) * ((α j)⁻¹ + 13 * M) * M
    else (M * M) ^ 2

lemma kernelCost_nonneg {k b Q : ℕ} {α : Deg k → ℝ} {good : Finset (Deg k)}
    (hα : ∀ j ∈ good, 0 < α j) : 0 ≤ kernelCost b Q α good := by
  unfold kernelCost
  apply Finset.prod_nonneg
  intro j _
  dsimp
  split_ifs with hj
  · have := hα j hj
    positivity
  · positivity

/-- An effective unconditional bilinear polynomial moment bound. The only
coefficient restrictions concern the chosen small-coefficient band; all other
coordinates use the trivial estimate. The VMVT count here is the actual
integer power-sum count, not an abstract moment hypothesis. -/
theorem polynomial_bilinear_moment {k b Q : ℕ} (hb : 1 ≤ b)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hα : ∀ j ∈ good, 0 < α j) (hαquarter : ∀ j ∈ good, α j ≤ 1 / 4) :
    ‖polySum Q α‖ ^ (((2 * b) * (2 * b)) * 2) ≤
      ((Q : ℝ) * Q) ^ (((2 * b) * (2 * b - 1)) * 2) *
        (JkI k b Q : ℝ) ^ 4 * kernelCost b Q α good := by
  classical
  letI : DecidableEq (Deg k) := Classical.decEq _
  let u : Fin Q → Deg k → ℝ := fun x j => ((x : ℝ) + 1) ^ (j : ℕ)
  let K : ℝ := ∑ g : Rect k b Q, ‖∑ d : Rect k b Q,
    charKernel α realCoord realCoord d g‖
  have hJ (d : Rect k b Q) :
      ((Finset.univ.filter (fun uv : (Fin b → Fin Q) × (Fin b → Fin Q) =>
        signature uv = d)).card : ℝ) ≤ (JkI k b Q : ℝ) := by
    convert (show (((Finset.univ.filter (fun uv : (Fin b → Fin Q) × (Fin b → Fin Q) =>
      signature uv = d)).card : ℝ)) ≤ (JkI k b Q : ℝ) from by
        exact_mod_cast signature_fiber_bound d) using 1
  have h := bilinear_character_two_moments α u u hb
    (signature (k := k)) (signature (k := k)) realCoord realCoord
    (fun uv j => realCoord_signature uv j) (fun uv j => realCoord_signature uv j)
    (JkI k b Q : ℝ) (JkI k b Q : ℝ) (Nat.cast_nonneg _)
    (fun d => by
      convert hJ d using 1 <;> congr 2 <;> ext uv <;> simp)
    (fun d => by
      convert hJ d using 1 <;> congr 2 <;> ext uv <;> simp)
  have hsum : (∑ x, ∑ y, charKernel α u u x y) = polySum Q α := by
    unfold polySum charKernel
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [u]
    rw [mul_pow]
    ring
  rw [hsum] at h
  simp only [Fintype.card_fin] at h
  change ‖polySum Q α‖ ^ ((2 * b) * (2 * b)) ≤
    ((Q : ℝ) * Q) ^ ((2 * b) * (2 * b - 1)) * (JkI k b Q : ℝ) * (JkI k b Q : ℝ) * K at h
  have hK : K ^ 2 ≤ kernelCost b Q α good := by
    have hk := rectangular_kernel_sq_mixed
      (fun j : Deg k => 2 * Radius b Q j + 1)
      (fun j : Deg k => 2 * Radius b Q j + 1)
      α (fun j => (Radius b Q j : ℝ)) (fun j => (Radius b Q j : ℝ)) good hα hαquarter
    change (∑ g : Rect k b Q, ‖∑ d : Rect k b Q,
      eR (∑ j : Deg k, α j * ((d j : ℝ) - (Radius b Q j : ℝ)) *
        ((g j : ℝ) - (Radius b Q j : ℝ)))‖) ^ 2 ≤ _
    unfold kernelCost
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hk
    simpa only [Radius, Nat.cast_mul] using hk
  have hsquared := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul] at hsquared
  calc
    _ ≤ (((Q : ℝ) * Q) ^ ((2 * b) * (2 * b - 1)) *
        (JkI k b Q : ℝ) * (JkI k b Q : ℝ) * K) ^ 2 := hsquared
    _ = (((Q : ℝ) * Q) ^ (((2 * b) * (2 * b - 1)) * 2) *
        (JkI k b Q : ℝ) ^ 4) * K ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

/-- The preceding actual bilinear estimate consumes the genuine VMVT with
its effective constant and classical residual. -/
theorem polynomial_bilinear_vmvt {k r Q : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hQ : 1 ≤ Q)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hα : ∀ j ∈ good, 0 < α j) (hαquarter : ∀ j ∈ good, α j ≤ 1 / 4) :
    ‖polySum Q α‖ ^ (((2 * (k * r)) * (2 * (k * r))) * 2) ≤
      ((Q : ℝ) * Q) ^ (((2 * (k * r)) * (2 * (k * r) - 1)) * 2) *
        (vmvtConst k r * (Q : ℝ) ^ (vmvtExp k r)) ^ 4 * kernelCost (k * r) Q α good := by
  have hb : 1 ≤ k * r := by nlinarith
  have h := polynomial_bilinear_moment (Q := Q) hb α good hα hαquarter
  have hvm := pow_le_pow_left₀ (Nat.cast_nonneg (JkI k (k * r) Q)) (vmvt k r Q hk hr hQ) 4
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvm (by positivity)) (kernelCost_nonneg hα))

end NT0374R1PolynomialBilinear
end

/- Source: .workspace/tmp/NT0374R1KernelBudgetWork.lean -/
section

namespace NT0374R1KernelBudget
open scoped BigOperators Classical

lemma scalar_cost_bound {M α E : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hE : 0 ≤ E) (hαE : α ≤ E) (hME : 1 ≤ M * E)
    (hαM : 1 ≤ α * M ^ 2 * E) :
    M * (4 * M * α + 1) * (α⁻¹ + 13 * M) * M ≤ 70 * M ^ 4 * E := by
  have h1 : M ^ 3 ≤ M ^ 4 * E := by
    have h := mul_le_mul_of_nonneg_left hME (pow_nonneg hM 3)
    nlinarith only [h]
  have h2 : M ^ 4 * α ≤ M ^ 4 * E :=
    mul_le_mul_of_nonneg_left hαE (pow_nonneg hM 4)
  have h3 : M ^ 2 * α⁻¹ ≤ M ^ 4 * E := by
    apply (mul_le_mul_iff_left₀ hα).mp
    have hinv : α⁻¹ * α = 1 := inv_mul_cancel₀ (ne_of_gt hα)
    have h := mul_le_mul_of_nonneg_left hαM (pow_nonneg hM 2)
    nlinarith only [h, hinv]
  have hexpand : M * (4 * M * α + 1) * (α⁻¹ + 13 * M) * M =
      17 * M ^ 3 + 52 * M ^ 4 * α + M ^ 2 * α⁻¹ := by
    field_simp
    <;> ring
  rw [hexpand]
  nlinarith only [h1, h2, h3]

lemma scalar_cost_envelope {M α β t j : ℝ}
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (hj : 0 ≤ j)
    (hM : Real.exp (β * j * t / 2) ≤ M)
    (hαlo : Real.exp (-(3 * β * j * t / 4)) ≤ α)
    (hαhi : α ≤ Real.exp (-(β * j * t / 16))) :
    M * (4 * M * α + 1) * (α⁻¹ + 13 * M) * M ≤
      70 * M ^ 4 * Real.exp (-(β * j * t / 16)) := by
  have hα : 0 < α := lt_of_lt_of_le (Real.exp_pos _) hαlo
  have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans hM
  apply scalar_cost_bound hM0 hα (Real.exp_pos _).le hαhi
  · calc
      1 ≤ Real.exp (β * j * t / 2) * Real.exp (-(β * j * t / 16)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith only [mul_nonneg (mul_nonneg hβ hj) ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
  · calc
      1 ≤ Real.exp (-(3 * β * j * t / 4)) *
          (Real.exp (β * j * t / 2)) ^ 2 * Real.exp (-(β * j * t / 16)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith only [mul_nonneg (mul_nonneg hβ hj) ht]
      _ ≤ _ := by gcongr

/-- The scalar savings multiply over any selected coordinate band. -/
theorem product_cost_envelope {J : Type*} [Fintype J]
    (M α order : J → ℝ) (good : Finset J) {β t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (horder : ∀ j, 0 ≤ order j)
    (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j ∈ good, Real.exp (β * order j * t / 2) ≤ M j)
    (hαlo : ∀ j ∈ good, Real.exp (-(3 * β * order j * t / 4)) ≤ α j)
    (hαhi : ∀ j ∈ good, α j ≤ Real.exp (-(β * order j * t / 16))) :
    (∏ j, if j ∈ good then
        M j * (4 * M j * α j + 1) * ((α j)⁻¹ + 13 * M j) * M j
      else (M j * M j) ^ 2) ≤
      (70 : ℝ) ^ Fintype.card J * (∏ j, M j) ^ 4 *
        Real.exp (-(β * t / 16) * ∑ j ∈ good, order j) := by
  have hpoint (j : J) :
      (if j ∈ good then M j * (4 * M j * α j + 1) * ((α j)⁻¹ + 13 * M j) * M j
        else (M j * M j) ^ 2) ≤
      70 * M j ^ 4 * Real.exp (if j ∈ good then -(β * order j * t / 16) else 0) := by
    split_ifs with hj
    · exact scalar_cost_envelope hβ ht (horder j) (hM j hj) (hαlo j hj) (hαhi j hj)
    · rw [Real.exp_zero]
      nlinarith only [pow_nonneg (hM0 j) 4]
  calc
    _ ≤ ∏ j, 70 * M j ^ 4 * Real.exp
        (if j ∈ good then -(β * order j * t / 16) else 0) := by
      apply Finset.prod_le_prod
      · intro j _
        split_ifs with hj
        · have := lt_of_lt_of_le (Real.exp_pos _) (hαlo j hj)
          have := hM0 j
          positivity
        · positivity
      · intro j _
        exact hpoint j
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Finset.prod_pow, ← Real.exp_sum]
      congr 2
      rw [Finset.sum_ite]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end NT0374R1KernelBudget
end

/- Source: .workspace/tmp/NT0374R1ActualKernelBudgetWork.lean -/
section

namespace NT0374R1ActualKernelBudget
open Salt.Vmvt NT0374R1IntervalSignatures NT0374R1PolynomialBilinear NT0374R1KernelBudget
open scoped BigOperators Classical

lemma radius_box_bounds {b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) (j : ℕ) :
    (Q : ℝ) ^ j ≤ 2 * (Radius b Q j : ℝ) + 1 ∧
      2 * (Radius b Q j : ℝ) + 1 ≤ (2 * (b : ℝ) + 1) * (Q : ℝ) ^ j := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpow : (1 : ℝ) ≤ (Q : ℝ) ^ j := one_le_pow₀ hQR
  simp only [Radius, Nat.cast_mul, Nat.cast_pow]
  constructor <;> nlinarith only [hbR, hpow, mul_le_mul_of_nonneg_right hbR (by positivity : 0 ≤ (Q : ℝ) ^ j)]

lemma radius_box_exp_lower {b Q j : ℕ} {β t : ℝ}
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hlogQ : β * t / 2 ≤ Real.log Q) :
    Real.exp (β * (j : ℝ) * t / 2) ≤ 2 * (Radius b Q j : ℝ) + 1 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  apply le_trans _ (radius_box_bounds hb hQ j).1
  rw [← Real.exp_log hQ0, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlogQ (by positivity : (0 : ℝ) ≤ j)]

lemma card_Deg (k : ℕ) : Fintype.card (Deg k) = k := by
  simp [Deg, Nat.card_Icc]

/-- Explicit coefficient-band gain in the actual rectangular signature box. -/
theorem kernelCost_envelope {k b Q : ℕ} {β t : ℝ}
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hlogQ : β * t / 2 ≤ Real.log Q)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hαlo : ∀ j ∈ good, Real.exp (-(3 * β * (j : ℝ) * t / 4)) ≤ α j)
    (hαhi : ∀ j ∈ good, α j ≤ Real.exp (-(β * (j : ℝ) * t / 16))) :
    kernelCost b Q α good ≤
      (70 : ℝ) ^ k * (∏ j : Deg k, (2 * (Radius b Q j : ℝ) + 1)) ^ 4 *
        Real.exp (-(β * t / 16) * ∑ j ∈ good, (j : ℝ)) := by
  have h := product_cost_envelope
    (fun j : Deg k => 2 * (Radius b Q j : ℝ) + 1) α (fun j => (j : ℝ)) good
    hβ ht (fun _ => by positivity) (fun _ => by positivity)
    (fun j _ => radius_box_exp_lower hb hQ hlogQ) hαlo hαhi
  simpa only [kernelCost, card_Deg] using h

lemma box_product_upper {k b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) :
    (∏ j : Deg k, (2 * (Radius b Q j : ℝ) + 1)) ≤
      (2 * (b : ℝ) + 1) ^ k * Real.exp (Real.log Q * ∑ j : Deg k, (j : ℝ)) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  calc
    _ ≤ ∏ j : Deg k, (2 * (b : ℝ) + 1) * (Q : ℝ) ^ (j : ℕ) := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j _
        exact (radius_box_bounds hb hQ j).2
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_Deg]
      congr 1
      have hp (j : ℕ) : (Q : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log Q) := by
        rw [Real.exp_nat_mul, Real.exp_log hQ0]
      simp_rw [hp]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma sum_Deg (k : ℕ) : (∑ j : Deg k, (j : ℝ)) = (k : ℝ) * (k + 1) / 2 := by
  have hs (n : ℕ) : (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      push_cast
      ring
  simpa only [Deg, Finset.sum_coe_sort] using hs k

/-- All box volume factors and the quadratic band gain are explicit. -/
theorem kernelCost_exp_bound {k b Q : ℕ} {β t γ : ℝ}
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hlogQlo : β * t / 2 ≤ Real.log Q) (hlogQhi : Real.log Q ≤ β * t)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hαlo : ∀ j ∈ good, Real.exp (-(3 * β * (j : ℝ) * t / 4)) ≤ α j)
    (hαhi : ∀ j ∈ good, α j ≤ Real.exp (-(β * (j : ℝ) * t / 16)))
    (hmass : 16 * γ * (k : ℝ) ^ 2 ≤ ∑ j ∈ good, (j : ℝ)) :
    kernelCost b Q α good ≤ Real.exp
      ((k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * (b : ℝ) + 1) +
        (2 * k * (k + 1) - γ * (k : ℝ) ^ 2) * Real.log Q) := by
  have hbox := box_product_upper (k := k) hb hQ
  have henv := kernelCost_envelope hb hQ hβ ht hlogQlo α good hαlo hαhi
  have hprod0 : (0 : ℝ) ≤ ∏ j : Deg k, (2 * (Radius b Q j : ℝ) + 1) := by positivity
  have hpower := pow_le_pow_left₀ hprod0 hbox 4
  have hQlog0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hsum0 : (0 : ℝ) ≤ ∑ j ∈ good, (j : ℝ) := by positivity
  have hgain : γ * (k : ℝ) ^ 2 * Real.log Q ≤
      (β * t / 16) * ∑ j ∈ good, (j : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlogQhi
      (mul_nonneg hγ (sq_nonneg (k : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hmass
      (show 0 ≤ β * t / 16 by positivity)
    nlinarith only [h1, h2]
  calc
    _ ≤ (70 : ℝ) ^ k *
        ((2 * (b : ℝ) + 1) ^ k * Real.exp (Real.log Q * ∑ j : Deg k, (j : ℝ))) ^ 4 *
          Real.exp (-(β * t / 16) * ∑ j ∈ good, (j : ℝ)) := by
      exact henv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower (by positivity)) (Real.exp_pos _).le)
    _ = Real.exp ((k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * (b : ℝ) + 1) +
        4 * Real.log Q * ∑ j : Deg k, (j : ℝ) -
          (β * t / 16) * ∑ j ∈ good, (j : ℝ)) := by
      rw [mul_pow]
      have h70 : (70 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 70) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 70)]
      have hbexp : ((2 * (b : ℝ) + 1) ^ k) ^ 4 =
          Real.exp (4 * k * Real.log (2 * (b : ℝ) + 1)) := by
        rw [show 4 * (k : ℝ) * Real.log (2 * (b : ℝ) + 1) =
          (4 : ℕ) * ((k : ℝ) * Real.log (2 * (b : ℝ) + 1)) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [h70, hbexp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [sum_Deg]
      nlinarith only [hgain]

end NT0374R1ActualKernelBudget
end

/- Source: .workspace/tmp/NT0374R1BilinearLedger.lean -/
section

/-! Effective scalar ledger for the Korobov double-moment route.
`eta` is the literal residual in the verified Salt VMVT. This file proves
only the scalar consequence; it does not assert the missing Fourier-kernel
packing or lossless bilinear transfer estimate.
-/
namespace NT0374R1BilinearLedger
open Real

noncomputable def eta (k r : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ r

lemma eta_nonneg {k r : ℕ} (hk : 1 ≤ k) : 0 ≤ eta k r := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hbase : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk0]; exact hkR
  unfold eta
  positivity

lemma eta_exp_upper {k r : ℕ} (hk : 1 ≤ k) :
    eta k r ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(r : ℝ) / k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hbase : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk0]; exact hkR
  have he : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
  unfold eta
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (1 - 1 / (k : ℝ)) ^ r ≤ (Real.exp (-(1 / (k : ℝ)))) ^ r :=
      pow_le_pow_left₀ hbase he r
    _ = Real.exp (-(r : ℝ) / k) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The logarithm of the rooted VMVT contribution, after a total
coefficient-denominator gain `gamma*k^2` and the final square-root transfer. -/
noncomputable def rootLog (k r : ℕ) (Q gamma : ℝ) : ℝ :=
  (24 * (k : ℝ) ^ 2 * r * Real.log k + eta k r * Real.log (2 * Q)) /
      (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) -
    gamma * (k : ℝ) ^ 2 * Real.log Q / (8 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2)

/-- A constant multiple of the degree suffices for VMVT depth. The large
VMVT constant has a bounded prefactor after taking the correct moment root.
There is no `k^3*log k <= log Q` threshold in this double-moment ledger. -/
theorem rootLog_linear_depth {k A : ℕ} {Q gamma : ℝ}
    (hk : 2 ≤ k) (hA : 1 ≤ A) (hQ : 1 ≤ Q)
    (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1)
    (hdepth : Real.exp (-(A : ℝ)) ≤ gamma / 2) :
    rootLog k (A * k) Q gamma ≤
      7 - gamma * Real.log Q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
  let r := A * k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hr0 : (0 : ℝ) < r := by dsimp [r]; positivity
  have hr1 : (1 : ℝ) ≤ r := by dsimp [r]; push_cast; nlinarith
  have hkr : (k : ℝ) ≤ r := by dsimp [r]; push_cast; nlinarith
  have hQ0 : 0 < Q := by linarith
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have heta0 : 0 ≤ eta k r := eta_nonneg (by omega)
  have heta : eta k r ≤ gamma / 4 * (k : ℝ) ^ 2 := by
    have h := eta_exp_upper (r := r) (by omega : 1 ≤ k)
    have heq : -(r : ℝ) / k = -(A : ℝ) := by dsimp [r]; push_cast; field_simp
    rw [heq] at h
    have h2 := mul_le_mul_of_nonneg_left hdepth
      (show 0 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 by positivity)
    nlinarith [h]
  have heta1 : eta k r ≤ (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (k : ℝ)]
  have hlogk : Real.log k ≤ (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hk0]
  have hlog2 : Real.log 2 ≤ (1 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm1 : 6 * Real.log k / (r : ℝ) ≤ 6 := by
    apply (div_le_iff₀ hr0).2
    linarith
  have hterm2 : eta k r * Real.log 2 / (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2)).2
    have hnum := mul_le_mul_of_nonneg_left hlog2 heta0
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg (k : ℝ))]
  have htail : (eta k r - gamma * (k : ℝ) ^ 2 / 2) * Real.log Q /
        (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) ≤
      -gamma * Real.log Q / (16 * (r : ℝ) ^ 2) := by
    calc
      _ ≤ (-gamma * (k : ℝ) ^ 2 / 4) * Real.log Q /
          (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hlogQ
        linarith [heta]
      _ = _ := by field_simp; ring
  have hid : rootLog k r Q gamma =
      6 * Real.log k / r +
        eta k r * Real.log 2 / (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) +
        (eta k r - gamma * (k : ℝ) ^ 2 / 2) * Real.log Q /
          (4 * (k : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
    unfold rootLog
    rw [Real.log_mul (by norm_num) (ne_of_gt hQ0)]
    field_simp
    <;> ring
  rw [hid]
  simp only [neg_mul, neg_div] at htail
  have hrpow : (r : ℝ) ^ 2 = (A : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
    dsimp [r]
    push_cast
    ring
  calc
    _ ≤ 7 - gamma * Real.log Q / (16 * (r : ℝ) ^ 2) := by linarith [htail]
    _ = _ := by rw [hrpow, mul_assoc]


/-- A quadratic degree saving is exactly strong enough for the benchmark
when the degree is bounded above by a multiple of `t^(lam-1)`. -/
theorem quadratic_rate {t lam gamma beta A B : ℝ} {k : ℕ}
    (ht : 0 < t) (hk : 0 < k) (hgamma : 0 < gamma) (hbeta : 0 < beta)
    (hA : 0 < A) (hB : 0 < B)
    (hdegree : (k : ℝ) ≤ B * t ^ (lam - 1)) :
    gamma * beta / (16 * A ^ 2 * B ^ 2) * t ^ (3 - 2 * lam) ≤
      gamma * (beta * t) / (16 * A ^ 2 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (t ^ (lam - 1)) ^ (2 : ℕ) * t ^ (3 - 2 * lam) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    convert Real.rpow_one t using 1 <;> ring
  have hkp : (k : ℝ) ^ 2 * t ^ (3 - 2 * lam) ≤ B ^ 2 * t := by
    calc
      _ ≤ (B * t ^ (lam - 1)) ^ 2 * t ^ (3 - 2 * lam) := by gcongr
      _ = B ^ 2 * t := by rw [mul_pow, mul_assoc, hpow]
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * A ^ 2 * B ^ 2)
    (by positivity : (0 : ℝ) < 16 * A ^ 2 * (k : ℝ) ^ 2)).2
  have hscaled := mul_le_mul_of_nonneg_left hkp
    (show 0 ≤ gamma * beta * (16 * A ^ 2) by positivity)
  convert hscaled using 1 <;> ring

end NT0374R1BilinearLedger
end

/- Source: .workspace/tmp/NT0374R1BilinearDecayWork.lean -/
section

namespace NT0374R1BilinearDecay
open Salt.Vmvt NT0374R1PolynomialBilinear NT0374R1ActualKernelBudget
open scoped BigOperators Classical

/-- Scalar moment ledger for the squared double-moment inequality. -/
lemma linear_depth_log_bound {k A : ℕ} {L η γ q : ℝ}
    (hk : 2 ≤ k) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hη : η ≤ γ / 8 * (k : ℝ) ^ 2)
    (hmain : 8 * ((k : ℝ) * (A * k : ℕ)) ^ 2 * L ≤
      16 * ((k : ℝ) * (A * k : ℕ)) ^ 2 * q +
        96 * (k : ℝ) ^ 2 * (A * k : ℕ) * Real.log k +
        (k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * ((k : ℝ) * (A * k : ℕ)) + 1) +
          (4 * η - γ * (k : ℝ) ^ 2) * q) :
    L ≤ 2 * q + 24 - γ * q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
  let r : ℝ := (A * k : ℕ)
  let b : ℝ := (k : ℝ) * r
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hrk : (k : ℝ) ≤ r := by dsimp [r]; push_cast; nlinarith
  have hr0 : 0 < r := hk0.trans_le hrk
  have hb0 : 0 < b := mul_pos hk0 hr0
  have hbk : (k : ℝ) ≤ b := by dsimp [b]; nlinarith
  have hb1 : 1 ≤ b := hk1.trans hbk
  have hlogk : Real.log k ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk0]
  have hlog70 : Real.log 70 ≤ (70 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 70)]
  have hlogb : Real.log (2 * b + 1) ≤ 2 * b := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * b + 1)]
  have hc1 : 96 * (k : ℝ) ^ 2 * r * Real.log k ≤ 96 * b ^ 2 := by
    calc
      _ ≤ 96 * (k : ℝ) ^ 2 * r * r := by gcongr; exact hlogk.trans hrk
      _ = _ := by dsimp [b]; ring
  have hc2 : (k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * b + 1) ≤ 96 * b ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog70 hk0.le
    have h2 := mul_le_mul_of_nonneg_left hlogb (show 0 ≤ 4 * (k : ℝ) by positivity)
    have hb2 : b ≤ b ^ 2 := by nlinarith only [hb1, sq_nonneg (b - 1)]
    have hkb : (k : ℝ) * b ≤ b ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hbk hb0.le]
    nlinarith only [h1, h2, hbk, hb2, hkb]
  have htail : (4 * η - γ * (k : ℝ) ^ 2) * q ≤ -(γ / 2 * (k : ℝ) ^ 2 * q) := by
    have h := mul_le_mul_of_nonneg_right hη hq
    nlinarith only [h]
  have hsave : (8 * b ^ 2) * (γ * q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2)) =
      γ / 2 * (k : ℝ) ^ 2 * q := by
    dsimp [b, r]
    push_cast
    field_simp
    <;> ring
  apply (mul_le_mul_iff_right₀ (show 0 < 8 * b ^ 2 by positivity)).mp
  rw [mul_sub, mul_add, hsave]
  change 8 * b ^ 2 * L ≤ 8 * b ^ 2 * (2 * q) + 8 * b ^ 2 * 24 - _
  change 8 * b ^ 2 * L ≤ 16 * b ^ 2 * q + 96 * (k : ℝ) ^ 2 * r * Real.log k +
    (k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * b + 1) +
      (4 * η - γ * (k : ℝ) ^ 2) * q at hmain
  nlinarith only [hmain, hc1, hc2, htail]

/-- Logarithmic form of the actual polynomial moment estimate. -/
theorem polynomial_bilinear_log {k r Q : ℕ} {γ : ℝ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hQ : 1 ≤ Q)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hα : ∀ j ∈ good, 0 < α j) (hαquarter : ∀ j ∈ good, α j ≤ 1 / 4)
    (hcost : kernelCost (k * r) Q α good ≤ Real.exp
      ((k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * ((k * r : ℕ) : ℝ) + 1) +
        (2 * k * (k + 1) - γ * (k : ℝ) ^ 2) * Real.log Q))
    (hnorm : 0 < ‖polySum Q α‖) :
    8 * ((k : ℝ) * r) ^ 2 * Real.log ‖polySum Q α‖ ≤
      16 * ((k : ℝ) * r) ^ 2 * Real.log Q +
        96 * (k : ℝ) ^ 2 * r * Real.log k +
        (k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * ((k : ℝ) * r) + 1) +
          (4 * vmvtEta k r - γ * (k : ℝ) ^ 2) * Real.log Q := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hb : 1 ≤ k * r := by nlinarith
  have hsub : 1 ≤ 2 * (k * r) := by omega
  have hDpos : 0 < vmvtConst k r := by unfold vmvtConst vmvtC0; positivity
  have h := polynomial_bilinear_vmvt hk hr hQ α good hα hαquarter
  have hfull := h.trans (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ ((Q : ℝ) * Q) ^ (((2 * (k * r)) * (2 * (k * r) - 1)) * 2) *
      (vmvtConst k r * (Q : ℝ) ^ vmvtExp k r) ^ 4 by positivity))
  have hDexp : vmvtConst k r = Real.exp (24 * (k : ℝ) ^ 2 * r * Real.log k) := by
    unfold vmvtConst vmvtC0
    rw [← Real.exp_log hk0, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp only [Real.exp_log hk0]
    congr 1
    push_cast
    ring
  have hQexp (n : ℕ) : ((Q : ℝ) * Q) ^ n = Real.exp (2 * n * Real.log Q) := by
    rw [show 2 * (n : ℝ) * Real.log Q = (n : ℝ) * (2 * Real.log Q) by ring,
      Real.exp_nat_mul, show 2 * Real.log Q = Real.log Q + Real.log Q by ring,
      Real.exp_add, Real.exp_log hQ0]
  have hQr : (Q : ℝ) ^ vmvtExp k r = Real.exp (vmvtExp k r * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ0]
    congr 1
    ring
  rw [hQexp, hDexp, hQr] at hfull
  simp only [← Real.exp_add, ← Real.exp_nat_mul] at hfull
  have hlog := Real.log_le_log (pow_pos hnorm _) hfull
  simp only [Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_sub hsub,
    Nat.cast_one, Nat.cast_ofNat] at hlog
  unfold vmvtExp at hlog
  convert hlog using 1 <;> ring

/-- Unconditional quadratic-degree saving from the genuine classical VMVT
and a proved rectangular kernel gain, with a bounded absolute prefactor. -/
theorem polynomial_bilinear_decay {k A Q : ℕ} {γ : ℝ}
    (hk : 2 ≤ k) (hA : 1 ≤ A) (hQ : 1 ≤ Q)
    (hdepth : Real.exp (-(A : ℝ)) ≤ γ / 4)
    (α : Deg k → ℝ) (good : Finset (Deg k))
    (hα : ∀ j ∈ good, 0 < α j) (hαquarter : ∀ j ∈ good, α j ≤ 1 / 4)
    (hcost : kernelCost (k * (A * k)) Q α good ≤ Real.exp
      ((k : ℝ) * Real.log 70 + 4 * k * Real.log (2 * ((k * (A * k) : ℕ) : ℝ) + 1) +
        (2 * k * (k + 1) - γ * (k : ℝ) ^ 2) * Real.log Q)) :
    ‖polySum Q α‖ ≤ (Q : ℝ) ^ 2 * Real.exp
      (24 - γ * Real.log Q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hr : 1 ≤ A * k := by nlinarith
  have hη : vmvtEta k (A * k) ≤ γ / 8 * (k : ℝ) ^ 2 := by
    have h := NT0374R1BilinearLedger.eta_exp_upper (r := A * k) (by omega : 1 ≤ k)
    change vmvtEta k (A * k) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 *
      Real.exp (-((A * k : ℕ) : ℝ) / k) at h
    have heq : -((A * k : ℕ) : ℝ) / k = -(A : ℝ) := by
      push_cast
      field_simp
    rw [heq] at h
    have hh := mul_le_mul_of_nonneg_left hdepth
      (show 0 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 by positivity)
    nlinarith only [h, hh]
  by_cases hz : ‖polySum Q α‖ = 0
  · rw [hz]
    positivity
  have hnorm : 0 < ‖polySum Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hlog := polynomial_bilinear_log hk hr hQ α good hα hαquarter hcost hnorm
  have hbound := linear_depth_log_bound hk hA
    (Real.log_nonneg (by exact_mod_cast hQ)) hη hlog
  calc
    ‖polySum Q α‖ = Real.exp (Real.log ‖polySum Q α‖) := (Real.exp_log hnorm).symm
    _ ≤ Real.exp (2 * Real.log Q + (24 - γ * Real.log Q /
        (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2))) := Real.exp_le_exp.mpr (by linarith only [hbound])
    _ = _ := by
      rw [Real.exp_add, show (2 : ℝ) * Real.log Q = (2 : ℕ) * Real.log Q by norm_num,
        Real.exp_nat_mul, Real.exp_log hQ0]

end NT0374R1BilinearDecay
end

/- Source: .workspace/tmp/NT0374R1RemainderBase.lean -/
section

/- Standalone dependency assembly for NT0374 round-1 remainder work.
Sources are copied inline below; original attribution is preserved. -/

/- SOURCE: NT0374UpperDerivativesBeyondSlope.lean -/

namespace NT0374Phase

noncomputable def phase (c lam : ℝ) (x : ℝ) : ℝ :=
  Real.exp (c * (Real.log x) ^ lam)

noncomputable def A (c lam : ℝ) (x : ℝ) : ℝ :=
  c * lam * (Real.log x) ^ (lam - 1) / x

noncomputable def coeff (c lam : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => coeff c lam n x * A c lam x + deriv (coeff c lam n) x

/-- The coefficient after changing variables `x = exp t` and removing `x⁻ⁿ`. -/
noncomputable def logCoeff (c lam : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => deriv (logCoeff c lam n) t +
      (c * lam * t ^ (lam - 1) - n) * logCoeff c lam n t

noncomputable def logPhase (c lam : ℝ) (t : ℝ) : ℝ :=
  Real.exp (c * t ^ lam)

noncomputable def fallingProduct (a : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a - j)

lemma fallingProduct_nonneg {a : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ a) :
    0 ≤ fallingProduct a n := by
  apply Finset.prod_nonneg
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hjr : (j : ℝ) < n := by exact_mod_cast hjn
  linarith

lemma fallingProduct_le_pow {a : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ a) :
    fallingProduct a n ≤ a ^ n := by
  rw [fallingProduct]
  rw [show a ^ n = ∏ _j ∈ Finset.range n, a by simp]
  apply Finset.prod_le_prod
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hjr : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  · intro j hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    linarith

lemma half_pow_le_fallingProduct {a : ℝ} {n : ℕ} (hn : 2 * (n : ℝ) ≤ a) :
    (a / 2) ^ n ≤ fallingProduct a n := by
  rw [fallingProduct]
  rw [show (a / 2) ^ n = ∏ _j ∈ Finset.range n, (a / 2) by
    rw [Finset.prod_const, Finset.card_range]]
  apply Finset.prod_le_prod
  · intro j hj
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hjr : (j : ℝ) < n := by exact_mod_cast hjn
    linarith

noncomputable def selectedOrder (a : ℝ) : ℕ := ⌊a / 4⌋₊

lemma selectedOrder_half_range {a : ℝ} (ha : 0 ≤ a) :
    2 * (selectedOrder a : ℝ) ≤ a := by
  have hfloor := Nat.floor_le (show 0 ≤ a / 4 by positivity)
  unfold selectedOrder
  linarith

lemma selectedOrder_lower {a : ℝ} :
    a / 4 - 1 < selectedOrder a := by
  have h := Nat.lt_floor_add_one (a / 4)
  unfold selectedOrder
  linarith

lemma selectedOrder_pos {a : ℝ} (ha : 4 ≤ a) :
    0 < selectedOrder a := by
  unfold selectedOrder
  rw [Nat.floor_pos]
  linarith

lemma selectedOrder_falling_bounds {a : ℝ} (ha : 0 ≤ a) :
    (a / 2) ^ selectedOrder a ≤ fallingProduct a (selectedOrder a) ∧
      fallingProduct a (selectedOrder a) ≤ a ^ selectedOrder a := by
  constructor
  · exact half_pow_le_fallingProduct (selectedOrder_half_range ha)
  · exact fallingProduct_le_pow (by
      have := selectedOrder_half_range ha
      linarith)

lemma hasDerivAt_logPhase {c lam t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPhase c lam)
      (logPhase c lam t * (c * lam * t ^ (lam - 1))) t := by
  unfold logPhase
  have hp := (hasDerivAt_const t c).mul
    (Real.hasDerivAt_rpow_const (p := lam) (Or.inl (ne_of_gt ht)))
  convert hp.exp using 1 <;> simp only [Pi.mul_apply] <;> ring

lemma deriv_logPhase {c lam t : ℝ} (ht : 0 < t) :
    deriv (logPhase c lam) t =
      logPhase c lam t * (c * lam * t ^ (lam - 1)) :=
  (hasDerivAt_logPhase ht).deriv

lemma phase_pos (c lam : ℝ) (x : ℝ) : 0 < phase c lam x := Real.exp_pos _

lemma hasDerivAt_log_rpow {lam x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y) ^ lam)
      (x⁻¹ * lam * (Real.log x) ^ (lam - 1)) x := by
  apply HasDerivAt.rpow_const (Real.hasDerivAt_log (by linarith))
  left
  exact ne_of_gt (Real.log_pos hx)

lemma hasDerivAt_phase {c lam x : ℝ} (hx : 1 < x) :
    HasDerivAt (phase c lam)
      (phase c lam x * (c * lam * (Real.log x) ^ (lam - 1) / x)) x := by
  unfold phase
  have hp := (hasDerivAt_const x c).mul (hasDerivAt_log_rpow (lam := lam) hx)
  convert hp.exp using 1 <;> simp only [Pi.mul_apply] <;> field_simp <;> ring

lemma deriv_phase {c lam x : ℝ} (hx : 1 < x) :
    deriv (phase c lam) x =
      phase c lam x * (c * lam * (Real.log x) ^ (lam - 1) / x) :=
  (hasDerivAt_phase hx).deriv

lemma hasDerivAt_A {c lam x : ℝ} (hx : 1 < x) :
    HasDerivAt (A c lam)
      (c * lam * ((lam - 1) * (Real.log x) ^ (lam - 2) -
        (Real.log x) ^ (lam - 1)) / x ^ 2) x := by
  unfold A
  have hp := (hasDerivAt_const x (c * lam)).mul
    (hasDerivAt_log_rpow (lam := lam - 1) hx)
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  convert hp.div hid (by linarith) using 1 <;>
    simp only [Pi.mul_apply, Pi.div_apply] <;> field_simp <;> ring

lemma deriv_A {c lam x : ℝ} (hx : 1 < x) :
    deriv (A c lam) x =
      c * lam * ((lam - 1) * (Real.log x) ^ (lam - 2) -
        (Real.log x) ^ (lam - 1)) / x ^ 2 :=
  (hasDerivAt_A hx).deriv

lemma deriv_phase_eq_mul_A {c lam x : ℝ} (hx : 1 < x) :
    deriv (phase c lam) x = phase c lam x * A c lam x := by
  rw [deriv_phase hx]
  rfl

lemma second_deriv_phase {c lam x : ℝ} (hx : 1 < x) :
    iteratedDeriv 2 (phase c lam) x =
      phase c lam x * (A c lam x ^ 2 + deriv (A c lam) x) := by
  rw [show (2 : ℕ) = 1 + 1 by omega, iteratedDeriv_succ, iteratedDeriv_one]
  have hevent : deriv (phase c lam) =ᶠ[nhds x]
      (fun y => phase c lam y * A c lam y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_phase_eq_mul_A hy
  rw [hevent.deriv_eq]
  have hp := hasDerivAt_phase (c := c) (lam := lam) hx
  have hA := hasDerivAt_A (c := c) (lam := lam) hx
  have hmul : deriv (fun y => phase c lam y * A c lam y) x =
      (phase c lam x * A c lam x) * A c lam x +
        phase c lam x * deriv (A c lam) x := by
    have hh := (hp.mul hA).deriv
    rw [deriv_A hx]
    simpa only [A] using hh
  change deriv (fun y => phase c lam y * A c lam y) x = _
  rw [hmul]
  ring

lemma contDiffOn_coeff (c lam : ℝ) (n : ℕ) :
    ContDiffOn ℝ ⊤ (coeff c lam n) (Set.Ioi 1) := by
  induction n with
  | zero => simpa [coeff] using (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 1))
  | succ n ih =>
      simp only [coeff]
      apply ContDiffOn.add
      · apply ContDiffOn.mul ih
        rw [isOpen_Ioi.contDiffOn_iff]
        intro x hx
        have hx' : 1 < x := hx
        unfold A
        exact (contDiffAt_const.mul
          ((Real.contDiffAt_log.mpr (ne_of_gt (lt_trans zero_lt_one hx'))).rpow_const_of_ne
            (ne_of_gt (Real.log_pos hx')))).div contDiffAt_id
              (ne_of_gt (lt_trans zero_lt_one hx'))
      · exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

lemma iteratedDeriv_phase_eq (c lam : ℝ) (n : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv n (phase c lam) x = phase c lam x * coeff c lam n x := by
  induction n generalizing x with
  | zero => simp [coeff]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hevent : iteratedDeriv n (phase c lam) =ᶠ[nhds x]
          (fun y => phase c lam y * coeff c lam n y) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih hy
      rw [hevent.deriv_eq]
      have hcoef : DifferentiableAt ℝ (coeff c lam n) x :=
        ((contDiffOn_coeff c lam n).contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)
      have hmul := deriv_mul
        (hasDerivAt_phase (c := c) (lam := lam) hx).differentiableAt hcoef
      change deriv (fun y => phase c lam y * coeff c lam n y) x = _
      have hmul' : deriv (fun y => phase c lam y * coeff c lam n y) x =
          deriv (phase c lam) x * coeff c lam n x +
            phase c lam x * deriv (coeff c lam n) x := by
        exact hmul
      rw [hmul', deriv_phase_eq_mul_A hx]
      simp only [coeff]
      ring

lemma contDiffOn_logCoeff (c lam : ℝ) (n : ℕ) :
    ContDiffOn ℝ ⊤ (logCoeff c lam n) (Set.Ioi 0) := by
  induction n with
  | zero => simpa [logCoeff] using
      (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0))
  | succ n ih =>
      simp only [logCoeff]
      apply ContDiffOn.add
      · exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
      · apply ContDiffOn.mul
        · apply ContDiffOn.sub
          · rw [isOpen_Ioi.contDiffOn_iff]
            intro t ht
            exact contDiffAt_const.mul
              (contDiffAt_id.rpow_const_of_ne (ne_of_gt ht))
          · exact contDiffOn_const
        · exact ih

lemma coeff_exp_eq_logCoeff (c lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    coeff c lam n (Real.exp t) =
      Real.exp (-(n : ℝ) * t) * logCoeff c lam n t := by
  induction n generalizing t with
  | zero => simp [coeff, logCoeff]
  | succ n ih =>
      have hexp : 1 < Real.exp t := by simpa using (Real.exp_lt_exp.mpr ht)
      have hcoef : DifferentiableAt ℝ (coeff c lam n) (Real.exp t) :=
        ((contDiffOn_coeff c lam n).contDiffAt (Ioi_mem_nhds hexp)).differentiableAt (by simp)
      have hlogcoef : DifferentiableAt ℝ (logCoeff c lam n) t :=
        ((contDiffOn_logCoeff c lam n).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)
      have hevent : (fun s => coeff c lam n (Real.exp s)) =ᶠ[nhds t]
          (fun s => Real.exp (-(n : ℝ) * s) * logCoeff c lam n s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih hs
      have hder := hevent.deriv_eq
      have hleft : deriv (fun s => coeff c lam n (Real.exp s)) t =
          deriv (coeff c lam n) (Real.exp t) * Real.exp t := by
        exact (hcoef.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv
      have hneg : HasDerivAt (fun s : ℝ => -(n : ℝ) * s) (-(n : ℝ)) t := by
        convert (hasDerivAt_const t (-(n : ℝ))).mul (hasDerivAt_id t) using 1 <;> ring
      have hright : deriv (fun s => Real.exp (-(n : ℝ) * s) * logCoeff c lam n s) t =
          Real.exp (-(n : ℝ) * t) *
            (deriv (logCoeff c lam n) t - (n : ℝ) * logCoeff c lam n t) := by
        have hm := deriv_mul hneg.exp.differentiableAt hlogcoef
        have hm' : deriv (fun s => Real.exp (-(n : ℝ) * s) * logCoeff c lam n s) t =
            deriv (fun s => Real.exp (-(n : ℝ) * s)) t * logCoeff c lam n t +
              Real.exp (-(n : ℝ) * t) * deriv (logCoeff c lam n) t := hm
        rw [hm', hneg.exp.deriv]
        ring
      rw [hleft, hright] at hder
      simp only [coeff, logCoeff]
      rw [ih ht]
      have hAexp : A c lam (Real.exp t) =
          c * lam * t ^ (lam - 1) / Real.exp t := by
        simp [A, Real.log_exp]
      rw [hAexp]
      have hexpne : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
      have hcoeffderiv : deriv (coeff c lam n) (Real.exp t) =
          Real.exp (-(n : ℝ) * t) *
            (deriv (logCoeff c lam n) t - (n : ℝ) * logCoeff c lam n t) /
              Real.exp t := by
        apply (eq_div_iff hexpne).2
        exact hder
      rw [hcoeffderiv]
      rw [show -((n + 1 : ℕ) : ℝ) * t = -(n : ℝ) * t - t by push_cast; ring,
        Real.exp_sub]
      field_simp
      ring



lemma contDiffAt_phase {c lam x : ℝ} (hx : 1 < x) :
    ContDiffAt ℝ ⊤ (phase c lam) x := by
  unfold phase
  apply ContDiffAt.exp
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.rpow_const_of_ne
  · exact Real.contDiffAt_log.mpr (by linarith)
  · exact ne_of_gt (Real.log_pos hx)

lemma contDiffOn_phase (c lam : ℝ) :
    ContDiffOn ℝ ⊤ (phase c lam) (Set.Ioi 1) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro x hx
  exact contDiffAt_phase hx

lemma deriv_phase_pos {c lam x : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hx : 1 < x) :
    0 < deriv (phase c lam) x := by
  rw [deriv_phase hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hrpow : 0 < Real.log x ^ (lam - 1) := Real.rpow_pos_of_pos hlog _
  exact mul_pos (phase_pos _ _ _) (div_pos (mul_pos (mul_pos hc hlam) hrpow) (by linarith))


end NT0374Phase

namespace NT0374ErrorDerivatives

open Filter Topology

open scoped BigOperators

/-- Falling factorial with a real top argument. -/
noncomputable def realFalling (a : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a - j)

lemma realFalling_zero (a : ℝ) : realFalling a 0 = 1 := by
  simp [realFalling]

lemma realFalling_succ (a : ℝ) (n : ℕ) :
    realFalling a (n + 1) = realFalling a n * (a - n) := by
  simp [realFalling, Finset.prod_range_succ]

/-- The exact higher derivative of a real power, away from the origin. -/
lemma iteratedDeriv_rpow_of_pos (p : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (fun u : ℝ => u ^ p) t =
      realFalling p n * t ^ (p - n) := by
  induction n generalizing t with
  | zero => simp [realFalling]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hevent : iteratedDeriv n (fun u : ℝ => u ^ p) =ᶠ[nhds t]
          (fun u => realFalling p n * u ^ (p - n)) := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        exact ih hu
      rw [hevent.deriv_eq]
      have hd := (Real.hasDerivAt_rpow_const (p := p - n)
        (Or.inl (ne_of_gt ht))).const_mul (realFalling p n)
      rw [hd.deriv, realFalling_succ]
      rw [show p - (n + 1 : ℕ) = p - n - 1 by push_cast; ring]
      ring

/-- The logarithmic slope used in the Pan--Pan phase. -/
noncomputable def slope (c lam : ℝ) (t : ℝ) : ℝ :=
  c * lam * t ^ (lam - 1)

/-- Exact formula for every derivative of the logarithmic slope. -/
lemma iteratedDeriv_slope (c lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (slope c lam) t =
      c * lam * realFalling (lam - 1) n * t ^ (lam - 1 - n) := by
  unfold slope
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_rpow_of_pos (lam - 1) n ht]
  ring

lemma abs_sub_nat_le_nat {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) (hj : 0 < j) :
    |a - j| ≤ j := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- For `0 ≤ a ≤ 1`, the real falling factorial is bounded by `n!`.
This is the estimate needed for `a = λ - 1` in the exercise. -/
lemma abs_realFalling_le_factorial {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |realFalling a n| ≤ n.factorial := by
  induction n with
  | zero => simp [realFalling]
  | succ n ih =>
      rw [realFalling_succ, abs_mul, Nat.factorial_succ]
      by_cases hn : n = 0
      · subst n
        simp [realFalling, abs_of_nonneg ha0, ha1]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hf := abs_sub_nat_le_nat ha0 ha1 n hnpos
        have hnonneg : 0 ≤ |a - n| := abs_nonneg _
        calc
          |realFalling a n| * |a - n|
              ≤ (n.factorial : ℝ) * n :=
                mul_le_mul ih hf hnonneg (by positivity)
          _ ≤ (n.factorial : ℝ) * (n + 1) := by
                apply mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n)
                positivity
          _ = ((n + 1).factorial : ℕ) := by
                rw [Nat.factorial_succ]
                push_cast
                ring

/-- A sharper positive-order bound retaining the small first factor `a`. -/
lemma abs_realFalling_succ_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |realFalling a (n + 1)| ≤ a * n.factorial := by
  induction n with
  | zero => simp [realFalling, abs_of_nonneg ha0]
  | succ n ih =>
      rw [realFalling_succ, abs_mul, Nat.factorial_succ]
      have hf : |a - (n + 1 : ℕ)| ≤ (n + 1 : ℕ) :=
        abs_sub_nat_le_nat ha0 ha1 (n + 1) (Nat.succ_pos n)
      calc
        |realFalling a (n + 1)| * |a - (n + 1 : ℕ)|
            ≤ (a * n.factorial) * (n + 1 : ℕ) :=
              mul_le_mul ih hf (abs_nonneg _) (mul_nonneg ha0 (by positivity))
        _ = a * ((n + 1).factorial : ℕ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring

lemma rpow_sub_nat_eq_div_pow {t : ℝ} (ht : 0 < t) (p : ℝ) (n : ℕ) :
    t ^ (p - n) = t ^ p / t ^ n := by
  rw [Real.rpow_sub ht, Real.rpow_natCast]

/-- Every positive-order derivative of the logarithmic slope loses the
corresponding power of `t`, with only factorial growth in the order. -/
lemma abs_iteratedDeriv_slope_le
    {c lam t : ℝ} (hc : 0 ≤ c) (hlam : 1 ≤ lam) (hlam' : lam ≤ 2)
    (ht : 0 < t) (n : ℕ) :
    |iteratedDeriv n (slope c lam) t| ≤
      n.factorial * slope c lam t / t ^ n := by
  rw [iteratedDeriv_slope c lam n ht]
  have hclam : 0 ≤ c * lam := mul_nonneg hc (by linarith)
  have habs : |c * lam * realFalling (lam - 1) n| =
      c * lam * |realFalling (lam - 1) n| := by
    rw [abs_mul, abs_of_nonneg hclam]
  rw [abs_mul, habs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    rpow_sub_nat_eq_div_pow ht]
  have hf := abs_realFalling_le_factorial (a := lam - 1) (by linarith) (by linarith) n
  unfold slope
  have hbase : 0 ≤ c * lam := mul_nonneg hc (by linarith)
  calc
    c * lam * |realFalling (lam - 1) n| * (t ^ (lam - 1) / t ^ n)
        ≤ c * lam * n.factorial * (t ^ (lam - 1) / t ^ n) := by
          gcongr
    _ = n.factorial * (c * lam * t ^ (lam - 1)) / t ^ n := by ring

/-- The specialization to the exercise's strict parameter range. -/
lemma abs_iteratedDeriv_slope_le_exercise
    {c lam t : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (n : ℕ) :
    |iteratedDeriv n (slope c lam) t| ≤
      n.factorial * slope c lam t / t ^ n := by
  apply abs_iteratedDeriv_slope_le hc.le hlam.le (by linarith) ht

/-- Sharper positive-order form.  It records the extra small factor `λ-1`
which drives the perturbative argument. -/
lemma abs_iteratedDeriv_slope_succ_le_exercise
    {c lam t : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (n : ℕ) :
    |iteratedDeriv (n + 1) (slope c lam) t| ≤
      (lam - 1) * n.factorial * slope c lam t / t ^ (n + 1) := by
  rw [iteratedDeriv_slope c lam (n + 1) ht]
  have hclam : 0 ≤ c * lam := mul_nonneg hc.le (by linarith)
  have ha0 : 0 ≤ lam - 1 := by linarith
  have ha1 : lam - 1 ≤ 1 := by linarith
  have habs : |c * lam * realFalling (lam - 1) (n + 1)| =
      c * lam * |realFalling (lam - 1) (n + 1)| := by
    rw [abs_mul, abs_of_nonneg hclam]
  rw [abs_mul, habs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    rpow_sub_nat_eq_div_pow ht]
  have hf := abs_realFalling_succ_le ha0 ha1 n
  unfold slope
  calc
    c * lam * |realFalling (lam - 1) (n + 1)| *
          (t ^ (lam - 1) / t ^ (n + 1))
        ≤ c * lam * ((lam - 1) * n.factorial) *
            (t ^ (lam - 1) / t ^ (n + 1)) := by
          gcongr
    _ = (lam - 1) * n.factorial * (c * lam * t ^ (lam - 1)) /
          t ^ (n + 1) := by ring

/-- Exact two-index jet recurrence for the logarithmic coefficients. Tracking
the second index is what permits estimates of derivative forcing rather than
postulating them. -/
noncomputable def coefficientJet (c lam : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, j => iteratedDeriv j (fun _ : ℝ => 1)
  | n + 1, j => fun t =>
      coefficientJet c lam n (j + 1) t +
        ∑ i ∈ Finset.range (j + 1),
          j.choose i *
            iteratedDeriv i (fun u => slope c lam u - n) t *
            coefficientJet c lam n (j - i) t

lemma coefficientJet_zero_zero (c lam t : ℝ) :
    coefficientJet c lam 0 0 t = 1 := by
  simp [coefficientJet]

lemma coefficientJet_zero_succ (c lam : ℝ) (j : ℕ) (t : ℝ) :
    coefficientJet c lam 0 (j + 1) t = 0 := by
  simp [coefficientJet, iteratedDeriv_const]

lemma coefficientJet_succ (c lam : ℝ) (n j : ℕ) (t : ℝ) :
    coefficientJet c lam (n + 1) j t =
      coefficientJet c lam n (j + 1) t +
        ∑ i ∈ Finset.range (j + 1),
          j.choose i *
            iteratedDeriv i (fun u => slope c lam u - n) t *
            coefficientJet c lam n (j - i) t := by
  rfl

/-- At jet order zero, the recurrence is the exact coefficient recurrence. -/
lemma coefficientJet_succ_zero (c lam : ℝ) (n : ℕ) (t : ℝ) :
    coefficientJet c lam (n + 1) 0 t =
      coefficientJet c lam n 1 t +
        (slope c lam t - n) * coefficientJet c lam n 0 t := by
  simp [coefficientJet, iteratedDeriv_zero]


end NT0374ErrorDerivatives

namespace NT0374PhaseHighOrder

open Filter Topology

/-- The Bell jet is the actual jet of the logarithmic coefficient. -/
theorem coefficientJet_eq_iteratedDeriv_logCoeff
    (c lam : ℝ) (n j : ℕ) {t : ℝ} (ht : 0 < t) :
    NT0374ErrorDerivatives.coefficientJet c lam n j t =
      iteratedDeriv j (NT0374Phase.logCoeff c lam n) t := by
  induction n generalizing j t with
  | zero =>
      cases j with
      | zero => simp [NT0374ErrorDerivatives.coefficientJet, NT0374Phase.logCoeff]
      | succ j =>
          simp [NT0374ErrorDerivatives.coefficientJet, NT0374Phase.logCoeff,
            iteratedDeriv_const]
  | succ n ih =>
      rw [NT0374ErrorDerivatives.coefficientJet_succ]
      simp_rw [ih _ ht]
      let q : ℝ → ℝ := fun u => NT0374ErrorDerivatives.slope c lam u - n
      have hq : ContDiffAt ℝ ⊤ q t := by
        dsimp [q, NT0374ErrorDerivatives.slope]
        exact ((contDiffAt_const.mul
          (contDiffAt_id.rpow_const_of_ne (ne_of_gt ht))).sub contDiffAt_const)
      have hB : ContDiffAt ℝ ⊤ (NT0374Phase.logCoeff c lam n) t :=
        (NT0374Phase.contDiffOn_logCoeff c lam n).contDiffAt (Ioi_mem_nhds ht)
      have hprod := iteratedDeriv_fun_mul (n := j)
        (hq.of_le (by simp)) (hB.of_le (by simp))
      change _ = iteratedDeriv j
        (fun u => deriv (NT0374Phase.logCoeff c lam n) u +
          q u * NT0374Phase.logCoeff c lam n u) t
      have hderiv :
          iteratedDeriv j (fun u => deriv (NT0374Phase.logCoeff c lam n) u) t =
            iteratedDeriv (j + 1) (NT0374Phase.logCoeff c lam n) t := by
        rw [iteratedDeriv_succ']
      have hBd : ContDiffAt ℝ j (deriv (NT0374Phase.logCoeff c lam n)) t :=
        hB.derivWithin (by simp)
      rw [iteratedDeriv_fun_add hBd ((hq.mul hB).of_le (by simp)), hderiv, hprod]

/-- Zeroth Bell jets are exactly the coefficients occurring in the transformed
high derivative formula. -/
theorem coefficientJet_zero_eq_logCoeff
    (c lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    NT0374ErrorDerivatives.coefficientJet c lam n 0 t =
      NT0374Phase.logCoeff c lam n t := by
  simpa using coefficientJet_eq_iteratedDeriv_logCoeff c lam n 0 ht

end NT0374PhaseHighOrder


namespace NT0374ErrorDerivatives

/-- The positive Bell majorant attached to the two-index coefficient recurrence.
The zeroth-order factor is the frozen factor `a-r`; every positive derivative
of the slope is represented by the supplied sequence `d`. -/
noncomputable def coefficientJetMajorant (a : ℝ) (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, j => coefficientJetMajorant a d r (j + 1) +
      ∑ i ∈ Finset.range (j + 1),
        j.choose i * (if i = 0 then a - r else d i) *
          coefficientJetMajorant a d r (j - i)

@[simp] lemma coefficientJetMajorant_zero_zero (a : ℝ) (d : ℕ → ℝ) :
    coefficientJetMajorant a d 0 0 = 1 := rfl

@[simp] lemma coefficientJetMajorant_zero_succ (a : ℝ) (d : ℕ → ℝ) (j : ℕ) :
    coefficientJetMajorant a d 0 (j + 1) = 0 := rfl

lemma coefficientJetMajorant_succ (a : ℝ) (d : ℕ → ℝ) (r j : ℕ) :
    coefficientJetMajorant a d (r + 1) j =
      coefficientJetMajorant a d r (j + 1) +
        ∑ i ∈ Finset.range (j + 1),
          j.choose i * (if i = 0 then a - r else d i) *
            coefficientJetMajorant a d r (j - i) := rfl

lemma coefficientJetMajorant_nonneg {a : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (ha : (N : ℝ) ≤ a) (hd : ∀ i, 0 ≤ d i) :
    ∀ r ≤ N, ∀ j, 0 ≤ coefficientJetMajorant a d r j := by
  intro r hr
  induction r with
  | zero => intro j; cases j <;> simp
  | succ r ih =>
      intro j
      rw [coefficientJetMajorant_succ]
      apply add_nonneg (ih (Nat.le_trans (Nat.le_succ r) hr) (j + 1))
      apply Finset.sum_nonneg
      intro i hi
      have hir : (r : ℝ) < N := by exact_mod_cast (Nat.lt_of_succ_le hr)
      have hafactor : 0 ≤ a - (r : ℝ) := by linarith
      have hfactor : 0 ≤ if i = 0 then a - (r : ℝ) else d i := by
        split_ifs
        · exact hafactor
        · exact hd i
      exact mul_nonneg (mul_nonneg (by positivity) hfactor)
        (ih (Nat.le_trans (Nat.le_succ r) hr) (j - i))

/-- The complete Bell-polynomial domination of the coefficient jets.  Unlike
an estimate of only the zeroth coefficient, this simultaneously controls all
higher derivatives and therefore closes under the Leibniz recurrence. -/
theorem abs_coefficientJet_le_majorant
    {c lam t a : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (ha : (N : ℝ) ≤ a) (hd : ∀ i, 0 ≤ d i)
    (hderiv : ∀ r < N, ∀ j,
      |iteratedDeriv j (fun u => slope c lam u - r) t| ≤
        if j = 0 then a - r else d j) :
    ∀ r ≤ N, ∀ j,
      |coefficientJet c lam r j t| ≤ coefficientJetMajorant a d r j := by
  intro r hr
  induction r with
  | zero =>
      intro j
      cases j with
      | zero => simp [coefficientJet, coefficientJetMajorant]
      | succ j => simp [coefficientJet, coefficientJetMajorant, iteratedDeriv_const]
  | succ r ih =>
      intro j
      rw [coefficientJet_succ, coefficientJetMajorant_succ]
      calc
        |coefficientJet c lam r (j + 1) t +
            ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) *
                iteratedDeriv i (fun u => slope c lam u - r) t *
                coefficientJet c lam r (j - i) t|
            ≤ |coefficientJet c lam r (j + 1) t| +
                ∑ i ∈ Finset.range (j + 1),
                  |(j.choose i : ℝ) *
                    iteratedDeriv i (fun u => slope c lam u - r) t *
                    coefficientJet c lam r (j - i) t| := by
              exact (abs_add_le _ _).trans
                (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
        _ ≤ coefficientJetMajorant a d r (j + 1) +
                ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) *
                    (if i = 0 then a - r else d i) *
                    coefficientJetMajorant a d r (j - i) := by
              apply add_le_add
              · exact ih (Nat.le_trans (Nat.le_succ r) hr) (j + 1)
              · apply Finset.sum_le_sum
                intro i hi
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j.choose i)]
                have hfnonneg : 0 ≤ if i = 0 then a - (r : ℝ) else d i := by
                  split_ifs with h
                  · subst i
                    have hrN : (r : ℝ) < (N : ℝ) := by
                      exact_mod_cast (Nat.lt_of_succ_le hr)
                    linarith
                  · exact hd i
                have hcore : |iteratedDeriv i (fun u => slope c lam u - r) t| *
                      |coefficientJet c lam r (j - i) t| ≤
                    (if i = 0 then a - (r : ℝ) else d i) *
                      coefficientJetMajorant a d r (j - i) := by
                  exact mul_le_mul (hderiv r (by omega) i)
                    (ih (Nat.le_trans (Nat.le_succ r) hr) (j - i))
                    (abs_nonneg _) hfnonneg
                calc
                  (j.choose i : ℝ) * |iteratedDeriv i (fun u => slope c lam u - r) t| *
                        |coefficientJet c lam r (j - i) t| =
                      (j.choose i : ℝ) *
                        (|iteratedDeriv i (fun u => slope c lam u - r) t| *
                          |coefficientJet c lam r (j - i) t|) := by ring
                  _ ≤ (j.choose i : ℝ) *
                        ((if i = 0 then a - (r : ℝ) else d i) *
                          coefficientJetMajorant a d r (j - i)) :=
                    mul_le_mul_of_nonneg_left hcore (by positivity)
                  _ = ((j.choose i : ℝ) *
                        (if i = 0 then a - (r : ℝ) else d i)) *
                          coefficientJetMajorant a d r (j - i) := by ring
        _ = coefficientJetMajorant a d (r + 1) j := rfl

/-- The factorial/power specialization supplied by the exact slope derivative
estimate.  This is the explicit majorant used when `dᵢ = i! a / tⁱ`. -/
noncomputable def factorialSlopeMajorant (a t : ℝ) (i : ℕ) : ℝ :=
  i.factorial * a / t ^ i

lemma factorialSlopeMajorant_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (i : ℕ) :
    0 ≤ factorialSlopeMajorant a t i := by
  unfold factorialSlopeMajorant
  positivity

/-- Instantiation of the Bell majorant for the Pan--Pan slope.  There is no
remaining analytic forcing hypothesis: it is discharged by the exact
derivative formula and its factorial estimate above. -/
theorem abs_coefficientJet_le_factorialSlopeMajorant
    {c lam t : ℝ} {N : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (hN : (N : ℝ) ≤ slope c lam t) :
    ∀ r ≤ N, ∀ j,
      |coefficientJet c lam r j t| ≤
        coefficientJetMajorant (slope c lam t)
          (factorialSlopeMajorant (slope c lam t) t) r j := by
  have ha : 0 ≤ slope c lam t := by
    unfold slope
    positivity
  apply abs_coefficientJet_le_majorant hN
    (factorialSlopeMajorant_nonneg ha ht)
  intro r hr j
  by_cases hj : j = 0
  · subst j
    simp only [iteratedDeriv_zero, if_pos]
    have hrN : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr
    have hnonneg : 0 ≤ slope c lam t - (r : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
  · rw [if_neg hj]
    have hfun : (fun u => slope c lam u - (r : ℝ)) =
        fun u => (-(r : ℝ)) + slope c lam u := by
      funext u
      ring
    rw [hfun, iteratedDeriv_const_add (Nat.pos_of_ne_zero hj) (-(r : ℝ))]
    exact abs_iteratedDeriv_slope_le_exercise hc hlam hlam' ht j


end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- The polynomial model of the factorial slope majorant, with `x = 1/t`. -/
noncomputable def polynomialSlopeMajorant (a x : ℝ) (i : ℕ) : ℝ :=
  i.factorial * a * x ^ i

lemma continuous_polynomialSlopeMajorant (a : ℝ) (i : ℕ) :
    Continuous (polynomialSlopeMajorant a · i) := by
  unfold polynomialSlopeMajorant
  exact continuous_const.mul (continuous_id.pow i)

lemma continuous_coefficientJetMajorant_polynomial (a : ℝ) : ∀ r j : ℕ,
    Continuous (fun x => coefficientJetMajorant a (polynomialSlopeMajorant a x) r j) := by
  intro r
  induction r with
  | zero =>
      intro j
      cases j <;> simp [coefficientJetMajorant, continuous_const]
  | succ r ih =>
      intro j
      rw [show (fun x => coefficientJetMajorant a (polynomialSlopeMajorant a x) (r + 1) j) =
          fun x => coefficientJetMajorant a (polynomialSlopeMajorant a x) r (j + 1) +
            ∑ i ∈ Finset.range (j + 1),
              j.choose i * (if i = 0 then a - r else polynomialSlopeMajorant a x i) *
                coefficientJetMajorant a (polynomialSlopeMajorant a x) r (j - i) by
        funext x; rfl]
      apply Continuous.add (ih (j + 1))
      apply continuous_finset_sum
      intro i hi
      apply Continuous.mul
      · by_cases h : i = 0
        · simp [h, continuous_const]
        · simpa [h] using
            (continuous_const.mul (continuous_polynomialSlopeMajorant a i))
      · exact ih (j - i)

lemma coefficientJetMajorant_polynomial_zero (a : ℝ) :
    ∀ r j,
      coefficientJetMajorant a (polynomialSlopeMajorant a 0) r j =
        if j = 0 then realFalling a r else 0 := by
  intro r
  induction r with
  | zero =>
      intro j
      cases j <;> simp [coefficientJetMajorant, realFalling]
  | succ r ih =>
      intro j
      rw [coefficientJetMajorant_succ]
      by_cases hj : j = 0
      · subst j
        simp [ih, polynomialSlopeMajorant, realFalling_succ, mul_comm]
      · rw [if_neg hj]
        simp only [ih]
        have hjp : 0 < j := Nat.pos_of_ne_zero hj
        simp only [if_neg (Nat.succ_ne_zero j)]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i hi
          by_cases hi0 : i = 0
          · subst i
            simp [hj]
          · have hpow : (0 : ℝ) ^ i = 0 := zero_pow hi0
            simp [polynomialSlopeMajorant, hi0, hpow]

/-- Zeroth and first Bell majorants generated by the factorial slope bounds. -/
noncomputable def zeroBellMajorant (a t : ℝ) (n : ℕ) : ℝ :=
  coefficientJetMajorant a (factorialSlopeMajorant a t) n 0

noncomputable def firstBellMajorant (a t : ℝ) (n : ℕ) : ℝ :=
  coefficientJetMajorant a (factorialSlopeMajorant a t) n 1

lemma factorialSlopeMajorant_eq_polynomial (a : ℝ) {t : ℝ} (_ht : t ≠ 0) (i : ℕ) :
    factorialSlopeMajorant a t i = polynomialSlopeMajorant a t⁻¹ i := by
  simp [factorialSlopeMajorant, polynomialSlopeMajorant, inv_pow, div_eq_mul_inv]

/-- For each fixed order, the Bell majorants converge to the frozen falling
product (and its first jet converges to zero) as the scale tends to infinity. -/
lemma tendsto_zero_firstBellMajorant_atTop (a : ℝ) (n : ℕ) :
    Filter.Tendsto (fun t => (zeroBellMajorant a t n, firstBellMajorant a t n)) Filter.atTop
      (nhds (realFalling a n, 0)) := by
  have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hc0 : ContinuousAt
      (fun x => coefficientJetMajorant a (polynomialSlopeMajorant a x) n 0) 0 :=
    (continuous_coefficientJetMajorant_polynomial a n 0).continuousAt
  have hc1 : ContinuousAt
      (fun x => coefficientJetMajorant a (polynomialSlopeMajorant a x) n 1) 0 :=
    (continuous_coefficientJetMajorant_polynomial a n 1).continuousAt
  have hp : Filter.Tendsto (fun x =>
      (coefficientJetMajorant a (polynomialSlopeMajorant a x) n 0,
       coefficientJetMajorant a (polynomialSlopeMajorant a x) n 1)) (nhds 0)
      (nhds (realFalling a n, 0)) := by
    rw [nhds_prod_eq]
    convert (Filter.Tendsto.prodMk hc0 hc1) using 1 <;>
      simp [coefficientJetMajorant_polynomial_zero]
  apply (hp.comp hinv).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, zeroBellMajorant, firstBellMajorant]
  have heq : factorialSlopeMajorant a t = polynomialSlopeMajorant a t⁻¹ := by
    funext i
    exact factorialSlopeMajorant_eq_polynomial a (ne_of_gt ht) i
  rw [heq]

/-- Scalar Bell estimate at every fixed order in the quarter range.  Once `t`
is large, the zeroth majorant differs from the frozen product by less than one
half of that product, and the first majorant is smaller than any prescribed
positive multiple of the next frozen product. -/
theorem zero_firstBellMajorant_eventually
    {a : ℝ} {n : ℕ} (ha : 4 * (n + 1 : ℕ) ≤ a) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t in Filter.atTop,
      |zeroBellMajorant a t n - realFalling a n| <
          (1 / 2 : ℝ) * realFalling a n ∧
        firstBellMajorant a t n < q * realFalling a (n + 1) := by
  have hapos : 0 < a := by
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hfour : (0 : ℝ) < 4 * (n + 1 : ℕ) := mul_pos (by norm_num) hpos
    exact lt_of_lt_of_le hfour ha
  have hn : (n : ℝ) ≤ a := by
    push_cast at ha
    linarith
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ a := by
    have hfour : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by nlinarith
    exact hfour.trans ha
  have hfall : 0 < realFalling a n := by
    unfold realFalling
    apply Finset.prod_pos
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  have hfall1 : 0 < realFalling a (n + 1) := by
    unfold realFalling
    apply Finset.prod_pos
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    have hjlt : (j : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hjn
    exact sub_pos.mpr (lt_of_lt_of_le hjlt hn1)
  have hlim := tendsto_zero_firstBellMajorant_atTop a n
  have hzero : Filter.Tendsto
      (fun t => |zeroBellMajorant a t n - realFalling a n|) Filter.atTop (nhds 0) := by
    convert (hlim.fst_nhds.sub_const (realFalling a n)).abs using 1 <;> simp
  have hfirst : Filter.Tendsto (fun t => firstBellMajorant a t n)
      Filter.atTop (nhds 0) := by
    convert hlim.snd_nhds using 1 <;> simp
  have hzmem : Set.Iio ((1 / 2 : ℝ) * realFalling a n) ∈ nhds (0 : ℝ) :=
    Iio_mem_nhds (by positivity)
  have hfmem : Set.Iio (q * realFalling a (n + 1)) ∈ nhds (0 : ℝ) :=
    Iio_mem_nhds (mul_pos hq hfall1)
  filter_upwards
    [hzero.eventually hzmem, hfirst.eventually hfmem]
    with t hz hf
  exact ⟨hz, hf⟩


end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

open scoped BigOperators

lemma realFalling_pos_of_lt {a : ℝ} {r : ℕ} (hr : (r : ℝ) ≤ a) :
    0 < realFalling a r := by
  unfold realFalling
  apply Finset.prod_pos
  intro j hj
  have hjr : j < r := Finset.mem_range.mp hj
  have hcast : (j : ℝ) < r := by exact_mod_cast hjr
  linarith

lemma factorialSlopeMajorant_weighted_term
    {a t K : ℝ} {j i : ℕ} (hK : 0 < K) (ht : 0 < t) (hi : i ≤ j) :
    (j.choose i : ℝ) * factorialSlopeMajorant a t i *
        ((j - i).factorial : ℝ) * K ^ (j - i) =
      (j.factorial : ℝ) * K ^ j * (a / (K * t) ^ i) := by
  unfold factorialSlopeMajorant
  have hKn : K ≠ 0 := ne_of_gt hK
  have htn : t ≠ 0 := ne_of_gt ht
  rw [show (j.choose i : ℝ) * (i.factorial * a / t ^ i) *
      (j - i).factorial * K ^ (j - i) =
      (((j.choose i * i.factorial * (j - i).factorial : ℕ) : ℝ) * a *
        K ^ (j - i)) / t ^ i by push_cast; field_simp]
  rw [Nat.choose_mul_factorial_mul_factorial hi]
  push_cast
  rw [mul_pow]
  field_simp
  calc
    a * K ^ (j - i) * K ^ i = a * (K ^ (j - i) * K ^ i) := by ring
    _ = a * K ^ ((j - i) + i) := by rw [pow_add]
    _ = a * K ^ j := by rw [Nat.sub_add_cancel hi]

lemma inv_pow_le_inv_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : 0 < i) :
    1 / x ^ i ≤ 1 / x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp : x ≤ x ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    simp only [pow_succ']
    exact le_mul_of_one_le_right hxpos.le (one_le_pow₀ hx)
  exact one_div_le_one_div_of_le hxpos hp

/-- A finite geometric tail beginning at exponent one. -/
lemma sum_Icc_pow_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, q ^ i ≤ 2 * q := by
  have hq1 : q ≠ 1 := by linarith
  have hset : Finset.Icc 1 j = (Finset.range (j + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have hsum : (∑ i ∈ Finset.Icc 1 j, q ^ i) + 1 =
      ∑ i ∈ Finset.range (j + 1), q ^ i := by
    rw [hset]
    have h := Finset.sum_erase_add (s := Finset.range (j + 1))
      (fun i => q ^ i) (by simp : 0 ∈ Finset.range (j + 1))
    simpa [add_comm] using h.symm
  rw [geom_sum_eq hq1] at hsum
  have hden : 0 < 1 - q := by linarith
  have hp : 0 ≤ q ^ j := pow_nonneg hq0 j
  have hform : ∑ i ∈ Finset.Icc 1 j, q ^ i = q * (1 - q ^ j) / (1 - q) := by
    rw [pow_succ] at hsum
    apply (eq_div_iff (ne_of_gt hden)).2
    have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    field_simp [hqm1] at hsum
    nlinarith
  rw [hform]
  have hnum : 1 - q ^ j ≤ 1 := by linarith
  have hqden : q / (1 - q) ≤ 2 * q := by
    apply (div_le_iff₀ hden).2
    nlinarith
  calc
    q * (1 - q ^ j) / (1 - q) ≤ q / (1 - q) := by
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith
    _ ≤ 2 * q := hqden


/-- The same geometric estimate with a common numerator. -/
lemma sum_Icc_div_pow_le_two_div {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hx2 : 2 ≤ x) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, a / x ^ i ≤ 2 * a / x := by
  have hq0 : 0 ≤ 1 / x := by positivity
  have hqhalf : 1 / x ≤ (1 / 2 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hx2
  have hgeom := sum_Icc_pow_le_two_mul hq0 hqhalf j
  have heq : ∑ i ∈ Finset.Icc 1 j, a / x ^ i =
      a * ∑ i ∈ Finset.Icc 1 j, (1 / x) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [one_div_pow]
    ring
  rw [heq]
  calc
    a * ∑ i ∈ Finset.Icc 1 j, (1 / x) ^ i ≤ a * (2 * (1 / x)) :=
      mul_le_mul_of_nonneg_left hgeom ha
    _ = 2 * a / x := by ring

/-- A moving-order Bell bound.  The order `L` and the slope `a` may vary:
under the single scale condition represented by the two balanced weights,
all jets in the triangle `r+j ≤ L` are bounded uniformly. -/
theorem coefficientJetMajorant_moving_triangle
    {a t K : ℝ} {L : ℕ} (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (ha : 4 * (L : ℝ) ≤ a) (hKt : 1 ≤ K * t)
    (hshift : 16 * (L : ℝ) ^ 2 * K ≤ a)
    (hgeom : 2 ≤ K * t)
    (hderiv : 32 * (L : ℝ) ≤ K * t) :
    ∀ r j : ℕ, r + j ≤ L →
      coefficientJetMajorant a (factorialSlopeMajorant a t) r j ≤
        realFalling a r * (1 + (r : ℝ) / (2 * L)) *
          j.factorial * K ^ j := by
  intro r
  induction r with
  | zero =>
      intro j hrj
      cases j with
      | zero => simp [coefficientJetMajorant, realFalling]
      | succ j =>
          simp only [coefficientJetMajorant, realFalling, Finset.prod_range_zero,
            one_mul, Nat.cast_nonneg]
          exact mul_nonneg (by positivity) (pow_nonneg hK.le _)
  | succ r ih =>
      intro j hrj
      have hrL : r < L := by omega
      have hjL : j + 1 ≤ L := by omega
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      have hrLr : (r : ℝ) < L := by exact_mod_cast hrL
      have hapos : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * L) ha
      have hfactor : 0 < a - (r : ℝ) := by
        have : (r : ℝ) < a := lt_of_lt_of_le hrLr (by nlinarith [ha])
        linarith
      have hfall : 0 < realFalling a r :=
        realFalling_pos_of_lt (by linarith)
      have hbase : 0 ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
          j.factorial * K ^ j := by positivity
      rw [coefficientJetMajorant_succ]
      have hsplit :
          ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (if i = 0 then a - (r : ℝ)
                else factorialSlopeMajorant a t i) *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) =
            (a - (r : ℝ)) *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r j +
              ∑ i ∈ Finset.Icc 1 j,
                (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                  coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) := by
        rw [← Finset.sum_erase_add (Finset.range (j + 1))
          (fun i => (j.choose i : ℝ) *
            (if i = 0 then a - (r : ℝ) else factorialSlopeMajorant a t i) *
              coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i))
          (show 0 ∈ Finset.range (j + 1) by simp)]
        rw [add_comm]
        simp only [Nat.choose_zero_right, Nat.cast_one, if_pos, Nat.sub_zero, one_mul]
        congr 1
        apply Finset.sum_congr
        · ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
          omega
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hine : i ≠ 0 := by omega
          simp [hine]
      rw [hsplit]
      have hjet : coefficientJetMajorant a (factorialSlopeMajorant a t) r (j + 1) ≤
          realFalling a r * (1 + (r : ℝ) / (2 * L)) *
            (j + 1).factorial * K ^ (j + 1) := ih (j + 1) (by omega)
      have hzero : coefficientJetMajorant a (factorialSlopeMajorant a t) r j ≤
          realFalling a r * (1 + (r : ℝ) / (2 * L)) *
            j.factorial * K ^ j := ih j (by omega)
      have hsum :
          ∑ i ∈ Finset.Icc 1 j,
              (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) ≤
            realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j * (2 * a / (K * t)) := by
        calc
          _ ≤ ∑ i ∈ Finset.Icc 1 j,
              (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                  (j - i).factorial * K ^ (j - i)) := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : i ≤ j := (Finset.mem_Icc.mp hi).2
                have hcoeff : 0 ≤ (j.choose i : ℝ) * factorialSlopeMajorant a t i := by
                  apply mul_nonneg (by positivity)
                  exact factorialSlopeMajorant_nonneg hapos.le ht i
                gcongr
                exact ih (j - i) (by omega)
          _ = realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              ∑ i ∈ Finset.Icc 1 j,
                ((j.choose i : ℝ) * factorialSlopeMajorant a t i *
                  (j - i).factorial * K ^ (j - i)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              ((j.factorial * K ^ j) *
                ∑ i ∈ Finset.Icc 1 j, a / (K * t) ^ i) := by
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [factorialSlopeMajorant_weighted_term hK ht (Finset.mem_Icc.mp hi).2]
          _ ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              (j.factorial * K ^ j * (2 * a / (K * t))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact sum_Icc_div_pow_le_two_div hapos.le (mul_pos hK ht) hgeom j
        exact le_of_eq (by ring)
      have hstep_small :
          ((j + 1 : ℕ) : ℝ) * K / (a - r) +
              (2 * a / (K * t)) / (a - r) ≤ 1 / (4 * L) := by
        have hden : 3 * a / 4 ≤ a - (r : ℝ) := by
          have hrquarter : (r : ℝ) ≤ a / 4 := by
            calc
              (r : ℝ) ≤ L := le_of_lt hrLr
              _ ≤ a / 4 := by linarith
          linarith
        have hshift' : ((j + 1 : ℕ) : ℝ) * K / (a - r) ≤ 1 / (12 * L) := by
          apply (div_le_div_iff₀ hfactor (by positivity : (0 : ℝ) < 12 * L)).2
          have hjcast : (((j + 1 : ℕ) : ℝ)) ≤ L := by exact_mod_cast hjL
          have := mul_le_mul_of_nonneg_right hjcast hK.le
          nlinarith [hshift]
        have hderiv' : (2 * a / (K * t)) / (a - r) ≤ 1 / (12 * L) := by
          have hKtpos : 0 < K * t := mul_pos hK ht
          have hratio : a / (a - r) ≤ (4 / 3 : ℝ) := by
            apply (div_le_iff₀ hfactor).2
            nlinarith [hden]
          calc
            (2 * a / (K * t)) / (a - r) =
                2 * (a / (a - r)) / (K * t) := by field_simp
            _ ≤ 2 * (4 / 3 : ℝ) / (K * t) := by
              apply div_le_div_of_nonneg_right _ hKtpos.le
              exact mul_le_mul_of_nonneg_left hratio (by norm_num)
            _ ≤ 1 / (12 * L) := by
              apply (div_le_div_iff₀ hKtpos
                (by positivity : (0 : ℝ) < 12 * L)).2
              nlinarith [hderiv]
        calc
          _ ≤ 1 / (12 * (L : ℝ)) + 1 / (12 * L) := add_le_add hshift' hderiv'
          _ ≤ 1 / (4 * L) := by
            have hLn : (L : ℝ) ≠ 0 := ne_of_gt hLr
            field_simp
            norm_num
      rw [realFalling_succ]
      have hmain :
          coefficientJetMajorant a (factorialSlopeMajorant a t) r (j + 1) +
              ((a - r) * coefficientJetMajorant a (factorialSlopeMajorant a t) r j +
                ∑ i ∈ Finset.Icc 1 j,
                  (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                    coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i)) ≤
            (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j) * (1 + 1 / (4 * L)) := by
        calc
          _ ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                (j + 1).factorial * K ^ (j + 1) +
              ((a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) +
                realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                  j.factorial * K ^ j * (2 * a / (K * t))) := by
                  gcongr
          _ = (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) *
              (1 + (((j + 1 : ℕ) : ℝ) * K / (a - r) +
                (2 * a / (K * t)) / (a - r))) := by
                  rw [Nat.factorial_succ, pow_succ]
                  push_cast
                  field_simp
                  ring
          _ ≤ (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) * (1 + 1 / (4 * L)) := by
                  gcongr
      calc
        _ ≤ (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j) * (1 + 1 / (4 * L)) := hmain
        _ ≤ realFalling a r * (a - r) *
              (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) * j.factorial * K ^ j := by
            have hrbound : (r : ℝ) ≤ L := le_of_lt hrLr
            have hscalar : (1 + (r : ℝ) / (2 * L)) * (1 + 1 / (4 * L)) ≤
                1 + ((r + 1 : ℕ) : ℝ) / (2 * L) := by
              push_cast
              field_simp
              nlinarith
            have hpref : 0 ≤ realFalling a r * (a - r) *
                (j.factorial : ℝ) * K ^ j := by positivity
            calc
              _ = (realFalling a r * (a - r) *
                    (j.factorial : ℝ) * K ^ j) *
                    ((1 + (r : ℝ) / (2 * L)) * (1 + 1 / (4 * L))) := by ring
              _ ≤ (realFalling a r * (a - r) *
                    (j.factorial : ℝ) * K ^ j) *
                    (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) :=
                mul_le_mul_of_nonneg_left hscalar hpref
              _ = _ := by ring
        _ = realFalling a r * (a - r) *
              (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) * j.factorial * K ^ j := rfl

end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

lemma realFalling_le_coefficientJetMajorant_zero
    {a : ℝ} {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∀ r : ℕ, (r : ℝ) ≤ a → realFalling a r ≤ coefficientJetMajorant a d r 0 := by
  intro r
  induction r with
  | zero => simp [realFalling, coefficientJetMajorant]
  | succ r ih =>
      intro ha
      rw [realFalling_succ, coefficientJetMajorant_succ]
      have har : (r : ℝ) ≤ a := by
        have : (r : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_succ r
        exact this.trans ha
      have hfactor : 0 ≤ a - (r : ℝ) := sub_nonneg.mpr har
      have hjet : 0 ≤ coefficientJetMajorant a d r 1 :=
        coefficientJetMajorant_nonneg har hd r le_rfl 1
      have hmul := mul_le_mul_of_nonneg_left (ih har) hfactor
      convert add_le_add hjet hmul using 1 <;> norm_num
      ring

/-- Quantitative replacement for the fixed-parameter convergence argument.
Both `a` and `L` may move.  The zeroth Bell majorant remains within one half
of the frozen falling product. -/
theorem zeroBellMajorant_moving_half
    {a t K : ℝ} {L : ℕ} (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (ha : 4 * (L : ℝ) ≤ a) (hKt : 1 ≤ K * t)
    (hshift : 16 * (L : ℝ) ^ 2 * K ≤ a)
    (hgeom : 2 ≤ K * t)
    (hderiv : 32 * (L : ℝ) ≤ K * t) :
    |zeroBellMajorant a t L - realFalling a L| ≤
      (1 / 2 : ℝ) * realFalling a L := by
  have hupper := coefficientJetMajorant_moving_triangle hL ht hK ha hKt hshift hgeom hderiv
    L 0 (by simp)
  have hapos : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * L) ha
  have hfall : 0 < realFalling a L := realFalling_pos_of_lt (by linarith)
  have hlower : realFalling a L ≤ zeroBellMajorant a t L := by
    exact realFalling_le_coefficientJetMajorant_zero
      (factorialSlopeMajorant_nonneg hapos.le ht) L (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
  norm_num at hupper
  change zeroBellMajorant a t L ≤
    realFalling a L * (1 + (L : ℝ) / (2 * L)) at hupper
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hhalf : (L : ℝ) / (2 * L) = 1 / 2 := by
    field_simp
  rw [hhalf] at hupper
  nlinarith [hupper]

/-- The accompanying first-jet estimate, one row below the edge of the
triangle.  It is explicit and remains useful when `a`, `L`, and `t` all move. -/
theorem firstBellMajorant_moving
    {a t K : ℝ} {L : ℕ} (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (ha : 4 * (L : ℝ) ≤ a) (hKt : 1 ≤ K * t)
    (hshift : 16 * (L : ℝ) ^ 2 * K ≤ a)
    (hgeom : 2 ≤ K * t)
    (hderiv : 32 * (L : ℝ) ≤ K * t) :
    firstBellMajorant a t (L - 1) ≤
      (2 * K / (a - (L - 1 : ℕ))) * realFalling a L := by
  have hupper := coefficientJetMajorant_moving_triangle hL ht hK ha hKt hshift hgeom hderiv
    (L - 1) 1 (by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hapos : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * L) ha
  have hLm1 : ((L - 1 : ℕ) : ℝ) < a := by
    have : ((L - 1 : ℕ) : ℝ) < L := by exact_mod_cast (Nat.sub_lt hL (by omega))
    nlinarith [ha]
  have hden : 0 < a - ((L - 1 : ℕ) : ℝ) := sub_pos.mpr hLm1
  have hfall : 0 < realFalling a (L - 1) :=
    realFalling_pos_of_lt hLm1.le
  norm_num at hupper
  change firstBellMajorant a t (L - 1) ≤
    realFalling a (L - 1) * (1 + (((L - 1 : ℕ) : ℝ) / (2 * L))) * K at hupper
  have hLm1succ : L - 1 + 1 = L := Nat.sub_add_cancel (by omega)
  have hfall_succ : realFalling a L = realFalling a (L - 1) *
      (a - (L - 1 : ℕ)) := by
    rw [← hLm1succ]
    exact realFalling_succ a (L - 1)
  rw [hfall_succ]
  have hratio : 1 + (((L - 1 : ℕ) : ℝ) / (2 * L)) ≤ (3 / 2 : ℝ) := by
    have hsub : (((L - 1 : ℕ) : ℝ)) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hquot : (((L - 1 : ℕ) : ℝ)) / (2 * L) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)).2
      nlinarith
    linarith
  calc
    firstBellMajorant a t (L - 1) ≤
        realFalling a (L - 1) * (1 + (((L - 1 : ℕ) : ℝ) / (2 * L))) * K := hupper
    _ ≤ realFalling a (L - 1) * (3 / 2 : ℝ) * K := by gcongr
    _ ≤ (2 * K / (a - (L - 1 : ℕ))) *
        (realFalling a (L - 1) * (a - (L - 1 : ℕ))) := by
          field_simp
          nlinarith


end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- The order used for the moving high-derivative estimate. -/
noncomputable def movingOrder (c lam t : ℝ) : ℕ :=
  ⌊slope c lam t / 4⌋₊

/-- The Bell estimate specialized to `a(t)=cλt^(λ-1)`. The geometric tail
estimate reduces the scale assumptions to the quadratic condition `8 a(t)^2 ≤ t`. -/
theorem slope_zeroBell_half
    {c lam t : ℝ} (hc : 0 < c) (hlam : 1 < lam) (ht : 0 < t)
    (ha : 4 ≤ slope c lam t)
    (hquad : 8 * (slope c lam t) ^ 2 ≤ t) :
    |zeroBellMajorant (slope c lam t) t (movingOrder c lam t) -
        realFalling (slope c lam t) (movingOrder c lam t)| ≤
      (1 / 2 : ℝ) * realFalling (slope c lam t) (movingOrder c lam t) := by
  let a := slope c lam t
  let L := movingOrder c lam t
  let K := 1 / a
  have hapos : 0 < a := by
    dsimp [a, slope]
    positivity
  have hL : 0 < L := by
    dsimp [L, movingOrder]
    rw [Nat.floor_pos]
    linarith
  have hLle : (L : ℝ) ≤ a / 4 := by
    dsimp [L, movingOrder]
    exact Nat.floor_le (by positivity)
  have hK : 0 < K := by dsimp [K]; positivity
  apply zeroBellMajorant_moving_half hL ht hK
  · linarith
  · dsimp [K]
    rw [one_div, inv_mul_eq_div]
    apply (one_le_div hapos).2
    nlinarith [hquad, sq_nonneg (a - 1)]
  · dsimp [K]
    have ha0 : a ≠ 0 := ne_of_gt hapos
    field_simp
    nlinarith [hLle]
  · dsimp [K]
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hapos).2
    nlinarith [hquad, sq_nonneg (a - 1)]
  · dsimp [K]
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hapos).2
    nlinarith [hLle, hquad]

end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- Consequently the moving Bell majorant itself is at most three halves of
its frozen falling product. -/
theorem slope_zeroBell_upper
    {c lam t : ℝ} (hc : 0 < c) (hlam : 1 < lam) (ht : 0 < t)
    (ha : 4 ≤ slope c lam t)
    (hquad : 8 * (slope c lam t) ^ 2 ≤ t) :
    zeroBellMajorant (slope c lam t) t (movingOrder c lam t) ≤
      (3 / 2 : ℝ) * realFalling (slope c lam t) (movingOrder c lam t) := by
  have h := slope_zeroBell_half hc hlam ht ha hquad
  have hLle : ((movingOrder c lam t : ℕ) : ℝ) ≤ slope c lam t := by
    have hf := Nat.floor_le
      (show 0 ≤ slope c lam t / 4 by
        unfold slope
        positivity)
    dsimp [movingOrder]
    linarith [ha]
  have hfall : 0 ≤ realFalling (slope c lam t) (movingOrder c lam t) :=
    (realFalling_pos_of_lt hLle).le
  rw [abs_le] at h
  linarith [h.2]


end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- The quadratic Bell condition holds uniformly for all sufficiently large
logarithmic scales throughout the exercise range `λ < 3/2`. -/
theorem eventually_slope_quadratic
    {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    ∀ᶠ t : ℝ in Filter.atTop, 8 * (slope c lam t) ^ 2 ≤ t := by
  have hδ : 0 < 3 - 2 * lam := by linarith
  have hlim : Filter.Tendsto (fun t : ℝ => t ^ (3 - 2 * lam))
      Filter.atTop Filter.atTop := tendsto_rpow_atTop hδ
  have hev : ∀ᶠ t : ℝ in Filter.atTop,
      8 * (c * lam) ^ 2 ≤ t ^ (3 - 2 * lam) :=
    hlim.eventually (Filter.eventually_ge_atTop (8 * (c * lam) ^ 2))
  filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with t hlarge ht
  unfold slope
  have heq : (t ^ (lam - 1)) ^ (2 : ℕ) = t ^ (2 * (lam - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [mul_pow, heq]
  have hpow : t ^ (2 * (lam - 1)) * t ^ (3 - 2 * lam) = t := by
    rw [← Real.rpow_add ht]
    convert Real.rpow_one t using 1 <;> ring
  calc
    8 * ((c * lam) ^ 2 * t ^ (2 * (lam - 1))) =
        (8 * (c * lam) ^ 2) * t ^ (2 * (lam - 1)) := by ring
    _ ≤ t ^ (3 - 2 * lam) * t ^ (2 * (lam - 1)) := by
      gcongr
    _ = t := by rw [mul_comm, hpow]

/-- The moving slope itself tends to infinity, hence eventually exceeds the
minimum order needed by the Bell estimate. -/
theorem eventually_four_le_slope
    {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam) :
    ∀ᶠ t : ℝ in Filter.atTop, 4 ≤ slope c lam t := by
  have hp : Filter.Tendsto (fun t : ℝ => t ^ (lam - 1))
      Filter.atTop Filter.atTop := tendsto_rpow_atTop (by linarith)
  have hcl : 0 < c * lam := mul_pos hc (by linarith)
  exact (hp.const_mul_atTop hcl).eventually (Filter.eventually_ge_atTop 4)

/-- Fully uniform large-scale specialization: the moving Bell majorant stays
within one half of the falling product for every sufficiently large `t`. -/
theorem eventually_slope_zeroBell_half
    {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    ∀ᶠ t : ℝ in Filter.atTop,
      |zeroBellMajorant (slope c lam t) t (movingOrder c lam t) -
          realFalling (slope c lam t) (movingOrder c lam t)| ≤
        (1 / 2 : ℝ) * realFalling (slope c lam t) (movingOrder c lam t) := by
  filter_upwards [eventually_slope_quadratic hc hlam hlam',
    eventually_four_le_slope hc hlam, Filter.eventually_gt_atTop (0 : ℝ)] with t hquad ha ht
  exact slope_zeroBell_half hc hlam ht ha hquad


end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- The Bell majorant depends only on the positive-index derivative bounds. -/
lemma coefficientJetMajorant_congr_pos (a : ℝ) {d e : ℕ → ℝ}
    (h : ∀ i, 0 < i → d i = e i) : ∀ r j,
    coefficientJetMajorant a d r j = coefficientJetMajorant a e r j := by
  intro r
  induction r with
  | zero => intro j; cases j <;> rfl
  | succ r ih =>
      intro j
      rw [coefficientJetMajorant_succ, coefficientJetMajorant_succ,
        ih (j + 1)]
      apply congrArg (fun z => coefficientJetMajorant a e r (j + 1) + z)
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (j - i)]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp [hi0, h i (Nat.pos_of_ne_zero hi0)]

/-- The Bell majorant with all positive-order slope derivatives suppressed is
exactly the frozen falling-product jet. -/
lemma coefficientJetMajorant_zero_derivatives (a : ℝ) (r j : ℕ) :
    coefficientJetMajorant a (fun _ => 0) r j =
      if j = 0 then realFalling a r else 0 := by
  have hp := coefficientJetMajorant_polynomial_zero a r j
  have hc := coefficientJetMajorant_congr_pos a
    (d := polynomialSlopeMajorant a 0) (e := fun _ => 0)
    (fun i hi => by simp [polynomialSlopeMajorant, ne_of_gt hi]) r j
  rwa [hc] at hp

/-- Signed-error form of Bell domination.  When the zeroth derivative is the
exact positive frozen factor `a-r`, only positive-order derivatives contribute
to the error from the falling product.  Thus the error is controlled by the
*excess* of the Bell majorant over its zero-derivative specialization. -/
theorem abs_coefficientJet_sub_frozen_le_majorant_excess
    {c lam t a : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (ha : (N : ℝ) ≤ a) (hd : ∀ i, 0 ≤ d i)
    (hzero : ∀ r < N,
      iteratedDeriv 0 (fun u => slope c lam u - r) t = a - r)
    (hpos : ∀ r < N, ∀ j, 0 < j →
      |iteratedDeriv j (fun u => slope c lam u - r) t| ≤ d j) :
    ∀ r ≤ N, ∀ j,
      |coefficientJet c lam r j t -
          coefficientJetMajorant a (fun _ => 0) r j| ≤
        coefficientJetMajorant a d r j -
          coefficientJetMajorant a (fun _ => 0) r j := by
  intro r hr
  induction r with
  | zero =>
      intro j
      cases j with
      | zero => simp [coefficientJet, coefficientJetMajorant]
      | succ j => simp [coefficientJet, coefficientJetMajorant, iteratedDeriv_const]
  | succ r ih =>
      intro j
      have hrN : r < N := Nat.lt_of_succ_le hr
      have hrle : r ≤ N := Nat.le_trans (Nat.le_succ r) hr
      have hfac : 0 ≤ a - (r : ℝ) := by
        have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hrN
        linarith
      have hBnonneg : ∀ k, 0 ≤ coefficientJetMajorant a d r k :=
        coefficientJetMajorant_nonneg ha hd r hrle
      have hZabs : ∀ k, |coefficientJet c lam r k t| ≤
          coefficientJetMajorant a d r k := by
        apply abs_coefficientJet_le_majorant ha hd
        intro s hs k
        by_cases hk : k = 0
        · subst k
          rw [if_pos rfl, hzero s hs, abs_of_nonneg]
          have : (s : ℝ) < (N : ℝ) := by exact_mod_cast hs
          linarith
        · rw [if_neg hk]
          exact hpos s hs k (Nat.pos_of_ne_zero hk)
        · exact hrle
      rw [coefficientJet_succ, coefficientJetMajorant_succ,
        coefficientJetMajorant_succ]
      have hmem : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ j)
      rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
      simp only [Nat.choose_zero_right, Nat.cast_one, if_pos, Nat.cast_zero,
        Nat.sub_zero, one_mul]
      have hzeroDer := hzero r hrN
      simp only [iteratedDeriv_zero] at hzeroDer
      rw [iteratedDeriv_zero, hzeroDer]
      have hzsum :
          (∑ i ∈ (Finset.range (j + 1)).erase 0,
            ((j.choose i : ℝ) * if i = 0 then a - r else 0) *
              coefficientJetMajorant a (fun _ => 0) r (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [hzsum]
      have hdsplit :
          (∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) * if i = 0 then a - r else d i) *
              coefficientJetMajorant a d r (j - i)) =
            (∑ i ∈ (Finset.range (j + 1)).erase 0,
              (j.choose i : ℝ) * d i * coefficientJetMajorant a d r (j - i)) +
              (a - r) * coefficientJetMajorant a d r j := by
        rw [← Finset.sum_erase_add _ _ hmem]
        simp only [Nat.choose_zero_right, Nat.cast_one, if_pos, Nat.sub_zero, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [hdsplit]
      simp only [zero_add, add_zero]
      have hsum :
          |∑ i ∈ (Finset.range (j + 1)).erase 0,
              (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                coefficientJet c lam r (j - i) t| ≤
            ∑ i ∈ (Finset.range (j + 1)).erase 0,
              (j.choose i : ℝ) * d i * coefficientJetMajorant a d r (j - i) := by
        calc
          |∑ i ∈ (Finset.range (j + 1)).erase 0,
              (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                coefficientJet c lam r (j - i) t| ≤
              ∑ i ∈ (Finset.range (j + 1)).erase 0,
                |(j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                  coefficientJet c lam r (j - i) t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ (Finset.range (j + 1)).erase 0,
                (j.choose i : ℝ) * d i * coefficientJetMajorant a d r (j - i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j.choose i)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hpos r hrN i (Nat.pos_of_ne_zero hi0))
                (by positivity))
              (hZabs (j - i)) (abs_nonneg _) (mul_nonneg (by positivity) (hd i))
      have hdiff1 := ih hrle (j + 1)
      have hdiff0 := ih hrle j
      calc
        |coefficientJet c lam r (j + 1) t +
              (∑ i ∈ (Finset.range (j + 1)).erase 0,
                  (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                    coefficientJet c lam r (j - i) t +
                (a - r) * coefficientJet c lam r j t) -
            (coefficientJetMajorant a (fun _ => 0) r (j + 1) +
              (a - r) * coefficientJetMajorant a (fun _ => 0) r j)| ≤
            |coefficientJet c lam r (j + 1) t -
                coefficientJetMajorant a (fun _ => 0) r (j + 1)| +
              (a - r) * |coefficientJet c lam r j t -
                coefficientJetMajorant a (fun _ => 0) r j| +
              |∑ i ∈ (Finset.range (j + 1)).erase 0,
                  (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                    coefficientJet c lam r (j - i) t| := by
              calc
                _ = |(coefficientJet c lam r (j + 1) t -
                      coefficientJetMajorant a (fun _ => 0) r (j + 1)) +
                    (a - r) * (coefficientJet c lam r j t -
                      coefficientJetMajorant a (fun _ => 0) r j) +
                    ∑ i ∈ (Finset.range (j + 1)).erase 0,
                      (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                        coefficientJet c lam r (j - i) t| := by congr 1 <;> ring
                _ ≤ |coefficientJet c lam r (j + 1) t -
                      coefficientJetMajorant a (fun _ => 0) r (j + 1)| +
                    |(a - r) * (coefficientJet c lam r j t -
                      coefficientJetMajorant a (fun _ => 0) r j)| +
                    |∑ i ∈ (Finset.range (j + 1)).erase 0,
                      (j.choose i : ℝ) * iteratedDeriv i (fun u => slope c lam u - r) t *
                        coefficientJet c lam r (j - i) t| := by
                    linarith [abs_add_le
                      (coefficientJet c lam r (j + 1) t -
                        coefficientJetMajorant a (fun _ => 0) r (j + 1) +
                       (a - r) * (coefficientJet c lam r j t -
                        coefficientJetMajorant a (fun _ => 0) r j))
                      (∑ i ∈ (Finset.range (j + 1)).erase 0,
                        (j.choose i : ℝ) * iteratedDeriv i
                          (fun u => slope c lam u - r) t *
                          coefficientJet c lam r (j - i) t),
                      abs_add_le
                        (coefficientJet c lam r (j + 1) t -
                          coefficientJetMajorant a (fun _ => 0) r (j + 1))
                        ((a - r) * (coefficientJet c lam r j t -
                          coefficientJetMajorant a (fun _ => 0) r j))]
                _ = _ := by rw [abs_mul, abs_of_nonneg hfac]
        _ ≤ (coefficientJetMajorant a d r (j + 1) -
                coefficientJetMajorant a (fun _ => 0) r (j + 1)) +
              (a - r) * (coefficientJetMajorant a d r j -
                coefficientJetMajorant a (fun _ => 0) r j) +
              ∑ i ∈ (Finset.range (j + 1)).erase 0,
                (j.choose i : ℝ) * d i * coefficientJetMajorant a d r (j - i) := by
              gcongr
        _ = coefficientJetMajorant a d r (j + 1) +
              (∑ i ∈ (Finset.range (j + 1)).erase 0,
                  (j.choose i : ℝ) * d i * coefficientJetMajorant a d r (j - i) +
                (a - r) * coefficientJetMajorant a d r j) -
            (coefficientJetMajorant a (fun _ => 0) r (j + 1) +
              (a - r) * coefficientJetMajorant a (fun _ => 0) r j) := by ring

/-- At jet order zero, the signed-error majorant is the Bell excess over the
principal falling product. -/
theorem abs_coefficientJet_zero_sub_realFalling_le
    {c lam t a : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (ha : (N : ℝ) ≤ a) (hd : ∀ i, 0 ≤ d i)
    (hzero : ∀ r < N,
      iteratedDeriv 0 (fun u => slope c lam u - r) t = a - r)
    (hpos : ∀ r < N, ∀ j, 0 < j →
      |iteratedDeriv j (fun u => slope c lam u - r) t| ≤ d j) :
    |coefficientJet c lam N 0 t - realFalling a N| ≤
      coefficientJetMajorant a d N 0 - realFalling a N := by
  simpa [coefficientJetMajorant_zero_derivatives] using
    abs_coefficientJet_sub_frozen_le_majorant_excess ha hd hzero hpos N le_rfl 0

end NT0374ErrorDerivatives

namespace NT0374ErrorDerivatives

/-- For the Pan--Pan slope, the exact coefficient jet differs from its frozen
falling product by at most the Bell excess. -/
theorem abs_coefficientJet_zero_sub_realFalling_le_zeroBell_excess
    {c lam t : ℝ} {N : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (hN : (N : ℝ) ≤ slope c lam t) :
    |coefficientJet c lam N 0 t - realFalling (slope c lam t) N| ≤
      zeroBellMajorant (slope c lam t) t N -
        realFalling (slope c lam t) N := by
  apply abs_coefficientJet_zero_sub_realFalling_le hN
    (factorialSlopeMajorant_nonneg (by unfold slope; positivity) ht)
  · intro r hr
    simp [iteratedDeriv_zero]
  · intro r hr j hj
    have hfun : (fun u => slope c lam u - (r : ℝ)) =
        fun u => (-(r : ℝ)) + slope c lam u := by
      funext u
      ring
    rw [hfun, iteratedDeriv_const_add hj (-(r : ℝ))]
    exact abs_iteratedDeriv_slope_le_exercise hc hlam hlam' ht j

/-- The direct signed perturbation estimate at the moving derivative order.
It supplies the lower as well as upper comparison with the frozen product. -/
theorem slope_coefficientJet_signed_half
    {c lam t : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (ha : 4 ≤ slope c lam t)
    (hquad : 8 * (slope c lam t) ^ 2 ≤ t) :
    |coefficientJet c lam (movingOrder c lam t) 0 t -
        realFalling (slope c lam t) (movingOrder c lam t)| ≤
      (1 / 2 : ℝ) * realFalling (slope c lam t) (movingOrder c lam t) := by
  let a := slope c lam t
  let L := movingOrder c lam t
  have hLle : (L : ℝ) ≤ a := by
    have hf := Nat.floor_le (show 0 ≤ a / 4 by
      dsimp [a]
      unfold slope
      positivity)
    dsimp [L, movingOrder]
    linarith
  have hsigned := abs_coefficientJet_zero_sub_realFalling_le_zeroBell_excess
    hc hlam hlam' ht hLle
  have hbell := slope_zeroBell_half hc hlam ht ha hquad
  have hfall : 0 ≤ realFalling a L := (realFalling_pos_of_lt hLle).le
  have hmajor : realFalling a L ≤ zeroBellMajorant a t L :=
    realFalling_le_coefficientJetMajorant_zero
      (factorialSlopeMajorant_nonneg (by dsimp [a]; unfold slope; positivity) ht)
      L hLle
  dsimp [a, L] at hsigned hbell ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hmajor)] at hbell
  exact hsigned.trans hbell

/-- Uniform large-scale signed error control in the exercise range. -/
theorem eventually_slope_coefficientJet_signed_half
    {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    ∀ᶠ t : ℝ in Filter.atTop,
      |coefficientJet c lam (movingOrder c lam t) 0 t -
          realFalling (slope c lam t) (movingOrder c lam t)| ≤
        (1 / 2 : ℝ) * realFalling (slope c lam t) (movingOrder c lam t) := by
  filter_upwards [eventually_slope_quadratic hc hlam hlam',
    eventually_four_le_slope hc hlam, Filter.eventually_gt_atTop (0 : ℝ)] with t hquad ha ht
  exact slope_coefficientJet_signed_half hc hlam (by linarith) ht ha hquad

/-- The signed Bell estimate with an arbitrary order in the admissible quarter
range.  This form lets one freeze the order at the left endpoint of an
interval. -/
theorem slope_coefficientJet_signed_half_order
    {c lam t : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hN : 4 * (N : ℝ) ≤ slope c lam t)
    (hquad : 8 * (slope c lam t) ^ 2 ≤ t) :
    |coefficientJet c lam N 0 t - realFalling (slope c lam t) N| ≤
      (1 / 2 : ℝ) * realFalling (slope c lam t) N := by
  let a := slope c lam t
  have ha : 0 < a := by
    dsimp [a, slope]
    positivity
  have hNle : (N : ℝ) ≤ a := by linarith
  have hsigned := abs_coefficientJet_zero_sub_realFalling_le_zeroBell_excess
    hc hlam hlam' ht hNle
  have hbell : |zeroBellMajorant a t N - realFalling a N| ≤
      (1 / 2 : ℝ) * realFalling a N := by
    by_cases hN0 : N = 0
    · subst N
      simp [zeroBellMajorant, realFalling, coefficientJetMajorant]
    · apply zeroBellMajorant_moving_half
        (Nat.pos_of_ne_zero hN0) ht (show 0 < 1 / a by positivity) hN
      · rw [one_div, inv_mul_eq_div]
        apply (one_le_div ha).2
        have hNp : (1 : ℝ) ≤ N := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
        nlinarith [hquad]
      · have hsquare : 16 * (N : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
        dsimp [a] at ha hsquare ⊢
        rw [one_div, ← div_eq_mul_inv]
        exact (div_le_iff₀ ha).2 (by simpa [pow_two] using hsquare)
      · dsimp [a] at ha ⊢
        rw [one_div, inv_mul_eq_div]
        apply (le_div_iff₀ ha).2
        have hNp : (1 : ℝ) ≤ N := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
        nlinarith [hquad]
      · dsimp [a] at ha ⊢
        rw [one_div, inv_mul_eq_div]
        apply (le_div_iff₀ ha).2
        nlinarith [hN, hquad]
  have hmajor : realFalling a N ≤ zeroBellMajorant a t N :=
    realFalling_le_coefficientJetMajorant_zero
      (factorialSlopeMajorant_nonneg ha.le ht) N hNle
  dsimp [a] at hsigned hbell hmajor ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hmajor)] at hbell
  exact hsigned.trans hbell


end NT0374ErrorDerivatives

namespace NT0374PhaseHighOrder

/-- Exact transformed phase derivative written with the Bell coefficient jet. -/
theorem iteratedDeriv_phase_exp_eq_jet
    (c lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (NT0374Phase.phase c lam) (Real.exp t) =
      Real.exp (c * t ^ lam) * Real.exp (-(n : ℝ) * t) *
        NT0374ErrorDerivatives.coefficientJet c lam n 0 t := by
  rw [NT0374Phase.iteratedDeriv_phase_eq c lam n (by
      simpa using Real.exp_lt_exp.mpr ht),
    NT0374Phase.coeff_exp_eq_logCoeff c lam n ht,
    ← coefficientJet_zero_eq_logCoeff c lam n ht]
  simp only [NT0374Phase.phase, Real.log_exp]
  ring

/-- Positive two-sided comparison for the high derivative of the original
phase.  The order is arbitrary subject to the quarter-slope condition, so it
can be held fixed while `t` ranges over a short interval. -/
theorem iteratedDeriv_phase_exp_bounds_order
    {c lam t : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hN : 4 * (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t)
    (hquad : 8 * (NT0374ErrorDerivatives.slope c lam t) ^ 2 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N ≤
      iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) ∧
      iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) ≤
        (3 / 2 : ℝ) * Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N := by
  have hsigned := NT0374ErrorDerivatives.slope_coefficientJet_signed_half_order
    hc hlam hlam' ht hN hquad
  have hNle : (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t := by linarith
  have hfall : 0 ≤ NT0374ErrorDerivatives.realFalling
      (NT0374ErrorDerivatives.slope c lam t) N :=
    (NT0374ErrorDerivatives.realFalling_pos_of_lt hNle).le
  rw [abs_le] at hsigned
  have hlower : (1 / 2 : ℝ) * NT0374ErrorDerivatives.realFalling
        (NT0374ErrorDerivatives.slope c lam t) N ≤
      NT0374ErrorDerivatives.coefficientJet c lam N 0 t := by
    linarith [hsigned.1]
  have hupper : NT0374ErrorDerivatives.coefficientJet c lam N 0 t ≤
      (3 / 2 : ℝ) * NT0374ErrorDerivatives.realFalling
        (NT0374ErrorDerivatives.slope c lam t) N := by
    linarith [hsigned.2]
  rw [iteratedDeriv_phase_exp_eq_jet c lam N ht]
  have hfac : 0 ≤ Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) := by positivity
  constructor
  · convert mul_le_mul_of_nonneg_left hlower hfac using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hupper hfac using 1 <;> ring


end NT0374PhaseHighOrder

namespace NT0374PhaseHighOrder

/-- Multiplying the phase by a real frequency scales the high derivative by
its absolute value. This handles negative integer frequencies in the sum. -/
theorem abs_iteratedDeriv_scaled_phase_exp_bounds_order
    {c lam t m : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hN : 4 * (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t)
    (hquad : 8 * (NT0374ErrorDerivatives.slope c lam t) ^ 2 ≤ t) :
    |m| * ((1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N) ≤
      |iteratedDeriv N (fun x ↦ m * NT0374Phase.phase c lam x) (Real.exp t)| ∧
      |iteratedDeriv N (fun x ↦ m * NT0374Phase.phase c lam x) (Real.exp t)| ≤
        |m| * ((3 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N) := by
  obtain ⟨hlower, hupper⟩ := iteratedDeriv_phase_exp_bounds_order
    hc hlam hlam' ht hN hquad
  have hNle : (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t := by linarith
  have hprincipal : 0 ≤ (1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
      Real.exp (-(N : ℝ) * t) *
      NT0374ErrorDerivatives.realFalling
        (NT0374ErrorDerivatives.slope c lam t) N := by
    have := (NT0374ErrorDerivatives.realFalling_pos_of_lt hNle).le
    positivity
  have hderiv : 0 ≤ iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) :=
    hprincipal.trans hlower
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hderiv]
  exact ⟨mul_le_mul_of_nonneg_left hlower (abs_nonneg m),
    mul_le_mul_of_nonneg_left hupper (abs_nonneg m)⟩


end NT0374PhaseHighOrder

namespace NT0374PhaseHighOrder

/-- The analytic phase used above is definitionally the real phase occurring
inside the additive character in Pan--Pan's exercise, including the natural to
real coercion of the summation variable. -/
theorem scaled_phase_nat_eq_exercise (c lam : ℝ) (m : ℤ) (r : ℕ) :
    (m : ℝ) * NT0374Phase.phase c lam (r : ℝ) =
      (m : ℝ) * Real.exp (c * (Real.log r) ^ lam) := by
  rfl

/-- The preceding frequency-scaled derivative theorem specialized to the
integer frequency and literal phase from the benchmark statement. -/
theorem abs_iteratedDeriv_exercise_phase_exp_bounds_order
    {c lam t : ℝ} {m : ℤ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hN : 4 * (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t)
    (hquad : 8 * (NT0374ErrorDerivatives.slope c lam t) ^ 2 ≤ t) :
    |(m : ℝ)| * ((1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N) ≤
      |iteratedDeriv N
        (fun x ↦ (m : ℝ) * Real.exp (c * (Real.log x) ^ lam)) (Real.exp t)| ∧
      |iteratedDeriv N
        (fun x ↦ (m : ℝ) * Real.exp (c * (Real.log x) ^ lam)) (Real.exp t)| ≤
        |(m : ℝ)| * ((3 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N) := by
  exact abs_iteratedDeriv_scaled_phase_exp_bounds_order
    hc hlam hlam' ht hN hquad


end NT0374PhaseHighOrder

namespace NT0374ErrorDerivatives

/-- A crude Bell bound which remains valid when the derivative order is above
its logarithmic slope.  The auxiliary radius `A` is deliberately allowed to
be much larger than the slope; this avoids every sign restriction on
`slope - r`. -/
theorem abs_coefficientJet_zero_le_above_slope
    {c lam t A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t) (hN : 0 < N)
    (hAslope : slope c lam t + 2 * (N : ℝ) ≤ A)
    (hAquad : 16 * (N : ℝ) ^ 2 ≤ A)
    (htorder : 32 * (N : ℝ) ≤ t) :
    |coefficientJet c lam N 0 t| ≤ (3 / 2 : ℝ) * A ^ N := by
  have hslope0 : 0 ≤ slope c lam t := by
    unfold slope
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * (N : ℝ) ^ 2) hAquad
  have hNA : (N : ℝ) ≤ A := by nlinarith [hAquad]
  have ht1 : 1 ≤ t := by nlinarith [htorder]
  have hmajor : |coefficientJet c lam N 0 t| ≤
      coefficientJetMajorant A (factorialSlopeMajorant A t) N 0 := by
    exact abs_coefficientJet_le_majorant hNA
      (factorialSlopeMajorant_nonneg hA0.le ht) (by
        intro r hr j
        by_cases hj : j = 0
        · subst j
          simp only [iteratedDeriv_zero, if_pos]
          have hrN : (r : ℝ) < N := by exact_mod_cast hr
          have habs : |slope c lam t - (r : ℝ)| ≤ slope c lam t + r := by
            rw [abs_le]
            constructor <;> linarith
          exact habs.trans (by nlinarith [hAslope])
        · rw [if_neg hj]
          have hfun : (fun u => slope c lam u - (r : ℝ)) =
              fun u => (-(r : ℝ)) + slope c lam u := by
            funext u
            ring
          rw [hfun, iteratedDeriv_const_add (Nat.pos_of_ne_zero hj) (-(r : ℝ))]
          have hs := abs_iteratedDeriv_slope_le_exercise hc hlam hlam' ht j
          apply hs.trans
          unfold factorialSlopeMajorant
          have hpow : 0 < t ^ j := pow_pos ht j
          apply div_le_div_of_nonneg_right _ hpow.le
          exact mul_le_mul_of_nonneg_left (show slope c lam t ≤ A by linarith)
            (by positivity)) N le_rfl 0
  have hfour : 4 * (N : ℝ) ≤ A := by nlinarith [hAquad]
  have hKt : (1 : ℝ) ≤ 1 * t := by simpa using ht1
  have hshift : 16 * (N : ℝ) ^ 2 * (1 : ℝ) ≤ A := by simpa using hAquad
  have hgeom : (2 : ℝ) ≤ 1 * t := by
    simpa using (show (2 : ℝ) ≤ t by nlinarith [htorder])
  have hderiv : 32 * (N : ℝ) ≤ (1 : ℝ) * t := by
    simpa using htorder
  have htriangle := @coefficientJetMajorant_moving_triangle A t 1 N
    hN ht (by norm_num) hfour hKt hshift hgeom hderiv N 0 (by omega)
  norm_num at htriangle
  have hfall : realFalling A N ≤ A ^ N := by
    rw [realFalling]
    rw [show A ^ N = ∏ _j ∈ Finset.range N, A by simp]
    apply Finset.prod_le_prod
    · intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hir : (i : ℝ) < N := by exact_mod_cast hiN
      nlinarith [hNA]
    · intro i hi
      have hi0 : (0 : ℝ) ≤ i := by positivity
      linarith
  calc
    |coefficientJet c lam N 0 t|
        ≤ coefficientJetMajorant A (factorialSlopeMajorant A t) N 0 := hmajor
    _ ≤ realFalling A N * (1 + (N : ℝ) / (2 * N)) := htriangle
    _ = (3 / 2 : ℝ) * realFalling A N := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
      field_simp
      ring
    _ ≤ (3 / 2 : ℝ) * A ^ N := by gcongr


end NT0374ErrorDerivatives

namespace NT0374PhaseHighOrder

/-- Upper derivative bound with no order-versus-slope restriction.  In
particular `N` may be chosen above the slope to make a Taylor remainder small. -/
theorem abs_iteratedDeriv_phase_exp_le_above_slope
    {c lam t A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t) (hN : 0 < N)
    (hAslope : NT0374ErrorDerivatives.slope c lam t + 2 * (N : ℝ) ≤ A)
    (hAquad : 16 * (N : ℝ) ^ 2 ≤ A)
    (htorder : 32 * (N : ℝ) ≤ t) :
    |iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t)| ≤
      (3 / 2 : ℝ) * Real.exp (c * t ^ lam) *
        Real.exp (-(N : ℝ) * t) * A ^ N := by
  rw [iteratedDeriv_phase_exp_eq_jet c lam N ht, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h := NT0374ErrorDerivatives.abs_coefficientJet_zero_le_above_slope
    hc hlam hlam' ht hN hAslope hAquad htorder
  calc
    Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          |NT0374ErrorDerivatives.coefficientJet c lam N 0 t|
      ≤ Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          ((3 / 2 : ℝ) * A ^ N) := by gcongr
    _ = (3 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) * A ^ N := by ring


end NT0374PhaseHighOrder

/- SOURCE: nt0374-phase/GenericLocalization.lean -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the Salt LICENSE.
Authors: Jason Hickey, Claude

This file adapts the Taylor-localization and character-sum reduction from
Salt/Vk/Taylor.lean and Salt/Vk/Shift.lean (Salt commit
64d4770765f318fca91bdf686c0fa6e05535bc68) to an arbitrary smooth real phase.
-/

/-!
# Generic Taylor localization for finite exponential sums

This is the phase-independent front end of the Salt `Vk` bridge.  A phase on
`[a,b]` is replaced by its degree `k` Taylor polynomial at `a`; a uniform bound
on the next derivative gives the complete additive error in the exponential
sum.  The result is stated for an arbitrary finite collection of sample points,
which lets the NT0374 proof use a short integer block without rebuilding the
analytic argument.
-/

namespace NT0374.GenericLocalization

open Finset Real Set MeasureTheory
open scoped BigOperators

/-- The normalized additive character `e(x) = exp(2 pi i x)`. -/
noncomputable def eR (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

@[simp] lemma norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  have h : eR x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [eR]
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The normalized character is `2 pi` Lipschitz. -/
lemma eR_lipschitz (x y : ℝ) : ‖eR x - eR y‖ ≤ 2 * Real.pi * |x - y| := by
  have hcont : Continuous eR := by
    unfold eR
    fun_prop
  have hint : IntervalIntegrable
      (fun t => eR t * (2 * (Real.pi : ℂ) * Complex.I)) volume y x :=
    (hcont.mul continuous_const).intervalIntegrable y x
  have hderiv (t : ℝ) :
      HasDerivAt eR (eR t * (2 * (Real.pi : ℂ) * Complex.I)) t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hf : HasDerivAt (fun s : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I) t := by
      simpa using h0.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact hf.cexp
  have hFTC : ∫ t in y..x, eR t * (2 * (Real.pi : ℂ) * Complex.I) = eR x - eR y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi) ?_).trans_eq rfl
  intro t _
  rw [norm_mul, norm_eR, one_mul]
  have hcast : (2 : ℂ) * (Real.pi : ℂ) * Complex.I =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Replacing finitely many phases by uniformly close phases costs at most
`2 pi` times the number of terms times the phase error. -/
lemma character_sum_replace {ι : Type*} (A : Finset ι) (f g : ι → ℝ) (R : ℝ)
    (hR : ∀ n ∈ A, |f n - g n| ≤ R) :
    ‖∑ n ∈ A, eR (f n) - ∑ n ∈ A, eR (g n)‖ ≤
      2 * Real.pi * ((A.card : ℝ) * R) := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ A, (eR (f n) - eR (g n))‖
        ≤ ∑ n ∈ A, ‖eR (f n) - eR (g n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ A, 2 * Real.pi * |f n - g n| :=
      Finset.sum_le_sum (fun n hn => eR_lipschitz (f n) (g n))
    _ ≤ ∑ _n ∈ A, 2 * Real.pi * R := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hR n hn) (by positivity)
    _ = 2 * Real.pi * ((A.card : ℝ) * R) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The degree `k` Taylor polynomial of `f` at `a`, with derivatives taken on
the localization interval `[a,b]`. -/
noncomputable def localTaylor (f : ℝ → ℝ) (k : ℕ) (a b x : ℝ) : ℝ :=
  taylorWithinEval f k (Set.Icc a b) a x

/-- Explicit coefficient form of `localTaylor`. -/
lemma localTaylor_eq_sum (f : ℝ → ℝ) (k : ℕ) (a b x : ℝ) :
    localTaylor f k a b x =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℝ)⁻¹ * (x - a) ^ j) * iteratedDerivWithin j f (Set.Icc a b) a := by
  rw [localTaylor, taylor_within_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [smul_eq_mul]

/-- A pointwise Taylor remainder bound in a form tailored to short blocks. -/
lemma localTaylor_error {f : ℝ → ℝ} {a b C x : ℝ} {k : ℕ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ (k + 1) f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b)
    (hC : ∀ y ∈ Set.Icc a b,
      ‖iteratedDerivWithin (k + 1) f (Set.Icc a b) y‖ ≤ C) :
    |f x - localTaylor f k a b x| ≤ C * (x - a) ^ (k + 1) / (k.factorial : ℝ) := by
  simpa [localTaylor, Real.norm_eq_abs] using
    (taylor_mean_remainder_bound hab hf hx hC)

/-- Uniform short-block form: if all sample points lie in `[a,a+H]`, the
Taylor replacement costs at most
`2 pi * #A * C * H^(k+1) / k!`. -/
theorem generic_phase_block_localization {ι : Type*} (A : Finset ι)
    (sample : ι → ℝ) (f : ℝ → ℝ) (k : ℕ) (a H C : ℝ)
    (hH : 0 ≤ H)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Icc a (a + H)))
    (hsample : ∀ n ∈ A, sample n ∈ Set.Icc a (a + H))
    (hC : ∀ y ∈ Set.Icc a (a + H),
      ‖iteratedDerivWithin (k + 1) f (Set.Icc a (a + H)) y‖ ≤ C) :
    ‖∑ n ∈ A, eR (f (sample n)) -
        ∑ n ∈ A, eR (localTaylor f k a (a + H) (sample n))‖ ≤
      2 * Real.pi * ((A.card : ℝ) * (C * H ^ (k + 1) / (k.factorial : ℝ))) := by
  apply character_sum_replace A
  intro n hn
  have hx := hsample n hn
  have hrem := localTaylor_error (f := f) (k := k) (a := a) (b := a + H)
    (by linarith) hf hx hC
  refine hrem.trans ?_
  have hxa : 0 ≤ sample n - a := sub_nonneg.mpr hx.1
  have hxH : sample n - a ≤ H := by linarith [hx.2]
  have hpow : (sample n - a) ^ (k + 1) ≤ H ^ (k + 1) :=
    pow_le_pow_left₀ hxa hxH (k + 1)
  have hC0 : 0 ≤ C := by
    have := hC a ⟨le_rfl, by linarith⟩
    exact (norm_nonneg _).trans this
  have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0) hfac

/-!
The next corollary exposes the coefficient box used by VMVT.  Each coefficient
is the normalized derivative `f^(j)(a)/j!`, while the preceding theorem carries
the entire analytic remainder separately.
-/

/-- Coefficients of the localized phase polynomial. -/
noncomputable def localCoeff (f : ℝ → ℝ) (a b : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f (Set.Icc a b) a

lemma localTaylor_eq_coeff_sum (f : ℝ → ℝ) (k : ℕ) (a b x : ℝ) :
    localTaylor f k a b x =
      ∑ j ∈ Finset.range (k + 1), localCoeff f a b j * (x - a) ^ j := by
  rw [localTaylor_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [localCoeff]
  ring

/-- Coefficients after translating a polynomial by `y`; these are the points
whose separation is used to place disjoint boxes before the VMVT integral. -/
noncomputable def coeffOrbit (k : ℕ) (c : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc i k, (Nat.choose j i : ℝ) * c j * y ^ (j - i)

/-- Binomial regrouping for the translated localized polynomial. -/
lemma polynomial_shift_orbit (k : ℕ) (c : ℕ → ℝ) (m y : ℝ) :
    ∑ j ∈ Finset.range (k + 1), c j * (m + y) ^ j =
      ∑ i ∈ Finset.range (k + 1), coeffOrbit k c y i * m ^ i := by
  have step1 : ∑ j ∈ Finset.range (k + 1), c j * (m + y) ^ j =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
        ((Nat.choose j i : ℝ) * c j * y ^ (j - i)) * m ^ i := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hswap : ∀ j i : ℕ,
      (j ∈ Finset.range (k + 1) ∧ i ∈ Finset.range (j + 1)) ↔
        (j ∈ Finset.Icc i k ∧ i ∈ Finset.range (k + 1)) := by
    intro j i
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [step1, Finset.sum_comm' hswap]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeffOrbit, Finset.sum_mul]

/-- Taylor localization already produces the coefficient orbit expected by the
Salt VMVT box argument after translating the short-block variable. -/
lemma localTaylor_shift_orbit (f : ℝ → ℝ) (k : ℕ) (a b m y : ℝ) :
    localTaylor f k a b (a + (m + y)) =
      ∑ i ∈ Finset.range (k + 1),
        coeffOrbit k (localCoeff f a b) y i * m ^ i := by
  rw [localTaylor_eq_coeff_sum]
  convert polynomial_shift_orbit k (localCoeff f a b) m y using 1
  ring


end NT0374.GenericLocalization
end

/- Source: .workspace/tmp/NT0374R1BelowSlopeWork.lean -/
section

/-!
NT0374: below-slope derivative extension for the Korobov double-sum route.
The triangle argument is adapted from NT0374FullLambdaMajorant.lean,
whose definitions and original quarter-slope proof are inlined in the base.
This is proof progress, not the benchmark cancellation theorem.
-/
namespace NT0374ErrorDerivatives
open scoped BigOperators

theorem coefficientJetMajorant_slack_triangle
    {a t K B : ℝ} {L : ℕ} (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (hB : 0 < B) (ha : (L : ℝ) + B ≤ a)
    (hshift : 8 * (L : ℝ) ^ 2 * K ≤ B)
    (hgeom : 2 ≤ K * t)
    (hderiv : 16 * a * (L : ℝ) ≤ K * t * B) :
    ∀ r j : ℕ, r + j ≤ L →
      coefficientJetMajorant a (factorialSlopeMajorant a t) r j ≤
        realFalling a r * (1 + (r : ℝ) / (2 * L)) *
          j.factorial * K ^ j := by
  intro r
  induction r with
  | zero =>
      intro j hrj
      cases j with
      | zero => simp [coefficientJetMajorant, realFalling]
      | succ j =>
          simp only [coefficientJetMajorant, realFalling, Finset.prod_range_zero,
            one_mul, Nat.cast_nonneg]
          exact mul_nonneg (by positivity) (pow_nonneg hK.le _)
  | succ r ih =>
      intro j hrj
      have hrL : r < L := by omega
      have hjL : j + 1 ≤ L := by omega
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      have hrLr : (r : ℝ) < L := by exact_mod_cast hrL
      have hapos : 0 < a := by linarith
      have hfactor : 0 < a - (r : ℝ) := by
        have : (r : ℝ) < a := lt_of_lt_of_le hrLr (by linarith)
        linarith
      have hfall : 0 < realFalling a r :=
        realFalling_pos_of_lt (by linarith)
      have hbase : 0 ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
          j.factorial * K ^ j := by positivity
      rw [coefficientJetMajorant_succ]
      have hsplit :
          ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (if i = 0 then a - (r : ℝ)
                else factorialSlopeMajorant a t i) *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) =
            (a - (r : ℝ)) *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r j +
              ∑ i ∈ Finset.Icc 1 j,
                (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                  coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) := by
        rw [← Finset.sum_erase_add (Finset.range (j + 1))
          (fun i => (j.choose i : ℝ) *
            (if i = 0 then a - (r : ℝ) else factorialSlopeMajorant a t i) *
              coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i))
          (show 0 ∈ Finset.range (j + 1) by simp)]
        rw [add_comm]
        simp only [Nat.choose_zero_right, Nat.cast_one, if_pos, Nat.sub_zero, one_mul]
        congr 1
        apply Finset.sum_congr
        · ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
          omega
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hine : i ≠ 0 := by omega
          simp [hine]
      rw [hsplit]
      have hjet : coefficientJetMajorant a (factorialSlopeMajorant a t) r (j + 1) ≤
          realFalling a r * (1 + (r : ℝ) / (2 * L)) *
            (j + 1).factorial * K ^ (j + 1) := ih (j + 1) (by omega)
      have hzero : coefficientJetMajorant a (factorialSlopeMajorant a t) r j ≤
          realFalling a r * (1 + (r : ℝ) / (2 * L)) *
            j.factorial * K ^ j := ih j (by omega)
      have hsum :
          ∑ i ∈ Finset.Icc 1 j,
              (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i) ≤
            realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j * (2 * a / (K * t)) := by
        calc
          _ ≤ ∑ i ∈ Finset.Icc 1 j,
              (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                  (j - i).factorial * K ^ (j - i)) := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : i ≤ j := (Finset.mem_Icc.mp hi).2
                have hcoeff : 0 ≤ (j.choose i : ℝ) * factorialSlopeMajorant a t i := by
                  apply mul_nonneg (by positivity)
                  exact factorialSlopeMajorant_nonneg hapos.le ht i
                gcongr
                exact ih (j - i) (by omega)
          _ = realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              ∑ i ∈ Finset.Icc 1 j,
                ((j.choose i : ℝ) * factorialSlopeMajorant a t i *
                  (j - i).factorial * K ^ (j - i)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              ((j.factorial * K ^ j) *
                ∑ i ∈ Finset.Icc 1 j, a / (K * t) ^ i) := by
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [factorialSlopeMajorant_weighted_term hK ht (Finset.mem_Icc.mp hi).2]
          _ ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              (j.factorial * K ^ j * (2 * a / (K * t))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact sum_Icc_div_pow_le_two_div hapos.le (mul_pos hK ht) hgeom j
        exact le_of_eq (by ring)
      have hstep_small :
          ((j + 1 : ℕ) : ℝ) * K / (a - r) +
              (2 * a / (K * t)) / (a - r) ≤ 1 / (4 * L) := by
        have hden : B ≤ a - (r : ℝ) := by linarith
        have hshift' : ((j + 1 : ℕ) : ℝ) * K / (a - r) ≤ 1 / (8 * L) := by
          apply (div_le_div_iff₀ hfactor (by positivity : (0 : ℝ) < 8 * L)).2
          have hjcast : (((j + 1 : ℕ) : ℝ)) ≤ L := by exact_mod_cast hjL
          have := mul_le_mul_of_nonneg_right hjcast hK.le
          nlinarith [hshift]
        have hderiv' : (2 * a / (K * t)) / (a - r) ≤ 1 / (8 * L) := by
          have hKtpos : 0 < K * t := mul_pos hK ht
          rw [div_div]
          apply (div_le_div_iff₀ (mul_pos hKtpos hfactor)
            (by positivity : (0 : ℝ) < 8 * L)).2
          have := mul_le_mul_of_nonneg_left hden hKtpos.le
          nlinarith [hderiv]
        calc
          _ ≤ 1 / (8 * (L : ℝ)) + 1 / (8 * L) := add_le_add hshift' hderiv'
          _ = 1 / (4 * L) := by ring

      rw [realFalling_succ]
      have hmain :
          coefficientJetMajorant a (factorialSlopeMajorant a t) r (j + 1) +
              ((a - r) * coefficientJetMajorant a (factorialSlopeMajorant a t) r j +
                ∑ i ∈ Finset.Icc 1 j,
                  (j.choose i : ℝ) * factorialSlopeMajorant a t i *
                    coefficientJetMajorant a (factorialSlopeMajorant a t) r (j - i)) ≤
            (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j) * (1 + 1 / (4 * L)) := by
        calc
          _ ≤ realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                (j + 1).factorial * K ^ (j + 1) +
              ((a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) +
                realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                  j.factorial * K ^ j * (2 * a / (K * t))) := by
                  gcongr
          _ = (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) *
              (1 + (((j + 1 : ℕ) : ℝ) * K / (a - r) +
                (2 * a / (K * t)) / (a - r))) := by
                  rw [Nat.factorial_succ, pow_succ]
                  push_cast
                  field_simp
                  ring
          _ ≤ (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
                j.factorial * K ^ j) * (1 + 1 / (4 * L)) := by
                  gcongr
      calc
        _ ≤ (a - r) * (realFalling a r * (1 + (r : ℝ) / (2 * L)) *
              j.factorial * K ^ j) * (1 + 1 / (4 * L)) := hmain
        _ ≤ realFalling a r * (a - r) *
              (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) * j.factorial * K ^ j := by
            have hrbound : (r : ℝ) ≤ L := le_of_lt hrLr
            have hscalar : (1 + (r : ℝ) / (2 * L)) * (1 + 1 / (4 * L)) ≤
                1 + ((r + 1 : ℕ) : ℝ) / (2 * L) := by
              push_cast
              field_simp
              nlinarith
            have hpref : 0 ≤ realFalling a r * (a - r) *
                (j.factorial : ℝ) * K ^ j := by positivity
            calc
              _ = (realFalling a r * (a - r) *
                    (j.factorial : ℝ) * K ^ j) *
                    ((1 + (r : ℝ) / (2 * L)) * (1 + 1 / (4 * L))) := by ring
              _ ≤ (realFalling a r * (a - r) *
                    (j.factorial : ℝ) * K ^ j) *
                    (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) :=
                mul_le_mul_of_nonneg_left hscalar hpref
              _ = _ := by ring
        _ = realFalling a r * (a - r) *
              (1 + ((r + 1 : ℕ) : ℝ) / (2 * L)) * j.factorial * K ^ j := rfl



/-- Any fixed positive relative distance below the slope is allowed.  The
threshold has quadratic slope growth, uniformly in the derivative order. -/
theorem slope_coefficientJet_signed_half_slack
    {c lam t δ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) + δ * slope c lam t ≤ slope c lam t)
    (hquad : 256 * (slope c lam t) ^ 2 ≤ δ ^ 2 * t) :
    |coefficientJet c lam N 0 t - realFalling (slope c lam t) N| ≤
      (1 / 2 : ℝ) * realFalling (slope c lam t) N := by
  by_cases hN0 : N = 0
  · subst N
    simp [coefficientJet, realFalling]
  let a := slope c lam t
  have ha : 0 < a := by dsimp [a, NT0374ErrorDerivatives.slope]; positivity
  have hNle : (N : ℝ) ≤ a := by
    have : 0 < δ * a := mul_pos hδ ha
    change (N : ℝ) + δ * a ≤ a at hN
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
    linarith
  have hK : 0 < δ / (16 * a) := by positivity
  have hB : 0 < δ * a := mul_pos hδ ha
  have hKt : 2 ≤ δ / (16 * a) * t := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show (0 : ℝ) < 16 * a by positivity)).2
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have hsmall := mul_le_mul_of_nonneg_right hδsq ht.le
    change 256 * a ^ 2 ≤ δ ^ 2 * t at hquad
    nlinarith [sq_nonneg (a - 1)]
  have hbell : zeroBellMajorant a t N ≤ (3 / 2 : ℝ) * realFalling a N := by
    have htri := coefficientJetMajorant_slack_triangle
      (Nat.pos_of_ne_zero hN0) ht hK hB hN
      (K := δ / (16 * a)) (B := δ * a) ?_ hKt ?_ N 0 (by simp)
    · simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] at htri
      have hNcast : (N : ℝ) / (2 * N) = 1 / 2 := by field_simp
      change zeroBellMajorant a t N ≤ realFalling a N * (1 + (N : ℝ) / (2 * N)) at htri
      rw [hNcast] at htri
      linarith
    · rw [← mul_div_assoc]
      apply (div_le_iff₀ (show (0 : ℝ) < 16 * a by positivity)).2
      have hsq : (N : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]
    · have heq : δ / (16 * a) * t * (δ * a) = δ ^ 2 * t / 16 := by
        field_simp
        <;> ring
      rw [heq]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
      have hprod : a * (N : ℝ) ≤ a ^ 2 := by nlinarith
      dsimp [a] at hprod ⊢
      nlinarith [hquad]
  have hsigned := abs_coefficientJet_zero_sub_realFalling_le_zeroBell_excess
    hc hlam hlam' ht hNle
  change |coefficientJet c lam N 0 t - realFalling a N| ≤ _ at hsigned
  exact hsigned.trans (by linarith [hbell])


/-- The quadratic condition for an arbitrary fixed relative slope margin. -/
theorem eventually_slack_quadratic {c lam δ : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in Filter.atTop, 256 * (slope c lam t) ^ 2 ≤ δ ^ 2 * t := by
  have hlim := tendsto_rpow_atTop (by linarith : 0 < 3 - 2 * lam)
  have hev : ∀ᶠ t : ℝ in Filter.atTop,
      256 * (c * lam) ^ 2 / δ ^ 2 ≤ t ^ (3 - 2 * lam) :=
    hlim.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with t hlarge ht
  have hlarge' : 256 * (c * lam) ^ 2 ≤ δ ^ 2 * t ^ (3 - 2 * lam) := by
    have := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hlarge
    nlinarith
  have hpow : (t ^ (lam - 1)) ^ (2 : ℕ) * t ^ (3 - 2 * lam) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    convert Real.rpow_one t using 1 <;> ring
  unfold slope
  calc
    256 * (c * lam * t ^ (lam - 1)) ^ 2 =
        (256 * (c * lam) ^ 2) * (t ^ (lam - 1)) ^ (2 : ℕ) := by ring
    _ ≤ (δ ^ 2 * t ^ (3 - 2 * lam)) * (t ^ (lam - 1)) ^ (2 : ℕ) := by gcongr
    _ = δ ^ 2 * t := by rw [mul_assoc, mul_comm (t ^ (3 - 2 * lam)), hpow]

/-- Simultaneous signed control of every derivative a fixed proportion below
slope. This includes degrees above `c*t^(lam-1)` when the proportion exceeds
`1/lam`, as needed for small nonzero Taylor coefficients. -/
theorem eventually_all_orders_signed_half {c lam θ : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ N : ℕ,
      (N : ℝ) ≤ θ * slope c lam t →
      |coefficientJet c lam N 0 t - realFalling (slope c lam t) N| ≤
        (1 / 2 : ℝ) * realFalling (slope c lam t) N := by
  filter_upwards [eventually_slack_quadratic hc hlam hlam'
    (by linarith : 0 < 1 - θ), Filter.eventually_gt_atTop (0 : ℝ)] with t hquad ht
  intro N hN
  apply slope_coefficientJet_signed_half_slack hc hlam hlam' ht
    (by linarith : 0 < 1 - θ) (by linarith : 1 - θ ≤ 1) _ hquad
  nlinarith

lemma pow_slack_le_realFalling {a δ : ℝ} {N : ℕ}
    (ha : 0 < a) (hδ : 0 < δ) (hN : (N : ℝ) + δ * a ≤ a) :
    (δ * a) ^ N ≤ realFalling a N := by
  rw [realFalling]
  have hpow : (δ * a) ^ N = ∏ _i ∈ Finset.range N, δ * a := by simp
  rw [hpow]
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    have hiN : (i : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hi
    linarith

lemma realFalling_le_pow {a : ℝ} {N : ℕ} (ha : (N : ℝ) ≤ a) :
    realFalling a N ≤ a ^ N := by
  rw [realFalling]
  have hpow : a ^ N = ∏ _i ∈ Finset.range N, a := by simp
  rw [hpow]
  apply Finset.prod_le_prod
  · intro i hi
    have hiN : (i : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hi
    linarith
  · intro i hi
    have : (0 : ℝ) ≤ i := by positivity
    linarith

end NT0374ErrorDerivatives

namespace NT0374PhaseHighOrder

theorem iteratedDeriv_phase_exp_bounds_slack
    {c lam t δ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 1 < lam)
    (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) + δ * NT0374ErrorDerivatives.slope c lam t ≤
      NT0374ErrorDerivatives.slope c lam t)
    (hquad : 256 * (NT0374ErrorDerivatives.slope c lam t) ^ 2 ≤ δ ^ 2 * t) :
    (1 / 2 : ℝ) * Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N ≤
      iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) ∧
      iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) ≤
        (3 / 2 : ℝ) * Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
          NT0374ErrorDerivatives.realFalling
            (NT0374ErrorDerivatives.slope c lam t) N := by
  have hsigned := NT0374ErrorDerivatives.slope_coefficientJet_signed_half_slack
    hc hlam hlam' ht hδ hδ1 hN hquad
  have hslope : 0 < NT0374ErrorDerivatives.slope c lam t := by
    unfold NT0374ErrorDerivatives.slope
    positivity
  have hNle : (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t := by
    nlinarith [mul_pos hδ hslope]
  have hfall : 0 ≤ NT0374ErrorDerivatives.realFalling
      (NT0374ErrorDerivatives.slope c lam t) N :=
    (NT0374ErrorDerivatives.realFalling_pos_of_lt hNle).le
  rw [abs_le] at hsigned
  have hlower : (1 / 2 : ℝ) * NT0374ErrorDerivatives.realFalling
        (NT0374ErrorDerivatives.slope c lam t) N ≤
      NT0374ErrorDerivatives.coefficientJet c lam N 0 t := by
    linarith [hsigned.1]
  have hupper : NT0374ErrorDerivatives.coefficientJet c lam N 0 t ≤
      (3 / 2 : ℝ) * NT0374ErrorDerivatives.realFalling
        (NT0374ErrorDerivatives.slope c lam t) N := by
    linarith [hsigned.2]
  rw [iteratedDeriv_phase_exp_eq_jet c lam N ht]
  have hfac : 0 ≤ Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) := by positivity
  constructor
  · convert mul_le_mul_of_nonneg_left hlower hfac using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hupper hfac using 1 <;> ring

end NT0374PhaseHighOrder

namespace NT0374R1ActualCoefficients
open NT0374ErrorDerivatives NT0374PhaseHighOrder

noncomputable def taylorCoeff (c lam m t : ℝ) (N : ℕ) : ℝ :=
  m * iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) / N.factorial

/-- The actual Taylor coefficients satisfy elementary exponential bounds,
uniformly for all orders a fixed relative distance below the slope. -/
theorem taylorCoeff_bounds_slack {c lam m t δ : ℝ} {N : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) + δ * slope c lam t ≤ slope c lam t)
    (hquad : 256 * (slope c lam t) ^ 2 ≤ δ ^ 2 * t) :
    (1 / 2 : ℝ) * |m| * Real.exp (c * t ^ lam - (N : ℝ) * t) * δ ^ N ≤
        |taylorCoeff c lam m t N| ∧
      |taylorCoeff c lam m t N| ≤
        (3 / 2 : ℝ) * |m| * Real.exp (c * t ^ lam - (N : ℝ) * t) *
          (slope c lam t) ^ N := by
  let a := slope c lam t
  have ha : 0 < a := by dsimp [a, NT0374ErrorDerivatives.slope]; positivity
  have hNle : (N : ℝ) ≤ a := by
    change (N : ℝ) + δ * a ≤ a at hN
    nlinarith [mul_pos hδ ha]
  obtain ⟨hlo, hhi⟩ := iteratedDeriv_phase_exp_bounds_slack
    hc hlam hlam' ht hδ hδ1 hN hquad
  have hfall : 0 ≤ realFalling a N := (realFalling_pos_of_lt hNle).le
  have hd : 0 ≤ iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) := by
    change (1 / 2 : ℝ) * Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) *
      realFalling a N ≤ _ at hlo
    exact (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
      Real.exp (-(N : ℝ) * t) * realFalling a N).trans hlo
  have hfpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hf1 : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hfac : (N.factorial : ℝ) ≤ a ^ N := by
    calc
      (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ a ^ N := pow_le_pow_left₀ (by positivity) hNle N
  have hpowlo := pow_slack_le_realFalling ha hδ hN
  have hpowhi := realFalling_le_pow hNle
  have hexp : Real.exp (c * t ^ lam - (N : ℝ) * t) =
      Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t) := by
    rw [sub_eq_add_neg, Real.exp_add]
    congr 2
    ring
  rw [taylorCoeff, abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hfpos, hexp]
  constructor
  · apply (le_div_iff₀ hfpos).2
    calc
      ((1 / 2 : ℝ) * |m| * (Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t)) * δ ^ N) * N.factorial ≤
          ((1 / 2 : ℝ) * |m| * (Real.exp (c * t ^ lam) *
            Real.exp (-(N : ℝ) * t))) * (δ * a) ^ N := by
        rw [mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left hfac
          (show 0 ≤ ((1 / 2 : ℝ) * |m| * (Real.exp (c * t ^ lam) *
            Real.exp (-(N : ℝ) * t))) * δ ^ N by positivity)]
      _ ≤ |m| * ((1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) * realFalling a N) := by
        convert mul_le_mul_of_nonneg_left hpowlo
          (show 0 ≤ (1 / 2 : ℝ) * |m| *
            (Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t)) by positivity) using 1 <;> ring
      _ ≤ |m| * iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) :=
        mul_le_mul_of_nonneg_left hlo (abs_nonneg m)
  · calc
      |m| * iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) /
          N.factorial ≤ |m| * iteratedDeriv N (NT0374Phase.phase c lam) (Real.exp t) :=
        div_le_self (mul_nonneg (abs_nonneg m) hd) hf1
      _ ≤ |m| * ((3 / 2 : ℝ) * Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t) * realFalling a N) :=
        mul_le_mul_of_nonneg_left hhi (abs_nonneg m)
      _ ≤ (3 / 2 : ℝ) * |m| * (Real.exp (c * t ^ lam) *
          Real.exp (-(N : ℝ) * t)) * a ^ N := by
        convert mul_le_mul_of_nonneg_left hpowhi
          (show 0 ≤ (3 / 2 : ℝ) * |m| *
            (Real.exp (c * t ^ lam) * Real.exp (-(N : ℝ) * t)) by positivity) using 1 <;> ring

end NT0374R1ActualCoefficients
end

/- Source: .workspace/tmp/NT0374R1ReciprocalApprox.lean -/
section

/-! Rational approximation for small actual Taylor coefficients.
The numerator is ±1, so the reduced denominator is automatically comparable
to the reciprocal coefficient. No uncontrolled Diophantine hypothesis occurs.
-/
namespace NT0374R1ReciprocalApprox

lemma positive_reciprocal_approx {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1 / 2) :
    ∃ q : ℕ, 1 ≤ q ∧ 1 / (2 * x) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / x ∧
      |x - 1 / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  let q : ℕ := ⌊1 / x⌋₊
  have hinv : 2 ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith)
  have hq1 : 1 ≤ q := Nat.le_floor (by simpa only [Nat.cast_one] using ((by norm_num : (1 : ℝ) ≤ 2).trans hinv))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqlo : 1 / x < (q : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
  have hqhi : (q : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
  have hhalf : 1 / (2 * x) ≤ (q : ℝ) := by
    have heq : 1 / (2 * x) = (1 / x) / 2 := by ring
    rw [heq]
    linarith
  have hqx : (q : ℝ) * x ≤ 1 := (le_div_iff₀ hx).mp hqhi
  have hxq : x ≤ 1 / (q : ℝ) := (le_div_iff₀ hqpos).2 (by nlinarith)
  have hxq1 : 1 ≤ ((q : ℝ) + 1) * x := by
    have h := (div_lt_iff₀ hx).mp hqlo
    linarith
  refine ⟨q, hq1, hhalf, hqhi, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hxq)]
  apply (le_div_iff₀ (sq_pos_of_pos hqpos)).2
  have hid : -(x - 1 / (q : ℝ)) * (q : ℝ) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ) * x) := by field_simp; ring
  rw [hid]
  have hsmall : 1 - (q : ℝ) * x ≤ x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsmall hqpos.le]

/-- A nonzero coefficient of absolute value at most one half admits a reduced
rational approximant with numerator ±1 and denominator in its reciprocal
window. This suffices for the denominator hypotheses in the Korobov route. -/
theorem signed_reciprocal_approx {x : ℝ} (hx : x ≠ 0) (hxhalf : |x| ≤ 1 / 2) :
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ a.natAbs.Coprime q ∧
      1 / (2 * |x|) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / |x| ∧
      |x - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨q, hq, hlo, hhi, happ⟩ := positive_reciprocal_approx (abs_pos.mpr hx) hxhalf
  by_cases hxp : 0 < x
  · refine ⟨1, q, hq, by simp, ?_, ?_, ?_⟩
    · exact hlo
    · exact hhi
    · simpa [abs_of_pos hxp] using happ
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    refine ⟨-1, q, hq, by simp, hlo, hhi, ?_⟩
    rw [abs_of_neg hxn] at happ
    convert happ using 1
    push_cast
    rw [show x - -1 / (q : ℝ) = -(-x - 1 / (q : ℝ)) by ring, abs_neg]

end NT0374R1ReciprocalApprox
end

/- Source: .workspace/tmp/NT0374R1CoefficientBandWork.lean -/
section

namespace NT0374R1CoefficientBand
open NT0374ErrorDerivatives NT0374R1ActualCoefficients Real Filter

/-- A scalar envelope for a Taylor coefficient in the nonzero small band.
The frequency range here is deliberately wider than the benchmark's. -/
theorem coefficient_envelope {F t b δ a m z : ℝ} {j : ℕ}
    (ht : 1 ≤ t) (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hamax : a ≤ Real.exp (b * t / 32))
    (hδmin : Real.exp (-b * t / 16) ≤ δ)
    (hj : 64 ≤ b * (j : ℝ))
    (hbandlo : (1 + b / 4) * F ≤ (j : ℝ) * t)
    (hbandhi : (j : ℝ) * t ≤ (1 + b / 2) * F)
    (hmlo : 1 ≤ |m|) (hmhi : |m| ≤ Real.exp t)
    (hzlo : (1 / 2 : ℝ) * |m| * Real.exp (F - (j : ℝ) * t) * δ ^ j ≤ z)
    (hzhi : z ≤ (3 / 2 : ℝ) * |m| * Real.exp (F - (j : ℝ) * t) * a ^ j) :
    Real.exp (-3 * b * (j : ℝ) * t / 4) ≤ z ∧
      z ≤ Real.exp (-b * (j : ℝ) * t / 16) := by
  have ht0 : 0 < t := by linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hbjt : 64 ≤ b * (j : ℝ) * t := by nlinarith
  have hFpos : 0 ≤ F := by
    have hprod : 0 ≤ (j : ℝ) * t := mul_nonneg hj0 ht0.le
    have hbpos : 0 < 1 + b / 2 := by linarith
    nlinarith
  have hFlo : (1 - b / 2) * ((j : ℝ) * t) ≤ F := by
    have hpos : 0 ≤ 1 - b / 2 := by linarith
    have h := mul_le_mul_of_nonneg_left hbandhi hpos
    have hprod : (1 - b / 2) * (1 + b / 2) ≤ 1 := by nlinarith [sq_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_right hprod hFpos]
  have hFhi : F ≤ (1 - b / 8) * ((j : ℝ) * t) := by
    have hpos : 0 ≤ 1 - b / 8 := by linarith
    have h := mul_le_mul_of_nonneg_left hbandlo hpos
    have hprod : 1 ≤ (1 - b / 8) * (1 + b / 4) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hprod hFpos]
  have hapow : a ^ j ≤ Real.exp (b * (j : ℝ) * t / 32) := by
    calc
      a ^ j ≤ (Real.exp (b * t / 32)) ^ j := pow_le_pow_left₀ ha hamax j
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hδpow : Real.exp (-b * (j : ℝ) * t / 16) ≤ δ ^ j := by
    calc
      _ = (Real.exp (-b * t / 16)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ δ ^ j := pow_le_pow_left₀ (Real.exp_pos _).le hδmin j
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hehalf : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he1
  constructor
  · calc
      Real.exp (-3 * b * (j : ℝ) * t / 4) ≤
          Real.exp (-1 + (F - (j : ℝ) * t) - b * (j : ℝ) * t / 16) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hFlo]
      _ = Real.exp (-1) * Real.exp (F - (j : ℝ) * t) *
          Real.exp (-b * (j : ℝ) * t / 16) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ (1 / 2 : ℝ) * |m| * Real.exp (F - (j : ℝ) * t) * δ ^ j := by
        apply mul_le_mul _ hδpow (Real.exp_pos _).le (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        nlinarith
      _ ≤ z := hzlo
  · calc
      z ≤ (3 / 2 : ℝ) * |m| * Real.exp (F - (j : ℝ) * t) * a ^ j := hzhi
      _ ≤ Real.exp 1 * Real.exp t * Real.exp (F - (j : ℝ) * t) *
          Real.exp (b * (j : ℝ) * t / 32) := by
        gcongr
        linarith
      _ = Real.exp (1 + t + (F - (j : ℝ) * t) + b * (j : ℝ) * t / 32) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-b * (j : ℝ) * t / 16) := by
        apply Real.exp_le_exp.mpr
        have hcost : t + 1 ≤ b * (j : ℝ) * t / 32 := by nlinarith
        nlinarith [hFhi]

/-- The coefficient envelope gives uniform reduced rational approximants in
an exponential denominator window. -/
theorem envelope_reciprocal_window {z T : ℝ} (hT : 64 ≤ T)
    (hlo : Real.exp (-3 * T / 4) ≤ |z|)
    (hhi : |z| ≤ Real.exp (-T / 16)) :
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ a.natAbs.Coprime q ∧
      Real.exp (T / 32) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (31 * T / 32) ∧
      |z - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hzpos : 0 < |z| := (Real.exp_pos _).trans_le hlo
  have he2 : (2 : ℝ) ≤ Real.exp (T / 32) := by
    have h := Real.add_one_le_exp (T / 32)
    linarith
  have hhalf : |z| ≤ 1 / 2 := by
    have hpow : 2 ≤ Real.exp (T / 16) := by
      exact he2.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      |z| ≤ Real.exp (-T / 16) := hhi
      _ = (Real.exp (T / 16))⁻¹ := by rw [show -T / 16 = -(T / 16) by ring, Real.exp_neg]
      _ ≤ 1 / 2 := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow
  obtain ⟨a, q, hq, hcop, hql, hqu, happ⟩ :=
    NT0374R1ReciprocalApprox.signed_reciprocal_approx (abs_pos.mp hzpos) hhalf
  refine ⟨a, q, hq, hcop, ?_, ?_, happ⟩
  · have hrec : Real.exp (T / 16) / 2 ≤ 1 / (2 * |z|) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hzpos)).2
      have h := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (T / 16)).le
      have hid : Real.exp (T / 16) * Real.exp (-T / 16) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1 <;> ring
      nlinarith [h]
    apply le_trans _ (hrec.trans hql)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      Real.exp (T / 32) * 2 ≤ Real.exp (T / 32) * Real.exp (T / 32) :=
        mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
      _ = Real.exp (T / 16) := by rw [← Real.exp_add]; congr 1; ring
  · calc
      (q : ℝ) ≤ 1 / |z| := hqu
      _ ≤ 1 / Real.exp (-3 * T / 4) := one_div_le_one_div_of_le (Real.exp_pos _) hlo
      _ = Real.exp (3 * T / 4) := by
        rw [one_div, ← Real.exp_neg]
        congr 1
        ring
      _ ≤ Real.exp (31 * T / 32) := Real.exp_le_exp.mpr (by linarith)

end NT0374R1CoefficientBand

namespace NT0374R1CoefficientBand
open NT0374ErrorDerivatives NT0374R1ActualCoefficients Real Filter

/-- A full band of the *actual* phase's Taylor coefficients has reduced
rational approximants in controlled windows.  The band is just above the
phase-height order `c*t^(lam-1)`, while remaining strictly below the NT0374ErrorDerivatives.slope.
It holds simultaneously for all real frequencies between one and `exp t`. -/
theorem eventually_actual_coefficient_band {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let b : ℝ := (lam - 1) / 4
    ∀ᶠ t : ℝ in atTop, ∀ (j : ℕ) (m : ℝ),
      1 ≤ |m| → |m| ≤ Real.exp t →
      (1 + b / 4) * (c * t ^ lam) ≤ (j : ℝ) * t →
      (j : ℝ) * t ≤ (1 + b / 2) * (c * t ^ lam) →
      ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ a.natAbs.Coprime q ∧
        Real.exp (b * (j : ℝ) * t / 32) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.exp (31 * (b * (j : ℝ) * t) / 32) ∧
        |taylorCoeff c lam m t j - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  let b : ℝ := (lam - 1) / 4
  let δ : ℝ := b / lam
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hlam0 : 0 < lam := by linarith
  have hδ : 0 < δ := div_pos hb hlam0
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one hlam0).2
    dsimp [b]
    linarith
  have haev : ∀ᶠ t : ℝ in atTop,
      NT0374ErrorDerivatives.slope c lam t ≤ Real.exp (b * t / 32) := by
    have hlim := tendsto_exp_mul_div_rpow_atTop (lam - 1) (b / 32) (by positivity)
    filter_upwards [hlim.eventually (eventually_ge_atTop (c * lam)),
      eventually_gt_atTop (0 : ℝ)] with t hlarge ht
    have hpow : 0 < t ^ (lam - 1) := Real.rpow_pos_of_pos ht _
    have h := (le_div_iff₀ hpow).mp hlarge
    simpa only [NT0374ErrorDerivatives.slope, show b / 32 * t = b * t / 32 by ring] using h
  have hδev : ∀ᶠ t : ℝ in atTop, Real.exp (-b * t / 16) ≤ δ := by
    filter_upwards [eventually_ge_atTop (-16 * Real.log δ / b)] with t ht
    rw [← Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hb).mp ht
    linarith
  have hjev : ∀ᶠ t : ℝ in atTop, 64 ≤ b * c * t ^ (lam - 1) :=
    ((tendsto_rpow_atTop (by linarith : 0 < lam - 1)).const_mul_atTop
      (mul_pos hb hc)).eventually (eventually_ge_atTop _)
  filter_upwards [haev, hδev, hjev, eventually_slack_quadratic hc hlam hlam' hδ,
    eventually_ge_atTop (1 : ℝ)] with t ha hδt hjmin hquad ht
  intro j m hmlo hmhi hjlo hjhi
  have ht0 : 0 < t := by linarith
  have hpowpos : 0 < t ^ (lam - 1) := Real.rpow_pos_of_pos ht0 _
  have hFt : c * t ^ lam = (c * t ^ (lam - 1)) * t := by
    rw [mul_assoc]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hFpos : 0 < c * t ^ lam := by positivity
  have hjlower : c * t ^ (lam - 1) ≤ (j : ℝ) := by
    have hbase : c * t ^ lam ≤ (j : ℝ) * t := by
      nlinarith [mul_pos hb hFpos]
    rw [hFt] at hbase
    exact (mul_le_mul_iff_left₀ ht0).mp hbase
  have hjupper : (j : ℝ) ≤ (1 + b / 2) * (c * t ^ (lam - 1)) := by
    rw [hFt, ← mul_assoc] at hjhi
    exact (mul_le_mul_iff_left₀ ht0).mp hjhi
  have hN : (j : ℝ) + δ * NT0374ErrorDerivatives.slope c lam t ≤ NT0374ErrorDerivatives.slope c lam t := by
    have heq : δ * NT0374ErrorDerivatives.slope c lam t = b * (c * t ^ (lam - 1)) := by
      dsimp [δ, NT0374ErrorDerivatives.slope]
      field_simp
      <;> ring
    rw [heq]
    unfold NT0374ErrorDerivatives.slope
    have hcoef : 1 + b / 2 + b ≤ lam := by dsimp [b]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoef (mul_pos hc hpowpos).le]
  obtain ⟨hzlo, hzhi⟩ := taylorCoeff_bounds_slack hc hlam hlam' ht0 hδ hδ1 hN hquad
    (m := m)
  have hjbig : 64 ≤ b * (j : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hjlower hb.le]
  have ha0 : 0 ≤ NT0374ErrorDerivatives.slope c lam t := by unfold NT0374ErrorDerivatives.slope; positivity
  obtain ⟨hlo, hhi⟩ := coefficient_envelope ht hb hb1 ha0 hδ.le ha hδt hjbig
    hjlo hjhi hmlo hmhi hzlo hzhi
  have hT : 64 ≤ b * (j : ℝ) * t := by nlinarith
  apply envelope_reciprocal_window hT
  · convert hlo using 1
    congr 1
    ring
  · convert hhi using 1
    congr 1
    ring

end NT0374R1CoefficientBand
end

/- Source: .workspace/tmp/NT0374R1ActualEnvelopeWork.lean -/
section
namespace NT0374R1CoefficientBand
open NT0374ErrorDerivatives NT0374R1ActualCoefficients Real Filter

theorem eventually_actual_coefficient_envelope {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let b : ℝ := (lam - 1) / 4
    ∀ᶠ t : ℝ in atTop, ∀ (j : ℕ) (m : ℝ),
      1 ≤ |m| → |m| ≤ Real.exp t →
      (1 + b / 4) * (c * t ^ lam) ≤ (j : ℝ) * t →
      (j : ℝ) * t ≤ (1 + b / 2) * (c * t ^ lam) →
      Real.exp (-3 * b * (j : ℝ) * t / 4) ≤ |taylorCoeff c lam m t j| ∧
        |taylorCoeff c lam m t j| ≤ Real.exp (-b * (j : ℝ) * t / 16) := by
  let b : ℝ := (lam - 1) / 4
  let δ : ℝ := b / lam
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hlam0 : 0 < lam := by linarith
  have hδ : 0 < δ := div_pos hb hlam0
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one hlam0).2
    dsimp [b]
    linarith
  have haev : ∀ᶠ t : ℝ in atTop,
      NT0374ErrorDerivatives.slope c lam t ≤ Real.exp (b * t / 32) := by
    have hlim := tendsto_exp_mul_div_rpow_atTop (lam - 1) (b / 32) (by positivity)
    filter_upwards [hlim.eventually (eventually_ge_atTop (c * lam)),
      eventually_gt_atTop (0 : ℝ)] with t hlarge ht
    have hpow : 0 < t ^ (lam - 1) := Real.rpow_pos_of_pos ht _
    have h := (le_div_iff₀ hpow).mp hlarge
    simpa only [NT0374ErrorDerivatives.slope, show b / 32 * t = b * t / 32 by ring] using h
  have hδev : ∀ᶠ t : ℝ in atTop, Real.exp (-b * t / 16) ≤ δ := by
    filter_upwards [eventually_ge_atTop (-16 * Real.log δ / b)] with t ht
    rw [← Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hb).mp ht
    linarith
  have hjev : ∀ᶠ t : ℝ in atTop, 64 ≤ b * c * t ^ (lam - 1) :=
    ((tendsto_rpow_atTop (by linarith : 0 < lam - 1)).const_mul_atTop
      (mul_pos hb hc)).eventually (eventually_ge_atTop _)
  filter_upwards [haev, hδev, hjev, eventually_slack_quadratic hc hlam hlam' hδ,
    eventually_ge_atTop (1 : ℝ)] with t ha hδt hjmin hquad ht
  intro j m hmlo hmhi hjlo hjhi
  have ht0 : 0 < t := by linarith
  have hpowpos : 0 < t ^ (lam - 1) := Real.rpow_pos_of_pos ht0 _
  have hFt : c * t ^ lam = (c * t ^ (lam - 1)) * t := by
    rw [mul_assoc]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hFpos : 0 < c * t ^ lam := by positivity
  have hjlower : c * t ^ (lam - 1) ≤ (j : ℝ) := by
    have hbase : c * t ^ lam ≤ (j : ℝ) * t := by
      nlinarith [mul_pos hb hFpos]
    rw [hFt] at hbase
    exact (mul_le_mul_iff_left₀ ht0).mp hbase
  have hjupper : (j : ℝ) ≤ (1 + b / 2) * (c * t ^ (lam - 1)) := by
    rw [hFt, ← mul_assoc] at hjhi
    exact (mul_le_mul_iff_left₀ ht0).mp hjhi
  have hN : (j : ℝ) + δ * NT0374ErrorDerivatives.slope c lam t ≤ NT0374ErrorDerivatives.slope c lam t := by
    have heq : δ * NT0374ErrorDerivatives.slope c lam t = b * (c * t ^ (lam - 1)) := by
      dsimp [δ, NT0374ErrorDerivatives.slope]
      field_simp
      <;> ring
    rw [heq]
    unfold NT0374ErrorDerivatives.slope
    have hcoef : 1 + b / 2 + b ≤ lam := by dsimp [b]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoef (mul_pos hc hpowpos).le]
  obtain ⟨hzlo, hzhi⟩ := taylorCoeff_bounds_slack hc hlam hlam' ht0 hδ hδ1 hN hquad
    (m := m)
  have hjbig : 64 ≤ b * (j : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hjlower hb.le]
  have ha0 : 0 ≤ NT0374ErrorDerivatives.slope c lam t := by unfold NT0374ErrorDerivatives.slope; positivity
  obtain ⟨hlo, hhi⟩ := coefficient_envelope ht hb hb1 ha0 hδ.le ha hδt hjbig
    hjlo hjhi hmlo hmhi hzlo hzhi
  exact ⟨hlo, hhi⟩

end NT0374R1CoefficientBand
end

/- Source: .workspace/tmp/NT0374R1BandMass.lean -/
section

namespace NT0374R1BandMass
open scoped BigOperators

noncomputable def lower (beta u : ℝ) : ℕ := ⌈(1 + beta / 4) * u⌉₊
noncomputable def upper (beta u : ℝ) : ℕ := ⌊(1 + beta / 2) * u⌋₊
noncomputable def degree (beta u : ℝ) : ℕ := ⌈(1 + 2 * beta) * u⌉₊
noncomputable def band (beta u : ℝ) : Finset ℕ := Finset.Icc (lower beta u) (upper beta u)

/-- The usable band of actual Taylor coefficients contains a positive
proportion of the degree, and its sum of orders is quadratic in the degree. -/
theorem band_mass {beta u : ℝ} (hbeta : 0 < beta) (hbeta8 : beta ≤ 1 / 8)
    (hlarge : 16 ≤ beta * u) :
    2 ≤ lower beta u ∧ upper beta u ≤ degree beta u ∧
      beta * u / 8 ≤ ((band beta u).card : ℝ) ∧
      (degree beta u : ℝ) ≤ 2 * u ∧
      beta / 32 * (degree beta u : ℝ) ^ 2 ≤ ∑ j ∈ band beta u, (j : ℝ) := by
  have hu : 0 < u := by nlinarith
  have hu1 : 1 ≤ u := by nlinarith
  have hl0 : 0 ≤ (1 + beta / 4) * u := by positivity
  have hu0 : 0 ≤ (1 + beta / 2) * u := by positivity
  have hk0 : 0 ≤ (1 + 2 * beta) * u := by positivity
  have hllo : (1 + beta / 4) * u ≤ (lower beta u : ℝ) := Nat.le_ceil _
  have hlhi : (lower beta u : ℝ) < (1 + beta / 4) * u + 1 := Nat.ceil_lt_add_one hl0
  have hulo : (1 + beta / 2) * u < (upper beta u : ℝ) + 1 := Nat.lt_floor_add_one _
  have huhi : (upper beta u : ℝ) ≤ (1 + beta / 2) * u := Nat.floor_le hu0
  have hklo : (1 + 2 * beta) * u ≤ (degree beta u : ℝ) := Nat.le_ceil _
  have hkhi : (degree beta u : ℝ) < (1 + 2 * beta) * u + 1 := Nat.ceil_lt_add_one hk0
  have hLU : lower beta u ≤ upper beta u := by
    have h : (lower beta u : ℝ) ≤ upper beta u := by nlinarith
    exact_mod_cast h
  have hcard : ((band beta u).card : ℝ) = (upper beta u : ℝ) + 1 - lower beta u := by
    rw [band, Nat.card_Icc, Nat.cast_sub (by omega : lower beta u ≤ upper beta u + 1)]
    push_cast
    ring
  have hmass : beta * u / 8 ≤ ((band beta u).card : ℝ) := by rw [hcard]; nlinarith
  have hkbound : (degree beta u : ℝ) ≤ 2 * u := by
    have hbu : beta * u ≤ u / 8 := by nlinarith
    nlinarith
  have hsum : ((band beta u).card : ℝ) * u ≤ ∑ j ∈ band beta u, (j : ℝ) := by
    calc
      _ = ∑ _j ∈ band beta u, u := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hjL : lower beta u ≤ j := (Finset.mem_Icc.mp hj).1
        have hjR : (lower beta u : ℝ) ≤ j := by exact_mod_cast hjL
        nlinarith [mul_pos hbeta hu]
  refine ⟨?_, ?_, hmass, hkbound, ?_⟩
  · have h : (2 : ℝ) ≤ lower beta u := by nlinarith
    exact_mod_cast h
  · have h : (upper beta u : ℝ) ≤ degree beta u := by nlinarith
    exact_mod_cast h
  · calc
      beta / 32 * (degree beta u : ℝ) ^ 2 ≤ beta / 32 * (2 * u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkbound 2) (by positivity)
      _ = (beta * u / 8) * u := by ring
      _ ≤ ((band beta u).card : ℝ) * u := mul_le_mul_of_nonneg_right hmass hu.le
      _ ≤ _ := hsum


lemma mem_band_bounds {beta u : ℝ} {j : ℕ} (hbeta : 0 < beta) (hu : 0 < u)
    (hj : j ∈ band beta u) :
    (1 + beta / 4) * u ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + beta / 2) * u := by
  have hmem := Finset.mem_Icc.mp hj
  have hlo : (1 + beta / 4) * u ≤ (lower beta u : ℝ) := Nat.le_ceil _
  have hhi : (upper beta u : ℝ) ≤ (1 + beta / 2) * u := Nat.floor_le (by positivity)
  have hjlo : (lower beta u : ℝ) ≤ j := by exact_mod_cast hmem.1
  have hjhi : (j : ℝ) ≤ upper beta u := by exact_mod_cast hmem.2
  exact ⟨hlo.trans hjlo, hjhi.trans hhi⟩

end NT0374R1BandMass
end

/- Source: .workspace/tmp/NT0374R1BelowSlopeParametersWork.lean -/
section

namespace NT0374R1BelowSlopeParameters
open Filter Real
open scoped BigOperators Topology

noncomputable def degree (c lam beta t : ℝ) : ℕ :=
  ⌈(1 + 3 * beta) * (c * t ^ (lam - 1))⌉₊

lemma eventually_shifted_rpow {p κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ t : ℝ in atTop, (t + 1) ^ p ≤ (1 + κ) * t ^ p := by
  have hlim : Tendsto (fun t : ℝ => 1 + t⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hi
  have hpow : Tendsto (fun t : ℝ => (1 + t⁻¹) ^ p) atTop (𝓝 (1 : ℝ)) := by
    simpa using hlim.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  filter_upwards [hpow.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + κ)),
    eventually_gt_atTop (0 : ℝ)] with t ht ht0
  have heq : t + 1 = (1 + t⁻¹) * t := by field_simp <;> ring
  rw [heq, Real.mul_rpow (by positivity) ht0.le]
  exact mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg ht0.le _)

lemma eventually_shifted_slope_exp {c lam κ : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hκ : 0 < κ) :
    ∀ᶠ t : ℝ in atTop,
      NT0374ErrorDerivatives.slope c lam (t + 1) ≤ Real.exp (κ * t) := by
  let D : ℝ := c * lam * (2 : ℝ) ^ (lam - 1)
  have hlim := tendsto_exp_mul_div_rpow_atTop (lam - 1) κ hκ
  filter_upwards [hlim.eventually (eventually_ge_atTop D), eventually_ge_atTop (1 : ℝ)]
    with t ht ht1
  have ht0 : 0 < t := by linarith
  have hD : D * t ^ (lam - 1) ≤ Real.exp (κ * t) := by
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).mp ht
  apply le_trans _ hD
  unfold NT0374ErrorDerivatives.slope
  calc
    _ ≤ c * lam * (2 * t) ^ (lam - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]; dsimp [D]; ring

/-- Parameters for the lower Taylor degree needed by product shifts. -/
theorem eventually_degree_parameters {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let β : ℝ := (lam - 1) / 4
    ∀ᶠ t : ℝ in atTop,
      1 ≤ t ∧ 2 ≤ degree c lam β t ∧
      (1 + 3 * β) * (c * t ^ (lam - 1)) ≤ (degree c lam β t : ℝ) ∧
      ((degree c lam β t + 1 : ℕ) : ℝ) ≤ (1 + 7 * β / 2) * (c * t ^ (lam - 1)) ∧
      ((degree c lam β t + 1 : ℕ) : ℝ) ≤ 2 * (c * t ^ (lam - 1)) ∧
      ((degree c lam β t + 1 : ℕ) : ℝ) +
          (β / (2 * lam)) * NT0374ErrorDerivatives.slope c lam t ≤
        NT0374ErrorDerivatives.slope c lam t := by
  let β : ℝ := (lam - 1) / 4
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ8 : β < 1 / 8 := by dsimp [β]; linarith
  have hlam0 : 0 < lam := by linarith
  have hevu : ∀ᶠ t : ℝ in atTop, 16 ≤ β * (c * t ^ (lam - 1)) :=
    ((tendsto_rpow_atTop (by linarith : 0 < lam - 1)).const_mul_atTop
      (mul_pos hβ hc)).eventually (eventually_ge_atTop 16) |>.mono (fun t ht => by nlinarith)
  filter_upwards [hevu, eventually_ge_atTop (1 : ℝ)] with t hlarge ht1
  have ht0 : 0 < t := by linarith
  let u : ℝ := c * t ^ (lam - 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hlo : (1 + 3 * β) * u ≤ (degree c lam β t : ℝ) := Nat.le_ceil _
  have hhi : (degree c lam β t : ℝ) < (1 + 3 * β) * u + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hNu : ((degree c lam β t + 1 : ℕ) : ℝ) ≤ (1 + 7 * β / 2) * u := by
    push_cast
    dsimp [u] at hu ⊢
    nlinarith
  have hN2u : ((degree c lam β t + 1 : ℕ) : ℝ) ≤ 2 * u := by
    have hcoef : 1 + 7 * β / 2 ≤ (2 : ℝ) := by linarith
    exact hNu.trans (mul_le_mul_of_nonneg_right hcoef hu.le)
  refine ⟨ht1, ?_, hlo, hNu, hN2u, ?_⟩
  · have h2 : (2 : ℝ) ≤ degree c lam β t := by
      have hu2 : 2 ≤ u := by dsimp [u]; nlinarith
      nlinarith
    exact_mod_cast h2
  · have hs : NT0374ErrorDerivatives.slope c lam t = lam * u := by
      dsimp [NT0374ErrorDerivatives.slope, u]; ring
    rw [hs]
    have heq : (β / (2 * lam)) * (lam * u) = β / 2 * u := by field_simp <;> ring
    rw [heq]
    have hcoef : 1 + 7 * β / 2 + β / 2 = lam := by dsimp [β]; ring
    nlinarith only [hNu, mul_le_mul_of_nonneg_right (le_of_eq hcoef) hu.le]

end NT0374R1BelowSlopeParameters
end

/- Source: .workspace/tmp/NT0374R1ProductRemainderWork.lean -/
section

namespace NT0374R1ProductRemainder
open Filter Real Set
open scoped BigOperators

/-- A derivative majorant on a product-shift interval, with degree below
slope and the logarithm varying by at most one. -/
theorem block_derivative_majorant {c lam t H δ : ℝ} {N : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2)
    (ht : 0 < t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) + δ * NT0374ErrorDerivatives.slope c lam t ≤
      NT0374ErrorDerivatives.slope c lam t)
    (hquad : ∀ s : ℝ, t ≤ s →
      256 * (NT0374ErrorDerivatives.slope c lam s) ^ 2 ≤ δ ^ 2 * s)
    (hH : H ≤ Real.exp t) :
    ∀ y ∈ Icc (Real.exp t) (Real.exp t + H),
      |iteratedDeriv N (NT0374Phase.phase c lam) y| ≤
        (3 / 2 : ℝ) * Real.exp (c * (t + 1) ^ lam) * Real.exp (-(N : ℝ) * t) *
          (NT0374ErrorDerivatives.slope c lam (t + 1)) ^ N := by
  intro y hy
  have hy0 : 0 < y := (Real.exp_pos t).trans_le hy.1
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hytop : y ≤ Real.exp (t + 1) := by
    rw [Real.exp_add]
    nlinarith only [hy.2, hH, mul_le_mul_of_nonneg_left he1 (Real.exp_pos t).le]
  have hlogs : t ≤ Real.log y ∧ Real.log y ≤ t + 1 := by
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hy.1
    · simpa only [Real.log_exp] using Real.log_le_log hy0 hytop
  have hs0 : 0 < Real.log y := ht.trans_le hlogs.1
  have hslope_lo : NT0374ErrorDerivatives.slope c lam t ≤
      NT0374ErrorDerivatives.slope c lam (Real.log y) := by
    unfold NT0374ErrorDerivatives.slope
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le hlogs.1 (by linarith)) (by positivity)
  have hslope_hi : NT0374ErrorDerivatives.slope c lam (Real.log y) ≤
      NT0374ErrorDerivatives.slope c lam (t + 1) := by
    unfold NT0374ErrorDerivatives.slope
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs0.le hlogs.2 (by linarith)) (by positivity)
  have hNy : (N : ℝ) + δ * NT0374ErrorDerivatives.slope c lam (Real.log y) ≤
      NT0374ErrorDerivatives.slope c lam (Real.log y) := by
    have hh := mul_le_mul_of_nonneg_left hslope_lo (sub_nonneg.mpr hδ1)
    nlinarith only [hN, hh]
  obtain ⟨hlo, hhi⟩ := NT0374PhaseHighOrder.iteratedDeriv_phase_exp_bounds_slack
    hc hlam hlam' hs0 hδ hδ1 hNy (hquad _ hlogs.1)
  rw [Real.exp_log hy0] at hlo hhi
  have hslope0 : 0 < NT0374ErrorDerivatives.slope c lam (Real.log y) := by
    unfold NT0374ErrorDerivatives.slope
    positivity
  have hNle : (N : ℝ) ≤ NT0374ErrorDerivatives.slope c lam (Real.log y) := by
    nlinarith [mul_pos hδ hslope0]
  have hfall0 := (NT0374ErrorDerivatives.realFalling_pos_of_lt hNle).le
  have hd0 : 0 ≤ iteratedDeriv N (NT0374Phase.phase c lam) y :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (c * Real.log y ^ lam) *
      Real.exp (-(N : ℝ) * Real.log y) *
        NT0374ErrorDerivatives.realFalling (NT0374ErrorDerivatives.slope c lam (Real.log y)) N).trans hlo
  rw [abs_of_nonneg hd0]
  apply hhi.trans
  have hfall := NT0374ErrorDerivatives.realFalling_le_pow hNle
  have hpow := pow_le_pow_left₀ hslope0.le hslope_hi N
  have hheight : Real.exp (c * Real.log y ^ lam) ≤ Real.exp (c * (t + 1) ^ lam) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs0.le hlogs.2 (by linarith)) hc.le)
  have hdecay : Real.exp (-(N : ℝ) * Real.log y) ≤ Real.exp (-(N : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hlogs.1 (show (0 : ℝ) ≤ N by positivity)
    linarith
  exact mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hheight (by norm_num : (0 : ℝ) ≤ 3 / 2))
      hdecay (Real.exp_pos _).le (by positivity))
    (hfall.trans hpow) hfall0 (by positivity)

/-- The complete derivative-times-shift factor is exponentially small with
the lower degree, since the product shifts are a small power of the base. -/
theorem majorant_times_product_small {c lam t H β κ : ℝ} {N : ℕ}
    (ht : 0 < t) (hH0 : 0 ≤ H) (hH : H ≤ Real.exp (2 * β * t))
    (hβ : 0 ≤ β) (hβ2 : 2 * β ≤ 1) (hκ : 0 < κ)
    (hκeq : 4 * κ = β - 6 * β ^ 2)
    (hphase : c * (t + 1) ^ lam ≤ (1 + κ) * (c * t ^ lam))
    (hdegree : (1 + 3 * β) * (c * t ^ lam) ≤ (N : ℝ) * t)
    (hslope : 0 < NT0374ErrorDerivatives.slope c lam (t + 1))
    (hlog : (N : ℝ) * Real.log (NT0374ErrorDerivatives.slope c lam (t + 1)) ≤
      κ * (c * t ^ lam))
    (hlarge : 8 * t ≤ 2 * κ * (c * t ^ lam)) :
    ((3 / 2 : ℝ) * Real.exp (c * (t + 1) ^ lam) * Real.exp (-(N : ℝ) * t) *
      (NT0374ErrorDerivatives.slope c lam (t + 1)) ^ N) * H ^ N ≤
        (3 / 2 : ℝ) * Real.exp (-8 * t) := by
  have hp : (NT0374ErrorDerivatives.slope c lam (t + 1)) ^ N =
      Real.exp ((N : ℝ) * Real.log (NT0374ErrorDerivatives.slope c lam (t + 1))) := by
    rw [Real.exp_nat_mul, Real.exp_log hslope]
  have hHpow : H ^ N ≤ Real.exp ((N : ℝ) * (2 * β * t)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hH0 hH N
  calc
    _ ≤ ((3 / 2 : ℝ) * Real.exp (c * (t + 1) ^ lam) * Real.exp (-(N : ℝ) * t) *
      (NT0374ErrorDerivatives.slope c lam (t + 1)) ^ N) *
        Real.exp ((N : ℝ) * (2 * β * t)) := by gcongr
    _ = (3 / 2 : ℝ) * Real.exp (c * (t + 1) ^ lam - (N : ℝ) * t +
        (N : ℝ) * Real.log (NT0374ErrorDerivatives.slope c lam (t + 1)) +
          (N : ℝ) * (2 * β * t)) := by
      rw [hp]
      simp only [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hdegree (sub_nonneg.mpr hβ2)
      have hκF := congrArg (fun x : ℝ => x * (c * t ^ lam)) hκeq
      nlinarith only [h, hphase, hlog, hlarge, hκF]

theorem actual_character_sum_remainder_of_majorant
    {ι : Type*} (A : Finset ι) (sample : ι → ℝ)
    {c lam t H m C : ℝ} {N : ℕ}
    (ht : 3 ≤ t) (hN : 1 ≤ N) (hH0 : 0 < H)
    (hm : |m| ≤ Real.exp t) (hcard : (A.card : ℝ) ≤ Real.exp t)
    (hC0 : 0 ≤ C)
    (hD : ∀ y ∈ Icc (Real.exp t) (Real.exp t + H),
      |iteratedDeriv N (NT0374Phase.phase c lam) y| ≤ C)
    (hCH8 : C * H ^ N ≤ (3 / 2 : ℝ) * Real.exp (-8 * t))
    (hsample : ∀ n ∈ A, sample n ∈ Icc (Real.exp t) (Real.exp t + H)) :
    ‖∑ n ∈ A, NT0374.GenericLocalization.eR (m * NT0374Phase.phase c lam (sample n)) -
      ∑ n ∈ A, NT0374.GenericLocalization.eR
        (NT0374.GenericLocalization.localTaylor (fun x => m * NT0374Phase.phase c lam x)
          (N - 1) (Real.exp t) (Real.exp t + H) (sample n))‖ ≤ Real.exp (-t) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hN0 : 0 < N := by omega
  have hNk : N - 1 + 1 = N := by omega
  have ha : 1 < Real.exp t := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ht0
  have hsub : Icc (Real.exp t) (Real.exp t + H) ⊆ Ioi (1 : ℝ) := by
    intro y hy
    exact lt_of_lt_of_le ha hy.1
  have hfTop : ContDiffOn ℝ ⊤ (fun x => m * NT0374Phase.phase c lam x)
      (Icc (Real.exp t) (Real.exp t + H)) :=
    contDiffOn_const.mul ((NT0374Phase.contDiffOn_phase c lam).mono hsub)
  have huniq : UniqueDiffOn ℝ (Icc (Real.exp t) (Real.exp t + H)) :=
    uniqueDiffOn_Icc (by linarith)
  have hwithin : ∀ y ∈ Icc (Real.exp t) (Real.exp t + H),
      ‖iteratedDerivWithin (N - 1 + 1)
        (fun x => m * NT0374Phase.phase c lam x)
        (Icc (Real.exp t) (Real.exp t + H)) y‖ ≤ |m| * C := by
    intro y hy
    rw [hNk, iteratedDerivWithin_eq_iteratedDeriv huniq
      ((contDiffAt_const.mul (NT0374Phase.contDiffAt_phase (hsub hy))).of_le le_top) hy,
      iteratedDeriv_const_mul_field, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD y hy) (abs_nonneg m)
  have hbound := NT0374.GenericLocalization.generic_phase_block_localization A sample
    (fun x => m * NT0374Phase.phase c lam x) (N - 1) (Real.exp t) H (|m| * C)
    hH0.le (hfTop.of_le le_top) hsample hwithin
  rw [hNk] at hbound
  refine hbound.trans ?_
  have hCH0 : 0 ≤ C * H ^ N := by positivity
  have hfac : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ (N - 1).factorial from Nat.factorial_pos _)
  have hquot : |m| * C * H ^ N / ((N - 1).factorial : ℝ) ≤ |m| * (C * H ^ N) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((N - 1).factorial : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hfac (mul_nonneg (abs_nonneg m) hCH0)]
  have hconst : 3 * Real.pi ≤ Real.exp (5 * t) := by
    linarith [Real.pi_le_four, Real.add_one_le_exp (5 * t)]
  calc
    2 * Real.pi * ((A.card : ℝ) * (|m| * C * H ^ N / ((N - 1).factorial : ℝ))) ≤
        2 * Real.pi * ((A.card : ℝ) * (|m| * (C * H ^ N))) := by gcongr
    _ ≤ 2 * Real.pi * (Real.exp t * (Real.exp t *
          ((3 / 2 : ℝ) * Real.exp (-8 * t)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hcard (mul_le_mul hm hCH8 hCH0 (Real.exp_pos t).le)
          (by positivity) (Real.exp_pos t).le) (by positivity)
    _ = 3 * Real.pi * Real.exp (-6 * t) := by
      have he : Real.exp t * Real.exp t * Real.exp (-8 * t) = Real.exp (-6 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = 3 * Real.pi * (Real.exp t * Real.exp t * Real.exp (-8 * t)) := by ring
        _ = _ := by rw [he]
    _ ≤ Real.exp (5 * t) * Real.exp (-6 * t) := by gcongr
    _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring

end NT0374R1ProductRemainder
end

/- Source: .workspace/tmp/NT0374R1ProductRemainderEventuallyWork.lean -/
section

namespace NT0374R1ProductRemainder
open NT0374R1BelowSlopeParameters Filter Real Set
open scoped BigOperators

/-- Genuine small Taylor replacement at the lower degree required by the
bilinear route, uniformly for all product shifts up to exp(2 beta t). -/
theorem eventually_product_shift_remainder {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let β : ℝ := (lam - 1) / 4
    ∀ᶠ t : ℝ in atTop, ∀ {ι : Type} (A : Finset ι) (sample : ι → ℝ) (m H : ℝ),
      0 < H → H ≤ Real.exp (2 * β * t) → |m| ≤ Real.exp t →
      (A.card : ℝ) ≤ Real.exp t →
      (∀ n ∈ A, sample n ∈ Icc (Real.exp t) (Real.exp t + H)) →
      ‖∑ n ∈ A, NT0374.GenericLocalization.eR (m * NT0374Phase.phase c lam (sample n)) -
        ∑ n ∈ A, NT0374.GenericLocalization.eR
          (NT0374.GenericLocalization.localTaylor (fun x => m * NT0374Phase.phase c lam x)
            (degree c lam β t) (Real.exp t) (Real.exp t + H) (sample n))‖ ≤
        Real.exp (-t) := by
  let β : ℝ := (lam - 1) / 4
  let δ : ℝ := β / (2 * lam)
  let κ : ℝ := (β - 6 * β ^ 2) / 4
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ8 : β < 1 / 8 := by dsimp [β]; linarith
  have hlam0 : 0 < lam := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity : 0 < 2 * lam)).2
    dsimp [β]
    linarith
  have hκ : 0 < κ := by
    have hsmall : 0 < 1 - 6 * β := by linarith
    have hprod := mul_pos hβ hsmall
    dsimp [κ]
    nlinarith only [hprod]
  have hκeq : 4 * κ = β - 6 * β ^ 2 := by dsimp [κ]; ring
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (NT0374ErrorDerivatives.eventually_slack_quadratic hc hlam hlam' hδ)
  have hquadall : ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, t ≤ s →
      256 * (NT0374ErrorDerivatives.slope c lam s) ^ 2 ≤ δ ^ 2 * s :=
    eventually_atTop.2 ⟨T, fun t ht s hs => hT s (ht.trans hs)⟩
  have hlargeu : ∀ᶠ t : ℝ in atTop, 4 / κ ≤ c * t ^ (lam - 1) :=
    ((tendsto_rpow_atTop (by linarith : 0 < lam - 1)).const_mul_atTop hc).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_degree_parameters hc hlam hlam',
    eventually_shifted_rpow (p := lam) hκ,
    eventually_shifted_slope_exp hc hlam (show 0 < κ / 2 by positivity),
    hquadall, hlargeu, eventually_ge_atTop (3 : ℝ)]
    with t hparams hshift hslopeexp hquad hu ht3
  rcases hparams with ⟨ht1, hk2, hklo, hNmargin, hN2, hNslot⟩
  change (1 + 3 * β) * (c * t ^ (lam - 1)) ≤ (degree c lam β t : ℝ) at hklo
  intro ι A sample m H hH0 hH hm hcard hsample
  let N : ℕ := degree c lam β t + 1
  let C : ℝ := (3 / 2 : ℝ) * Real.exp (c * (t + 1) ^ lam) *
    Real.exp (-(N : ℝ) * t) * (NT0374ErrorDerivatives.slope c lam (t + 1)) ^ N
  have ht : 0 < t := by linarith
  have hu0 : 0 < c * t ^ (lam - 1) := by positivity
  have hFt : c * t ^ lam = (c * t ^ (lam - 1)) * t := by
    rw [mul_assoc]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hslope0 : 0 < NT0374ErrorDerivatives.slope c lam (t + 1) := by
    unfold NT0374ErrorDerivatives.slope
    positivity
  have hlogcap : Real.log (NT0374ErrorDerivatives.slope c lam (t + 1)) ≤ κ / 2 * t := by
    simpa only [Real.log_exp] using Real.log_le_log hslope0 hslopeexp
  have hlog : (N : ℝ) * Real.log (NT0374ErrorDerivatives.slope c lam (t + 1)) ≤
      κ * (c * t ^ lam) := by
    have h1 := mul_le_mul_of_nonneg_left hlogcap (show (0 : ℝ) ≤ N by positivity)
    have h2 := mul_le_mul_of_nonneg_right hN2 (show 0 ≤ κ / 2 * t by positivity)
    rw [hFt]
    change (N : ℝ) ≤ 2 * (c * t ^ (lam - 1)) at hN2
    nlinarith only [h1, h2]
  have hlarge : 8 * t ≤ 2 * κ * (c * t ^ lam) := by
    have huu : 4 ≤ κ * (c * t ^ (lam - 1)) := by
      have hh := (div_le_iff₀ hκ).mp hu
      nlinarith only [hh]
    have hh := mul_le_mul_of_nonneg_right huu ht.le
    rw [hFt]
    nlinarith only [hh]
  have hdegree : (1 + 3 * β) * (c * t ^ lam) ≤ (N : ℝ) * t := by
    have hh := mul_le_mul_of_nonneg_right hklo ht.le
    rw [hFt]
    dsimp [N]
    push_cast
    nlinarith only [hh, ht.le]
  have hphase : c * (t + 1) ^ lam ≤ (1 + κ) * (c * t ^ lam) := by
    nlinarith only [mul_le_mul_of_nonneg_left hshift hc.le]
  have hCH : C * H ^ N ≤ (3 / 2 : ℝ) * Real.exp (-8 * t) :=
    majorant_times_product_small ht hH0.le hH hβ.le (by linarith) hκ hκeq
      hphase hdegree hslope0 hlog hlarge
  have hHsmall : H ≤ Real.exp t := hH.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hD := block_derivative_majorant hc hlam hlam' ht hδ hδ1 hNslot hquad hHsmall
  have hrem := actual_character_sum_remainder_of_majorant A sample ht3
    (show 1 ≤ N by dsimp [N]; omega) hH0 hm hcard (show 0 ≤ C by dsimp [C]; positivity) hD hCH hsample
  simpa only [N, Nat.add_sub_cancel] using hrem

end NT0374R1ProductRemainder
end

/- Source: .workspace/tmp/NT0374R1ActualTaylorWork.lean -/
section

namespace NT0374R1ActualTaylor
open Salt.Vmvt NT0374R1ActualCoefficients NT0374ErrorDerivatives
open NT0374R1PolynomialBilinear NT0374R1BilinearCharacter
open scoped BigOperators Classical

lemma taylorCoeff_nonneg_slack {c lam m t δ : ℝ} {j : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 ≤ m)
    (hj : (j : ℝ) + δ * NT0374ErrorDerivatives.slope c lam t ≤ NT0374ErrorDerivatives.slope c lam t)
    (hquad : 256 * (NT0374ErrorDerivatives.slope c lam t) ^ 2 ≤ δ ^ 2 * t) :
    0 ≤ taylorCoeff c lam m t j := by
  have ha : 0 < NT0374ErrorDerivatives.slope c lam t := by
    unfold NT0374ErrorDerivatives.slope
    positivity
  have hjle : (j : ℝ) ≤ NT0374ErrorDerivatives.slope c lam t := by nlinarith
  have hfall := (realFalling_pos_of_lt hjle).le
  have hd := (NT0374PhaseHighOrder.iteratedDeriv_phase_exp_bounds_slack
    hc hlam hlam' ht hδ hδ1 hj hquad).1
  have hd0 : 0 ≤ iteratedDeriv j (NT0374Phase.phase c lam) (Real.exp t) :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (c * t ^ lam) *
      Real.exp (-(j : ℝ) * t) * realFalling (NT0374ErrorDerivatives.slope c lam t) j).trans hd
  unfold taylorCoeff
  positivity

lemma localCoeff_eq_taylorCoeff {c lam m t H : ℝ} (ht : 0 < t) (hH : 0 < H) (j : ℕ) :
    NT0374.GenericLocalization.localCoeff (fun x => m * NT0374Phase.phase c lam x)
      (Real.exp t) (Real.exp t + H) j = taylorCoeff c lam m t j := by
  have ha : 1 < Real.exp t := by simpa using Real.exp_lt_exp.mpr ht
  have huniq : UniqueDiffOn ℝ (Set.Icc (Real.exp t) (Real.exp t + H)) :=
    uniqueDiffOn_Icc (by linarith)
  unfold NT0374.GenericLocalization.localCoeff taylorCoeff
  rw [iteratedDerivWithin_eq_iteratedDeriv huniq
    ((contDiffAt_const.mul (NT0374Phase.contDiffAt_phase ha)).of_le le_top)
      (show Real.exp t ∈ Set.Icc (Real.exp t) (Real.exp t + H) by constructor <;> linarith),
    iteratedDeriv_const_mul_field]
  ring

lemma localTaylor_eq_constant_add {c lam m t H z : ℝ} (ht : 0 < t) (hH : 0 < H) (k : ℕ) :
    NT0374.GenericLocalization.localTaylor (fun x => m * NT0374Phase.phase c lam x)
      k (Real.exp t) (Real.exp t + H) (Real.exp t + z) =
      taylorCoeff c lam m t 0 + ∑ j : Deg k, taylorCoeff c lam m t j * z ^ (j : ℕ) := by
  rw [NT0374.GenericLocalization.localTaylor_eq_coeff_sum]
  simp_rw [localCoeff_eq_taylorCoeff ht hH]
  simp only [add_sub_cancel_left]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1), Finset.Ico_add_one_right_eq_Icc]
  simp only [pow_zero, mul_one]
  congr 1
  exact (Finset.sum_coe_sort _ _).symm

lemma norm_taylor_product_sum {c lam m t H : ℝ} (ht : 0 < t) (hH : 0 < H) (k Q : ℕ) :
    ‖∑ x : Fin Q, ∑ y : Fin Q, NT0374.GenericLocalization.eR
      (NT0374.GenericLocalization.localTaylor (fun x => m * NT0374Phase.phase c lam x)
        k (Real.exp t) (Real.exp t + H)
          (Real.exp t + ((x : ℝ) + 1) * ((y : ℝ) + 1)))‖ =
      ‖polySum Q (fun j : Deg k => taylorCoeff c lam m t j)‖ := by
  simp_rw [localTaylor_eq_constant_add ht hH]
  change ‖∑ x : Fin Q, ∑ y : Fin Q, eR (taylorCoeff c lam m t 0 +
    ∑ j : Deg k, taylorCoeff c lam m t j * (((x : ℝ) + 1) * ((y : ℝ) + 1)) ^ (j : ℕ))‖ = _
  simp_rw [eR_add]
  simp_rw [← Finset.mul_sum]
  rw [norm_mul, norm_eR, one_mul]
  rfl

end NT0374R1ActualTaylor
end

/- Source: .workspace/tmp/NT0374R1ActualBandMassWork.lean -/
section

namespace NT0374R1ActualBandMass
open Salt.Vmvt NT0374R1BandMass
open scoped BigOperators Classical

noncomputable def ofNatBand (k : ℕ) (B : Finset ℕ) : Finset (Deg k) :=
  Finset.univ.filter (fun j => (j : ℕ) ∈ B)

lemma mem_ofNatBand {k : ℕ} {B : Finset ℕ} {j : Deg k} :
    j ∈ ofNatBand k B ↔ (j : ℕ) ∈ B := by simp [ofNatBand]

lemma sum_ofNatBand {k : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 k) :
    (∑ j ∈ ofNatBand k B, (j : ℝ)) = ∑ j ∈ B, (j : ℝ) := by
  apply Finset.sum_bij (fun (j : Deg k) _ => (j : ℕ))
  · intro j hj
    exact mem_ofNatBand.mp hj
  · intro j hj j' hj' heq
    exact Subtype.ext heq
  · intro j hj
    refine ⟨⟨j, hB hj⟩, ?_, rfl⟩
    exact mem_ofNatBand.mpr hj
  · intro j hj
    rfl

/-- The same band mass works for every Taylor degree at most 2u. -/
theorem band_mass_for_degree {beta u : ℝ} {k : ℕ}
    (hbeta : 0 < beta) (hbeta8 : beta ≤ 1 / 8)
    (hlarge : 16 ≤ beta * u) (hk : (k : ℝ) ≤ 2 * u)
    (hupper : upper beta u ≤ k) :
    beta / 32 * (k : ℝ) ^ 2 ≤
      ∑ j ∈ ofNatBand k (band beta u), (j : ℝ) := by
  have hm := band_mass hbeta hbeta8 hlarge
  have hu : 0 < u := by nlinarith
  have hB : band beta u ⊆ Finset.Icc 1 k := by
    intro j hj
    have hh := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, hh.2.trans hupper⟩
  rw [sum_ofNatBand hB]
  have hsum : ((band beta u).card : ℝ) * u ≤ ∑ j ∈ band beta u, (j : ℝ) := by
    calc
      _ = ∑ _j ∈ band beta u, u := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := mem_band_bounds hbeta hu hj
        nlinarith only [hh.1, mul_nonneg hbeta.le hu.le]
  calc
    beta / 32 * (k : ℝ) ^ 2 ≤ beta / 32 * (2 * u) ^ 2 := by gcongr
    _ = (beta * u / 8) * u := by ring
    _ ≤ ((band beta u).card : ℝ) * u := mul_le_mul_of_nonneg_right hm.2.2.1 hu.le
    _ ≤ _ := hsum

end NT0374R1ActualBandMass
end

/- Source: .workspace/tmp/NT0374R1ActualBilinearDecayWork.lean -/
section

namespace NT0374R1ActualBilinearDecay
open NT0374R1BelowSlopeParameters NT0374R1BandMass NT0374R1ActualBandMass
open NT0374R1ActualCoefficients NT0374R1ActualTaylor NT0374R1PolynomialBilinear
open NT0374R1ActualKernelBudget NT0374R1BilinearDecay Salt.Vmvt Filter
open scoped BigOperators Classical

/-- Uniform quadratic-degree cancellation for the actual Taylor coefficients,
with the below-slope degree used by the proved product-shift remainder. -/
theorem eventually_actual_polynomial_bilinear_decay {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let β : ℝ := (lam - 1) / 4
    let γ : ℝ := β / 512
    ∀ (A : ℕ), 1 ≤ A → Real.exp (-(A : ℝ)) ≤ γ / 4 →
      ∀ᶠ t : ℝ in atTop, ∀ (m : ℝ) (Q : ℕ),
        1 ≤ m → m ≤ Real.exp t → 1 ≤ Q →
        β * t / 2 ≤ Real.log Q → Real.log Q ≤ β * t →
        ‖polySum Q (fun j : Deg (NT0374R1BelowSlopeParameters.degree c lam β t) =>
          taylorCoeff c lam m t j)‖ ≤
          (Q : ℝ) ^ 2 * Real.exp (24 - γ * Real.log Q /
            (16 * (A : ℝ) ^ 2 * (NT0374R1BelowSlopeParameters.degree c lam β t : ℝ) ^ 2)) := by
  let β : ℝ := (lam - 1) / 4
  let γ : ℝ := β / 512
  let δ : ℝ := β / (2 * lam)
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ8 : β ≤ 1 / 8 := by dsimp [β]; linarith
  have hlam0 : 0 < lam := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity : 0 < 2 * lam)).2
    dsimp [β]
    linarith
  dsimp only
  intro A hA hdepth
  have huLarge : ∀ᶠ t : ℝ in atTop, 64 ≤ β * (c * t ^ (lam - 1)) := by
    have hh := ((tendsto_rpow_atTop (by linarith : 0 < lam - 1)).const_mul_atTop
      (mul_pos hβ hc)).eventually (eventually_ge_atTop 64)
    filter_upwards [hh] with t ht
    nlinarith only [ht]
  filter_upwards [eventually_degree_parameters hc hlam hlam',
    NT0374R1CoefficientBand.eventually_actual_coefficient_envelope hc hlam hlam',
    NT0374ErrorDerivatives.eventually_slack_quadratic hc hlam hlam' hδ, huLarge]
    with t hparams hactual hquad huLarge
  rcases hparams with ⟨ht1, hk2, hklo, hNmargin, hN2, hNslot⟩
  change (1 + 3 * β) * (c * t ^ (lam - 1)) ≤
    (NT0374R1BelowSlopeParameters.degree c lam β t : ℝ) at hklo
  intro m Q hmlo hmhi hQ hlogQlo hlogQhi
  let k : ℕ := NT0374R1BelowSlopeParameters.degree c lam β t
  let u : ℝ := c * t ^ (lam - 1)
  let α : Deg k → ℝ := fun j => taylorCoeff c lam m t j
  let good : Finset (Deg k) := ofNatBand k (band β u)
  have ht : 0 < t := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hm0 : 0 ≤ m := by linarith
  have hFt : c * t ^ lam = u * t := by
    dsimp [u]
    rw [mul_assoc]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hα0 (j : Deg k) : 0 ≤ α j := by
    apply taylorCoeff_nonneg_slack hc hlam hlam' ht hδ hδ1 hm0 _ hquad
    have hjk : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp j.property).2
    change (((k + 1 : ℕ) : ℝ)) + δ * NT0374ErrorDerivatives.slope c lam t ≤
      NT0374ErrorDerivatives.slope c lam t at hNslot
    push_cast at hNslot
    linarith
  have henv (j : Deg k) (hj : j ∈ good) :
      Real.exp (-3 * β * (j : ℝ) * t / 4) ≤ α j ∧
        α j ≤ Real.exp (-β * (j : ℝ) * t / 16) := by
    have hjband : (j : ℕ) ∈ band β u := mem_ofNatBand.mp hj
    have hbounds := mem_band_bounds hβ hu hjband
    have hlo := mul_le_mul_of_nonneg_right hbounds.1 ht.le
    have hhi := mul_le_mul_of_nonneg_right hbounds.2 ht.le
    dsimp only [β] at hlo hhi
    have hh := hactual (j : ℕ) m (by simpa only [abs_of_nonneg hm0] using hmlo)
      (by simpa only [abs_of_nonneg hm0] using hmhi)
      (by rw [hFt]; nlinarith only [hlo]) (by rw [hFt]; nlinarith only [hhi])
    change Real.exp (-3 * β * (j : ℝ) * t / 4) ≤ |α j| ∧
      |α j| ≤ Real.exp (-β * (j : ℝ) * t / 16) at hh
    simpa only [abs_of_nonneg (hα0 j)] using hh
  have hαpos (j : Deg k) (hj : j ∈ good) : 0 < α j := (Real.exp_pos _).trans_le (henv j hj).1
  have hquarter (j : Deg k) (hj : j ∈ good) : α j ≤ 1 / 4 := by
    have hbounds := mem_band_bounds hβ hu (mem_ofNatBand.mp hj)
    have hjlo : u ≤ (j : ℝ) := by nlinarith only [hbounds.1, mul_nonneg hβ.le hu.le]
    have hT : 64 ≤ β * (j : ℝ) * t := by
      have hh := mul_le_mul_of_nonneg_left hjlo hβ.le
      have htj := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ β * (j : ℝ) by positivity)
      change 64 ≤ β * u at huLarge
      nlinarith only [hh, htj, huLarge]
    have he : (4 : ℝ) ≤ Real.exp (β * (j : ℝ) * t / 16) := by
      linarith only [Real.add_one_le_exp (β * (j : ℝ) * t / 16), hT]
    apply (henv j hj).2.trans
    rw [show -β * (j : ℝ) * t / 16 = -(β * (j : ℝ) * t / 16) by ring, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) he
  have hupper : upper β u ≤ k := by
    have hh := Nat.floor_le (show 0 ≤ (1 + β / 2) * u by positivity)
    change (1 + 3 * β) * u ≤ (k : ℝ) at hklo
    have hh2 : ((upper β u : ℕ) : ℝ) ≤ k := by
      change ((⌊(1 + β / 2) * u⌋₊ : ℕ) : ℝ) ≤ k
      nlinarith only [hh, hklo, mul_nonneg hβ.le hu.le]
    exact_mod_cast hh2
  have hku : (k : ℝ) ≤ 2 * u := by
    change (((k + 1 : ℕ) : ℝ)) ≤ 2 * u at hN2
    push_cast at hN2
    linarith
  have hmass : 16 * γ * (k : ℝ) ^ 2 ≤ ∑ j ∈ good, (j : ℝ) := by
    have hh := band_mass_for_degree hβ hβ8 (by dsimp [u]; linarith only [huLarge]) hku hupper
    dsimp [γ]
    convert hh using 1 <;> ring
  have hb : 1 ≤ k * (A * k) := by
    change 2 ≤ k at hk2
    exact Nat.mul_le_mul (by omega : 1 ≤ k)
      (Nat.mul_le_mul hA (by omega : 1 ≤ k))
  have hcost := kernelCost_exp_bound hb hQ hβ.le ht.le (show 0 ≤ γ by dsimp [γ]; positivity)
    hlogQlo hlogQhi α good (fun j hj => by convert (henv j hj).1 using 1 <;> congr 1 <;> ring)
    (fun j hj => by convert (henv j hj).2 using 1 <;> congr 1 <;> ring) hmass
  exact polynomial_bilinear_decay hk2 hA hQ hdepth α good hαpos hquarter hcost

end NT0374R1ActualBilinearDecay
end

/- Source: .workspace/tmp/NT0374R1ActualShiftBoundWork.lean -/
section

namespace NT0374R1ActualShiftBound
open NT0374R1ActualBilinearDecay NT0374R1BelowSlopeParameters
open NT0374R1ActualCoefficients NT0374R1ActualTaylor NT0374R1PolynomialBilinear
open NT0374R1ProductRemainder NT0374R1BilinearCharacter Salt.Vmvt Filter
open scoped BigOperators Classical

/-- The actual phase itself, averaged over product shifts, has the same
quadratic-degree saving plus an absolutely small Taylor replacement error. -/
theorem eventually_actual_product_sum_bound {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let β : ℝ := (lam - 1) / 4
    let γ : ℝ := β / 512
    ∀ (A : ℕ), 1 ≤ A → Real.exp (-(A : ℝ)) ≤ γ / 4 →
      ∀ᶠ t : ℝ in atTop, ∀ (m : ℝ) (Q : ℕ),
        1 ≤ m → m ≤ Real.exp t → 1 ≤ Q →
        β * t / 2 ≤ Real.log Q → Real.log Q ≤ β * t →
        ‖∑ x : Fin Q, ∑ y : Fin Q,
          eR (m * NT0374Phase.phase c lam (Real.exp t + ((x : ℝ) + 1) * ((y : ℝ) + 1)))‖ ≤
          (Q : ℝ) ^ 2 * Real.exp (24 - γ * Real.log Q /
            (16 * (A : ℝ) ^ 2 * (degree c lam β t : ℝ) ^ 2)) + Real.exp (-t) := by
  let β : ℝ := (lam - 1) / 4
  let γ : ℝ := β / 512
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ8 : β < 1 / 8 := by dsimp [β]; linarith
  dsimp only
  intro A hA hdepth
  filter_upwards [eventually_actual_polynomial_bilinear_decay hc hlam hlam' A hA hdepth,
    eventually_product_shift_remainder hc hlam hlam', eventually_ge_atTop (1 : ℝ)]
    with t hpoly hrem ht1
  intro m Q hmlo hmhi hQ hlogQlo hlogQhi
  have ht : 0 < t := by linarith
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hH : (Q : ℝ) ^ 2 ≤ Real.exp (2 * β * t) := by
    have heq : (Q : ℝ) ^ 2 = Real.exp (2 * Real.log Q) := by
      rw [show (2 : ℝ) * Real.log Q = (2 : ℕ) * Real.log Q by norm_num,
        Real.exp_nat_mul, Real.exp_log hQ0]
    rw [heq]
    apply Real.exp_le_exp.mpr
    change Real.log Q ≤ β * t at hlogQhi
    linarith
  have hcard : (Q : ℝ) ^ 2 ≤ Real.exp t := hH.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hsamp : ∀ p ∈ (Finset.univ : Finset (Fin Q × Fin Q)),
      Real.exp t + ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ∈
        Set.Icc (Real.exp t) (Real.exp t + (Q : ℝ) ^ 2) := by
    intro p _
    have hx : (p.1 : ℝ) + 1 ≤ Q := by exact_mod_cast (Nat.succ_le_iff.mpr p.1.isLt)
    have hy : (p.2 : ℝ) + 1 ≤ Q := by exact_mod_cast (Nat.succ_le_iff.mpr p.2.isLt)
    have hh := mul_le_mul hx hy (by positivity) hQ0.le
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · nlinarith only [hh]
  have hh := hrem (Finset.univ : Finset (Fin Q × Fin Q))
    (fun p => Real.exp t + ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) m ((Q : ℝ) ^ 2)
    (by positivity) hH (by simpa only [abs_of_nonneg (by linarith : 0 ≤ m)] using hmhi)
    (by simpa [Fintype.card_prod, pow_two] using hcard) hsamp
  simp only [Fintype.sum_prod_type] at hh
  let S : ℂ := ∑ x : Fin Q, ∑ y : Fin Q,
    eR (m * NT0374Phase.phase c lam (Real.exp t + ((x : ℝ) + 1) * ((y : ℝ) + 1)))
  let T : ℂ := ∑ x : Fin Q, ∑ y : Fin Q, NT0374.GenericLocalization.eR
    (NT0374.GenericLocalization.localTaylor (fun x => m * NT0374Phase.phase c lam x)
      (degree c lam β t) (Real.exp t) (Real.exp t + (Q : ℝ) ^ 2)
        (Real.exp t + ((x : ℝ) + 1) * ((y : ℝ) + 1)))
  have hST : ‖S - T‖ ≤ Real.exp (-t) := hh
  have hT : ‖T‖ ≤ (Q : ℝ) ^ 2 * Real.exp (24 - γ * Real.log Q /
      (16 * (A : ℝ) ^ 2 * (degree c lam β t : ℝ) ^ 2)) := by
    dsimp [T]
    rw [norm_taylor_product_sum ht (by positivity)]
    exact hpoly m Q hmlo hmhi hQ hlogQlo hlogQhi
  have hn := norm_sub_norm_le S T
  change ‖S‖ ≤ _
  linarith only [hST, hT, hn]

end NT0374R1ActualShiftBound
end

/- Source: .workspace/tmp/NT0374R1ActualProductRateWork.lean -/
section

namespace NT0374R1ActualProductRate
open NT0374R1ActualShiftBound NT0374R1BelowSlopeParameters NT0374R1BilinearCharacter Filter
open scoped BigOperators Classical

/-- A fixed positive benchmark-rate saving for the actual product-shift sum,
uniformly over the entire local frequency and shift-length windows. -/
theorem exists_eventually_actual_product_rate {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    let β : ℝ := (lam - 1) / 4
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ (m : ℝ) (Q : ℕ),
      1 ≤ m → m ≤ Real.exp t → 1 ≤ Q →
      β * t / 2 ≤ Real.log Q → Real.log Q ≤ β * t →
      ‖∑ x : Fin Q, ∑ y : Fin Q,
        eR (m * NT0374Phase.phase c lam (Real.exp t + ((x : ℝ) + 1) * ((y : ℝ) + 1)))‖ ≤
        (Q : ℝ) ^ 2 * Real.exp (24 - d * t ^ (3 - 2 * lam)) + Real.exp (-t) := by
  let β : ℝ := (lam - 1) / 4
  let γ : ℝ := β / 512
  have hβ : 0 < β := by dsimp [β]; linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨A, hAlarge⟩ := exists_nat_gt (max (1 : ℝ) (-Real.log (γ / 4)))
  have hA1 : 1 ≤ A := by
    have hh : (1 : ℝ) ≤ A := (le_max_left _ _).trans hAlarge.le
    exact_mod_cast hh
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hdepth : Real.exp (-(A : ℝ)) ≤ γ / 4 := by
    rw [← Real.exp_log (show 0 < γ / 4 by positivity)]
    apply Real.exp_le_exp.mpr
    have hh := (le_max_right (1 : ℝ) (-Real.log (γ / 4))).trans hAlarge.le
    linarith
  let d : ℝ := γ * (β / 2) / (16 * (A : ℝ) ^ 2 * (2 * c) ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_actual_product_sum_bound hc hlam hlam' A hA1 hdepth,
    eventually_degree_parameters hc hlam hlam'] with t hsum hparams
  rcases hparams with ⟨ht1, hk2, hklo, hNmargin, hN2, hNslot⟩
  intro m Q hmlo hmhi hQ hlogQlo hlogQhi
  have ht : 0 < t := by linarith
  let k : ℕ := degree c lam β t
  have hku : (k : ℝ) ≤ (2 * c) * t ^ (lam - 1) := by
    change (((k + 1 : ℕ) : ℝ)) ≤ 2 * (c * t ^ (lam - 1)) at hN2
    push_cast at hN2
    nlinarith only [hN2]
  have hrate := NT0374R1BilinearLedger.quadratic_rate ht (show 0 < k by change 2 ≤ k at hk2; omega)
    hγ (show 0 < β / 2 by positivity) hA0 (show 0 < 2 * c by positivity) hku
  have hsaving : d * t ^ (3 - 2 * lam) ≤
      γ * Real.log Q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
    apply hrate.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hγ.le
    change β * t / 2 ≤ Real.log Q at hlogQlo
    nlinarith only [hlogQlo]
  have hh := hsum m Q hmlo hmhi hQ hlogQlo hlogQhi
  apply hh.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change _ - γ * Real.log Q / (16 * (A : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ _
  linarith only [hsaving]

end NT0374R1ActualProductRate
end

/- Source: .workspace/tmp/NT0374R1GlobalParameters.lean -/
section

namespace NT0374R1GlobalParameters
open Filter Real
open scoped BigOperators

noncomputable def cutoff (T : ℝ) : ℕ := ⌊Real.exp (3 * T / 4)⌋₊
noncomputable def shifts (β T : ℝ) : ℕ := ⌊Real.exp (5 * β * T / 8)⌋₊

/-- A single integer product-shift length works on the terminal three-quarter
logarithmic interval, with slack on both sides of its coefficient window. -/
theorem eventually_global_parameters {β : ℝ} (hβ : 0 < β) (hβ8 : β ≤ 1 / 8) :
    ∀ᶠ T : ℝ in atTop, 4 ≤ T ∧ 1 ≤ shifts β T ∧
      Real.exp (β * T / 2) ≤ (shifts β T : ℝ) ∧
      (shifts β T : ℝ) ≤ Real.exp (5 * β * T / 8) ∧
      (cutoff T : ℝ) ≤ Real.exp (3 * T / 4) ∧
      Real.exp (3 * T / 4) < (cutoff T : ℝ) + 1 ∧
      2 * (cutoff T : ℝ) ≤ Real.exp T ∧
      2 * (shifts β T : ℝ) ^ 2 ≤ Real.exp T ∧
      (shifts β T : ℝ) ^ 2 ≤ Real.exp (3 * T / 4) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (8 / β)] with T hT hTβ
  have hT0 : 0 ≤ T := by linarith
  have hβT : 8 ≤ β * T := by have hh := (div_le_iff₀ hβ).mp hTβ; nlinarith only [hh]
  have hE : 2 ≤ Real.exp (β * T / 8) := by linarith [Real.add_one_le_exp (β * T / 8)]
  have hL : 1 ≤ Real.exp (β * T / 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hX : Real.exp (5 * β * T / 8) = Real.exp (β * T / 8) * Real.exp (β * T / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfloor : Real.exp (5 * β * T / 8) < (shifts β T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQlo : Real.exp (β * T / 2) ≤ (shifts β T : ℝ) := by
    rw [hX] at hfloor
    have hh := mul_le_mul_of_nonneg_right hE (Real.exp_pos (β * T / 2)).le
    nlinarith only [hfloor, hh, hL]
  have hQ1 : 1 ≤ shifts β T := by exact_mod_cast hL.trans hQlo
  have hQhi : (shifts β T : ℝ) ≤ Real.exp (5 * β * T / 8) := Nat.floor_le (Real.exp_pos _).le
  have ha : (cutoff T : ℝ) ≤ Real.exp (3 * T / 4) := Nat.floor_le (Real.exp_pos _).le
  have hal : Real.exp (3 * T / 4) < (cutoff T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hE4 : 2 ≤ Real.exp (T / 4) := by linarith [Real.add_one_le_exp (T / 4)]
  have heT : Real.exp (3 * T / 4) * Real.exp (T / 4) = Real.exp T := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htwo : 2 * Real.exp (3 * T / 4) ≤ Real.exp T := by
    rw [← heT]
    nlinarith only [mul_le_mul_of_nonneg_left hE4 (Real.exp_pos (3 * T / 4)).le]
  have hQsq : (shifts β T : ℝ) ^ 2 ≤ Real.exp (3 * T / 4) := by
    calc
      _ ≤ (Real.exp (5 * β * T / 8)) ^ 2 := pow_le_pow_left₀ (by positivity) hQhi 2
      _ = Real.exp (5 * β * T / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hβ8 hT0, hT0]
  exact ⟨hT, hQ1, hQlo, hQhi, ha, hal, by linarith only [ha, htwo],
    by linarith only [hQsq, htwo], hQsq⟩

lemma terminal_power_lower {T t δ : ℝ} (hT : 0 ≤ T) (ht : 3 * T / 4 ≤ t)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : (1 / 2 : ℝ) * T ^ δ ≤ t ^ δ := by
  have hc : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) hδ1
  have hh := Real.rpow_le_rpow (show 0 ≤ (3 / 4 : ℝ) * T by positivity)
    (show (3 / 4 : ℝ) * T ≤ t by linarith) hδ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hT] at hh
  have hmul := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hT δ)
  nlinarith only [hh, hmul, Real.rpow_nonneg hT δ]

lemma eventually_power_error_absorbed {δ d : ℝ} (hδ : δ < 1) (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (3 * T / 4) ≤ Real.exp T * Real.exp (-d * T ^ δ) := by
  have hlarge : ∀ᶠ T : ℝ in atTop, 4 * d ≤ T ^ (1 - δ) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with T hlarge hT
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hprod : T ^ δ * T ^ (1 - δ) = T := by
    rw [← Real.rpow_add hT]
    convert Real.rpow_one T using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hT.le δ)
  rw [hprod] at hh
  nlinarith only [hh]

end NT0374R1GlobalParameters
end

/- Source: .workspace/tmp/NT0374R1ProductAverage.lean -/
section
/-!
Boundary estimate adapted from Salt/Vk/Shift.lean, commit
64d4770765f318fca91bdf686c0fa6e05535bc68.
Copyright (c) 2026 Jason Hickey. Apache 2.0. Authors: Jason Hickey, Claude.
-/
namespace NT0374R1ProductAverage
open scoped BigOperators Classical

private lemma norm_sum_Ioc_le {z : ℤ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1) (a : ℤ) (y : ℕ) :
    ‖∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n‖ ≤ (y : ℝ) := by
  have hcard : (Finset.Ioc a (a + (y : ℤ))).card = y := by rw [Int.card_Ioc]; omega
  calc ‖∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n‖
      ≤ ∑ n ∈ Finset.Ioc a (a + (y : ℤ)), ‖z n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc a (a + (y : ℤ)), (1 : ℝ) :=
        Finset.sum_le_sum (fun n _ => hz n)
    _ = (y : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

/-- **VK-SHIFT shift identity.**  A window `Ioc a (a+P)` and its `y`-shift
`Ioc (a+y) (a+P+y)` (`y ≤ P`) carry character sums differing by `≤ 2y`
(the two boundary strips of `y` unit-modulus terms). -/
theorem sum_Ioc_shift_boundary {z : ℤ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    (a : ℤ) (P y : ℕ) (hyP : y ≤ P) :
    ‖(∑ n ∈ Finset.Ioc a (a + (P : ℤ)), z n)
        - ∑ n ∈ Finset.Ioc (a + (y : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n‖ ≤ 2 * (y : ℝ) := by
  have hle_ay : a ≤ a + (y : ℤ) := le_add_of_nonneg_right (by positivity)
  have hle_yP : a + (y : ℤ) ≤ a + (P : ℤ) := by
    have : (y : ℤ) ≤ (P : ℤ) := by exact_mod_cast hyP
    linarith
  have hle_PPy : a + (P : ℤ) ≤ a + (P : ℤ) + (y : ℤ) := le_add_of_nonneg_right (by positivity)
  have splitIoc : ∀ p q r : ℤ, p ≤ q → q ≤ r →
      (∑ n ∈ Finset.Ioc p r, z n) = (∑ n ∈ Finset.Ioc p q, z n) + ∑ n ∈ Finset.Ioc q r, z n := by
    intro p q r hpq hqr
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hpq hqr,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl q))]
  have hc1 := splitIoc a (a + (y : ℤ)) (a + (P : ℤ)) hle_ay hle_yP
  have hc2 := splitIoc (a + (y : ℤ)) (a + (P : ℤ)) (a + (P : ℤ) + (y : ℤ)) hle_yP hle_PPy
  have hEq : (∑ n ∈ Finset.Ioc a (a + (P : ℤ)), z n)
        - ∑ n ∈ Finset.Ioc (a + (y : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n
      = (∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n)
        - ∑ n ∈ Finset.Ioc (a + (P : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n := by
    rw [hc1, hc2]; ring
  rw [hEq]
  have hb1 : ‖∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n‖ ≤ (y : ℝ) := norm_sum_Ioc_le hz a y
  have hb2 : ‖∑ n ∈ Finset.Ioc (a + (P : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n‖ ≤ (y : ℝ) :=
    norm_sum_Ioc_le hz (a + (P : ℤ)) y
  calc ‖(∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n)
          - ∑ n ∈ Finset.Ioc (a + (P : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n‖
      ≤ ‖∑ n ∈ Finset.Ioc a (a + (y : ℤ)), z n‖
        + ‖∑ n ∈ Finset.Ioc (a + (P : ℤ)) (a + (P : ℤ) + (y : ℤ)), z n‖ := norm_sub_le _ _
    _ ≤ (y : ℝ) + (y : ℝ) := add_le_add hb1 hb2
    _ = 2 * (y : ℝ) := by ring


lemma shift_window_sum (z : ℤ → ℂ) (a h : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + h)) =
      ∑ n ∈ Finset.Ioc (a + h) (a + (N : ℤ) + h), z n := by
  rw [← Finset.map_add_right_Ioc a (a + (N : ℤ)) h, Finset.sum_map]
  rfl

lemma sum_shift_difference {z : ℤ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    (a : ℤ) (N h : ℕ) (hh : h ≤ N) :
    ‖(∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z n) -
      ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + (h : ℤ))‖ ≤ 2 * (h : ℝ) := by
  rw [shift_window_sum]
  exact sum_Ioc_shift_boundary hz a N h hh

/-- Elementary averaging over product shifts. No logarithmic transfer loss
is incurred because the maximum shift is a small power of the interval size. -/
theorem product_average {z : ℤ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    (a : ℤ) (N Q : ℕ) (hQN : Q ^ 2 ≤ N) (B : ℝ)
    (hB : ∀ n ∈ Finset.Ioc a (a + (N : ℤ)),
      ‖∑ x : Fin Q, ∑ y : Fin Q, z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))‖ ≤ B) :
    (Q : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z n‖ ≤
      (N : ℝ) * B + 2 * (Q : ℝ) ^ 4 := by
  let S : ℂ := ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z n
  let T : ℂ := ∑ x : Fin Q, ∑ y : Fin Q,
    ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))
  have hshift (x y : Fin Q) :
      ‖S - ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))‖ ≤
        2 * (Q : ℝ) ^ 2 := by
    have hxy : ((x : ℕ) + 1) * ((y : ℕ) + 1) ≤ Q ^ 2 := by
      have hh := Nat.mul_le_mul (Nat.succ_le_iff.mpr x.isLt) (Nat.succ_le_iff.mpr y.isLt)
      nlinarith only [hh]
    have hh := sum_shift_difference hz a N _ (hxy.trans hQN)
    change ‖S - ∑ n ∈ Finset.Ioc a (a + (N : ℤ)),
      z (n + (((x : ℕ) + 1) * ((y : ℕ) + 1) : ℕ))‖ ≤ _ at hh
    have hxyR : (((x : ℕ) + 1 : ℕ) : ℝ) * (((y : ℕ) + 1 : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by
      exact_mod_cast hxy
    push_cast at hh hxyR ⊢
    exact hh.trans (by nlinarith only [hxyR])
  have hdiff : ‖(Q : ℂ) ^ 2 * S - T‖ ≤ 2 * (Q : ℝ) ^ 4 := by
    have heq : (Q : ℂ) ^ 2 * S - T =
        ∑ x : Fin Q, ∑ y : Fin Q, (S -
          ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, T]
      ring
    rw [heq]
    calc
      _ ≤ ∑ x : Fin Q, ∑ y : Fin Q, ‖S -
          ∑ n ∈ Finset.Ioc a (a + (N : ℤ)), z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => norm_sum_le _ _))
      _ ≤ ∑ _x : Fin Q, ∑ _y : Fin Q, 2 * (Q : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.sum_le_sum (fun y _ => hshift x y)
      _ = _ := by simp; ring
  have hT : ‖T‖ ≤ (N : ℝ) * B := by
    have heq : T = ∑ n ∈ Finset.Ioc a (a + (N : ℤ)),
        ∑ x : Fin Q, ∑ y : Fin Q, z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1)) := by
      dsimp [T]
      calc
        _ = ∑ x : Fin Q, ∑ n ∈ Finset.Ioc a (a + (N : ℤ)),
            ∑ y : Fin Q, z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    rw [heq]
    calc
      _ ≤ ∑ n ∈ Finset.Ioc a (a + (N : ℤ)),
          ‖∑ x : Fin Q, ∑ y : Fin Q, z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc a (a + (N : ℤ)), B := Finset.sum_le_sum hB
      _ = _ := by simp [Int.card_Ioc]
  have hnorm : ‖(Q : ℂ) ^ 2 * S‖ = (Q : ℝ) ^ 2 * ‖S‖ := by
    rw [norm_mul, norm_pow]
    simp
  rw [← hnorm]
  have hh := norm_add_le T ((Q : ℂ) ^ 2 * S - T)
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add hT hdiff)

end NT0374R1ProductAverage
end

/- Source: .workspace/tmp/NT0374R1GlobalSumWork.lean -/
section

namespace NT0374R1GlobalSum
open NT0374R1ActualProductRate NT0374R1GlobalParameters NT0374R1BilinearCharacter Filter
open scoped BigOperators Classical

/-- The actual exponential sum satisfies the benchmark decay uniformly for
positive real frequencies up to sqrt(P), for every sufficiently large P. -/
theorem exists_eventually_global_sum {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hlam' : lam < 3 / 2) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ P : ℕ in atTop, ∀ m : ℝ,
      1 ≤ m → m ≤ Real.exp (Real.log P / 2) →
      ‖∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ), eR (m * NT0374Phase.phase c lam (n : ℝ))‖ ≤
        (Real.exp 24 + 4) * (P : ℝ) * Real.exp (-d * (Real.log P) ^ (3 - 2 * lam)) := by
  let β : ℝ := (lam - 1) / 4
  let δ : ℝ := 3 - 2 * lam
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ8 : β ≤ 1 / 8 := by dsimp [β]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨d, hd, hrate⟩ := exists_eventually_actual_product_rate hc hlam hlam'
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hrate
  have hlogNat : Tendsto (fun P : ℕ => Real.log P) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [hlogNat.eventually (eventually_global_parameters hβ hβ8),
    hlogNat.eventually (eventually_power_error_absorbed hδ1 (show 0 < d / 2 by positivity)),
    hlogNat.eventually (eventually_ge_atTop (4 * T0 / 3)), eventually_ge_atTop (1 : ℕ)]
    with P hp he hTlarge hP
  rcases hp with ⟨hT4, hQ1, hQlo, hQhi, ha, hal, h2a, h2Q, hQs⟩
  intro m hmlo hmhi
  let T : ℝ := Real.log P
  let a : ℕ := cutoff T
  let Q : ℕ := shifts β T
  let N : ℕ := P - a
  let z : ℤ → ℂ := fun n => eR (m * NT0374Phase.phase c lam (n : ℝ))
  let V : ℝ := Real.exp (3 * T / 4)
  let E : ℝ := Real.exp (24 - (d / 2) * T ^ δ)
  let F : ℝ := Real.exp (-(3 * T / 4))
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hT0pos : 0 ≤ T := by change 4 ≤ T at hT4; linarith
  have heT : Real.exp T = (P : ℝ) := Real.exp_log hP0
  change 1 ≤ Q at hQ1
  change Real.exp (β * T / 2) ≤ (Q : ℝ) at hQlo
  change (Q : ℝ) ≤ Real.exp (5 * β * T / 8) at hQhi
  change (a : ℝ) ≤ V at ha
  change V < (a : ℝ) + 1 at hal
  change 2 * (a : ℝ) ≤ Real.exp T at h2a
  change 2 * (Q : ℝ) ^ 2 ≤ Real.exp T at h2Q
  change (Q : ℝ) ^ 2 ≤ V at hQs
  rw [heT] at h2a h2Q he
  have haP : a ≤ P := by
    have hh : (a : ℝ) ≤ P := by nlinarith only [h2a, (show (0 : ℝ) ≤ a by positivity)]
    exact_mod_cast hh
  have hNcast : (N : ℝ) = (P : ℝ) - a := Nat.cast_sub haP
  have hEnd : (a : ℤ) + (N : ℤ) = P := by
    dsimp [N]
    omega
  have hNle : (N : ℝ) ≤ P := by rw [hNcast]; linarith only [show (0 : ℝ) ≤ a by positivity]
  have hQN : Q ^ 2 ≤ N := by
    have hh : (Q : ℝ) ^ 2 ≤ N := by rw [hNcast]; nlinarith only [h2a, h2Q]
    exact_mod_cast hh
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQsq1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    nlinarith only [hh, sq_nonneg ((Q : ℝ) - 1)]
  have hB (n : ℤ) (hn : n ∈ Finset.Ioc (a : ℤ) ((a : ℤ) + N)) :
      ‖∑ x : Fin Q, ∑ y : Fin Q, z (n + ((x : ℕ) + 1) * ((y : ℕ) + 1))‖ ≤
        (Q : ℝ) ^ 2 * E + F := by
    have hni := Finset.mem_Ioc.mp hn
    have hnlow : (a : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show (a : ℤ) + 1 ≤ n by omega)
    have hnhigh : (n : ℝ) ≤ P := by
      have hh : n ≤ (P : ℤ) := by omega
      exact_mod_cast hh
    have hnV : V ≤ (n : ℝ) := hal.le.trans hnlow
    have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hnV
    have htl : 3 * T / 4 ≤ Real.log (n : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hnV
    have htu : Real.log (n : ℝ) ≤ T := Real.log_le_log hn0 hnhigh
    have hthresh : T0 ≤ Real.log (n : ℝ) := by
      change 4 * T0 / 3 ≤ T at hTlarge
      linarith
    have hmN : m ≤ Real.exp (Real.log (n : ℝ)) := by
      rw [Real.exp_log hn0]
      apply hmhi.trans
      apply le_trans _ hnV
      apply Real.exp_le_exp.mpr
      nlinarith only [hT0pos]
    have hloglo : β * Real.log (n : ℝ) / 2 ≤ Real.log Q := by
      have hh : β * T / 2 ≤ Real.log Q := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hQlo
      nlinarith only [hh, mul_le_mul_of_nonneg_left htu hβ.le]
    have hloghi : Real.log Q ≤ β * Real.log (n : ℝ) := by
      have hh : Real.log Q ≤ 5 * β * T / 8 := by
        simpa only [Real.log_exp] using Real.log_le_log hQ0 hQhi
      have hmul := mul_le_mul_of_nonneg_left htl hβ.le
      have hβT : 0 ≤ β * T := mul_nonneg hβ.le hT0pos
      nlinarith only [hh, hmul, hβT]
    have hh := hT0 (Real.log (n : ℝ)) hthresh m Q hmlo hmN hQ1 hloglo hloghi
    rw [Real.exp_log hn0] at hh
    have hpower := terminal_power_lower hT0pos htl hδ.le hδ1.le
    have hmain : Real.exp (24 - d * (Real.log (n : ℝ)) ^ δ) ≤ E := by
      apply Real.exp_le_exp.mpr
      change _ ≤ 24 - (d / 2) * T ^ δ
      nlinarith only [mul_le_mul_of_nonneg_left hpower hd.le]
    have herr : Real.exp (-Real.log (n : ℝ)) ≤ F :=
      Real.exp_le_exp.mpr (by linarith only [htl])
    have hbound := hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left hmain (sq_nonneg (Q : ℝ))) herr)
    simpa only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_one] using hbound
  have havg := NT0374R1ProductAverage.product_average (fun n => by dsimp [z]; simp)
    (a : ℤ) N Q hQN ((Q : ℝ) ^ 2 * E + F) hB
  rw [hEnd] at havg
  have hNF : (N : ℝ) * F ≤ V := by
    calc
      _ ≤ (P : ℝ) * F := mul_le_mul_of_nonneg_right hNle (Real.exp_pos _).le
      _ = Real.exp (T / 4) := by
        rw [← heT]
        dsimp [F]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ V := Real.exp_le_exp.mpr (by linarith only [hT0pos])
  have hNE : (N : ℝ) * E ≤ (P : ℝ) * E :=
    mul_le_mul_of_nonneg_right hNle (Real.exp_pos _).le
  have hterm : ‖∑ n ∈ Finset.Ioc (a : ℤ) (P : ℤ), z n‖ ≤ (P : ℝ) * E + 3 * V := by
    apply (mul_le_mul_iff_right₀ (show 0 < (Q : ℝ) ^ 2 by positivity)).mp
    have hscale := mul_le_mul_of_nonneg_left hNE (sq_nonneg (Q : ℝ))
    have hQscale := mul_le_mul_of_nonneg_left hQs (sq_nonneg (Q : ℝ))
    have hVscale := mul_le_mul_of_nonneg_right hQsq1 (Real.exp_pos (3 * T / 4)).le
    nlinarith only [havg, hNF, hscale, hQscale, hVscale]
  have hinit : ‖∑ n ∈ Finset.Ioc (0 : ℤ) (a : ℤ), z n‖ ≤ V := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc (0 : ℤ) (a : ℤ), ‖z n‖ := norm_sum_le _ _
      _ = (a : ℝ) := by simp [z, Int.card_Ioc]
      _ ≤ V := ha
  have hsplit : (∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ), z n) =
      (∑ n ∈ Finset.Ioc (0 : ℤ) (a : ℤ), z n) +
        ∑ n ∈ Finset.Ioc (a : ℤ) (P : ℤ), z n := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (show (0 : ℤ) ≤ a by positivity)
      (show (a : ℤ) ≤ P by exact_mod_cast haP),
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl (a : ℤ)))]
  have hfull : ‖∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ), z n‖ ≤ (P : ℝ) * E + 4 * V := by
    rw [hsplit]
    have hh := (norm_add_le _ _).trans (add_le_add hinit hterm)
    nlinarith only [hh]
  have hE : E = Real.exp 24 * Real.exp (-(d / 2) * T ^ δ) := by
    dsimp [E]
    rw [sub_eq_add_neg, Real.exp_add]
    congr 1
    ring
  rw [hE] at hfull
  change V ≤ (P : ℝ) * Real.exp (-(d / 2) * T ^ δ) at he
  change ‖∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ), z n‖ ≤
    (Real.exp 24 + 4) * (P : ℝ) * Real.exp (-(d / 2) * T ^ δ)
  nlinarith only [hfull, he]

end NT0374R1GlobalSum
end

/- Source: .workspace/tmp/NT0374R1TargetWork.lean -/
section

namespace NT0374R1TargetSupport
open NT0374R1BilinearCharacter Filter
open scoped BigOperators Classical ComplexConjugate

lemma sum_nat_eq_sum_int (P : ℕ) (f : ℤ → ℂ) :
    (∑ r ∈ Finset.Icc 1 P, f (r : ℤ)) = ∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ), f n := by
  apply Finset.sum_bij (fun (r : ℕ) _ => (r : ℤ))
  · intro r hr
    have hh := Finset.mem_Icc.mp hr
    apply Finset.mem_Ioc.mpr
    constructor <;> exact_mod_cast (by omega : _)
  · intro r hr s hs heq
    exact_mod_cast heq
  · intro n hn
    have hh := Finset.mem_Ioc.mp hn
    have hn0 : 0 ≤ n := by omega
    have hncast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    refine ⟨n.toNat, ?_, hncast⟩
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro r hr
    rfl

lemma norm_sum_abs_frequency {ι : Type*} (B : Finset ι) (f : ι → ℝ) (m : ℝ) :
    ‖∑ n ∈ B, eR (m * f n)‖ = ‖∑ n ∈ B, eR (|m| * f n)‖ := by
  by_cases hm : 0 ≤ m
  · simp only [abs_of_nonneg hm]
  have hmneg : m < 0 := lt_of_not_ge hm
  have heq : (∑ n ∈ B, eR (m * f n)) = conj (∑ n ∈ B, eR (|m| * f n)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [conj_eR, abs_of_neg hmneg]
    congr 1
    ring
  rw [heq, Complex.norm_conj]

lemma int_frequency_one_le_abs {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  rcases lt_or_gt_of_ne hm with hn | hp
  · have hh : m ≤ -1 := by omega
    have hhR : (m : ℝ) ≤ -1 := by exact_mod_cast hh
    rw [abs_of_neg (by linarith : (m : ℝ) < 0)]
    linarith
  · have hh : 1 ≤ m := by omega
    have hhR : (1 : ℝ) ≤ m := by exact_mod_cast hh
    rw [abs_of_pos (by linarith : (0 : ℝ) < m)]
    exact hhR

theorem eventually_frequency_le_sqrt {delta : ℝ} (hdelta : delta < 1) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℤ,
      |(m : ℝ)| < Real.exp ((Real.log P) ^ delta) →
      |(m : ℝ)| ≤ Real.exp (Real.log P / 2) := by
  have hlogNat : Tendsto (fun P : ℕ => Real.log P) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ t : ℝ in atTop, 2 ≤ t ^ (1 - delta) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - delta)).eventually
      (eventually_ge_atTop 2)
  filter_upwards [hlogNat.eventually hlarge,
    hlogNat.eventually (eventually_gt_atTop (0 : ℝ))] with P hlarge ht
  intro m hm
  have hprod : (Real.log P) ^ delta * (Real.log P) ^ (1 - delta) = Real.log P := by
    rw [← Real.rpow_add ht]
    convert Real.rpow_one (Real.log P) using 1 <;> ring
  have hp : (Real.log P) ^ delta ≤ Real.log P / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlarge
      (show 0 ≤ (Real.log P) ^ delta by positivity)
    rw [hprod] at hmul
    linarith
  exact hm.le.trans (Real.exp_le_exp.mpr hp)

end NT0374R1TargetSupport

namespace PanPan_P337_Ex19
namespace PanPan.FoundationsAnalyticNT
open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
namespace P337_Ex19

open NT0374R1TargetSupport

/-- Pan--Pan P337 Ex19, with the exact benchmark signature. -/
theorem statement (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ) (hlam : 1 < lam ∧ lam < 3 / 2)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀ ∧ ε₀ < 3 - 2 * lam) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (m : ℤ) (P : ℕ), m ≠ 0 → 1 ≤ P →
      |(m : ℝ)| < Real.exp ((Real.log P) ^ (3 - 2 * lam - ε₀)) →
      ‖∑ r ∈ Finset.Icc 1 P, e ((m : ℝ) * Real.exp (c₀ * (Real.log r) ^ lam))‖ ≤
        c₁ * (P : ℝ) * Real.exp (-c₂ * (Real.log P) ^ (3 - 2 * lam)) := by
  obtain ⟨d, hd, hglobal⟩ := NT0374R1GlobalSum.exists_eventually_global_sum hc₀ hlam.1 hlam.2
  have hfreq := eventually_frequency_le_sqrt (show 3 - 2 * lam - ε₀ < 1 by linarith [hlam.1, hε₀.1])
  obtain ⟨P0, hP0⟩ := eventually_atTop.1 (hglobal.and hfreq)
  let M : ℕ := max 1 P0
  let C : ℝ := Real.exp 24 + 4
  let K : ℝ := Real.exp (d * (Real.log M) ^ (3 - 2 * lam))
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := Real.exp_pos _
  refine ⟨C + K, d, by positivity, hd, ?_⟩
  intro m P hm hP hmrange
  have hP0R : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hnorm : ‖∑ r ∈ Finset.Icc 1 P, e ((m : ℝ) * Real.exp (c₀ * (Real.log r) ^ lam))‖ =
      ‖∑ n ∈ Finset.Ioc (0 : ℤ) (P : ℤ),
        NT0374R1BilinearCharacter.eR (|(m : ℝ)| * NT0374Phase.phase c₀ lam (n : ℝ))‖ := by
    change ‖∑ r ∈ Finset.Icc 1 P,
      NT0374R1BilinearCharacter.eR ((m : ℝ) * NT0374Phase.phase c₀ lam (r : ℝ))‖ = _
    have heq := sum_nat_eq_sum_int P
      (fun n : ℤ => NT0374R1BilinearCharacter.eR ((m : ℝ) * NT0374Phase.phase c₀ lam (n : ℝ)))
    simp only [Int.cast_natCast] at heq
    rw [heq]
    exact norm_sum_abs_frequency _ _ _
  by_cases hlarge : M ≤ P
  · have hp0 : P0 ≤ P := (le_max_right 1 P0).trans hlarge
    have hh := (hP0 P hp0).1 |(m : ℝ)| (int_frequency_one_le_abs hm) ((hP0 P hp0).2 m hmrange)
    rw [hnorm]
    apply hh.trans
    have hc : C ≤ C + K := by linarith only [hK]
    change C * (P : ℝ) * Real.exp (-d * (Real.log P) ^ (3 - 2 * lam)) ≤ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hP0R.le) (Real.exp_pos _).le
  · have hPM : P ≤ M := by omega
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast hP)
    have hlogPM : Real.log P ≤ Real.log M := Real.log_le_log hP0R (by exact_mod_cast hPM)
    have hpow : (Real.log P) ^ (3 - 2 * lam) ≤ (Real.log M) ^ (3 - 2 * lam) :=
      Real.rpow_le_rpow hlogP hlogPM (by linarith [hlam.2])
    have hone : 1 ≤ K * Real.exp (-d * (Real.log P) ^ (3 - 2 * lam)) := by
      dsimp [K]
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hpow hd.le]
    have hbound : ‖∑ r ∈ Finset.Icc 1 P, e ((m : ℝ) * Real.exp (c₀ * (Real.log r) ^ lam))‖ ≤ (P : ℝ) := by
      calc
        _ ≤ ∑ r ∈ Finset.Icc 1 P, ‖e ((m : ℝ) * Real.exp (c₀ * (Real.log r) ^ lam))‖ := norm_sum_le _ _
        _ = _ := by
          have he (x : ℝ) : ‖e x‖ = 1 := NT0374R1BilinearCharacter.norm_eR x
          simp only [he, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          norm_num
    apply hbound.trans
    have hh := mul_le_mul_of_nonneg_left hone hP0R.le
    have hCK : K ≤ C + K := by linarith only [hC]
    have hscale := mul_le_mul_of_nonneg_right hCK
      (show 0 ≤ (P : ℝ) * Real.exp (-d * (Real.log P) ^ (3 - 2 * lam)) by positivity)
    nlinarith only [hh, hscale]

end P337_Ex19
end PanPan.FoundationsAnalyticNT
end PanPan_P337_Ex19

end

#print axioms PanPan_P337_Ex19.PanPan.FoundationsAnalyticNT.P337_Ex19.statement
