/- @problem
id:          NT-0331
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 3.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_3_4.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/340
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- ═══════════════ II.(3.4) Approximation Theorem — pairwise-inequivalent valuations, simultaneous approximation ═══════════════ -/

namespace II_3_4

open Filter Topology

/-- Neukirch II.(3.4), Approximation Theorem.

We model a valuation in the sense of (3.1) as a real-valued `AbsoluteValue K ℝ`
(nonnegativity with `|x| = 0 ↔ x = 0`, multiplicativity, and the triangle
inequality are exactly the `AbsoluteValue` axioms).

Neukirch's standing convention in Chapter II §3 tacitly excludes the *trivial*
valuation; we record this faithfully via `(v i).IsNontrivial` for each `i`
(`IsNontrivial v ↔ v ≠ AbsoluteValue.trivial`). This is not an extra strengthening
hypothesis: under Neukirch's conventions all the `| |ᵢ` are nontrivial, and indeed
without it the statement is false (a trivial `| |ᵢ` forces `x = aᵢ` exactly).

'Pairwise inequivalent' (3.2)/(3.3) is encoded as `¬ (v i).IsEquiv (v j)` for `i ≠ j`;
by `AbsoluteValue.isEquiv_iff_lt_one_iff` this `IsEquiv` is exactly Neukirch's
characterization `|x|ᵢ < 1 ↔ |x|ⱼ < 1`. The finite family of valuations is indexed
by a `Fintype ι` (corresponding to `i = 1, … , n`).

The conclusion asserts a single `x : K` with `|x − aᵢ|ᵢ < ε` for all `i`. -/
theorem statement {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ)
    (h_ineq : ∀ i j : ι, i ≠ j → ¬ (v i).IsEquiv (v j))
    (h_nontriv : ∀ i : ι, (v i).IsNontrivial)
    (a : ι → K) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : K, ∀ i : ι, (v i) (x - a i) < ε := by
  classical
  let hdiv := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := v) h_nontriv (fun i j hij ↦ h_ineq i j hij)
  let b : ι → K := fun i ↦ Classical.choose (hdiv i)
  have hb (i : ι) : 1 < (v i) (b i) ∧ ∀ j ≠ i, (v j) (b i) < 1 :=
    Classical.choose_spec (hdiv i)
  let q (j : ι) (n : ℕ) : K := 1 / (1 + b j ^ n)
  let X (n : ℕ) : K := Finset.univ.sum (fun j ↦ a j * (1 - q j n))
  have hq_zero (i : ι) :
      Tendsto (fun n : ℕ ↦ WithAbs.toAbs (v i) (q i n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    simpa [WithAbs.norm_toAbs_eq, q] using
      (AbsoluteValue.tendsto_div_one_add_pow_nhds_zero (v := v i) (ha := (hb i).1))
  have hq_one (i j : ι) (hij : j ≠ i) :
      Tendsto (fun n : ℕ ↦ WithAbs.toAbs (v i) (q j n)) atTop (𝓝 1) := by
    simpa [q] using WithAbs.tendsto_one_div_one_add_pow_nhds_one
      (v := v i) (ha := (hb j).2 i hij.symm)
  have hX (i : ι) :
      Tendsto (fun n : ℕ ↦ WithAbs.toAbs (v i) (X n)) atTop
        (𝓝 (WithAbs.toAbs (v i) (a i))) := by
    have hterm (j : ι) :
        Tendsto (fun n : ℕ ↦ WithAbs.toAbs (v i) (a j) *
          (1 - WithAbs.toAbs (v i) (q j n))) atTop
          (𝓝 (if j = i then WithAbs.toAbs (v i) (a j) else 0)) := by
      by_cases hji : j = i
      · subst j
        have hone : Tendsto (fun _ : ℕ ↦ (1 : WithAbs (v i))) atTop (𝓝 1) :=
          tendsto_const_nhds
        have hf : Tendsto (fun n : ℕ ↦ (1 : WithAbs (v i)) -
            WithAbs.toAbs (v i) (q i n)) atTop (𝓝 1) := by
          simpa using hone.sub (hq_zero i)
        have ha : Tendsto (fun _ : ℕ ↦ WithAbs.toAbs (v i) (a i)) atTop
            (𝓝 (WithAbs.toAbs (v i) (a i))) := tendsto_const_nhds
        convert ha.mul hf using 1
        · congr 1
          simpa only [if_pos rfl] using (mul_one (WithAbs.toAbs (v i) (a i))).symm
      · have hf : Tendsto (fun n : ℕ ↦ (1 : WithAbs (v i)) -
            WithAbs.toAbs (v i) (q j n)) atTop (𝓝 0) := by
          have hone : Tendsto (fun _ : ℕ ↦ (1 : WithAbs (v i))) atTop (𝓝 1) :=
            tendsto_const_nhds
          simpa using hone.sub (hq_one i j hji)
        simpa [hji] using tendsto_const_nhds.mul hf
    have hsum := tendsto_finset_sum (s := Finset.univ) (fun j _ ↦ hterm j)
    have heq : (fun n ↦ WithAbs.toAbs (v i) (X n)) =
        (fun n ↦ ∑ j : ι, WithAbs.toAbs (v i) (a j) *
          (1 - WithAbs.toAbs (v i) (q j n))) := by
      funext n
      change (WithAbs.equiv (v i)).symm (X n) =
        Finset.univ.sum (fun j : ι ↦ WithAbs.toAbs (v i) (a j) *
          (1 - WithAbs.toAbs (v i) (q j n)))
      exact RingEquiv.map_sum (WithAbs.equiv (v i)).symm
        (fun j : ι ↦ a j * (1 - q j n)) Finset.univ
    rw [heq]
    simpa using hsum
  have herr (i : ι) :
      Tendsto (fun n : ℕ ↦ (v i) (X n - a i)) atTop (𝓝 0) := by
    have ha : Tendsto (fun _ : ℕ ↦ WithAbs.toAbs (v i) (a i)) atTop
        (𝓝 (WithAbs.toAbs (v i) (a i))) := tendsto_const_nhds
    have h := (hX i).sub ha
    have h' : Tendsto (fun n : ℕ ↦ WithAbs.toAbs (v i) (X n - a i)) atTop (𝓝 0) := by
      simpa using h
    have hn := (tendsto_zero_iff_norm_tendsto_zero).1 h'
    simpa [WithAbs.norm_toAbs_eq] using hn
  have hev (i : ι) : ∀ᶠ n : ℕ in atTop, (v i) (X n - a i) < ε := by
    exact (herr i).eventually (Iio_mem_nhds hε)
  choose N hN using fun i ↦ Filter.eventually_atTop.1 (hev i)
  let n := Finset.univ.sup N
  refine ⟨X n, fun i ↦ ?_⟩
  exact hN i n (Finset.le_sup (Finset.mem_univ i))

end II_3_4
