/- @problem
id:          NT-0015
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex9.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/24
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.9 -/
namespace Apostol_Ch13_Ex9

/-- Exercise 9 (a).  Assume `L(s,χ)` has a zero of order `m ≥ 1` at `s = 1 + it`.
Then for this `t`,
`(L'/L)(σ+it,χ) = m/(σ-1) + O(1)` as `σ → 1+`.

In LaTeX:
`\frac{L'}{L}(\sigma+it,\chi)=\frac{m}{\sigma-1}+O(1)\quad(\sigma\to 1^{+}).`

The `O(1)` remainder is encoded by the existence of a uniform bound `C` on the
difference, valid eventually as `σ → 1+` (i.e. on `nhdsWithin 1 (Ioi 1)`).

(Apostol Ch.13, Ex. 9(a)) -/
theorem statement_a (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (t : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hz : analyticOrderAt (fun s => DirichletCharacter.LFunction χ s)
            (1 + t * Complex.I) = (m : ℕ∞)) :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
      ‖logDeriv (fun s => DirichletCharacter.LFunction χ s) (σ + t * Complex.I)
          - (m : ℂ) / ((σ : ℂ) - 1)‖ ≤ C := by
  classical
  let f : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ s
  let z : ℂ := 1 + t * Complex.I
  have hf : AnalyticAt ℂ f z := by
    by_contra hna
    have hzero : analyticOrderAt f z = 0 := analyticOrderAt_of_not_analyticAt hna
    have hmcast : (m : ℕ∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
    have hzero' : analyticOrderAt (fun s => DirichletCharacter.LFunction χ s)
        (1 + t * Complex.I) = 0 := by simpa [f, z] using hzero
    exact hmcast (hz.symm.trans hzero')
  obtain ⟨g, hg, hg0, hfactor⟩ := (hf.analyticOrderAt_eq_natCast).mp hz
  let p : ℂ → ℂ := fun w => (w - z) ^ m
  let u : ℂ → ℂ := fun w => p w * g w
  have hfactor' : f =ᶠ[nhds z] u := by
    filter_upwards [hfactor] with w hw
    simpa [f, p, u, smul_eq_mul] using hw
  have hderiv := hfactor'.deriv
  have hgan := hg.eventually_analyticAt
  have hgne : ∀ᶠ w : ℂ in nhds z, g w ≠ 0 := hg.continuousAt.eventually_ne hg0
  let q : ℂ → ℂ := fun w => deriv g w / g w
  have hq : ContinuousAt q z := by
    change ContinuousAt (fun w : ℂ => deriv g w / g w) z
    exact hg.deriv.continuousAt.div hg.continuousAt hg0
  have hcurve : Tendsto (fun σ : ℝ => (σ : ℂ) + t * Complex.I)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds z) := by
    have hid : Tendsto (fun σ : ℝ => (σ : ℂ))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [z] using hid.add_const (t * Complex.I)
  have hclose : ∀ᶠ w : ℂ in nhds z, ‖q w - q z‖ < 1 := by
    have hconst : ContinuousAt (fun _ : ℂ => q z) z := continuousAt_const
    have hdiff : Tendsto (fun w : ℂ => q w - q z) (nhds z) (nhds (0 : ℂ)) := by
      simpa using (hq.sub hconst).tendsto
    have htend := hdiff.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
    filter_upwards [htend] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hσgt : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < σ := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hσ
  have hbound : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      ‖q ((σ : ℂ) + t * Complex.I)‖ ≤ ‖q z‖ + 1 := by
    have hclose' := hcurve.eventually hclose
    filter_upwards [hclose', hσgt] with σ hσ hσgt'
    have htri := norm_le_norm_sub_add (q ((σ : ℂ) + t * Complex.I)) (q z)
    have hlt : ‖q ((σ : ℂ) + t * Complex.I)‖ < 1 + ‖q z‖ := by
      calc
        ‖q ((σ : ℂ) + t * Complex.I)‖
            ≤ ‖q ((σ : ℂ) + t * Complex.I) - q z‖ + ‖q z‖ := htri
        _ < 1 + ‖q z‖ := by linarith
    exact hlt.le.trans_eq (by ring)
  have hformula : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      logDeriv f ((σ : ℂ) + t * Complex.I) -
        (m : ℂ) / ((σ : ℂ) - 1) = q ((σ : ℂ) + t * Complex.I) := by
    have hfactor'' := hcurve.eventually hfactor'
    have hderiv' := hcurve.eventually hderiv
    have hgan' := hcurve.eventually hgan
    have hgne' := hcurve.eventually hgne
    filter_upwards [hfactor'', hderiv', hgan', hgne', hσgt] with σ hfσ hdσ hgaσ hgnσ hσ
    let w : ℂ := (σ : ℂ) + t * Complex.I
    have hwz : w ≠ z := by
      intro h
      have heq : σ = 1 := by simpa [w, z] using congrArg Complex.re h
      linarith
    have hp : p w ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hwz)
    have hdp : DifferentiableAt ℂ p w := by fun_prop
    have hdg : DifferentiableAt ℂ g w := hgaσ.differentiableAt
    have hpow : logDeriv p w = (m : ℂ) / (w - z) := by
      simpa [p] using
        (logDeriv_comp (f := fun v : ℂ => v ^ m) (g := fun v : ℂ => v - z) (x := w)
          (by fun_prop) (by fun_prop))
    have hlog : logDeriv f w = (m : ℂ) / (w - z) + q w := by
      calc
        logDeriv f w = deriv f w / f w := logDeriv_apply f w
        _ = deriv u w / u w := by rw [hdσ, hfσ]
        _ = logDeriv u w := (logDeriv_apply u w).symm
        _ = logDeriv p w + logDeriv g w :=
          logDeriv_mul w hp hgnσ hdp hdg
        _ = (m : ℂ) / (w - z) + q w := by rw [hpow]; rfl
    have hwsub : w - z = (σ : ℂ) - 1 := by
      dsimp [w, z]
      ring
    rw [hlog, hwsub]
    ring
  refine ⟨‖q z‖ + 1, ?_⟩
  filter_upwards [hformula, hbound] with σ hσ hboundσ
  rw [hσ]
  exact hboundσ

/-- Exercise 9 (b).  Under the hypotheses of Exercise 9, there exists an integer
`r ≥ 0` such that
`(L'/L)(σ+2it,χ²) = r/(σ-1) + O(1)` as `σ → 1+`,
except when `χ² = χ₁` and `t = 0`.

In LaTeX:
`\frac{L'}{L}(\sigma+2it,\chi^{2})=\frac{r}{\sigma-1}+O(1)\quad(\sigma\to 1^{+}),`
for some integer `r\ge 0`, provided not (`\chi^{2}=\chi_{1}` and `t=0`).

The exceptional case is excluded by the hypothesis `hexc : ¬ (χ ^ 2 = 1 ∧ t = 0)`
(`χ ^ 2 = 1` is `χ² = χ₁`, the principal character mod `k`).  The `O(1)`
remainder is encoded by the existence of a uniform bound `C` valid eventually as
`σ → 1+`.

(Apostol Ch.13, Ex. 9(b)) -/
theorem statement_b (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (t : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hz : analyticOrderAt (fun s => DirichletCharacter.LFunction χ s)
            (1 + t * Complex.I) = (m : ℕ∞))
    (hexc : ¬ (χ ^ 2 = 1 ∧ t = 0)) :
    ∃ r : ℕ, ∃ C : ℝ, ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
      ‖logDeriv (fun s => DirichletCharacter.LFunction (χ ^ 2) s)
            (σ + 2 * t * Complex.I)
          - (r : ℂ) / ((σ : ℂ) - 1)‖ ≤ C := by
  classical
  let ψ := χ ^ 2
  let z : ℂ := 1 + 2 * t * Complex.I
  have hzre : z.re = 1 := by simp [z]
  have hψz : ψ ≠ 1 ∨ z ≠ 1 := by
    by_cases hψ : ψ = 1
    · right
      intro hz
      have him := congrArg Complex.im hz
      have ht : t = 0 := by simpa [z] using him
      exact hexc ⟨hψ, ht⟩
    · exact Or.inl hψ
  have hne : DirichletCharacter.LFunction ψ z ≠ 0 :=
    ψ.LFunction_ne_zero_of_re_eq_one hzre hψz
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) z := by
    by_cases hψ : ψ = 1
    · have hz : z ≠ 1 := hψz.resolve_left (by simp [hψ])
      have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) ({1}ᶜ : Set ℂ) :=
        DifferentiableOn.analyticOnNhd
          (fun w hw => (ψ.differentiableAt_LFunction w
            (Or.inl (by simpa using hw))).differentiableWithinAt)
          isOpen_compl_singleton
      exact hAn z (by simpa using hz)
    · have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Set.univ : Set ℂ) :=
        DifferentiableOn.analyticOnNhd
          (fun w _ => (ψ.differentiableAt_LFunction w (Or.inr hψ)).differentiableWithinAt)
          isOpen_univ
      exact hAn z (Set.mem_univ z)
  let q : ℂ → ℂ := fun w => deriv (DirichletCharacter.LFunction ψ) w /
      DirichletCharacter.LFunction ψ w
  have hq : ContinuousAt q z := by
    change ContinuousAt (fun w : ℂ => deriv (DirichletCharacter.LFunction ψ) w /
      DirichletCharacter.LFunction ψ w) z
    exact hA.deriv.continuousAt.div hA.continuousAt hne
  have hcurve : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * t * Complex.I)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds z) := by
    have hid : Tendsto (fun σ : ℝ => (σ : ℂ))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [z] using hid.add_const (2 * t * Complex.I)
  have hclose : ∀ᶠ w : ℂ in nhds z,
      ‖q w - q z‖ < 1 := by
    have hconst : ContinuousAt (fun _ : ℂ => q z) z := continuousAt_const
    have hdiff : Tendsto (fun w : ℂ => q w - q z) (nhds z) (nhds (0 : ℂ)) := by
      simpa using (hq.sub hconst).tendsto
    have htend := hdiff.eventually
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
    filter_upwards [htend] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hev := hcurve.eventually hclose
  refine ⟨0, ‖q z‖ + 1, ?_⟩
  filter_upwards [hev] with σ hσ
  have htriangle := norm_le_norm_sub_add
    (q ((σ : ℂ) + 2 * t * Complex.I)) (q z)
  have hbound' : ‖q ((σ : ℂ) + 2 * t * Complex.I)‖ ≤ 1 + ‖q z‖ := le_of_lt (by
    calc
      ‖q ((σ : ℂ) + 2 * t * Complex.I)‖
          ≤ ‖q ((σ : ℂ) + 2 * t * Complex.I) - q z‖ + ‖q z‖ := htriangle
      _ < 1 + ‖q z‖ := by linarith)
  have hbound : ‖q ((σ : ℂ) + 2 * t * Complex.I)‖ ≤ ‖q z‖ + 1 := by
    simpa [add_comm] using hbound'
  simpa [Nat.cast_zero, zero_div, sub_zero, q, logDeriv_apply] using hbound

end Apostol_Ch13_Ex9
