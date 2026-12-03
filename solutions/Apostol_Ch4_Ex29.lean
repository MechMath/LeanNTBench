/- @problem
id:          NT-0064
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex29
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex29.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/73
upstream:
reviewed_by:
defects:
-/
/- The prime number theorem proof is adapted from
   AlexKontorovich/PrimeNumberTheoremAnd at d7f9e2bfdcc7 (Apache 2.0),
   ported to Lean 4.29.1 by pr500/pr514/pr653. The Ex27/Ex28 and divisor
   estimates below are adapted from the independently compiled
   solutions/Apostol_Ch4_Ex28.lean (pr465/pr500/pr514/pr653). -/
import Mathlib


/- Source: PNTAsymptoticsPort.lean -/
section NT0065InlinePart0

open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop

theorem isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
  (isLittleO_const_id_cocompact c).mono atTop_le_cocompact

theorem isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact

theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


end NT0065InlinePart0

/- Source: PNTLogBasicPort.lean -/
section NT0065InlinePart1

open Filter Real

theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith


end NT0065InlinePart1

/- Source: SmoothExistencePort.lean -/
section NT0065InlinePart2

open MeasureTheory Set Real
open scoped ContDiff

private theorem support_id_real : Function.support (fun x : ℝ ↦ x) = {0}ᶜ := by
  ext x
  simp [Function.mem_support]

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, support_id_real]
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith


end NT0065InlinePart2

/- Source: PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/Sobolev.lean -/
section NT0065InlinePart3

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[ext] structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv x = _root_.deriv f x := rfl

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  ext x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  ext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end NT0065InlinePart3

/- Source: PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/Fourier.lean -/
section NT0065InlinePart4

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 := NNReal.coe_eq_one.mp (by simp)

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  simp ; ring

lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  simp [fourier_real_eq, ← integral_const_mul, Real.fourierChar, Circle.exp,
    ← smul_mul_assoc, mul_smul_comm]

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end NT0065InlinePart4

/- Source: NT0065Wiener.lean -/
section NT0065InlinePart5

set_option maxHeartbeats 1000000

set_option lang.lemmaCmd true

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

/--
The Fourier transform of an absolutely integrable function $\psi: \R \to \C$ is defined by the
formula $$ \hat \psi(u) := \int_\R e(-tu) \psi(t)\ dt$$ where $e(\theta) := e^{2\pi i \theta}$.

Let $f: \N \to \C$ be an arithmetic function such that $\sum_{n=1}^\infty \frac{|f(n)|}{n^\sigma} <
\infty$ for all $\sigma>1$.  Then the Dirichlet series
$$ F(s) := \sum_{n=1}^\infty \frac{f(n)}{n^s}$$
is absolutely convergent for $\sigma>1$.
-/

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

-- TODO - add to mathlib
attribute [fun_prop] Real.continuous_fourierChar

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

set_option backward.isDefEq.respectTransparency false in

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



@[continuity]
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

attribute [fun_prop] measurable_coe_nnreal_ennreal

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- TODO: find out why fun_prop does not play well with Multiplicative.ofAdd
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one,
      Multiplicative.ofAdd, Equiv.coe_fn_mk, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

set_option backward.isDefEq.respectTransparency false in

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    rw [AddChar.coe_mk, Submonoid.mk_smul, smul_eq_mul]
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

/--
Now let $A \in \C$, and suppose that there is a continuous function $G(s)$ defined on
$\mathrm{Re} s \geq 1$ such that $G(s) = F(s) - \frac{A}{s-1}$ whenever $\mathrm{Re} s > 1$.
We also make the Chebyshev-type hypothesis
\begin{equation}\label{cheby}
\sum_{n \leq x} |f(n)| \ll x
\end{equation}
for all $x \geq 1$ (this hypothesis is not strictly necessary, but simplifies the arguments and
can be obtained fairly easily in applications).
-/

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)


theorem prelim_decay (ψ : ℝ → ℂ) (u : ℝ) : ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ ∫ t, ‖ψ t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm ..


lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_aux {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) :
    ∫ t, ‖f t‖ ≤ π * A := by
  have l1 : Integrable (fun x ↦ A * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul A
  simp_rw [← integral_univ_inv_one_add_sq, mul_comm, ← integral_const_mul]
  exact integral_mono (l1.mono' hf (Eventually.of_forall h)).norm l1 h

theorem decay_bounds_W21 (f : W21) (hA : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv (deriv f) t‖ ≤ A / (1 + t ^ 2)) (u) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  have l0 : 1 * (4 * π)⁻¹ * A = (4 * π ^ 2)⁻¹ * (π * A) := by field_simp
  have l1 : ∫ (v : ℝ), ‖f v‖ ≤ π * A := by
    apply decay_bounds_aux f.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA
  have l2 : ∫ (v : ℝ), ‖deriv (deriv f) v‖ ≤ π * A := by
    apply decay_bounds_aux f.deriv.deriv.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA'
  apply decay_bounds_key f u |>.trans
  change W21.norm _ * _ ≤ _
  simp_rw [W21.norm, div_eq_mul_inv, add_mul, l0] ; gcongr


lemma decay_bounds (ψ : CS 2 ℂ) (hA : ∀ t, ‖ψ t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv^[2] ψ t‖ ≤ A / (1 + t ^ 2)) :
    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  exact decay_bounds_W21 ψ hA hA' u

lemma decay_bounds_cor_aux (ψ : CS 2 ℂ) : ∃ C : ℝ, ∀ u, ‖ψ u‖ ≤ C / (1 + u ^ 2) := by
  have l1 : HasCompactSupport (fun u : ℝ => ((1 + u ^ 2) : ℝ) * ψ u) := by exact ψ.h2.mul_left
  have := ψ.h1.continuous
  obtain ⟨C, hC⟩ := l1.exists_bound_of_continuous (by fun_prop)
  refine ⟨C, fun u => ?_⟩
  specialize hC u
  simp only [norm_mul, Complex.norm_real, norm_of_nonneg (one_add_sq_pos u).le] at hC
  rwa [le_div_iff₀' (one_add_sq_pos _)]

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

set_option backward.isDefEq.respectTransparency false in
@[continuity, fun_prop] lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
set_option backward.isDefEq.respectTransparency false in
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- TODO nnabla is redundant -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

lemma nnabla_cast (u : ℝ → E) [Sub E] : nnabla u ∘ ((↑) : ℕ → ℝ) = nnabla (u ∘ (↑)) := by
  ext n ; simp [nnabla]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_front' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = (fun _ => u 0) + cumsum (shift u) := by
  ext n ; apply Finset.sum_shift_front

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma Finset.sum_shift_back' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = cumsum u + u := by
  ext n ; apply Finset.sum_shift_back

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one, eventually_atTop, ge_iff_le]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel <| NeZero.one_le.trans hn.le
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ => x ^ m) =O[atTop] (fun x : ℝ => x ^ n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x l1
  simpa [abs_eq_self.mpr (zero_le_one.trans l1)] using pow_le_pow_right₀ l1 h

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
@[local gcongr]
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    gcongr

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])


lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext ; congr ; ext
    simp only [← ofReal_mul, mul_comm (f _), fourierChar, Circle.exp, ContinuousMap.coe_mk,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg, ofReal_neg,
      neg_mul]
    congr
    rw [← neg_mul] ; congr ; norm_cast ; field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)


lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm






lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

lemma one_div_sub_one (n : ℕ) : 1 / (↑(n - 1) : ℝ) ≤ 2 / n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => { norm_cast ; rw [div_le_div_iff₀] <;> simp [mul_add] <;> linarith }

lemma quadratic_pos (a b c x : ℝ) (ha : 0 < a) (hΔ : discrim a b c < 0) :
    0 < a * x ^ 2 + b * x + c := by
  have l1 : a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 - discrim a b c / (4 * a) := by
    simp only [discrim]; field_simp; ring
  have l2 : 0 < - discrim a b c := by linarith
  rw [l1, sub_eq_add_neg, ← neg_div] ; positivity

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

noncomputable def pp' (a x : ℝ) : ℝ := a ^ 2 * (2 * (x + 1))

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

lemma pp_deriv (a x : ℝ) : HasDerivAt (pp a) (pp' a x) x := by
  unfold pp pp'
  simpa using hasDerivAt_id x |>.add_const 1 |>.pow 2 |>.const_mul _

lemma pp_deriv_eq (a : ℝ) : deriv (pp a) = pp' a := by
  ext x ; exact pp_deriv a x |>.deriv

lemma pp'_deriv (a x : ℝ) : HasDerivAt (pp' a) (a ^ 2 * 2) x := by
  simpa using hasDerivAt_id x |>.add_const 1 |>.const_mul 2 |>.const_mul (a ^ 2)

lemma pp'_deriv_eq (a : ℝ) : deriv (pp' a) = fun _ => a ^ 2 * 2 := by
  ext x ; exact pp'_deriv a x |>.deriv

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_le (a t : ℝ) (ht : 0 ≤ t) : |hh a t| ≤ t⁻¹ := by
  by_cases h0 : t = 0
  · simp [hh, h0]
  replace ht : 0 < t := lt_of_le_of_ne ht (by tauto)
  unfold hh
  rw [abs_inv, inv_le_inv₀ (by positivity) ht, abs_mul, abs_eq_self.mpr ht.le]
  convert_to t * 1 ≤ _
  · simp
  apply mul_le_mul le_rfl ?_ zero_le_one ht.le
  rw [abs_eq_self.mpr (by positivity)]
  simp only [le_add_iff_nonneg_right]
  positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_l1 {x : ℝ} (hx : 0 < x) (n : ℕ) : |gg x n| ≤ 1 / n := by
  simp only [gg_of_hh hx.ne.symm, one_div, mul_inv_rev, abs_mul]
  apply mul_le_mul le_rfl (hh_le _ _ (by positivity)) (by positivity) (by positivity) |>.trans
    (le_of_eq ?_)
  simp [abs_inv, abs_eq_self.mpr hx.le] ; field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma sum_telescopic (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := by
  apply Finset.sum_range_sub

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) (hn : 2 ≤ n) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  convert cancel_aux' hf hg hf' hg' n using 1
  match n with
  | n + 2 => simp only [cumsum_succ, Nat.cast_add, Nat.cast_ofNat, Nat.add_one_sub_one,
    add_tsub_cancel_right] ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← diff_eq_compl_inter]
    simp [ae, this]

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)


lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead


lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) := h2.toSchwartzMap h1

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : toSchwartz f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

set_option backward.isDefEq.respectTransparency false in
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]




lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz_apply, ofReal_exp, ofReal_mul,
      ofReal_ofNat, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz_apply, ofReal_exp, ofReal_mul, ofReal_ofNat,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

@[norm_cast]
theorem set_integral_ofReal {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
  integral_ofReal

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

/--
Now we add the hypothesis that $f(n) \geq 0$ for all $n$.

-/


lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma le_floor_mul_iff (hb : 0 ≤ b) (hx : 0 < x) : n ≤ ⌊b * x⌋₊ ↔ n / x ≤ b := by
  rw [div_le_iff₀ hx, Nat.le_floor_iff] ; positivity

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Icc_iff_div (hb : 0 ≤ b) (hx : 0 < x) : n ∈ Finset.Icc ⌈a * x⌉₊ ⌊b * x⌋₊ ↔ n / x ∈ Icc a b := by
  rw [Finset.mem_Icc, mem_Icc, ceil_mul_le_iff hx, le_floor_mul_iff hb hx]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    rw [Finset.range_eq_Ico] ; symm ; apply Finset.Ico_union_Ico_eq_Ico (by simp)
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using l2.trans_lt h1


theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

/--
\section{Weak PNT}

-/

-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)


theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2


end NT0065InlinePart5

/- Source: NT0065PNT.lean -/
section NT0065InlinePart6

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

theorem NT0065_WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _
  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

theorem NT0065_WeakPNT'' : Chebyshev.psi ~[atTop] (fun x ↦ x) := by
  rw [(by rfl : Chebyshev.psi = (fun x ↦ Chebyshev.psi x))]
  simp_rw [Chebyshev.psi_eq_sum_Icc]
  apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
  · rw [isEquivalent_iff_tendsto_one]
    · convert Tendsto.comp NT0065_WeakPNT' tendsto_nat_floor_atTop
      infer_instance
    rw [eventually_iff]
    simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets, ge_iff_le,
      Set.mem_setOf_eq]
    use 1
    simp only [imp_self, implies_true]
  apply IsLittleO.isEquivalent
  rw [← isLittleO_neg_left]
  apply IsLittleO.of_bound
  intro ε hε
  simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop, ge_iff_le]
  use ε⁻¹
  intro b hb
  have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
  rw [abs_of_nonneg, abs_of_nonneg hb']
  · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
    linarith [Nat.lt_floor_add_one b]
  rw [sub_nonneg]
  exact floor_le hb'


end NT0065InlinePart6

/- Source: NT0065Limits.lean -/
section NT0065InlinePart7

open Asymptotics Filter

namespace Apostol_Ch4_Ex30

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

theorem psi_eq_chebyshev (x : ℝ) : psi x = Chebyshev.psi x := by
  rw [psi, Chebyshev.psi_eq_sum_Icc]
  have hzero : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt.map_zero
  rw [← Finset.add_sum_Ioc_eq_sum_Icc
    (f := ArithmeticFunction.vonMangoldt) (by omega : 0 ≤ ⌊x⌋₊)]
  rw [hzero, zero_add]
  congr

private theorem psi_ratio_tendsto :
    Tendsto (fun x : ℝ => psi x / x) atTop (nhds 1) := by
  have heq : psi ~[atTop] (fun x : ℝ => x) := by
    simpa only [psi_eq_chebyshev] using NT0065_WeakPNT''
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'
  exact (isEquivalent_iff_tendsto_one hne).mp heq

theorem psi_liminf_limsup :
    Filter.liminf (fun x : ℝ => psi x / x) atTop = 1 ∧
      Filter.limsup (fun x : ℝ => psi x / x) atTop = 1 := by
  exact ⟨psi_ratio_tendsto.liminf_eq, psi_ratio_tendsto.limsup_eq⟩


end Apostol_Ch4_Ex30

end NT0065InlinePart7
/- Standalone proof of Apostol Ch.4, Ex.28.  The finite Selberg inversion,
   divisor estimates, and normalized Ex.27 identity below are adapted from
   `solutions/Apostol_Ch4_Ex27.lean` (pr465/pr514/pr500/pr653). -/

/- NT0062 proof. Finite divisor estimates adapted from the independently verified
   NT0064/Ex29 work; Selberg finite inversion and model calculation by pr514;
   real cutoff bridge by pr653; dyadic and hyperbola estimates from this work. -/


open Finset
namespace NT0063Dyadic
 theorem quotient_double_le (N d : ℕ) : 2 * (N / 2 / d) ≤ N / d := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  omega
 theorem upper_quotient (N d : ℕ) (hd : N / 2 < d) (hdN : d ≤ N) : N / d = 1 := by
  have hd0 : 0 < d := by omega
  apply Nat.div_eq_of_lt_le
  · omega
  · omega
 theorem dyadic (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    (∑ d ∈ Icc 1 N, a d) - (∑ d ∈ Icc 1 (N / 2), a d) ≤
    (∑ d ∈ Icc 1 N, a d * (N / d : ℕ)) -
    2 * (∑ d ∈ Icc 1 (N / 2), a d * (N / 2 / d : ℕ)) := by
  have hsub : Icc 1 (N / 2) ⊆ Icc 1 N := by
    intro d hd
    simp only [mem_Icc] at *
    omega
  have hsmall :
      2 * (∑ d ∈ Icc 1 (N / 2), a d * (N / 2 / d : ℕ)) ≤
      ∑ d ∈ Icc 1 (N / 2), a d * (N / d : ℕ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hh : (2:ℝ) * (N / 2 / d : ℕ) ≤ (N / d : ℕ) := by
      exact_mod_cast quotient_double_le N d
    nlinarith [mul_le_mul_of_nonneg_left hh (ha d)]
  have hlarge :
      (∑ d ∈ Icc 1 N \ Icc 1 (N / 2), a d * (N / d : ℕ)) =
      ∑ d ∈ Icc 1 N \ Icc 1 (N / 2), a d := by
    apply sum_congr rfl
    intro d hd
    simp only [mem_sdiff, mem_Icc, not_and] at hd
    have hq := upper_quotient N d (by have := hd.2 hd.1.1; omega) hd.1.2
    simp [hq]
  have hA := sum_sdiff hsub (f := a)
  have hT := sum_sdiff hsub (f := fun d => a d * (N / d : ℕ))
  rw [hlarge] at hT
  linarith
end NT0063Dyadic


open Filter Asymptotics
open scoped Topology

namespace NT0063Shapiro

private theorem error_eventually_linear (R : ℝ → ℝ)
    (hR : R =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∀ᶠ x : ℝ in atTop, |R x| ≤ x := by
  have hb := hR.bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (Real.exp 1)] with x hx hlarge
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hlarge
  have hlog : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxpos).2
    simpa using hlarge
  have hq : |x / Real.log x| ≤ x := by
    rw [abs_of_nonneg (div_nonneg hxpos.le (by positivity))]
    exact div_le_self hxpos.le hlog
  simp only [Real.norm_eq_abs, one_mul] at hx
  exact hx.trans hq

private theorem model_dyadic_bound (T : ℝ → ℝ) (a b : ℝ)
    (hT : (fun x : ℝ => T x - (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∀ᶠ x : ℝ in atTop,
      T x - 2 * T (x / 2) ≤ (|a * Real.log 2| + 2) * x := by
  let R : ℝ → ℝ := fun x => T x - (a * x * Real.log x + b * x)
  have herror := error_eventually_linear R hT
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
    exact tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [herror, hhalf.eventually herror,
      eventually_ge_atTop (2 : ℝ)] with x hx hxhalf hx2
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (x / 2) = Real.log x - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hx0) (by norm_num)]
  have hmain : a * x * Real.log x + b * x -
      2 * (a * (x / 2) * Real.log (x / 2) + b * (x / 2)) =
      (a * Real.log 2) * x := by rw [hlog]; ring
  have heq : T x - 2 * T (x / 2) =
      (a * Real.log 2) * x + R x - 2 * R (x / 2) := by
    dsimp [R]
    rw [← hmain]
    ring
  rw [heq]
  have hax : (a * Real.log 2) * x ≤ |a * Real.log 2| * x := by
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
  have herr : R x - 2 * R (x / 2) ≤ 2 * x := by
    have := (neg_abs_le (R (x / 2)))
    linarith [le_abs_self (R x)]
  linarith

private theorem dyadic_recurrence_bound (A : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hA0 : A 0 = 0) (hApos : ∀ N, 0 ≤ A N)
    (hmono : Monotone A)
    (hdiff : ∀ᶠ N : ℕ in atTop, A N - A (N / 2) ≤ C * N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, A N ≤ K * N := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hdiff
  let M := max M₀ 2
  have hM : 2 ≤ M := le_max_right _ _
  have hdiff' : ∀ N ≥ M, A N - A (N / 2) ≤ C * N := by
    intro N hN
    exact hM₀ N ((le_max_left _ _).trans hN)
  let K : ℝ := 2 * C + A M
  have hK : 0 ≤ K := by dsimp [K]; linarith [hApos M]
  have hKC : 2 * C ≤ K := by dsimp [K]; linarith [hApos M]
  refine ⟨K, hK, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      by_cases hN0 : N = 0
      · subst N
        simp [hA0]
      by_cases hNM : N < M
      · have hAN : A N ≤ A M := hmono hNM.le
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
        have hAM : 0 ≤ A M := hApos M
        dsimp [K]
        nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ N by positivity)]
      · have hN : M ≤ N := by omega
        have hN2 : 2 ≤ N := hM.trans hN
        have hhalf : N / 2 < N := Nat.div_lt_self (by omega) (by omega)
        have ih' := ih (N / 2) hhalf
        have hd := hdiff' N hN
        have hdiv : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ N := by
          exact_mod_cast Nat.mul_div_le N 2
        have hNreal : (0 : ℝ) ≤ N := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hKC) hNreal,
          mul_nonneg hK (sub_nonneg.mpr hdiv)]

private theorem shapiro_linear_bound (A : ℕ → ℝ) (T : ℝ → ℝ)
    (a b : ℝ) (hA0 : A 0 = 0) (hApos : ∀ N, 0 ≤ A N)
    (hmono : Monotone A)
    (hdiff : ∀ N : ℕ, A N - A (N / 2) ≤
      T N - 2 * T ((N : ℝ) / 2))
    (hT : (fun x : ℝ => T x - (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, A N ≤ K * N := by
  have hmodel := model_dyadic_bound T a b hT
  have hnat : ∀ᶠ N : ℕ in atTop,
      A N - A (N / 2) ≤ (|a * Real.log 2| + 2) * N := by
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually hmodel] with N hN
    exact (hdiff N).trans hN
  exact dyadic_recurrence_bound A (|a * Real.log 2| + 2)
    (by positivity) hA0 hApos hmono hnat

def countSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, a n

noncomputable def weightedFloor (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)

private theorem weightedFloor_nat (a : ℕ → ℝ) (N : ℕ) :
    weightedFloor a N = ∑ n ∈ Finset.Icc 1 N, a n * (N / n : ℕ) := by
  unfold weightedFloor
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.floor_div_natCast, Nat.floor_natCast]

private theorem weightedFloor_half (a : ℕ → ℝ) (N : ℕ) :
    weightedFloor a ((N : ℝ) / 2) =
      ∑ n ∈ Finset.Icc 1 (N / 2), a n * (N / 2 / n : ℕ) := by
  unfold weightedFloor
  have hf : ⌊(N : ℝ) / 2⌋₊ = N / 2 := by
    change ⌊(N : ℝ) / (2 : ℕ)⌋₊ = N / 2
    rw [Nat.floor_div_natCast]
    simp
  rw [hf]
  apply Finset.sum_congr rfl
  intro n _
  change a n * (⌊((N : ℝ) / 2) / (n : ℕ)⌋₊ : ℝ) =
    a n * (N / 2 / n : ℕ)
  rw [Nat.floor_div_natCast, hf]

theorem cumulative_linear_bound (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, countSum a N ≤ K * N := by
  apply shapiro_linear_bound (countSum a) (weightedFloor a) acoef bcoef
  · simp [countSum]
  · intro N
    exact Finset.sum_nonneg (fun n hn => ha n)
  · intro M N hMN
    unfold countSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hMN) (fun n hn hnot => ha n)
  · intro N
    simpa only [countSum, weightedFloor_nat, weightedFloor_half] using
      NT0063Dyadic.dyadic a ha N
  · exact hhyp

theorem cumulative_ratio_bounded (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      0 ≤ countSum a ⌊x⌋₊ / x ∧ countSum a ⌊x⌋₊ / x ≤ K := by
  obtain ⟨K, hK, hbound⟩ := cumulative_linear_bound a acoef bcoef ha hhyp
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hA0 : 0 ≤ countSum a ⌊x⌋₊ := by
    exact Finset.sum_nonneg (fun n hn => ha n)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hAK := hbound ⌊x⌋₊
  constructor
  · exact div_nonneg hA0 hx0.le
  · apply (div_le_iff₀ hx0).2
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hfloor)]

theorem cumulative_ratio_isBoundedUnder (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    atTop.IsBoundedUnder (· ≤ ·)
        (fun x : ℝ => countSum a ⌊x⌋₊ / x) ∧
      atTop.IsBoundedUnder (· ≥ ·)
        (fun x : ℝ => countSum a ⌊x⌋₊ / x) := by
  obtain ⟨K, hK, hbound⟩ := cumulative_ratio_bounded a acoef bcoef ha hhyp
  constructor
  · apply isBoundedUnder_of_eventually_le (a := K)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (hbound x hx).2
  · apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (hbound x hx).1


end NT0063Shapiro


open Finset
open Asymptotics Filter

namespace NT0063Hyperbola

def partialA (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, a n

noncomputable def partialPsi (M : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 M, ArithmeticFunction.vonMangoldt d

private theorem sqrt_cover (N d n : ℕ) (hdn : d * n ≤ N) :
    d ≤ Nat.sqrt N ∨ n ≤ Nat.sqrt N := by
  by_contra! h
  have hsq := Nat.lt_succ_sqrt N
  nlinarith [Nat.mul_le_mul (show Nat.sqrt N + 1 ≤ d by omega)
    (show Nat.sqrt N + 1 ≤ n by omega)]

private theorem hyperbola_pairs (N : ℕ) (f g : ℕ → ℝ) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N, f p.1 * g p.2) =
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ Nat.sqrt N,
        f p.1 * g p.2) +
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ Nat.sqrt N,
        f p.1 * g p.2) -
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with
        p.1 ≤ Nat.sqrt N ∧ p.2 ≤ Nat.sqrt N, f p.1 * g p.2) := by
  classical
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hprod : p.1 * p.2 ≤ N
  · rcases sqrt_cover N p.1 p.2 hprod with hleft | hright
    · by_cases hright : p.2 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]
    · by_cases hleft : p.1 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]
  · by_cases hleft : p.1 ≤ Nat.sqrt N
    · by_cases hright : p.2 ≤ Nat.sqrt N
      · have hsq := Nat.sqrt_le N
        exfalso
        nlinarith [Nat.mul_le_mul hleft hright]
      · simp [hprod, hleft, hright]
    · by_cases hright : p.2 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]

private theorem pair_sum_left (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
      f p.1 * g p.2) =
      ∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
  rw [sum_filter, sum_product]
  have houter : ∀ d ∈ Ioc 0 N,
      (if d ≤ s then
        ∑ n ∈ Ioc 0 N, if d * n ≤ N then f d * g n else 0
       else 0) =
      if d ≤ s then f d * ∑ n ∈ Ioc 0 (N / d), g n else 0 := by
    intro d hd
    split_ifs with hds
    · rw [← sum_filter, ← mul_sum]
      have hsets : (Ioc 0 N).filter (fun n => d * n ≤ N) = Ioc 0 (N / d) := by
        ext n
        simp only [mem_filter, mem_Ioc]
        constructor
        · intro ⟨hn, hprod⟩
          exact ⟨hn.1, (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).2
            (by simpa [mul_comm] using hprod)⟩
        · intro ⟨hn, hdiv⟩
          exact ⟨⟨hn, (le_trans hdiv (Nat.div_le_self N d))⟩,
            by simpa [mul_comm] using
              (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).1 hdiv⟩
      rw [hsets]
    · rfl
  have hfactor (d n : ℕ) :
      (if d * n ≤ N ∧ d ≤ s then f d * g n else 0) =
        if d ≤ s then (if d * n ≤ N then f d * g n else 0) else 0 := by
    by_cases hd : d ≤ s <;> by_cases hp : d * n ≤ N <;> simp [hd, hp]
  simp_rw [hfactor]
  calc
    (∑ d ∈ Ioc 0 N,
        ∑ n ∈ Ioc 0 N,
          if d ≤ s then (if d * n ≤ N then f d * g n else 0) else 0) =
      ∑ d ∈ Ioc 0 N,
        if d ≤ s then f d * ∑ n ∈ Ioc 0 (N / d), g n else 0 := by
          apply sum_congr rfl
          intro d hd
          by_cases hds : d ≤ s
          · simpa only [if_pos hds] using houter d hd
          · simp [hds]
    _ = ∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc]
      omega

private theorem pair_sum_right (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
      f p.1 * g p.2) =
      ∑ n ∈ Ioc 0 s, g n * ∑ d ∈ Ioc 0 (N / n), f d := by
  have hswap :
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
        f p.1 * g p.2) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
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
  exact pair_sum_left N s g f hs

private theorem pair_sum_overlap (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ s ∧ p.2 ≤ s,
      f p.1 * g p.2) =
      (∑ d ∈ Ioc 0 s, f d) * (∑ n ∈ Ioc 0 s, g n) := by
  have hsets : ((Ioc 0 N ×ˢ Ioc 0 N).filter
      (fun p => p.1 ≤ s ∧ p.2 ≤ s)) = Ioc 0 s ×ˢ Ioc 0 s := by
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

theorem hyperbola_identity (N : ℕ) (a : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * partialA a (N / d)) =
      (∑ d ∈ Ioc 0 (Nat.sqrt N),
        ArithmeticFunction.vonMangoldt d * partialA a (N / d)) +
      (∑ n ∈ Ioc 0 (Nat.sqrt N), a n * partialPsi (N / n)) -
      partialA a (Nat.sqrt N) * partialPsi (Nat.sqrt N) := by
  let f : ℕ → ℝ := fun d => ArithmeticFunction.vonMangoldt d
  let s := Nat.sqrt N
  have hs : s ≤ N := Nat.sqrt_le_self N
  calc
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * partialA a (N / d)) =
        ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N,
          f p.1 * a p.2 := by
            exact pair_sum_all N f a
    _ = (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
          f p.1 * a p.2) +
        (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
          f p.1 * a p.2) -
        (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ s ∧ p.2 ≤ s,
          f p.1 * a p.2) := hyperbola_pairs N f a
    _ = (∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), a n) +
        (∑ n ∈ Ioc 0 s, a n * ∑ d ∈ Ioc 0 (N / n), f d) -
        (∑ d ∈ Ioc 0 s, f d) * (∑ n ∈ Ioc 0 s, a n) := by
          rw [pair_sum_left N s f a hs, pair_sum_right N s f a hs,
            pair_sum_overlap N s f a hs]
    _ = (∑ d ∈ Ioc 0 (Nat.sqrt N),
          ArithmeticFunction.vonMangoldt d * partialA a (N / d)) +
        (∑ n ∈ Ioc 0 (Nat.sqrt N), a n * partialPsi (N / n)) -
        partialA a (Nat.sqrt N) * partialPsi (Nat.sqrt N) := by
          dsimp [s, f, partialA, partialPsi]
          rw [mul_comm (∑ d ∈ Ioc 0 (Nat.sqrt N),
            ArithmeticFunction.vonMangoldt d)
            (∑ n ∈ Ioc 0 (Nat.sqrt N), a n)]


theorem hyperbola_overlap_isBigO (A Ψ : ℕ → ℝ)
    (CA CΨ : ℝ) (hCA : 0 ≤ CA) (hCΨ : 0 ≤ CΨ)
    (hA : ∀ N : ℕ, |A N| ≤ CA * N)
    (hΨ : ∀ N : ℕ, |Ψ N| ≤ CΨ * N) :
    (fun N : ℕ => A (Nat.sqrt N) * Ψ (Nat.sqrt N)) =O[atTop]
      (fun N : ℕ => (N : ℝ)) := by
  apply IsBigO.of_bound (CA * CΨ)
  filter_upwards [] with N
  let s := Nat.sqrt N
  have hs : (s : ℝ) * s ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  have hAs := hA s
  have hΨs := hΨ s
  have hnonnegA : 0 ≤ CA * (s : ℝ) := mul_nonneg hCA (Nat.cast_nonneg _)
  have hnonnegΨ : 0 ≤ CΨ * (s : ℝ) := mul_nonneg hCΨ (Nat.cast_nonneg _)
  calc
    ‖A (Nat.sqrt N) * Ψ (Nat.sqrt N)‖ = |A s| * |Ψ s| := by
      simp only [Real.norm_eq_abs, abs_mul]
      rfl
    _ ≤ (CA * s) * (CΨ * s) :=
      mul_le_mul hAs hΨs (abs_nonneg _) hnonnegA
    _ = (CA * CΨ) * (s * s) := by ring
    _ ≤ (CA * CΨ) * N :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hCA hCΨ)
    _ = (CA * CΨ) * ‖(N : ℝ)‖ := by simp


end NT0063Hyperbola


namespace NT0062RealBridge

theorem floor_sqrt_eq_nat_sqrt_floor (x : ℝ) (hx : 0 ≤ x) :
    ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  let s := Nat.sqrt N
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hs2 : s * s ≤ N := Nat.sqrt_le N
  have hNs : N + 1 ≤ (s + 1) * (s + 1) := by
    exact Nat.succ_le_iff.mpr (Nat.lt_succ_sqrt N)
  have hNsR : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
    have h : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by
      exact_mod_cast hNs
    nlinarith
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg x)).2
  constructor
  · apply (Real.le_sqrt (Nat.cast_nonneg s) hx).2
    nlinarith [show (s : ℝ) * s ≤ x from
      (by exact_mod_cast hs2 : (s : ℝ) * s ≤ N).trans hN]
  · apply (Real.sqrt_lt' (by positivity : (0 : ℝ) < s + 1)).2
    linarith


end NT0062RealBridge
namespace Apostol_Ch4_Ex27

/-- Chebyshev's psi-function. -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private theorem Icc_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

private theorem A_quotient (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (x : ℝ) (n : ℕ) :
    A (x / n) = NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
  rw [hA, NT0063Hyperbola.partialA, ← Icc_eq_Ioc]
  rw [Nat.floor_div_natCast]

private theorem psi_quotient (x : ℝ) (n : ℕ) :
    psi (x / n) = NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) := by
  rw [psi, NT0063Hyperbola.partialPsi, ← Icc_eq_Ioc]
  rw [Nat.floor_div_natCast]

private theorem error_eq_overlap (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n) -
      ((∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
          A (x / n) * ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n) =
      -NT0063Hyperbola.partialA a (Nat.sqrt ⌊x⌋₊) *
        NT0063Hyperbola.partialPsi (Nat.sqrt ⌊x⌋₊) := by
  let N := ⌊x⌋₊
  have hs : ⌊Real.sqrt x⌋₊ = Nat.sqrt N :=
    NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx
  simp_rw [A_quotient a A hA x, psi_quotient x]
  rw [hs]
  simp only [Icc_eq_Ioc]
  have hid := NT0063Hyperbola.hyperbola_identity N a
  dsimp [N] at hid
  have hcomm1 :
      (∑ n ∈ Ioc 0 ⌊x⌋₊,
        NT0063Hyperbola.partialA a (⌊x⌋₊ / n) *
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n *
          NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  have hcomm2 :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        NT0063Hyperbola.partialA a (⌊x⌋₊ / n) *
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt n *
          NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  have hcomm3 :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) * a n) =
      ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        a n * NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  rw [hcomm1, hcomm2, hcomm3]
  linarith [hid]

theorem statement_a (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n)
          - ((∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
              + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
      =O[atTop] (fun x : ℝ => x) := by
  obtain ⟨C, hC, hbound⟩ :=
    NT0063Shapiro.cumulative_linear_bound a acoef bcoef hnonneg hhyp
  let Cψ : ℝ := Real.log 4 + 4
  have hCψ : 0 ≤ Cψ := by dsimp [Cψ]; positivity
  apply IsBigO.of_bound (C * Cψ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [error_eq_overlap a A hA x hx]
  let N := ⌊x⌋₊
  let s := Nat.sqrt N
  have hAs : |NT0063Hyperbola.partialA a s| ≤ C * s := by
    have hnonnegA : 0 ≤ NT0063Hyperbola.partialA a s := by
      exact Finset.sum_nonneg fun n hn => hnonneg n
    rw [abs_of_nonneg hnonnegA]
    simpa only [NT0063Hyperbola.partialA, Icc_eq_Ioc] using hbound s
  have hpsis : |NT0063Hyperbola.partialPsi s| ≤ Cψ * s := by
    have heq : NT0063Hyperbola.partialPsi s = Chebyshev.psi s := by
      rw [NT0063Hyperbola.partialPsi, Chebyshev.psi_eq_sum_Icc,
        Nat.floor_natCast]
      have hset : Icc 0 s = insert 0 (Ioc 0 s) := by
        ext n
        simp only [mem_Icc, mem_insert, mem_Ioc]
        omega
      rw [hset, sum_insert (by simp)]
      simp
    rw [heq, abs_of_nonneg (Chebyshev.psi_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hs2 : (s : ℝ) * s ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx
  have hprod :
      |NT0063Hyperbola.partialA a s * NT0063Hyperbola.partialPsi s| ≤
        (C * Cψ) * x := by
    calc
      _ = |NT0063Hyperbola.partialA a s| *
          |NT0063Hyperbola.partialPsi s| := abs_mul _ _
      _ ≤ (C * s) * (Cψ * s) := by
        exact mul_le_mul hAs hpsis (abs_nonneg _)
          (mul_nonneg hC (Nat.cast_nonneg _))
      _ = (C * Cψ) * ((s : ℝ) * s) := by ring
      _ ≤ (C * Cψ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC hCψ)
      _ ≤ (C * Cψ) * x :=
        mul_le_mul_of_nonneg_left hNx (mul_nonneg hC hCψ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, neg_mul, abs_neg,
    show s = Nat.sqrt ⌊x⌋₊ from rfl] using hprod


end Apostol_Ch4_Ex27


open Finset Asymptotics Filter





open Finset Asymptotics Filter
namespace Apostol_Ch4_Ex29

open Finset

private theorem count_multiples_below (N d : ℕ) (hd : 0 < d) :
    (∑ y ∈ Icc 1 N, if d * y ≤ N then (1 : ℕ) else 0) = N / d := by
  have hfilter : (Icc 1 N).filter (fun y => d * y ≤ N) = Icc 1 (N / d) := by
    ext y
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hy, hyN⟩, hprod⟩
      exact ⟨hy, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hprod)⟩
    · rintro ⟨hy, hydiv⟩
      have hprod : y * d ≤ N := (Nat.le_div_iff_mul_le hd).1 hydiv
      have hyN : y ≤ N := by
        have hd1 : 1 ≤ d := hd
        nlinarith [Nat.mul_le_mul_left y hd1]
      exact ⟨⟨hy, hyN⟩, by simpa [mul_comm] using hprod⟩
  calc
    _ = ((Icc 1 N).filter (fun y => d * y ≤ N)).card := by
      rw [card_filter]
    _ = (Icc 1 (N / d)).card := by rw [hfilter]
    _ = N / d := by simp


private theorem sum_floor_eq_hyperbola (N : ℕ) :
    (∑ d ∈ Icc 1 N, N / d) =
      ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card := by
  rw [card_filter, sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  exact (count_multiples_below N d (mem_Icc.mp hd).1).symm


private theorem card_small_hyperbola (N r : ℕ) :
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card =
      ∑ d ∈ Icc 1 r, N / d := by
  rw [card_filter, sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  exact count_multiples_below N d (mem_Icc.mp hd).1

private theorem card_swap_hyperbola (N r : ℕ) :
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card =
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card := by
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    rcases p with ⟨d, y⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [mul_comm] using hp.2⟩
  · intro p hp q hq heq
    exact Prod.swap_injective heq
  · intro p hp
    refine ⟨p.swap, ?_, rfl⟩
    rcases p with ⟨d, y⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [mul_comm] using hp.2⟩

private theorem union_hyperbola (N : ℕ) :
    let r := Nat.sqrt N
    (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) =
      ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) ∪
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) := by
  dsimp
  ext p
  rcases p with ⟨d, y⟩
  simp only [mem_filter, mem_product, mem_union, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    by_cases hdr : d ≤ Nat.sqrt N
    · exact Or.inl ⟨⟨⟨hd1, hdr⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    · have hyr : y ≤ Nat.sqrt N := by
        by_contra hy
        have hd' : Nat.sqrt N + 1 ≤ d := by omega
        have hy' : Nat.sqrt N + 1 ≤ y := by omega
        have hmul : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ d * y :=
          Nat.mul_le_mul hd' hy'
        have hsq : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := by
          simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
        omega
      exact Or.inr ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr⟩⟩, hprod⟩
  · rintro (⟨⟨⟨hd1, hdr⟩, ⟨hy1, hyN⟩⟩, hprod⟩ |
      ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr⟩⟩, hprod⟩)
    · exact ⟨⟨⟨hd1, hdr.trans (Nat.sqrt_le_self N)⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    · exact ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr.trans (Nat.sqrt_le_self N)⟩⟩, hprod⟩


private theorem inter_hyperbola (N : ℕ) :
    let r := Nat.sqrt N
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) ∩
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) =
      Icc 1 r ×ˢ Icc 1 r := by
  dsimp
  ext p
  rcases p with ⟨d, y⟩
  simp only [mem_inter, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd, hyN⟩, hp⟩, ⟨⟨hdN, hy⟩, hp'⟩⟩
    exact ⟨hd, hy⟩
  · rintro ⟨hd, hy⟩
    have hprod : d * y ≤ N :=
      (Nat.mul_le_mul hd.2 hy.2).trans (Nat.sqrt_le N)
    have hdN : d ≤ N := hd.2.trans (Nat.sqrt_le_self N)
    have hyN : y ≤ N := hy.2.trans (Nat.sqrt_le_self N)
    exact ⟨⟨⟨hd, ⟨hy.1, hyN⟩⟩, hprod⟩,
      ⟨⟨⟨hd.1, hdN⟩, hy⟩, hprod⟩⟩

theorem floor_sum_hyperbola (N : ℕ) :
    (∑ d ∈ Icc 1 N, N / d) + (Nat.sqrt N) ^ 2 =
      2 * ∑ d ∈ Icc 1 (Nat.sqrt N), N / d := by
  let r := Nat.sqrt N
  let S := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  let L := (Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  let R := (Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  have hS : S = L ∪ R := union_hyperbola N
  have hI : L ∩ R = Icc 1 r ×ˢ Icc 1 r := inter_hyperbola N
  have hScard : S.card = ∑ d ∈ Icc 1 N, N / d := (sum_floor_eq_hyperbola N).symm
  have hLcard : L.card = ∑ d ∈ Icc 1 r, N / d := card_small_hyperbola N r
  have hRcard : R.card = ∑ d ∈ Icc 1 r, N / d := by
    rw [← card_swap_hyperbola N r]
    exact hLcard
  have hIcard : (L ∩ R).card = r ^ 2 := by
    rw [hI, card_product]
    simp [pow_two]
  have hcard : S.card + (L ∩ R).card = L.card + R.card := by
    have hle : (L ∩ R).card ≤ L.card :=
      card_le_card (Finset.inter_subset_left)
    rw [hS, card_union]
    omega
  rw [hScard, hIcard, hLcard, hRcard] at hcard
  simpa only [r, two_mul, pow_two] using hcard


private theorem harmonic_gamma_error (r : ℕ) (hr : 0 < r) :
    0 ≤ (harmonic r : ℝ) - Real.log r - Real.eulerMascheroniConstant ∧
    (harmonic r : ℝ) - Real.log r - Real.eulerMascheroniConstant ≤ 1 / r := by
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hlow := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' r
  have hupp := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant r
  have hgap : Real.log ((r : ℝ) + 1) - Real.log r ≤ 1 / r := by
    have hqpos : 0 < ((r : ℝ) + 1) / r := by positivity
    have hlog := Real.log_le_sub_one_of_pos hqpos
    rw [Real.log_div (by positivity : (r : ℝ) + 1 ≠ 0)
      (by positivity : (r : ℝ) ≠ 0)] at hlog
    calc
      Real.log ((r : ℝ) + 1) - Real.log r ≤ ((r : ℝ) + 1) / r - 1 := hlog
      _ = 1 / r := by field_simp; ring
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq',
    show r ≠ 0 by omega, if_false] at hlow hupp
  constructor
  · linarith
  · linarith


private theorem floor_harmonic_error (N r : ℕ) :
    0 ≤ (N : ℝ) * (harmonic r : ℝ) -
      ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ) ∧
    (N : ℝ) * (harmonic r : ℝ) -
      ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ) ≤ r := by
  have hsum : (N : ℝ) * (harmonic r : ℝ) =
      ∑ d ∈ Icc 1 r, (N : ℝ) / d := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hpoint (d : ℕ) (hd : d ∈ Icc 1 r) :
      0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) ∧
      (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hfloor : ⌊(N : ℝ) / d⌋₊ = N / d := by
      rw [Nat.floor_div_natCast]
      simp
    have hlo := Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity)
    have hhi := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [hfloor] at hlo hhi
    constructor <;> linarith
  rw [hsum, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun d hd => (hpoint d hd).1)
  · calc
      _ ≤ ∑ d ∈ Icc 1 r, (1 : ℝ) := sum_le_sum (fun d hd => (hpoint d hd).2)
      _ = r := by simp


private theorem log_sqrt_error (N : ℕ) (hN : 0 < N) :
    let r := Nat.sqrt N
    0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r := by
  dsimp
  let r := Nat.sqrt N
  change 0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r
  have hr : 0 < r := Nat.sqrt_pos.mpr hN
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (r : ℝ) ^ 2 ≤ N := by
    have h : r ^ 2 ≤ N := by simpa [r, pow_two] using Nat.sqrt_le N
    exact_mod_cast h
  have hhi : (N : ℝ) < (r + 1 : ℝ) ^ 2 := by
    have h : N < (r + 1) ^ 2 := by
      simpa only [r, Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt N
    exact_mod_cast h
  have hloglo : 2 * Real.log (r : ℝ) ≤ Real.log (N : ℝ) := by
    calc
      2 * Real.log (r : ℝ) = Real.log ((r : ℝ) ^ 2) := by simp [Real.log_pow]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hlo
  have hloghi : Real.log (N : ℝ) ≤ 2 * Real.log ((r : ℝ) + 1) := by
    calc
      Real.log (N : ℝ) ≤ Real.log (((r : ℝ) + 1) ^ 2) :=
        Real.log_le_log hNreal hhi.le
      _ = 2 * Real.log ((r : ℝ) + 1) := by simp [Real.log_pow]
  have hgap : Real.log ((r : ℝ) + 1) - Real.log r ≤ 1 / r := by
    have hqpos : 0 < ((r : ℝ) + 1) / r := by positivity
    have hlog := Real.log_le_sub_one_of_pos hqpos
    rw [Real.log_div (by positivity : (r : ℝ) + 1 ≠ 0)
      (by positivity : (r : ℝ) ≠ 0)] at hlog
    calc
      _ ≤ ((r : ℝ) + 1) / r - 1 := hlog
      _ = 1 / r := by field_simp; ring
  constructor
  · linarith
  · rw [show (2 : ℝ) / r = 2 * (1 / r) by ring]
    linarith


theorem floor_sum_asymptotic_error (N : ℕ) (hN : 0 < N) :
    |(∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ)) -
      ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤
      12 * (Nat.sqrt N : ℝ) := by
  let r := Nat.sqrt N
  let F : ℝ := ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ)
  let D : ℝ := ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ)
  let H : ℝ := (harmonic r : ℝ)
  let γ : ℝ := Real.eulerMascheroniConstant
  have hr : 0 < r := Nat.sqrt_pos.mpr hN
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hhyper : D + (r : ℝ) ^ 2 = 2 * F := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (floor_sum_hyperbola N)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat] at hh
    exact hh
  have hfloor := floor_harmonic_error N r
  change 0 ≤ (N : ℝ) * H - F ∧ (N : ℝ) * H - F ≤ r at hfloor
  have hharm := harmonic_gamma_error r hr
  change 0 ≤ H - Real.log (r : ℝ) - γ ∧
    H - Real.log (r : ℝ) - γ ≤ 1 / r at hharm
  have hlog := log_sqrt_error N hN
  change 0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r at hlog
  have hlowNat : r * r ≤ N := Nat.sqrt_le N
  have hhighNat : N ≤ r ^ 2 + 2 * r := by
    have hh : N < (r + 1) * (r + 1) := by
      simpa only [r, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
    have heq : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hlow : (r : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (show r ^ 2 ≤ N by simpa [pow_two] using hlowNat)
  have hhigh : (N : ℝ) - (r : ℝ) ^ 2 ≤ 2 * r := by
    have hh : (N : ℝ) ≤ (r : ℝ) ^ 2 + 2 * r := by exact_mod_cast hhighNat
    linarith
  have hNupper : (N : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hp : 0 ≤ ((r : ℝ) - 1) * (3 * r + 1) := by
      apply mul_nonneg <;> nlinarith
    nlinarith [hhigh]
  have hNdiv : (N : ℝ) / r ≤ 4 * r := by
    apply (div_le_iff₀ hrreal).mpr
    nlinarith [hNupper]
  have hharmbound : (N : ℝ) * (H - Real.log (r : ℝ) - γ) ≤ 4 * r := by
    calc
      _ ≤ (N : ℝ) * (1 / r) := mul_le_mul_of_nonneg_left hharm.2 hNreal.le
      _ = (N : ℝ) / r := by ring
      _ ≤ 4 * r := hNdiv
  have hlogbound : (N : ℝ) * (Real.log (N : ℝ) - 2 * Real.log (r : ℝ)) ≤
      8 * r := by
    calc
      _ ≤ (N : ℝ) * (2 / r) := mul_le_mul_of_nonneg_left hlog.2 hNreal.le
      _ = 2 * ((N : ℝ) / r) := by ring
      _ ≤ 8 * r := by linarith [hNdiv]
  change |D - ((N : ℝ) * Real.log N + (2 * γ - 1) * N)| ≤ 12 * r
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hNreal.le hharm.1,
    mul_nonneg hNreal.le hlog.1, hlow]



open Asymptotics Filter

private theorem sqrt_isLittleO_x_div_log :
    (fun x : ℝ => Real.sqrt x) =o[atTop] (fun x => x / Real.log x) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hg
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((div_ne_zero hx0 hlog0) hg).elim
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.sqrt_eq_rpow]
    field_simp
    have hrpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      norm_num
    nlinarith


private theorem log_isLittleO_x_div_log :
    (fun x : ℝ => Real.log x) =o[atTop] (fun x => x / Real.log x) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hg
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((div_ne_zero hx0 hlog0) hg).elim
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp
    norm_num [Real.rpow_natCast]


private theorem main_floor_error (x : ℝ) (hx : 3 ≤ x) :
    let n := ⌊x⌋₊
    let c := 2 * Real.eulerMascheroniConstant - 1
    |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
      (2 + |c|) * Real.log x := by
  dsimp
  let n := ⌊x⌋₊
  let c := 2 * Real.eulerMascheroniConstant - 1
  have hn : (1 : ℝ) ≤ n := by
    have hf := Nat.floor_le (by linarith : 0 ≤ x)
    have hs := Nat.lt_floor_add_one x
    exact_mod_cast (show 1 ≤ n by
      have hn' : (n : ℝ) > 2 := by change x < (n : ℝ) + 1 at hs; linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ n))
  have hfloorlo : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloorhi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have ht0 : 0 ≤ x - (n : ℝ) := by linarith
  have ht1 : x - (n : ℝ) ≤ 1 := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxpos).2
    exact Real.exp_one_lt_three.le.trans hx
  have hlogdiff0 : 0 ≤ Real.log x - Real.log (n : ℝ) := by
    exact sub_nonneg.mpr (Real.log_le_log hnpos hfloorlo)
  have hlogdiff : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
    have hq : 0 < x / (n : ℝ) := div_pos hxpos hnpos
    have hh := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity : x ≠ 0) (by positivity : (n : ℝ) ≠ 0)] at hh
    have hm := mul_le_mul_of_nonneg_left hh hnpos.le
    have heq : (n : ℝ) * (x / n - 1) = x - n := by field_simp
    linarith
  have hmain0 : 0 ≤ x * Real.log x - (n : ℝ) * Real.log n := by
    nlinarith [mul_nonneg ht0 (show 0 ≤ Real.log x by linarith),
      mul_nonneg hnpos.le hlogdiff0]
  have hmain1 : x * Real.log x - (n : ℝ) * Real.log n ≤ Real.log x + 1 := by
    have hp : (x - n) * Real.log x ≤ Real.log x := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - (x - n) by linarith)
        (show 0 ≤ Real.log x by linarith)]
    nlinarith
  change |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
    (2 + |c|) * Real.log x
  have htri : |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
      |x * Real.log x - (n : ℝ) * Real.log n| + |c * (x - n)| := by
    have heq : (n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x) =
        -((x * Real.log x - (n : ℝ) * Real.log n) + c * (x - n)) := by ring
    rw [heq, abs_neg]
    exact abs_add_le _ _
  rw [abs_of_nonneg hmain0, abs_mul, abs_of_nonneg ht0] at htri
  nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) (show 0 ≤ Real.log x - 1 by linarith)]


theorem divisor_asymptotic_of_discrete_error
    (hdisc : ∀ N : ℕ, 0 < N →
      |(∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤
        12 * (Nat.sqrt N : ℝ)) :
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  let E : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
  let g : ℝ → ℝ := fun x => x / Real.log x
  have hbound : ∀ᶠ x : ℝ in atTop,
      |E x| ≤ 12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    let N := ⌊x⌋₊
    have hN : 0 < N := by
      have hf := Nat.floor_le (by linarith : 0 ≤ x)
      have hs := Nat.lt_floor_add_one x
      have : (2 : ℝ) < N := by change x < (N : ℝ) + 1 at hs; linarith
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    have hsum :
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.sigma 0 n) =
          ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
      have hh := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
      simpa only [Finset.Icc_add_one_left_eq_Ioc, zero_add, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hh
    have hdisc' := hdisc N hN
    have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt x := by
      apply (Real.le_sqrt (by positivity : 0 ≤ (Nat.sqrt N : ℝ))
        (by positivity : 0 ≤ x)).2
      have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ N := by
        exact_mod_cast (show (Nat.sqrt N) ^ 2 ≤ N by simpa [pow_two] using Nat.sqrt_le N)
      have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      nlinarith
    have hmain := main_floor_error x hx
    change |(N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
      (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x at hmain
    dsimp [E]
    rw [hsum]
    have htri := abs_add_le
      ((∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N))
      ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
    have hsqrt' : 12 * (Nat.sqrt N : ℝ) ≤ 12 * Real.sqrt x := by linarith
    have heq :
        (∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x) =
        ((∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
          ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)) +
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)) := by ring
    rw [heq]
    linarith
  have hsqrtO : E =O[atTop] (fun x : ℝ =>
      12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x) := by
    apply IsBigO.of_norm_eventuallyLE
    simpa only [Real.norm_eq_abs] using hbound
  have hsqrtLittle : (fun x : ℝ =>
      12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x) =o[atTop] g := by
    exact (sqrt_isLittleO_x_div_log.const_mul_left 12).add
      (log_isLittleO_x_div_log.const_mul_left
        (2 + |2 * Real.eulerMascheroniConstant - 1|))
  exact hsqrtO.trans_isLittleO hsqrtLittle


theorem divisor_asymptotic :
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  exact divisor_asymptotic_of_discrete_error floor_sum_asymptotic_error


end Apostol_Ch4_Ex29



open Finset Asymptotics Filter

namespace NT0063ModelError

noncomputable def modelCoeff (a c : ℝ) (n : ℕ) : ℝ :=
  a + if n = 1 then c else 0

noncomputable def weightedFloor (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, f n * (⌊x / n⌋₊ : ℝ)

theorem weightedFloor_model (a c x : ℝ) :
    weightedFloor (modelCoeff a c) x =
      a * (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) + c * ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  have hfloor (n : ℕ) : ⌊x / n⌋₊ = N / n := by
    simpa only [N] using Nat.floor_div_natCast x n
  simp only [weightedFloor, modelCoeff, hfloor, add_mul, sum_add_distrib]
  have hmain : (∑ n ∈ Icc 1 N, a * ((N / n : ℕ) : ℝ)) =
      a * (∑ n ∈ Icc 1 N, ArithmeticFunction.sigma 0 n) := by
    rw [← mul_sum]
    congr 1
    have h := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
    simpa only [Icc_add_one_left_eq_Ioc, zero_add, Nat.cast_sum] using
      (congrArg (Nat.cast : ℕ → ℝ) h).symm
  rw [hmain]
  have hdelta : (∑ n ∈ Icc 1 N, (if n = 1 then c else 0) * ((N / n : ℕ) : ℝ)) =
      c * N := by
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp only [this]
      simp
  rw [hdelta]

private theorem x_div_log_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
      simpa only [pow_one, one_mul, add_zero] using h
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact Set.mem_Ioi.mpr (div_pos (Real.log_pos (by linarith)) (by linarith))
  have h := tendsto_inv_nhdsGT_zero.comp hlog
  simpa only [Function.comp_def, inv_div] using h

private theorem constant_isLittleO_x_div_log :
    (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun x => x / Real.log x) := by
  exact isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp x_div_log_atTop))

private theorem floor_sub_self_isLittleO :
    (fun x : ℝ => (⌊x⌋₊ : ℝ) - x) =o[atTop] (fun x => x / Real.log x) := by
  have hO : (fun x : ℝ => (⌊x⌋₊ : ℝ) - x) =O[atTop] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hlo := Nat.floor_le hx
    have hhi := Nat.lt_floor_add_one x
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith
  exact hO.trans_isLittleO constant_isLittleO_x_div_log

theorem weightedFloor_model_asymptotic (a b : ℝ) :
    (fun x : ℝ => weightedFloor (modelCoeff a
        (b - a * (2 * Real.eulerMascheroniConstant - 1))) x -
      (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  have hD := Apostol_Ch4_Ex29.divisor_asymptotic
  have hsum := hD.const_mul_left a
  have hfloor := floor_sub_self_isLittleO.const_mul_left
    (b - a * (2 * Real.eulerMascheroniConstant - 1))
  convert hsum.add hfloor using 1
  funext x
  rw [weightedFloor_model]
  ring

end NT0063ModelError



open Finset

private theorem sum_log_eq_log_factorial (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  have hprod : ∀ N : ℕ, (∏ n ∈ Icc 1 N, n) = N.factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have he : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← Real.log_prod]
  · congr 1
    simpa only [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) (hprod N)
  · intro n hn
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    exact_mod_cast (Nat.ne_of_gt hn0)

theorem log_sum_error_linear (N : ℕ) (hN : 0 < N) :
    0 ≤ (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) -
      ((N : ℝ) * Real.log N - N) ∧
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) -
      ((N : ℝ) * Real.log N - N) ≤ N := by
  have hlow := Stirling.le_log_factorial_stirling (n := N) (Nat.ne_of_gt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hconstant : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hp := Real.pi_gt_three
    linarith
  have hupper : (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, Real.log (N : ℝ) := by
        apply sum_le_sum
        intro n hn
        exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
          (by exact_mod_cast (mem_Icc.mp hn).2)
      _ = (N : ℝ) * Real.log N := by simp
  rw [sum_log_eq_log_factorial] at hupper ⊢
  constructor <;> nlinarith



open Filter

theorem linear_error_div_nlog_tendsto_zero (E : ℕ → ℝ) (C : ℝ)
    (hE : ∀ᶠ N : ℕ in atTop, |E N| ≤ C * N) :
    Tendsto (fun N : ℕ => E N / ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => C / Real.log (N : ℝ)) atTop (nhds 0) := by
    convert tendsto_const_nhds.div_atTop hlog using 1 <;> simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hinv
  filter_upwards [hE, eventually_gt_atTop (2 : ℕ)] with N hEN hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) * Real.log N := mul_pos hNp hlogp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  calc
    |E N| / ((N : ℝ) * Real.log N) ≤ (C * N) / ((N : ℝ) * Real.log N) :=
      div_le_div_of_nonneg_right hEN hden.le
    _ = C / Real.log N := by field_simp



open Asymptotics Filter

open Finset

namespace NT0063CompactBound

noncomputable def weightedFloor (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, a n * (⌊y / n⌋₊ : ℝ)

theorem weightedFloor_locally_bounded (a : ℕ → ℝ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |weightedFloor a y| ≤ C := by
  intro K hK
  let C : ℝ := ∑ n ∈ Icc 1 ⌊K⌋₊, |a n| * K
  have hC : 0 ≤ C := Finset.sum_nonneg fun n hn =>
    mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro y hy hyK
  have hfloor : ⌊y⌋₊ ≤ ⌊K⌋₊ := Nat.floor_mono hyK
  have hsubset : Icc 1 ⌊y⌋₊ ⊆ Icc 1 ⌊K⌋₊ :=
    Finset.Icc_subset_Icc_right hfloor
  calc
    |weightedFloor a y| ≤ ∑ n ∈ Icc 1 ⌊y⌋₊,
        |a n * (⌊y / n⌋₊ : ℝ)| := by
          simpa only [weightedFloor, Real.norm_eq_abs] using
            norm_sum_le (s := Icc 1 ⌊y⌋₊)
              (f := fun n => a n * (⌊y / n⌋₊ : ℝ))
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, |a n| * K := by
      apply sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hdiv : y / (n : ℝ) ≤ y := div_le_self (by linarith) (by exact_mod_cast hn1)
      have hfloorDiv : ⌊y / (n : ℝ)⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hdiv
      have hfloorK : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
      have hcast : (⌊y / (n : ℝ)⌋₊ : ℝ) ≤ (⌊K⌋₊ : ℝ) := by
        exact_mod_cast hfloorDiv.trans hfloor
      have hbound : (⌊y / (n : ℝ)⌋₊ : ℝ) ≤ K :=
        hcast.trans hfloorK
      simpa only [abs_mul, Nat.abs_cast] using
        mul_le_mul_of_nonneg_left hbound (abs_nonneg (a n))
    _ ≤ C := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro n hn hnnot
      exact mul_nonneg (abs_nonneg _) (by linarith)


theorem small_and_locally_bounded_implies_log_linear (R : ℝ → ℝ)
    (hsmall : R =o[atTop] (fun y : ℝ => y / Real.log y))
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |R y| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |R y * Real.log y| ≤ C * y := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 2
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right A 2)
  obtain ⟨C₀, hC₀, hloc⟩ := hlocal K hK
  let C := max 1 (C₀ * Real.log K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  by_cases hKy : K ≤ y
  · have hlogy : 0 < Real.log y :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        ((le_max_right A 2).trans hKy))
    have hR : |R y| ≤ y / Real.log y := by
      have h := hA y ((le_max_left A 2).trans hKy)
      have hdivpos : 0 < y / Real.log y := div_pos (by linarith) hlogy
      simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hdivpos] using h
    have hprod : |R y * Real.log y| ≤ y := by
      rw [abs_mul, abs_of_pos hlogy]
      have hh := mul_le_mul_of_nonneg_right hR hlogy.le
      rwa [div_mul_cancel₀ y hlogy.ne'] at hh
    have hC1 : 1 ≤ C := le_max_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ y by linarith)]
  · have hyK : y ≤ K := le_of_lt (lt_of_not_ge hKy)
    have hRy : |R y| ≤ C₀ := hloc y hy hyK
    have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
    have hlogle : Real.log y ≤ Real.log K := Real.log_le_log (by linarith) hyK
    have hprod : |R y * Real.log y| ≤ C₀ * Real.log K := by
      rw [abs_mul, abs_of_nonneg hlogy]
      exact (mul_le_mul_of_nonneg_right hRy hlogy).trans
        (mul_le_mul_of_nonneg_left hlogle hC₀)
    have hCD : C₀ * Real.log K ≤ C := le_max_right _ _
    nlinarith [mul_nonneg hC (show 0 ≤ y - 1 by linarith)]


theorem small_and_log_locally_bounded_implies_log_linear (R : ℝ → ℝ)
    (hsmall : R =o[atTop] (fun y : ℝ => y / Real.log y))
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |R y * Real.log y| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |R y * Real.log y| ≤ C * y := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 2
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right A 2)
  obtain ⟨B, hB, hloc⟩ := hlocal K hK
  let C := max 1 B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy
  by_cases hKy : K ≤ y
  · have hlogy : 0 < Real.log y :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        ((le_max_right A 2).trans hKy))
    have hR : |R y| ≤ y / Real.log y := by
      have h := hA y ((le_max_left A 2).trans hKy)
      have hdivpos : 0 < y / Real.log y := div_pos (by linarith) hlogy
      simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hdivpos] using h
    have hprod : |R y * Real.log y| ≤ y := by
      rw [abs_mul, abs_of_pos hlogy]
      have hh := mul_le_mul_of_nonneg_right hR hlogy.le
      rwa [div_mul_cancel₀ y hlogy.ne'] at hh
    have hC1 : 1 ≤ C := le_max_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ y by linarith)]
  · have hyK : y ≤ K := le_of_lt (lt_of_not_ge hKy)
    have hprod := hloc y hy hyK
    have hBC : B ≤ C := le_max_right _ _
    nlinarith [mul_nonneg hC (show 0 ≤ y - 1 by linarith)]


end NT0063CompactBound


open scoped BigOperators
open Asymptotics Filter Topology

namespace NT0063ErrorConvolution

/- Adapted from `solutions/Apostol_Ch4_Ex21.lean`; the proof is kept inline for NT-0063. -/
private lemma error_sum_isLittleO_linear (R : ℝ → ℝ)
    (hRsmall : R =o[atTop] id)
    (D : ℝ) (hD : 0 ≤ D)
    (hRbound : ∀ y : ℝ, 1 ≤ y → |R y| ≤ D * y) :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, R (x / n)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  rw [isLittleO_iff]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨A, hA⟩ := (eventually_atTop.1 (hRsmall.bound hε'))
  let B := max A 2
  have hB : 2 ≤ B := le_max_right _ _
  have hsmall : ∀ y, B ≤ y → |R y| ≤ (ε / 4) * |y| := by
    intro y hy
    exact hA y (le_trans (le_max_left _ _) hy)
  filter_upwards [eventually_ge_atTop (max B (Real.exp (max 1 (8 * D * B / ε))))] with x hx
  have hxB : B ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hB.trans hxB
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hlogpos : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx2)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  let M := ⌊x / B⌋₊
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, R (x / n)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |R (x / n)| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (s := Finset.Icc 1 ⌊x⌋₊)
            (f := fun n => R (x / n))
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (ε / 4) * (x / n) +
          ∑ n ∈ Finset.Ioc M ⌊x⌋₊, D * (x / n) := by
      have hM : M ≤ ⌊x⌋₊ := by
        apply Nat.floor_mono
        exact div_le_self hxpos.le (by linarith : 1 ≤ B)
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M ⌊x⌋₊) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hU : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 M ∪ Finset.Ioc M ⌊x⌋₊ := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hU, Finset.sum_union hdisj]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro n hnmem
        have hn := Finset.mem_Icc.mp hnmem
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn.1
        have hdiv : B ≤ x / n := by
          rw [le_div_iff₀ hnpos]
          have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn.2
          calc
            B * n ≤ B * M := mul_le_mul_of_nonneg_left hnM (by positivity)
            _ ≤ B * (x / B) := mul_le_mul_of_nonneg_left
              (Nat.floor_le (div_nonneg hxpos.le (by linarith : 0 ≤ B))) (by linarith)
            _ = x := by
              have hB0 : B ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hB)
              exact mul_div_cancel₀ x hB0
        simpa [abs_of_pos (div_pos hxpos hnpos)] using hsmall (x / n) hdiv
      · apply Finset.sum_le_sum
        intro n hnmem
        have hn := Finset.mem_Ioc.mp hnmem
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn.1)
        have hdiv1 : 1 ≤ x / n := by
          rw [le_div_iff₀ hnpos]
          have hnreal : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn.2
          simpa only [one_mul] using hnreal.trans hfloor
        simpa [abs_of_pos (div_pos hxpos hnpos)] using hRbound (x / n) hdiv1
    _ ≤ (ε / 4) * x * (1 + Real.log x) + D * B * x := by
      apply add_le_add
      · have hrecip : (∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) ≤
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ)⁻¹) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.Icc_subset_Icc_right (by
              apply Nat.floor_mono
              exact div_le_self hxpos.le (by linarith : 1 ≤ B))
          · intro _ _ _
            positivity
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        have hh : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ)⁻¹)) ≤ 1 + Real.log x := by
          simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log x (by linarith)
        convert mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrecip.trans hh) hxpos.le) hε'.le using 1 <;> ring
      · calc
          ∑ n ∈ Finset.Ioc M ⌊x⌋₊, D * (x / n)
              ≤ ∑ _n ∈ Finset.Ioc M ⌊x⌋₊, D * B := by
                apply Finset.sum_le_sum
                intro n hnmem
                have hn := Finset.mem_Ioc.mp hnmem
                have hnpos : 0 < (n : ℝ) := by
                  exact_mod_cast (Nat.zero_lt_of_lt hn.1)
                have hMn : x / B < n := by
                  exact lt_of_lt_of_le (Nat.lt_floor_add_one (x / B)) (by exact_mod_cast hn.1)
                have : x / n < B := (div_lt_iff₀ hnpos).2 (by
                  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hB)] at hMn
                  nlinarith)
                nlinarith [div_nonneg hxpos.le hnpos.le]
          _ ≤ D * B * x := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hc : (Finset.Ioc M ⌊x⌋₊).card ≤ ⌊x⌋₊ := by
                  rw [Nat.card_Ioc]
                  omega
                have hc' : ((Finset.Ioc M ⌊x⌋₊).card : ℝ) ≤ x :=
                  (show ((Finset.Ioc M ⌊x⌋₊).card : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hc) |>.trans hfloor
                nlinarith [mul_nonneg hD (by positivity : 0 ≤ B)]
    _ ≤ ε * ‖x * Real.log x‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxpos hlogpos)]
      have hloglarge : 8 * D * B / ε ≤ Real.log x := by
        apply (Real.le_log_iff_exp_le hxpos).2
        exact le_trans (Real.exp_le_exp.mpr (le_max_right _ _))
                  ((le_max_right _ _).trans hx)
      have hlogone : 1 ≤ Real.log x := by
        apply (Real.le_log_iff_exp_le hxpos).2
        exact le_trans (Real.exp_le_exp.mpr (le_max_left _ _))
          ((le_max_right _ _).trans hx)
      have hDB : D * B ≤ (ε / 8) * Real.log x := by
        have hε0 : 0 < ε := hε
        calc
          D * B = (ε / 8) * (8 * D * B / ε) := by field_simp
          _ ≤ (ε / 8) * Real.log x := by gcongr
      have hmain : (ε / 4) * x * (1 + Real.log x) ≤
          (ε * 3 / 4) * x * Real.log x := by
        have hxε : 0 < ε * x := mul_pos hε hxpos
        nlinarith [mul_pos hxpos hlogpos]
      have htail : D * B * x ≤ (ε / 8) * x * Real.log x := by
        nlinarith [mul_le_mul_of_nonneg_right hDB hxpos.le]
      nlinarith [mul_pos hxpos hlogpos]

private lemma error_sum_isLittleO_local (F : ℝ → ℝ)
    (hsmall : F =o[atTop] id)
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ C) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, F (x / d)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 1
  obtain ⟨C, hC⟩ := hlocal K (le_max_right _ _)
  let D := max 1 C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound : ∀ y : ℝ, 1 ≤ y → |F y| ≤ D * y := by
    intro y hy
    by_cases hKy : K ≤ y
    · have h := hA y ((le_max_left _ _).trans hKy)
      have hD1 : 1 ≤ D := le_max_left _ _
      have h' : |F y| ≤ y := by
        simpa only [Real.norm_eq_abs, id_eq, one_mul,
          abs_of_nonneg (show 0 ≤ y by linarith)] using h
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1) (show 0 ≤ y by linarith)]
    · have h := hC y hy (le_of_lt (lt_of_not_ge hKy))
      have hCD : C ≤ D := le_max_right _ _
      have hCnonneg : 0 ≤ C := by
        have h1 := hC 1 (by norm_num) (le_max_right _ _)
        linarith [abs_nonneg (F 1)]
      nlinarith
  exact error_sum_isLittleO_linear F hsmall D hD hbound

private lemma moebius_error_sum_isLittleO (F : ℝ → ℝ)
    (hsmall : F =o[atTop] id)
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ C) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * F (x / d)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  have hsum := error_sum_isLittleO_local (fun y => |F y|) hsmall.abs_left
    (fun K hK => by
      obtain ⟨C, hC⟩ := hlocal K hK
      exact ⟨C, fun y hy hyK => by simpa using hC y hy hyK⟩)
  rw [isLittleO_iff] at hsum ⊢
  intro ε hε
  filter_upwards [hsum hε] with x hx
  calc
    ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius d : ℝ) * F (x / d)‖
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |F (x / d)| := by
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro d hd
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_nonneg (F (x / d))]
    _ = ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |F (x / d)|‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    _ ≤ ε * ‖x * Real.log x‖ := hx

theorem nt0063_error_convolution (R : ℝ → ℝ)
    (hRsmall : R =o[atTop] (fun y => y / Real.log y))
    (hRbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      1 ≤ y → |R y * Real.log y| ≤ C * y) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) *
        (R (x / d) * Real.log (x / d))) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  let F : ℝ → ℝ := fun y => R y * Real.log y
  have hFsmall : F =o[atTop] id := by
    have hmul : F =o[atTop] (fun y => (y / Real.log y) * Real.log y) :=
      hRsmall.mul_isBigO (isBigO_refl Real.log atTop)
    apply hmul.trans_eventuallyEq
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    simpa only [id_eq] using div_mul_cancel₀ y (ne_of_gt (Real.log_pos hy))
  obtain ⟨C, hC0, hC⟩ := hRbound
  have hFlocal : ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ B := by
    intro K hK
    refine ⟨C * K, fun y hy hyK => ?_⟩
    exact (hC y hy).trans (mul_le_mul_of_nonneg_left hyK hC0)
  exact moebius_error_sum_isLittleO F hFsmall hFlocal


end NT0063ErrorConvolution


open Finset
open scoped ArithmeticFunction.zeta
open scoped ArithmeticFunction.Moebius

namespace Apostol_Ch4_Ex28

private noncomputable def logWeighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩

private theorem selberg_convolution_identity (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f * ArithmeticFunction.zeta) n * Real.log n =
      (logWeighted f * ArithmeticFunction.zeta) n +
        (f * ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) n := by
  rw [mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
  simp only [logWeighted, ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply,
    ArithmeticFunction.log_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun d q => f d * Real.log q)]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [Nat.cast_div hdn (by exact_mod_cast hd0), Real.log_div (by exact_mod_cast hn)
      (by exact_mod_cast hd0)]
  ring

private theorem selberg_sum_identity (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * ArithmeticFunction.zeta) n * Real.log n) =
      (∑ n ∈ Ioc 0 N, f n * Real.log n * ((N / n : ℕ) : ℝ)) +
        (∑ n ∈ Ioc 0 N,
          (f * ArithmeticFunction.vonMangoldt) n * ((N / n : ℕ) : ℝ)) := by
  simp_rw [selberg_convolution_identity]
  rw [Finset.sum_add_distrib]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rfl

private theorem selberg_sum_identity_Icc (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (f * ArithmeticFunction.zeta) n * Real.log n) =
      (∑ n ∈ Icc 1 N, f n * Real.log n * ((N / n : ℕ) : ℝ)) +
        (∑ n ∈ Icc 1 N,
          (f * ArithmeticFunction.vonMangoldt) n * ((N / n : ℕ) : ℝ)) := by
  have hset : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simpa only [hset] using selberg_sum_identity f N

private noncomputable def mobiusLogKernel (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n : ℝ) * (Real.log N - Real.log n), by simp⟩

private theorem mobiusLogKernel_mul_zeta (N : ℕ) (n : ℕ) :
    (mobiusLogKernel N * ArithmeticFunction.zeta) n =
      (1 : ArithmeticFunction ℝ) n * Real.log N + ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [mobiusLogKernel, ArithmeticFunction.coe_mk, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have hsum : (∑ i ∈ n.divisors, (μ i : ℝ)) = (1 : ArithmeticFunction ℝ) n := by
    have h := congrArg (fun h : ArithmeticFunction ℝ => h n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    change ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.zeta) n =
      (1 : ArithmeticFunction ℝ) n at h
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa only [ArithmeticFunction.intCoe_apply] using h
  have hlog : (∑ i ∈ n.divisors, (μ i : ℝ) * Real.log i) =
      -ArithmeticFunction.vonMangoldt n := by
    simpa only [ArithmeticFunction.log_apply] using
      (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  rw [hsum, hlog]
  ring

private theorem apostol_inversion_finite (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), f n) =
      ∑ d ∈ Ioc 0 N,
        (μ d : ℝ) * (Real.log N - Real.log d) *
          ∑ n ∈ Ioc 0 (N / d), (f * ArithmeticFunction.zeta) n := by
  have hpoint (n : ℕ) :
      ((mobiusLogKernel N * ArithmeticFunction.zeta) * f) n =
        f n * Real.log N + (ArithmeticFunction.vonMangoldt * f) n := by
    rw [ArithmeticFunction.mul_apply]
    simp_rw [mobiusLogKernel_mul_zeta, add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst :
        (∑ p ∈ n.divisorsAntidiagonal,
          (1 : ArithmeticFunction ℝ) p.1 * Real.log N * f p.2) =
          f n * Real.log N := by
      calc
        _ = (∑ p ∈ n.divisorsAntidiagonal,
              (1 : ArithmeticFunction ℝ) p.1 * f p.2) * Real.log N := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro p _
                ring
        _ = f n * Real.log N := by rw [← ArithmeticFunction.mul_apply, one_mul]
    rw [hfirst, ← ArithmeticFunction.mul_apply]
  calc
    (∑ n ∈ Ioc 0 N, f n) * Real.log N +
        (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Ioc 0 (N / d), f n) =
      ∑ n ∈ Ioc 0 N,
        (f n * Real.log N + (ArithmeticFunction.vonMangoldt * f) n) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul,
              ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ = ∑ n ∈ Ioc 0 N, ((mobiusLogKernel N * ArithmeticFunction.zeta) * f) n := by
          apply Finset.sum_congr rfl
          intro n _
          exact (hpoint n).symm
    _ = ∑ n ∈ Ioc 0 N, (mobiusLogKernel N * (f * ArithmeticFunction.zeta)) n := by
          congr 1
          ac_rfl
    _ = ∑ d ∈ Ioc 0 N,
          (μ d : ℝ) * (Real.log N - Real.log d) *
            ∑ n ∈ Ioc 0 (N / d), (f * ArithmeticFunction.zeta) n := by
          rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
          rfl

private noncomputable def coeffFun (a : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else a n, by simp⟩

private theorem weighted_floor_as_convolution (a : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((⌊x / n⌋₊ : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (coeffFun a * ArithmeticFunction.zeta) n := by
  have hset : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [mem_Ioc] at hn
  rw [Nat.floor_div_natCast]
  simp [coeffFun, hn.1.ne']

private noncomputable def linearModelCoeff (a c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else a + if n = 1 then c else 0, by simp⟩

private theorem linearModelCoeff_apply_pos (a c : ℝ) {n : ℕ} (hn : 0 < n) :
    linearModelCoeff a c n = a + if n = 1 then c else 0 := by
  simp [linearModelCoeff, hn.ne']

private theorem linearModelCoeff_sum (a c : ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n) = a * N + c := by
  calc
    _ = ∑ n ∈ Ioc 0 N, (a + if n = 1 then c else 0) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact linearModelCoeff_apply_pos a c (Finset.mem_Ioc.mp hn).1
    _ = a * N + c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Ioc 0 N).card = N := by simp
          rw [hcard, Finset.sum_ite_eq']
          have h1 : 1 ≤ N := hN
          simp [h1, mul_comm]

private theorem linearModelCoeff_weighted_sum (a c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n * ((N / n : ℕ) : ℝ)) =
      a * (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + c * N := by
  calc
    _ = ∑ n ∈ Ioc 0 N,
          (a + if n = 1 then c else 0) * ((N / n : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [linearModelCoeff_apply_pos a c (Finset.mem_Ioc.mp hn).1]
    _ = a * (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + c * N := by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs :
              (∑ n ∈ Ioc 0 N,
                (if n = 1 then c else 0) * ((N / n : ℕ) : ℝ)) = c * N := by
            simp only [ite_mul, zero_mul]
            rw [Finset.sum_ite_eq']
            by_cases hN : 0 < N
            · have h1 : 1 ≤ N := hN
              simp [h1]
            · have : N = 0 := by omega
              subst N
              simp
          rw [hs]

private theorem vonMangoldt_floor_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 N, Real.log n := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  simp_rw [ArithmeticFunction.vonMangoldt_mul_zeta,
    ArithmeticFunction.log_apply]

private theorem linearModel_selberg_exact (a c : ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), linearModelCoeff a c n) =
      (a * N + c) * Real.log N +
        a * (∑ n ∈ Ioc 0 N, Real.log n) +
          c * (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) := by
  rw [linearModelCoeff_sum a c hN]
  have hdiv (d : ℕ) (hd : d ∈ Ioc 0 N) : 0 < N / d := by
    obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
    exact Nat.div_pos hdN hd0
  calc
    _ = (a * N + c) * Real.log N +
        (∑ d ∈ Ioc 0 N,
          ArithmeticFunction.vonMangoldt d * (a * ((N / d : ℕ) : ℝ) + c)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro d hd
            rw [linearModelCoeff_sum a c (hdiv d hd)]
    _ = (a * N + c) * Real.log N +
          a * (∑ n ∈ Ioc 0 N, Real.log n) +
            c * (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) := by
            rw [← vonMangoldt_floor_sum]
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            have hsum1 :
                (∑ d ∈ Ioc 0 N,
                  ArithmeticFunction.vonMangoldt d * (a * ((N / d : ℕ) : ℝ))) =
                  a * ∑ d ∈ Ioc 0 N,
                    ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d _
              ring
            have hsum2 :
                (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * c) =
                  c * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d _
              ring
            rw [hsum1, hsum2]
            ring

private theorem vonMangoldt_sum_eq_psi (N : ℕ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi N := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hset : Icc 0 N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

private theorem linearModel_selberg_error_linear (a c : ℝ) (N : ℕ) (hN : 0 < N) :
    |((∑ n ∈ Ioc 0 N, linearModelCoeff a c n) * Real.log N +
        ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Ioc 0 (N / d), linearModelCoeff a c n) -
        2 * a * N * Real.log N| ≤
      (|a| + |c| * (2 + Real.log 4 + 4)) * N := by
  rw [linearModel_selberg_exact a c N hN, vonMangoldt_sum_eq_psi]
  have hlogsum := log_sum_error_linear N hN
  have hψ0 : 0 ≤ Chebyshev.psi (N : ℝ) := Chebyshev.psi_nonneg _
  have hψ : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogN : Real.log (N : ℝ) ≤ N := Real.log_le_self (by positivity)
  have hsum :
      |(∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N| ≤ N := by
    have hset : Ioc 0 N = Icc 1 N := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hset]
    rw [abs_le]
    constructor <;> linarith [hlogsum.1, hlogsum.2]
  have ha0 : 0 ≤ |a| := abs_nonneg _
  have hc0 : 0 ≤ |c| := abs_nonneg _
  have hψconst : 0 ≤ Real.log 4 + 4 := by positivity
  have heq :
      (a * N + c) * Real.log N +
        a * (∑ n ∈ Ioc 0 N, Real.log n) + c * Chebyshev.psi N -
          2 * a * N * Real.log N =
        a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) +
          c * Real.log N + c * Chebyshev.psi N := by ring
  rw [heq]
  calc
    |a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) +
        c * Real.log N + c * Chebyshev.psi N| ≤
      |a| * |(∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N| +
        |c| * Real.log N + |c| * Chebyshev.psi N := by
          calc
            _ ≤ |a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N)| +
                |c * Real.log N| + |c * Chebyshev.psi N| := by
                  linarith [abs_add_le
                    (a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) + c * Real.log N)
                    (c * Chebyshev.psi N),
                    abs_add_le
                      (a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N))
                      (c * Real.log N)]
            _ = _ := by rw [abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg hlog, abs_of_nonneg hψ0]
    _ ≤ (|a| + |c| * (2 + Real.log 4 + 4)) * N := by
          have h1 := mul_le_mul_of_nonneg_left hsum ha0
          have h2 := mul_le_mul_of_nonneg_left hlogN hc0
          have h3 := mul_le_mul_of_nonneg_left hψ hc0
          calc
            _ ≤ |a| * N + |c| * N + |c| * ((Real.log 4 + 4) * N) :=
              add_le_add (add_le_add h1 h2) h3
            _ ≤ _ := by nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ N by positivity)]

private noncomputable def deltaCoeff (a : ℕ → ℝ) (acoef c : ℝ) :
    ArithmeticFunction ℝ := coeffFun a - linearModelCoeff acoef c

private noncomputable def modelFloor (acoef c : ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊,
    linearModelCoeff acoef c n * ((⌊x⌋₊ / n : ℕ) : ℝ)

private noncomputable def errorFloor (a : ℕ → ℝ) (acoef c : ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) - modelFloor acoef c x

private theorem delta_convolution_sum_eq_error (a : ℕ → ℝ) (acoef c : ℝ)
    (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊,
      (deltaCoeff a acoef c * ArithmeticFunction.zeta) n) =
      errorFloor a acoef c x := by
  rw [deltaCoeff, sub_mul]
  change (∑ n ∈ Ioc 0 ⌊x⌋₊,
      ((coeffFun a * ArithmeticFunction.zeta) n -
       (linearModelCoeff acoef c * ArithmeticFunction.zeta) n)) = _
  rw [Finset.sum_sub_distrib]
  rw [← weighted_floor_as_convolution]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rfl

private theorem delta_sum_eq (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) =
      (∑ n ∈ Ioc 0 N, a n) -
        ∑ n ∈ Ioc 0 N, linearModelCoeff acoef c n := by
  change (∑ n ∈ Ioc 0 N,
      (coeffFun a n - linearModelCoeff acoef c n)) = _
  rw [Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp [coeffFun, (Finset.mem_Ioc.mp hn).1.ne']

private theorem delta_inversion (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), deltaCoeff a acoef c n) =
      ∑ d ∈ Ioc 0 N,
        (μ d : ℝ) * errorFloor a acoef c ((N : ℝ) / d) *
          Real.log ((N : ℝ) / d) := by
  rw [apostol_inversion_finite]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Finset.mem_Ioc.mp hd).1.ne'
  have hNpos : 0 < N := lt_of_lt_of_le (Finset.mem_Ioc.mp hd).1
    (Finset.mem_Ioc.mp hd).2
  have hlog : Real.log (N : ℝ) - Real.log (d : ℝ) =
      Real.log ((N : ℝ) / d) := by
    rw [Real.log_div (by exact_mod_cast hNpos.ne') (by exact_mod_cast hd0)]
  rw [hlog]
  have hfloor : ⌊((N : ℝ) / (d : ℝ))⌋₊ = N / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have herror := delta_convolution_sum_eq_error a acoef c ((N : ℝ) / d)
  rw [hfloor] at herror
  calc
    (μ d : ℝ) * Real.log ((N : ℝ) / d) *
        (∑ n ∈ Ioc 0 (N / d),
          (deltaCoeff a acoef c * ArithmeticFunction.zeta) n) =
      (μ d : ℝ) * errorFloor a acoef c ((N : ℝ) / d) *
          Real.log ((N : ℝ) / d) := by rw [herror]; ring

private theorem modelFloor_eq_modelWeighted (acoef c : ℝ) (x : ℝ) :
    modelFloor acoef c x =
      NT0063ModelError.weightedFloor
        (NT0063ModelError.modelCoeff acoef c) x := by
  unfold modelFloor NT0063ModelError.weightedFloor
  have hset : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [linearModelCoeff_apply_pos acoef c hn0, Nat.floor_div_natCast]
  rfl

private theorem errorFloor_small (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    (errorFloor a acoef
      (bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)))
        =o[Filter.atTop] (fun x : ℝ => x / Real.log x) := by
  have hm := NT0063ModelError.weightedFloor_model_asymptotic acoef bcoef
  have h := hhyp.sub hm
  convert h using 1
  funext x
  unfold errorFloor
  rw [modelFloor_eq_modelWeighted]
  ring

private noncomputable def deltaSelberg (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), deltaCoeff a acoef c n

private theorem deltaSelberg_small (a : ℕ → ℝ) (acoef c : ℝ)
    (hsmall : errorFloor a acoef c =o[Filter.atTop]
      (fun x : ℝ => x / Real.log x))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      1 ≤ y → |errorFloor a acoef c y * Real.log y| ≤ C * y) :
    deltaSelberg a acoef c =o[Filter.atTop]
      (fun N : ℕ => (N : ℝ) * Real.log N) := by
  have h := NT0063ErrorConvolution.nt0063_error_convolution
    (errorFloor a acoef c) hsmall hbound
  have hc := h.comp_tendsto tendsto_natCast_atTop_atTop
  convert hc using 1
  funext N
  simp only [Function.comp_def, Nat.floor_natCast]
  rw [deltaSelberg, delta_inversion]
  have hset : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem errorFloor_local (a : ℕ → ℝ) (acoef c : ℝ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |errorFloor a acoef c y| ≤ C := by
  intro K hK
  obtain ⟨C₁, hC₁, hbound₁⟩ := NT0063CompactBound.weightedFloor_locally_bounded a K hK
  obtain ⟨C₂, hC₂, hbound₂⟩ := NT0063CompactBound.weightedFloor_locally_bounded
    (NT0063ModelError.modelCoeff acoef c) K hK
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro y hy hyK
  have h₁ := hbound₁ y hy hyK
  have h₂ := hbound₂ y hy hyK
  have h₁' : |∑ n ∈ Icc 1 ⌊y⌋₊, a n * (⌊y / n⌋₊ : ℝ)| ≤ C₁ := by
    simpa only [NT0063CompactBound.weightedFloor] using h₁
  have h₂' : |modelFloor acoef c y| ≤ C₂ := by
    rw [modelFloor_eq_modelWeighted]
    simpa only [NT0063CompactBound.weightedFloor,
      NT0063ModelError.weightedFloor] using h₂
  unfold errorFloor
  exact (abs_sub _ _).trans (by linarith)

private theorem errorFloor_log_linear (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |errorFloor a acoef
        (bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)) y *
          Real.log y| ≤ C * y := by
  exact NT0063CompactBound.small_and_locally_bounded_implies_log_linear
    _ (errorFloor_small a acoef bcoef hhyp) (errorFloor_local a acoef _)

private noncomputable def modelSelberg (acoef c : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, linearModelCoeff acoef c n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), linearModelCoeff acoef c n

noncomputable def totalSelberg (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, a n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), a n

theorem totalSelberg_eq_countSum (a : ℕ → ℝ) (N : ℕ) :
    totalSelberg a N =
      (∑ n ∈ Icc 1 N, a n) * Real.log N +
        ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Icc 1 (N / d), a n := by
  have hset (M : ℕ) : Ioc 0 M = Icc 1 M := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [totalSelberg, hset]

private theorem totalSelberg_eq_model_add_delta
    (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    totalSelberg a N = modelSelberg acoef c N +
      deltaSelberg a acoef c N := by
  rw [totalSelberg, modelSelberg, deltaSelberg,
    delta_sum_eq a acoef c N]
  simp_rw [delta_sum_eq a acoef c (N / _)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem totalSelberg_normalized_limit
    (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    Filter.Tendsto
      (fun N : ℕ => totalSelberg a N / ((N : ℝ) * Real.log N))
      Filter.atTop (nhds (2 * acoef)) := by
  let c := bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)
  let den : ℕ → ℝ := fun N => (N : ℝ) * Real.log N
  have hdelta := deltaSelberg_small a acoef c
    (errorFloor_small a acoef bcoef hhyp)
    (errorFloor_log_linear a acoef bcoef hhyp)
  have hdeltaLim : Filter.Tendsto (fun N => deltaSelberg a acoef c N / den N)
      Filter.atTop (nhds 0) := hdelta.tendsto_div_nhds_zero
  let C := |acoef| + |c| * (2 + Real.log 4 + 4)
  have hmodelBound : ∀ᶠ N : ℕ in Filter.atTop,
      |modelSelberg acoef c N - 2 * acoef * den N| ≤ C * N := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    convert linearModel_selberg_error_linear acoef c N (by omega) using 1 <;>
      simp only [modelSelberg, den, C] <;> ring
  have hmodelLim : Filter.Tendsto
      (fun N => (modelSelberg acoef c N - 2 * acoef * den N) / den N)
      Filter.atTop (nhds 0) :=
    linear_error_div_nlog_tendsto_zero _ C hmodelBound
  have herror : Filter.Tendsto
      (fun N => (totalSelberg a N - 2 * acoef * den N) / den N)
      Filter.atTop (nhds 0) := by
    convert hmodelLim.add hdeltaLim using 1
    · funext N
      rw [totalSelberg_eq_model_add_delta]
      ring
    · norm_num
  have hden : ∀ᶠ N : ℕ in Filter.atTop, den N ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
    dsimp [den]
    have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact mul_ne_zero (by positivity) (Real.log_pos hNr).ne'
  have hshift : Filter.Tendsto
      (fun N => (totalSelberg a N - 2 * acoef * den N) / den N +
        2 * acoef) Filter.atTop (nhds (2 * acoef)) := by
    convert herror.add_const (2 * acoef) using 1 <;> ring
  apply hshift.congr'
  filter_upwards [hden] with N hN
  rw [sub_div, mul_div_cancel_right₀ _ hN]
  ring


end Apostol_Ch4_Ex28


open Filter Asymptotics
open scoped Topology

namespace NT0063LiminfSqueeze

/-- Rational harmonic sums have leading term `log N`. -/
theorem harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsub : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N)
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hzero : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) * (Real.log N)⁻¹)
      atTop (𝓝 0) := by simpa using hsub.mul hinv
  have hone : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) *
        (Real.log N)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using hzero.add_const 1
  apply hone.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hN)).ne'
  field_simp
  ring

/-- Passing from integer to real cutoffs preserves the `x log x` normalization. -/
theorem floor_mul_log_div_tendsto_one :
    Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
        (x * Real.log x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).mul hlog
  have h' : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) / x) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 1) := by
    simpa using h
  convert h' using 1
  ext x
  ring

/-- Transfer any normalized integer Selberg sum to a real cutoff. -/
theorem real_normalized_of_nat_normalized (S : ℕ → ℝ) (L : ℝ)
    (hS : Tendsto (fun N : ℕ => S N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => S ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 L) := by
  have hcomp : Tendsto
      (fun x : ℝ => S ⌊x⌋₊ /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)))
      atTop (𝓝 L) := hS.comp tendsto_nat_floor_atTop
  have h := hcomp.mul floor_mul_log_div_tendsto_one
  have h' : Tendsto
      (fun x : ℝ =>
        (S ⌊x⌋₊ /
          ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
          (x * Real.log x))) atTop (𝓝 L) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hden : (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.log_pos hfloor).ne'
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

end NT0063LiminfSqueeze



open Finset Filter Asymptotics
open scoped Topology

namespace Apostol_Ch4_Ex27

private theorem bigO_div_xlog_tendsto_zero (E : ℝ → ℝ)
    (hE : E =O[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => E x / (x * Real.log x)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsmall : (fun x : ℝ => x) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
    apply (isLittleO_iff_tendsto' ?_).2
    · apply hinv.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxne : x ≠ 0 := by positivity
      field_simp
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
      have hxne : x ≠ 0 := by positivity
      have hlogne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      exact False.elim ((mul_ne_zero hxne hlogne) hzero)
  exact (hE.trans_isLittleO hsmall).tendsto_div_nhds_zero

private theorem totalSelberg_real_limit (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ => Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ /
        (x * Real.log x)) atTop (𝓝 (2 * acoef)) :=
  NT0063LiminfSqueeze.real_normalized_of_nat_normalized _ _
    (Apostol_Ch4_Ex28.totalSelberg_normalized_limit a acoef bcoef hhyp)

private theorem totalSelberg_as_real (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n) (x : ℝ) :
    Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ =
      A x * Real.log (⌊x⌋₊ : ℝ) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n := by
  rw [Apostol_Ch4_Ex28.totalSelberg_eq_countSum, hA x]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [hA (x / n), Nat.floor_div_natCast]
  simp only [mul_comm]

private theorem floor_log_count_correction (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ =>
      (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1))
      atTop (𝓝 0) := by
  have hratio := NT0063Shapiro.cumulative_ratio_isBoundedUnder
    a acoef bcoef hnonneg (by simpa only [NT0063Shapiro.weightedFloor] using hhyp)
  have hident : (fun x : ℝ => NT0063Shapiro.countSum a ⌊x⌋₊ / x) =
      (fun x => A x / x) := by
    funext x
    rw [hA]
    rfl
  rw [hident] at hratio
  have hb : atTop.IsBoundedUnder (· ≤ ·)
      (norm ∘ fun x : ℝ => A x / x) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, isBoundedUnder_le_abs]
      using hratio
  have hlogratio : Tendsto
      (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x)
      atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hzero : Tendsto
      (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1)
      atTop (𝓝 0) := by simpa using hlogratio.sub_const 1
  have h := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
    hzero hb
  apply h.congr'
  exact Filter.Eventually.of_forall (fun x => by
    change (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1) * (A x / x) =
      (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1)
    ring)

theorem statement_b (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (A x / x
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
          - 2 * acoef)
      =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  let E : ℝ → ℝ := fun x =>
    (∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n) -
      ((∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
          A (x / n) * ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n)
  have hE : E =O[atTop] (fun x : ℝ => x) :=
    statement_a a acoef bcoef hnonneg A hA hhyp
  have hElim := bigO_div_xlog_tendsto_zero E hE
  have hmain := totalSelberg_real_limit a acoef bcoef hhyp
  have hfloor := floor_log_count_correction a acoef bcoef hnonneg A hA hhyp
  have hcombined : Tendsto (fun x : ℝ =>
      Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ / (x * Real.log x) -
        (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1) -
        E x / (x * Real.log x)) atTop (𝓝 (2 * acoef)) := by
    simpa using (hmain.sub hfloor).sub hElim
  have htarget : Tendsto (fun x : ℝ =>
      A x / x +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
            A (x / n) * ArithmeticFunction.vonMangoldt n) +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
        atTop (𝓝 (2 * acoef)) := by
    apply hcombined.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxne : x ≠ 0 := by positivity
    have hlogne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [totalSelberg_as_real a A hA x]
    dsimp [E]
    field_simp
    ring
  have hzero : Tendsto (fun x : ℝ =>
      (A x / x +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
            A (x / n) * ArithmeticFunction.vonMangoldt n) +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n)) -
          2 * acoef) atTop (𝓝 0) := by
    simpa using htarget.sub_const (2 * acoef)
  exact (isLittleO_one_iff ℝ).2 hzero


end Apostol_Ch4_Ex27




open Finset Filter Asymptotics

namespace NT0063Mass

noncomputable def reciprocalMass (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, a n / n

theorem mass_floor_error (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ (N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N ∧
    (N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N ≤
      NT0063Shapiro.countSum a N := by
  have hmass : (N : ℝ) * reciprocalMass a N =
      ∑ n ∈ Icc 1 N, a n * ((N : ℝ) / n) := by
    simp only [reciprocalMass, mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  have hfloor : NT0063Shapiro.weightedFloor a N =
      ∑ n ∈ Icc 1 N, a n * (((N / n : ℕ)) : ℝ) := by
    simp only [NT0063Shapiro.weightedFloor, Nat.floor_natCast]
    apply sum_congr rfl
    intro n hn
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [hmass, hfloor, ← sum_sub_distrib]
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      0 ≤ a n * ((N : ℝ) / n) - a n * ((N / n : ℕ) : ℝ) ∧
      a n * ((N : ℝ) / n) - a n * ((N / n : ℕ) : ℝ) ≤ a n := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hfloorN : ⌊(N : ℝ) / n⌋₊ = N / n := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hlo := Nat.floor_le (show 0 ≤ (N : ℝ) / n by positivity)
    have hhi := Nat.lt_floor_add_one ((N : ℝ) / n)
    rw [hfloorN] at hlo hhi
    constructor <;> nlinarith [ha n]
  constructor
  · exact sum_nonneg (fun n hn => (hpoint n hn).1)
  · exact (sum_le_sum (fun n hn => (hpoint n hn).2)).trans_eq rfl


theorem reciprocalMass_limit_of_weighted_limit (a : ℕ → ℝ) (acoef K : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hK : 0 ≤ K)
    (hbound : ∀ N : ℕ, NT0063Shapiro.countSum a N ≤ K * N)
    (hT : Tendsto (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) atTop (nhds acoef)) :
    Tendsto (fun N : ℕ => reciprocalMass a N / Real.log N)
      atTop (nhds acoef) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => K / Real.log (N : ℝ)) atTop (nhds 0) := by
    exact tendsto_const_nhds.div_atTop hlog
  have herr : Tendsto (fun N : ℕ =>
      ((N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N) /
        ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact div_nonneg (mass_floor_error a ha N).1
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hN)))
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlogp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
      have he := (mass_floor_error a ha N).2.trans (hbound N)
      calc
        ((N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N) /
            ((N : ℝ) * Real.log N)
            ≤ (K * N) / ((N : ℝ) * Real.log N) :=
          div_le_div_of_nonneg_right he (mul_pos hNp hlogp).le
        _ = K / Real.log N := by field_simp
    · exact hzero
  have hsum := herr.add hT
  simp only [zero_add] at hsum
  convert hsum using 1
  funext N
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    by_cases hl : Real.log (N : ℝ) = 0
    · simp [hl]
    · field_simp
      ring


theorem weighted_limit_of_hypothesis (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) atTop (nhds acoef) := by
  let E (x : ℝ) := NT0063Shapiro.weightedFloor a x -
    (acoef * x * Real.log x + bcoef * x)
  have hE : Tendsto (fun N : ℕ => E N / ((N : ℝ) / Real.log N))
      atTop (nhds 0) := hhyp.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => bcoef / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlogInv : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hh : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlog
    exact tendsto_const_nhds.div_atTop hh
  have herror : Tendsto (fun N : ℕ => E N /
      ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
    have hp := hE.mul hlogInv
    simpa only [zero_mul] using hp.congr' (by
      filter_upwards [eventually_gt_atTop (2 : ℕ)] with N hN
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hl : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      field_simp)
  have hsum := (herror.add hb).const_add acoef
  have heq : (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) =ᶠ[atTop]
      (fun N : ℕ => acoef +
        (E N / ((N : ℝ) * Real.log N) + bcoef / Real.log N)) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hl : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hN)).ne'
    dsimp [E]
    field_simp
    ring
  simpa using hsum.congr' heq.symm


theorem log_floor_sqrt_ratio_limit :
    Tendsto (fun x : ℝ => Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x)
      atTop (nhds (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop
  have hfloor : Tendsto (fun x : ℝ => (⌊Real.sqrt x⌋₊ : ℝ) /
      Real.sqrt x) atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop.comp hsqrt
  have hlogratio : Tendsto (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x)) atTop (nhds 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hfloor
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop
  have hdiff : Tendsto (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x) / Real.log x)
      atTop (nhds 0) := by
    convert hlogratio.mul (tendsto_inv_atTop_zero.comp hlog) using 1 <;>
      simp [div_eq_mul_inv]
  have hmain := hdiff.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (nhds (1 / 2)))
  have heq : (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x) / Real.log x + 1 / 2)
      =ᶠ[atTop] (fun x : ℝ => Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxp : 0 < x := by linarith
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxp).ne'
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.log_div (by
      have hf : (0 : ℝ) < (⌊Real.sqrt x⌋₊ : ℝ) := by
        have hsq : 1 < Real.sqrt x := by
          nlinarith [Real.sq_sqrt hxp.le, Real.sqrt_nonneg x]
        exact_mod_cast (Nat.floor_pos.2 hsq.le)
      exact hf.ne') hs, Real.log_sqrt hxp.le]
    field_simp
    ring
  simpa only [zero_add] using hmain.congr' heq


theorem reciprocalMass_sqrt_limit (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ => reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log x)
      atTop (nhds (acoef / 2)) := by
  obtain ⟨K, hK, hbound⟩ := NT0063Shapiro.cumulative_linear_bound a acoef bcoef ha hhyp
  have hnat := reciprocalMass_limit_of_weighted_limit a acoef K ha hK hbound
    (weighted_limit_of_hypothesis a acoef bcoef hhyp)
  have hk : Tendsto (fun x : ℝ => ⌊Real.sqrt x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop
  have hratio := (hnat.comp hk).mul log_floor_sqrt_ratio_limit
  have heq : (fun x : ℝ =>
      (reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log (⌊Real.sqrt x⌋₊ : ℝ)) *
        (Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x)) =ᶠ[atTop]
      (fun x : ℝ => reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log x) := by
    filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono hk] with x hx
    have hl : Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hx)).ne'
    field_simp
  convert hratio.congr' heq using 1 <;> ring


end NT0063Mass

open Finset Filter Asymptotics
open scoped Topology

namespace NT0063PsiRealError

private theorem short_samples_large (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), B ≤ x / (n : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop ((K * K + 1 : ℕ) : ℝ)] with x hx n hn
  have hx0 : 0 ≤ x := by
    have hnonneg : (0 : ℝ) ≤ (K * K + 1 : ℕ) := by positivity
    exact hnonneg.trans hx
  have hN : K * K ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    have hcast : ((K * K : ℕ) : ℝ) ≤ (K * K + 1 : ℕ) := by exact_mod_cast Nat.le_succ _
    exact hcast.trans hx
  have hKs : K ≤ Nat.sqrt ⌊x⌋₊ := Nat.le_sqrt.mpr hN
  have hns : n ≤ Nat.sqrt ⌊x⌋₊ := (mem_Ioc.mp hn).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hsquare : ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2 ≤ x := by
    have hs := Nat.sqrt_le ⌊x⌋₊
    have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    nlinarith [show ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ)^2 ≤ ⌊x⌋₊ by
      exact_mod_cast (by simpa [pow_two] using hs)]
  apply (le_div_iff₀ hnpos).2
  have hKR : B < (K : ℝ) := hK
  have hKsR : (K : ℝ) ≤ Nat.sqrt ⌊x⌋₊ := by exact_mod_cast hKs
  have hnsR : (n : ℝ) ≤ Nat.sqrt ⌊x⌋₊ := by exact_mod_cast hns
  nlinarith

theorem psi_replacement_of_short_mass
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (L : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y))
    (hmass : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
          a n * (Ψ (x / n) - x / n)) / (x * Real.log x))
      atTop (𝓝 0) := by
  let E : ℝ → ℝ := fun x =>
    ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (Ψ (x / n) - x / n)
  let D : ℝ → ℝ := fun x => x * Real.log x
  have hratioBound : ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x| ≤
        |L| + 1 := by
    filter_upwards [hmass.norm.eventually
      (eventually_lt_nhds (by linarith : |L| < |L| + 1))] with x hx
    simpa only [Real.norm_eq_abs] using hx.le
  have hlittle : E =o[atTop] D := by
    rw [isLittleO_iff]
    intro ε hε
    let δ := ε / (|L| + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hψ.bound hδ)
    filter_upwards [short_samples_large B, hratioBound,
      eventually_ge_atTop (2 : ℝ)] with x hsamp hmassB hx
    have hxpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hsum0 : 0 ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ) := by
      exact Finset.sum_nonneg (fun n hn => div_nonneg (ha n) (by positivity))
    have hmassAbs :
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x ≤
          |L| + 1 := by
      exact (le_abs_self _).trans hmassB
    have hsumBound : ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ) ≤
        (|L| + 1) * Real.log x := by
      apply (div_le_iff₀ hlog).mp hmassAbs
    have hE : |E x| ≤ δ * x *
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) := by
      calc
        |E x| ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
            |a n * (Ψ (x / n) - x / n)| := by
              simpa only [E, Real.norm_eq_abs] using
                norm_sum_le (s := Ioc 0 (Nat.sqrt ⌊x⌋₊))
                  (f := fun n => a n * (Ψ (x / n) - x / n))
        _ ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), δ * x * (a n / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          have hypos : 0 < x / (n : ℝ) := div_pos hxpos hnpos
          have he := hB (x / (n : ℝ)) (hsamp n hn)
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n),
            abs_of_pos hypos] at he ⊢
          calc
            a n * |Ψ (x / ↑n) - x / ↑n| ≤ a n * (δ * (x / ↑n)) :=
              mul_le_mul_of_nonneg_left he (ha n)
            _ = δ * x * (a n / ↑n) := by ring
        _ = _ := by rw [Finset.mul_sum]
    simp only [Real.norm_eq_abs, E, D]
    rw [abs_of_pos (mul_pos hxpos hlog)]
    calc
      |∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (Ψ (x / ↑n) - x / ↑n)| ≤
          δ * x * ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / ↑n := hE
      _ ≤ δ * x * ((|L| + 1) * Real.log x) := by
        exact mul_le_mul_of_nonneg_left hsumBound (mul_nonneg hδ.le hxpos.le)
      _ = ε * (x * Real.log x) := by
        dsimp [δ]
        field_simp
  simpa only [E, D] using hlittle.tendsto_div_nhds_zero

theorem psi_short_weighted_limit
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (L : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y))
    (hmass : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * Ψ (x / n)) /
          (x * Real.log x))
      atTop (𝓝 L) := by
  have herror := psi_replacement_of_short_mass a Ψ L ha hψ hmass
  have hsum := herror.add hmass
  have hsum' : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
          a n * (Ψ (x / n) - x / n)) / (x * Real.log x) +
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L) := by simpa only [zero_add] using hsum
  apply hsum'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hx0, hlog0]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  have hterms :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (x / (n : ℝ))) =
        ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), x * (a n / (n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hterms]
  ring

end NT0063PsiRealError


open Finset Asymptotics Filter
open scoped Topology

namespace NT0063Ha

theorem short_a_mass (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 (acoef / 2)) := by
  have h := NT0063Mass.reciprocalMass_sqrt_limit a acoef bcoef ha hhyp
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx]
  simp only [NT0063Mass.reciprocalMass]
  have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]

theorem psi_short_weighted_limit_of_hypothesis
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x))
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * Ψ (x / n)) /
          (x * Real.log x))
      atTop (𝓝 (acoef / 2)) := by
  have hm := short_a_mass a acoef bcoef ha hhyp
  have h := NT0063PsiRealError.psi_short_weighted_limit a Ψ (acoef / 2) ha hψ hm
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx]
  have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]

end NT0063Ha


open Filter Asymptotics
open scoped Topology

namespace NT0063LiminfFinal

/-- Rational harmonic sums have leading term `log N`. -/
theorem harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsub : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N)
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hzero : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) * (Real.log N)⁻¹)
      atTop (𝓝 0) := by simpa using hsub.mul hinv
  have hone : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) *
        (Real.log N)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using hzero.add_const 1
  apply hone.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hN)).ne'
  field_simp
  ring

/-- Passing from integer to real cutoffs preserves the `x log x` normalization. -/
theorem floor_mul_log_div_tendsto_one :
    Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
        (x * Real.log x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).mul hlog
  have h' : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) / x) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 1) := by
    simpa using h
  convert h' using 1
  ext x
  ring

/-- Transfer any normalized integer Selberg sum to a real cutoff. -/
theorem real_normalized_of_nat_normalized (S : ℕ → ℝ) (L : ℝ)
    (hS : Tendsto (fun N : ℕ => S N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => S ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 L) := by
  have hcomp : Tendsto
      (fun x : ℝ => S ⌊x⌋₊ /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)))
      atTop (𝓝 L) := hS.comp tendsto_nat_floor_atTop
  have h := hcomp.mul floor_mul_log_div_tendsto_one
  have h' : Tendsto
      (fun x : ℝ =>
        (S ⌊x⌋₊ /
          ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
          (x * Real.log x))) atTop (𝓝 L) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hden : (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.log_pos hfloor).ne'
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

/-- A linear error disappears under `x log x` normalization. -/
theorem linear_error_div_xlog_tendsto_zero (E : ℝ → ℝ)
    (hE : E =O[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => E x / (x * Real.log x)) atTop (𝓝 0) := by
  have hx : (fun x : ℝ => x) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
    · have hlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      apply hlog.congr'
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by positivity
      field_simp
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hzero
      have hx0 : x ≠ 0 := by positivity
      exact False.elim (hx0 ((mul_eq_zero.mp hzero).resolve_right
        (Real.log_pos (by linarith)).ne'))
  exact (hE.trans_isLittleO hx).tendsto_div_nhds_zero

/-- The integer square-root cutoff contributes half of the logarithmic mass. -/
theorem nat_sqrt_log_div_log_tendsto_half :
    Tendsto (fun N : ℕ => Real.log (Nat.sqrt N : ℝ) / Real.log N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have heq : (fun N : ℕ => (Nat.sqrt N : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt (N : ℝ)) := by
    have h := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).comp_tendsto hsqrt
    simpa only [Function.comp_def, Nat.cast_id, Real.nat_floor_real_sqrt_eq_nat_sqrt]
      using h
  have hlog := heq.log hsqrt
  have hne : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hne2 : ∀ᶠ N : ℕ in atTop, Real.log (Real.sqrt (N : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hs : (1 : ℝ) < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hN'
    exact (Real.log_pos hs).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hne2).mp hlog
  have hratio' : Tendsto
      (fun N : ℕ => Real.log (Nat.sqrt N : ℝ) /
        Real.log (Real.sqrt (N : ℝ))) atTop (𝓝 1) := hratio
  have hhalf : Tendsto
      (fun N : ℕ => (Real.log (Nat.sqrt N : ℝ) /
        Real.log (Real.sqrt (N : ℝ))) / 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hratio'.div_const 2
  apply hhalf.congr'
  filter_upwards [hne] with N hN
  rw [Real.log_sqrt (Nat.cast_nonneg N)]
  field_simp

/-- Discrete summation by parts for reciprocal weights. -/
theorem reciprocal_partial_summation (c : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, c d / d) =
      (∑ d ∈ Finset.Icc 1 N, c d) / N +
        ∑ k ∈ Finset.Icc 1 (N - 1),
          (∑ d ∈ Finset.Icc 1 k, c d) / ((k : ℝ) * (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst N
      simp
    have hpos : 0 < N := Nat.pos_of_ne_zero hN
    have hsum : ∀ f : ℕ → ℝ,
        (∑ d ∈ Finset.Icc 1 (N + 1), f d) =
          (∑ d ∈ Finset.Icc 1 N, f d) + f (N + 1) := by
      intro f
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hsum2 : ∀ f : ℕ → ℝ,
        (∑ d ∈ Finset.Icc 1 N, f d) =
          (∑ d ∈ Finset.Icc 1 (N - 1), f d) + f N := by
      intro f
      calc
        (∑ d ∈ Finset.Icc 1 N, f d) =
            ∑ d ∈ Finset.Icc 1 (N - 1 + 1), f d := by rw [Nat.sub_add_cancel hpos]
        _ = (∑ d ∈ Finset.Icc 1 (N - 1), f d) + f N := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), Nat.sub_add_cancel hpos]
    rw [hsum, hsum, show N + 1 - 1 = N by omega]
    rw [hsum2 (fun k => (∑ d ∈ Finset.Icc 1 k, c d) /
      ((k : ℝ) * (k + 1))), ih]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hN1r : (N + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Floor weights differ from reciprocal weights by at most one coefficient each. -/
theorem weighted_floor_reciprocal_bounds (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n / n) -
        (∑ n ∈ Finset.Icc 1 N, a n) / N ≤
      (∑ n ∈ Finset.Icc 1 N, a n * ((N / n : ℕ) : ℝ)) / N ∧
      (∑ n ∈ Finset.Icc 1 N, a n * ((N / n : ℕ) : ℝ)) / N ≤
        ∑ n ∈ Finset.Icc 1 N, a n / n := by
  by_cases hN : N = 0
  · subst N; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      a n / (n : ℝ) - a n / (N : ℝ) ≤
        a n * ((N / n : ℕ) : ℝ) / N ∧
      a n * ((N / n : ℕ) : ℝ) / N ≤ a n / (n : ℝ) := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hfloor : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.floor_le (div_nonneg hNpos.le hnR.le)
    have hceil : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.lt_floor_add_one _
    constructor
    · apply (le_div_iff₀ hNpos).2
      have he : 0 ≤ (((N / n : ℕ) : ℝ) + 1) - (N : ℝ) / n := by linarith
      have hid : (a n / n - a n / N) * (N : ℝ) =
          a n * ((N : ℝ) / n - 1) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp
      rw [hid]
      nlinarith [mul_nonneg (ha n) he]
    · apply (div_le_iff₀ hNpos).2
      have he : 0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) := by linarith
      have hid : (a n / n) * (N : ℝ) = a n * ((N : ℝ) / n) := by ring
      rw [hid]
      nlinarith [mul_nonneg (ha n) he]
  constructor
  · rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).2

/-- A vanishing sequence averaged with harmonic weights remains negligible. -/
theorem harmonic_weighted_error (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (harmonic N : ℝ)) atTop (𝓝 0) := by
  have hgpos : ∀ k : ℕ, 0 ≤ (1 / (k + 1 : ℝ)) := by
    intro k
    positivity
  have hgsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1 / (k + 1 : ℝ))) atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hfg : (fun k : ℕ => e k / (k + 1 : ℝ)) =o[atTop]
      (fun k : ℕ => 1 / (k + 1 : ℝ)) := by
    apply (Asymptotics.isLittleO_iff_tendsto ?_).2
    · convert he using 1
      ext k
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    · intro k hk
      have hk' : (1 / (k + 1 : ℝ)) ≠ 0 := by positivity
      exact False.elim (hk' hk)
  have hsum := hfg.sum_range hgpos hgsum
  have hsum' : Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (∑ k ∈ Finset.range N, 1 / (k + 1 : ℝ)))
      atTop (𝓝 0) := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).1 hsum
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN hden
    have hzero : (0 : ℝ) < ∑ k ∈ Finset.range N, 1 / (k + 1 : ℝ) := by
      apply Finset.sum_pos'
      · intro k hk; positivity
      · exact ⟨0, Finset.mem_range.mpr hN, by norm_num⟩
    exact False.elim ((ne_of_gt hzero) hden)
  simpa [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, one_div] using hsum'

/-- The harmonic-weighted error normalized by `log N` also vanishes. -/
theorem harmonic_weighted_error_div_log (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) / Real.log N)
      atTop (𝓝 0) := by
  have h := (harmonic_weighted_error e he).mul harmonic_div_log_tendsto_one
  have h' : Tendsto
      (fun N : ℕ =>
        ((∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (harmonic N : ℝ)) * ((harmonic N : ℝ) / Real.log N))
      atTop (𝓝 0) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hh : (harmonic N : ℝ) ≠ 0 := by
    have : (0 : ℚ) < harmonic N := by
      rw [harmonic]
      apply Finset.sum_pos'
      · intro k hk; positivity
      · exact ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
    exact_mod_cast this.ne'
  field_simp

/-- If partial sums have density one, their reciprocal-weighted sum has logarithmic density one. -/
theorem reciprocal_sum_div_log_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d / d) / Real.log N)
      atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (∑ d ∈ Finset.Icc 1 k, c d) / (k : ℝ) - 1
  have he : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_sub_nhds_zero_iff.mpr hC
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simp only [e, if_neg (by omega : k ≠ 0)]
  have hErr := harmonic_weighted_error_div_log e he
  have hratio : Tendsto
      (fun N : ℕ =>
        ((∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ)) / Real.log N)
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hC.mul hlog
  have hbase : Tendsto (fun N : ℕ =>
      ((harmonic N : ℝ) - 1) / Real.log N) atTop (𝓝 1) := by
    have hlog : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h := harmonic_div_log_tendsto_one.sub hlog
    simpa only [sub_div, one_div, sub_zero] using h
  have htarget := (hratio.add (hbase.add hErr))
  have htarget' : Tendsto (fun N : ℕ =>
      ((∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ)) / Real.log N +
        ((harmonic N : ℝ) - 1) / Real.log N +
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) / Real.log N)
      atTop (𝓝 1) := by simpa [add_assoc] using htarget
  apply htarget'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNpos : 0 < N := by omega
  have hsum : (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (N - 1), e k / (k + 1 : ℝ) := by
    have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp), show e 0 = 0 by simp [e]]
    simp
  have hmain : (∑ k ∈ Finset.Icc 1 (N - 1),
      (∑ d ∈ Finset.Icc 1 k, c d) / ((k : ℝ) * (k + 1))) =
      ((harmonic N : ℝ) - 1) +
        ∑ k ∈ Finset.Icc 1 (N - 1), e k / (k + 1 : ℝ) := by
    have hbase : ((harmonic N : ℝ) - 1) =
        ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (k + 1 : ℝ) := by
      rw [harmonic]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      norm_num only [zero_add, Nat.cast_one, inv_one]
      ring_nf
      apply Finset.sum_congr rfl
      intro k hk
      simp [Nat.cast_add, add_comm]
    rw [hbase, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp only [e, if_neg hk0]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hk1R : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [reciprocal_partial_summation, hsum, hmain]
  ring

/-- A PNT partial-sum limit gives half the logarithmic Λ mass below `sqrt N`. -/
theorem short_reciprocal_mass_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun N : ℕ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), c d / d) /
          Real.log N) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun N : ℕ => Nat.sqrt N) atTop atTop := by
    have h := tendsto_nat_floor_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt] using h
  have hmass := (reciprocal_sum_div_log_of_partial_sum c hC).comp hsqrt
  have hprod := hmass.mul nat_sqrt_log_div_log_tendsto_half
  have hprod' : Tendsto (fun N : ℕ =>
      ((∑ d ∈ Finset.Icc 1 (Nat.sqrt N), c d / d) /
          Real.log (Nat.sqrt N : ℝ)) *
        (Real.log (Nat.sqrt N : ℝ) / Real.log N))
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
  have hs : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hlog : Real.log (Nat.sqrt N : ℝ) ≠ 0 := by
    apply (Real.log_pos _).ne'
    exact_mod_cast (by omega : 1 < Nat.sqrt N)
  have hset : Finset.Ioc 0 (Nat.sqrt N) = Finset.Icc 1 (Nat.sqrt N) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset]
  field_simp

/-- Real-cutoff form of the half-logarithmic reciprocal mass. -/
theorem real_short_reciprocal_mass_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun x : ℝ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), c d / d) /
          Real.log x) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hmass := (short_reciprocal_mass_of_partial_sum c hC).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hprod := hmass.mul hlog
  have hprod' : Tendsto
      (fun x : ℝ =>
        ((∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), c d / d) /
          Real.log (⌊x⌋₊ : ℝ)) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x))
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

/-- Adapt Chebyshev's psi asymptotic to the integer partial-sum interface. -/
theorem vonMangoldt_partial_sum_of_psi_equiv
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    Tendsto
      (fun N : ℕ =>
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) / (N : ℝ))
      atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'
  have hreal : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hpnt
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  convert hnat using 1
  ext N
  congr 1
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hzero : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt.map_zero
  rw [← Finset.add_sum_Ioc_eq_sum_Icc
    (f := ArithmeticFunction.vonMangoldt) (by omega : 0 ≤ N)]
  rw [hzero, zero_add]
  congr

/-- Chebyshev's psi asymptotic supplies the real short Λ mass. -/
theorem real_short_vonMangoldt_mass_of_psi_equiv
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    Tendsto
      (fun x : ℝ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          ArithmeticFunction.vonMangoldt d / d) /
          Real.log x) atTop (𝓝 (1 / 2 : ℝ)) :=
  real_short_reciprocal_mass_of_partial_sum _
    (vonMangoldt_partial_sum_of_psi_equiv hpnt)

/-- Every divisor in the short hyperbola sum samples the large argument range. -/
theorem short_range_samples_atTop (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt N),
      B ≤ (N : ℝ) / d := by
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine eventually_atTop.mpr ⟨K * K, ?_⟩
  intro N hN d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hds : d ≤ Nat.sqrt N := (Finset.mem_Ioc.mp hd).2
  have hKs : K ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  apply (le_div_iff₀ hdposR).2
  have hKR : B < (K : ℝ) := hK
  have hdsR : (d : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hds
  have hKsR : (K : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hKs
  have hsqR : ((Nat.sqrt N : ℕ) : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast hsq
  nlinarith

/-- Eventual liminf/limsup bounds hold uniformly on the short hyperbola range. -/
theorem short_range_local_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt N),
      liminf F atTop - ε ≤ F ((N : ℝ) / d) ∧
      F ((N : ℝ) / d) ≤ limsup F atTop + ε := by
  have hFl : ∀ᶠ x : ℝ in atTop, liminf F atTop - ε < F x :=
    eventually_lt_of_lt_liminf (by linarith) hlower
  have hFu : ∀ᶠ x : ℝ in atTop, F x < limsup F atTop + ε :=
    eventually_lt_of_limsup_lt (by linarith) hupper
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hFl.and hFu)
  filter_upwards [short_range_samples_atTop B] with N hN d hd
  exact ⟨(hB _ (hN d hd)).1.le, (hB _ (hN d hd)).2.le⟩

/-- Uniform large-argument bound for the real hyperbola cutoff. -/
theorem real_short_range_samples_atTop (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
      B ≤ x / d := by
  have hnat : ∀ᶠ x : ℝ in atTop,
      ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), B ≤ (⌊x⌋₊ : ℝ) / d :=
    tendsto_nat_floor_atTop.eventually (short_range_samples_atTop B)
  filter_upwards [hnat, eventually_ge_atTop (0 : ℝ)] with x hN hx d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  exact (hN d hd).trans (div_le_div_of_nonneg_right hfloor hdposR.le)

/-- Uniform liminf/limsup bounds on the real short hyperbola range. -/
theorem real_short_range_local_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
      liminf F atTop - ε ≤ F (x / d) ∧
      F (x / d) ≤ limsup F atTop + ε := by
  have hFl : ∀ᶠ x : ℝ in atTop, liminf F atTop - ε < F x :=
    eventually_lt_of_lt_liminf (by linarith) hlower
  have hFu : ∀ᶠ x : ℝ in atTop, F x < limsup F atTop + ε :=
    eventually_lt_of_limsup_lt (by linarith) hupper
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hFl.and hFu)
  filter_upwards [real_short_range_samples_atTop B] with x hx d hd
  exact ⟨(hB _ (hx d hd)).1.le, (hB _ (hx d hd)).2.le⟩

/-- A nonnegative weighted average inherits eventual bounds from all sampled values. -/
theorem weighted_sum_bounds
    {ι : Type*} [Preorder ι]
    (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (sample : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (α β : ℝ)
    (hw : ∀ᶠ x in atTop, ∀ d ∈ s x, 0 ≤ w x d)
    (hmass : Tendsto (fun x => ∑ d ∈ s x, w x d) atTop (𝓝 (1 / 2 : ℝ)))
    (hlocal : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ∀ d ∈ s x, α - ε ≤ F (sample x d) ∧ F (sample x d) ≤ β + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      α / 2 - ε ≤ ∑ d ∈ s x, F (sample x d) * w x d ∧
      (∑ d ∈ s x, F (sample x d) * w x d) ≤ β / 2 + ε := by
  intro ε hε
  have hlowlim : Tendsto (fun N => (α - ε) * ∑ d ∈ s N, w N d)
      atTop (𝓝 ((α - ε) / 2)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hmass)
  have hhighlim : Tendsto (fun N => (β + ε) * ∑ d ∈ s N, w N d)
      atTop (𝓝 ((β + ε) / 2)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hmass)
  have hlow : ∀ᶠ N in atTop,
      α / 2 - ε < (α - ε) * ∑ d ∈ s N, w N d :=
    hlowlim.eventually (eventually_gt_nhds (by linarith))
  have hhigh : ∀ᶠ N in atTop,
      (β + ε) * ∑ d ∈ s N, w N d < β / 2 + ε :=
    hhighlim.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hw, hlocal ε hε, hlow, hhigh] with N hW hN hl hh
  have hsumlow : (α - ε) * ∑ d ∈ s N, w N d ≤
      ∑ d ∈ s N, F (sample N d) * w N d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right (hN d hd).1 (hW d hd)
  have hsumhigh : (∑ d ∈ s N, F (sample N d) * w N d) ≤
      (β + ε) * ∑ d ∈ s N, w N d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right (hN d hd).2 (hW d hd)
  exact ⟨le_trans hl.le hsumlow, le_trans hsumhigh hh.le⟩

/-- The short von Mangoldt weighted sum, conditional only on its normalized mass limit. -/
theorem vonMangoldt_short_sum_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hmass : Tendsto
      (fun N : ℕ =>
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)
      atTop (𝓝 (1 / 2 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          F ((N : ℝ) / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          F ((N : ℝ) / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)) ≤
        limsup F atTop / 2 + ε := by
  apply weighted_sum_bounds
    (fun N => Finset.Ioc 0 (Nat.sqrt N))
    (fun N d => (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)
    (fun N d => (N : ℝ) / d) F
    (liminf F atTop) (limsup F atTop) ?_ hmass ?_
  · refine eventually_atTop.mpr ⟨2, ?_⟩
    intro N hN d hd
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdposR.le)
      hlog.le
  · exact short_range_local_bounds F hupper hlower

/-- Real-cutoff version of the short von Mangoldt weighted sum. -/
theorem real_vonMangoldt_short_sum_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hmass : Tendsto
      (fun x : ℝ =>
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
      atTop (𝓝 (1 / 2 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) ≤
        limsup F atTop / 2 + ε := by
  apply weighted_sum_bounds
    (fun x : ℝ => Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊))
    (fun x d => (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
    (fun x d => x / d) F
    (liminf F atTop) (limsup F atTop) ?_ hmass ?_
  · refine eventually_atTop.mpr ⟨2, ?_⟩
    intro x hx d hd
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdposR.le)
      hlog.le
  · exact real_short_range_local_bounds F hupper hlower

/-- The Λ weighted bounds with only the psi asymptotic as analytic input. -/
theorem real_vonMangoldt_short_sum_bounds_of_psi_equiv (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) ≤
        limsup F atTop / 2 + ε := by
  apply real_vonMangoldt_short_sum_bounds F hupper hlower
  convert real_short_vonMangoldt_mass_of_psi_equiv hpnt using 1
  ext x
  rw [Finset.sum_div]

/-- Rewrite the normalized Λ short sum in terms of the cumulative count. -/
theorem real_vonMangoldt_weighted_sum_eq (A : ℝ → ℝ) (x : ℝ)
    (hx : 0 < x) :
    (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
        (A (x / d) / (x / d)) *
          ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) =
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt d * A (x / d)) /
        (x * Real.log x) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hxne : x ≠ 0 := hx.ne'
  have hxd : x / (d : ℝ) ≠ 0 := div_ne_zero hxne hdne
  field_simp

/-- The analytic end of the hyperbola identity, with its two weighted sums isolated. -/
theorem inequalities_from_weighted_bounds
    (F HΛ Ha S : ℕ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hidentity : ∀ N, S N = F N + HΛ N + Ha N)
    (hS : Tendsto S atTop (𝓝 (2 * a)))
    (hHa : Tendsto Ha atTop (𝓝 (a / 2)))
    (hΛ : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, liminf F atTop / 2 - ε ≤ HΛ N ∧
        HΛ N ≤ limsup F atTop / 2 + ε) :
    2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2 ∧
      limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a := by
  let α := liminf F atTop
  let β := limsup F atTop
  have hlo : 2 * a - β / 2 - a / 2 ≤ α := by
    apply (le_liminf_iff' hupper.isCoboundedUnder_ge hlower).2
    intro y hy
    let ε := (2 * a - β / 2 - a / 2 - y) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ N in atTop, 2 * a - ε < S N :=
      hS.eventually (eventually_gt_nhds (by linarith))
    have hHa' : ∀ᶠ N in atTop, Ha N < a / 2 + ε :=
      hHa.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with N hSN hHN hΛN
    rw [hidentity] at hSN
    dsimp [ε] at *
    linarith [hΛN.2]
  have hhi : β ≤ 2 * a - α / 2 - a / 2 := by
    apply (limsup_le_iff hlower.isCoboundedUnder_le hupper).2
    intro y hy
    let ε := (y - (2 * a - α / 2 - a / 2)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ N in atTop, S N < 2 * a + ε :=
      hS.eventually (eventually_lt_nhds (by linarith))
    have hHa' : ∀ᶠ N in atTop, a / 2 - ε < Ha N :=
      hHa.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with N hSN hHN hΛN
    rw [hidentity] at hSN
    dsimp [ε] at *
    linarith [hΛN.1]
  constructor <;> dsimp [α, β] at * <;> linarith

/-- The same endpoint with real cutoff, matching the benchmark's liminf and limsup. -/
theorem real_inequalities_from_weighted_bounds
    (F HΛ Ha S : ℝ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hidentity : ∀ x, S x = F x + HΛ x + Ha x)
    (hS : Tendsto S atTop (𝓝 (2 * a)))
    (hHa : Tendsto Ha atTop (𝓝 (a / 2)))
    (hΛ : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in atTop, liminf F atTop / 2 - ε ≤ HΛ x ∧
        HΛ x ≤ limsup F atTop / 2 + ε) :
    2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2 ∧
      limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a := by
  let α := liminf F atTop
  let β := limsup F atTop
  have hlo : 2 * a - β / 2 - a / 2 ≤ α := by
    apply (le_liminf_iff' hupper.isCoboundedUnder_ge hlower).2
    intro y hy
    let ε := (2 * a - β / 2 - a / 2 - y) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ x in atTop, 2 * a - ε < S x :=
      hS.eventually (eventually_gt_nhds (by linarith))
    have hHa' : ∀ᶠ x in atTop, Ha x < a / 2 + ε :=
      hHa.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with x hSx hHx hΛx
    rw [hidentity] at hSx
    dsimp [ε] at *
    linarith [hΛx.2]
  have hhi : β ≤ 2 * a - α / 2 - a / 2 := by
    apply (limsup_le_iff hlower.isCoboundedUnder_le hupper).2
    intro y hy
    let ε := (y - (2 * a - α / 2 - a / 2)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ x in atTop, S x < 2 * a + ε :=
      hS.eventually (eventually_lt_nhds (by linarith))
    have hHa' : ∀ᶠ x in atTop, a / 2 - ε < Ha x :=
      hHa.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with x hSx hHx hΛx
    rw [hidentity] at hSx
    dsimp [ε] at *
    linarith [hΛx.1]
  constructor <;> dsimp [α, β] at * <;> linarith

/-- Algebraic end of Apostol's Exercise 28 once the two weighted sums are bounded. -/
theorem conclude (F : ℝ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hlo : 2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2)
    (hhi : limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a) :
    liminf F atTop = a ∧ limsup F atTop = a ∧ Tendsto F atTop (𝓝 a) := by
  have hle : liminf F atTop ≤ limsup F atTop := liminf_le_limsup hupper hlower
  have hinf : liminf F atTop = a := by linarith
  have hsup : limsup F atTop = a := by linarith
  exact ⟨hinf, hsup, tendsto_of_liminf_eq_limsup hinf hsup hupper hlower⟩

end NT0063LiminfFinal


open Finset

namespace NT0063LambdaRewrite

theorem lambda_weighted_average (A : ℝ → ℝ) (x : ℝ) (hx : 1 < x) :
    (1 / (x * Real.log x)) *
      (∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        A (x / d) * ArithmeticFunction.vonMangoldt d) =
      ∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        (A (x / d) / (x / d)) *
          ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp

end NT0063LambdaRewrite



open Finset Filter Asymptotics
open scoped Topology

namespace NT0063Final

noncomputable def psiAux (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private theorem psiAux_eq_chebyshev (x : ℝ) : psiAux x = Chebyshev.psi x := by
  rw [psiAux, Chebyshev.psi_eq_sum_Icc]
  have hset : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

theorem final_of_normalized_ex27
    (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x)) =o[atTop]
          (fun x : ℝ => x / Real.log x))
    (pnt : psiAux ~[atTop] (fun x : ℝ => x))
    (hEx27 : Tendsto
      (fun x : ℝ =>
        A x / x +
          (1 / (x * Real.log x)) *
            (∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊,
              A (x / d) * ArithmeticFunction.vonMangoldt d) +
          (1 / (x * Real.log x)) *
            (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psiAux (x / n) * a n))
      atTop (𝓝 (2 * acoef))) :
    let α := liminf (fun x : ℝ => A x / x) atTop
    let β := limsup (fun x : ℝ => A x / x) atTop
    α + β / 2 + acoef / 2 ≥ 2 * acoef ∧
      β + α / 2 + acoef / 2 ≤ 2 * acoef ∧
      α = acoef ∧ β = acoef ∧
      Tendsto (fun x : ℝ => A x / x) atTop (𝓝 acoef) := by
  dsimp only
  let F : ℝ → ℝ := fun x => A x / x
  let HΛ : ℝ → ℝ := fun x =>
    ∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
      F (x / d) *
        ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
  let Ha : ℝ → ℝ := fun x =>
    (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * psiAux (x / n)) /
      (x * Real.log x)
  let S : ℝ → ℝ := fun x => F x + HΛ x + Ha x
  have hhyp' : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x) := hhyp
  have hbound := NT0063Shapiro.cumulative_ratio_isBoundedUnder
    a acoef bcoef hnonneg hhyp'
  have hFupper : atTop.IsBoundedUnder (· ≤ ·) F := by
    convert hbound.1 using 1
    funext x
    simp only [F, NT0063Shapiro.countSum, hA]
  have hFlower : atTop.IsBoundedUnder (· ≥ ·) F := by
    convert hbound.2 using 1
    funext x
    simp only [F, NT0063Shapiro.countSum, hA]
  have hpnt' : Chebyshev.psi ~[atTop] (fun x : ℝ => x) := by
    convert pnt using 1
  have hΛ := NT0063LiminfFinal.real_vonMangoldt_short_sum_bounds_of_psi_equiv
    F hFupper hFlower hpnt'
  have hHa' := NT0063Ha.psi_short_weighted_limit_of_hypothesis
    a psiAux acoef bcoef hnonneg hhyp' pnt.isLittleO
  have hHa : Tendsto Ha atTop (𝓝 (acoef / 2)) := by
    convert hHa' using 1
  have hS : Tendsto S atTop (𝓝 (2 * acoef)) := by
    apply hEx27.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hcut := NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x (by linarith)
    have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    change _ = S x
    dsimp [S, F, HΛ, Ha]
    rw [← hcut]
    have hset' : Ioc 0 ⌊Real.sqrt x⌋₊ = Icc 1 ⌊Real.sqrt x⌋₊ := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hset']
    have hlam := NT0063LambdaRewrite.lambda_weighted_average A x hx
    rw [← hset, ← hcut] at hlam
    rw [← hlam]
    have hcomm :
        (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psiAux (x / n) * a n) =
          ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * psiAux (x / n) := by
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hcomm]
    ring
  have hineq := NT0063LiminfFinal.real_inequalities_from_weighted_bounds
    F HΛ Ha S acoef hFupper hFlower (fun x => rfl) hS hHa hΛ
  have hfinal := NT0063LiminfFinal.conclude F acoef hFupper hFlower
    hineq.1 hineq.2
  dsimp [F] at hineq hfinal
  exact ⟨hineq.1, hineq.2, hfinal.1, hfinal.2.1, hfinal.2.2⟩

end NT0063Final

namespace Apostol_Ch4_Ex28

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

theorem statement (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x))
    (pnt : (psi) ~[atTop] (fun x : ℝ => x)) :
    let α := Filter.liminf (fun x : ℝ => A x / x) atTop
    let β := Filter.limsup (fun x : ℝ => A x / x) atTop
    (α + β / 2 + acoef / 2 ≥ 2 * acoef)
      ∧ (β + α / 2 + acoef / 2 ≤ 2 * acoef)
      ∧ α = acoef ∧ β = acoef
      ∧ Tendsto (fun x : ℝ => A x / x) atTop (nhds acoef) := by
  have hpsi : psi = NT0063Final.psiAux := by
    funext x
    rfl
  have hpnt' : NT0063Final.psiAux ~[atTop] (fun x : ℝ => x) := by
    simpa only [← hpsi] using pnt
  have hEx27small := Apostol_Ch4_Ex27.statement_b a acoef bcoef hnonneg A hA hhyp
  have hpsi27 : Apostol_Ch4_Ex27.psi = NT0063Final.psiAux := by
    funext x
    rfl
  have hEx27 : Tendsto
      (fun x : ℝ =>
        A x / x +
          (1 / (x * Real.log x)) *
            (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              A (x / d) * ArithmeticFunction.vonMangoldt d) +
          (1 / (x * Real.log x)) *
            (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              NT0063Final.psiAux (x / n) * a n))
      atTop (nhds (2 * acoef)) := by
    have hz := (isLittleO_one_iff ℝ).mp hEx27small
    have hshift := hz.add_const (2 * acoef)
    have hshift' : Tendsto
        (fun x : ℝ =>
          (A x / x +
            (1 / (x * Real.log x)) *
              (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / d) * ArithmeticFunction.vonMangoldt d) +
            (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                Apostol_Ch4_Ex27.psi (x / n) * a n) - 2 * acoef) +
              2 * acoef)
        atTop (nhds (2 * acoef)) := by
      simpa only [zero_add] using hshift
    apply hshift'.congr'
    filter_upwards with x
    rw [hpsi27]
    ring
  exact NT0063Final.final_of_normalized_ex27
    a acoef bcoef hnonneg A hA hhyp hpnt' hEx27

#print axioms statement

end Apostol_Ch4_Ex28

open Finset Asymptotics Filter
namespace Apostol_Ch4_Ex29
noncomputable def a (n : ℕ) : ℝ := 1 + (ArithmeticFunction.moebius n : ℝ)

noncomputable def A (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, a n

private theorem a_nonneg (n : ℕ) : 0 ≤ a n := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [a]
  have hm : -(1 : ℝ) ≤ (ArithmeticFunction.moebius n : ℝ) := by
    exact_mod_cast (neg_le_of_abs_le h)
  linarith

private theorem divisor_sum_a (n : ℕ) :
    (∑ d ∈ n.divisors, a d) =
      ArithmeticFunction.sigma 0 n + if n = 1 then 1 else 0 := by
  simp only [a, Finset.sum_add_distrib]
  have hμ : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa [ArithmeticFunction.one_apply] using h
  have hσ : (∑ d ∈ n.divisors, (1 : ℝ)) = ArithmeticFunction.sigma 0 n := by
    simp [ArithmeticFunction.sigma_zero_apply]
  rw [hμ, hσ]

private theorem weighted_floor_eq_divisor_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, f d * ((N / d : ℕ) : ℝ)) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hleft :
        (∑ d ∈ Icc 1 (N + 1), f d * ((((N + 1) / d : ℕ)) : ℝ)) =
          (∑ d ∈ Icc 1 N, f d * ((N / d : ℕ) : ℝ)) +
            ∑ d ∈ (N + 1).divisors, f d := by
      have he : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext d
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, sum_insert (by simp), Nat.div_self (by omega : 0 < N + 1)]
      simp only [Nat.cast_one, mul_one]
      have hstep :
          (∑ d ∈ Icc 1 N, f d * ((((N + 1) / d : ℕ)) : ℝ)) =
            (∑ d ∈ Icc 1 N, f d * ((N / d : ℕ) : ℝ)) +
              ∑ d ∈ Icc 1 N with d ∣ N + 1, f d := by
        rw [sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro d hd
        rw [Nat.succ_div]
        split_ifs <;> push_cast <;> ring
      rw [hstep]
      have hdiv : (N + 1).divisors =
          insert (N + 1) (Icc 1 N |>.filter (· ∣ N + 1)) := by
        ext d
        simp only [Nat.mem_divisors, mem_insert, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hdd, hn⟩
          have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdd (by omega)
          have hle := Nat.le_of_dvd (by omega : 0 < N + 1) hdd
          by_cases he : d = N + 1
          · exact Or.inl he
          · exact Or.inr ⟨⟨hdp, by omega⟩, hdd⟩
        · rintro (he | ⟨⟨hdp, hle⟩, hdd⟩)
          · subst d; exact ⟨dvd_refl _, by omega⟩
          · exact ⟨hdd, by omega⟩
      rw [hdiv, sum_insert (by simp)]
      ring
    rw [hleft, ih]
    have he : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), add_comm]

private theorem weighted_floor_a (N : ℕ) :
    (∑ d ∈ Icc 1 N, a d * ((N / d : ℕ) : ℝ)) =
      (∑ n ∈ Icc 1 N, ArithmeticFunction.sigma 0 n) + if 1 ≤ N then 1 else 0 := by
  rw [weighted_floor_eq_divisor_sum]
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      (∑ d ∈ n.divisors, a d) =
        ArithmeticFunction.sigma 0 n + if n = 1 then 1 else 0 :=
    divisor_sum_a n
  rw [sum_congr rfl hpoint]
  rw [sum_add_distrib]
  by_cases hN : 1 ≤ N
  · simp [hN]
  · have : N = 0 := by omega
    subst N
    simp

private theorem weighted_floor_a_real (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) +
        if 1 ≤ ⌊x⌋₊ then 1 else 0 := by
  have hf : (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * (((⌊x⌋₊ / n : ℕ)) : ℝ) := by
    apply sum_congr rfl
    intro n hn
    rw [Nat.floor_div_natCast]
  rw [hf, weighted_floor_a]

noncomputable def mertensM (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)

private theorem sum_a_eq_floor_add_M (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, a n) = (⌊x⌋₊ : ℝ) + mertensM x := by
  simp only [a, sum_add_distrib, mertensM]
  simp

private theorem floor_div_self_tendsto_one :
    Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) :=
  tendsto_nat_floor_div_atTop

private theorem mertens_limit_of_ratio_limit
    (hA : Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x)
      atTop (nhds 1)) :
    Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  have h := hA.sub floor_div_self_tendsto_one
  have he : (fun x : ℝ => (1 / x) * mertensM x) =ᶠ[atTop]
      (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x - (⌊x⌋₊ : ℝ) / x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [sum_a_eq_floor_add_M]
    field_simp
    ring
  simpa using h.congr' he.symm

private theorem mertens_limit_of_mu_pnt
    (hμ : (fun x : ℝ => ∑ n ∈ range ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ)) =o[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  have hsum (x : ℝ) : mertensM x =
      (∑ n ∈ range ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)) +
        (ArithmeticFunction.moebius ⌊x⌋₊ : ℝ) := by
    have heq : Icc 1 ⌊x⌋₊ = Ico 1 (⌊x⌋₊ + 1) := by
      ext n
      simp only [mem_Icc, mem_Ico]
      omega
    rw [mertensM, heq, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_succ]
    simp [ArithmeticFunction.moebius.map_zero]
  have hμfloor : (fun x : ℝ => (ArithmeticFunction.moebius ⌊x⌋₊ : ℝ))
      =o[atTop] (fun x : ℝ => x) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hbound (x : ℝ) :
          |(ArithmeticFunction.moebius ⌊x⌋₊ : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hlim : Tendsto (fun x : ℝ => 1 / |x|) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_atTop_atTop)
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
      intro x
      simp only [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hbound x) (abs_nonneg x)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      intro h
      exact (hx.ne' h).elim
  have hM : mertensM =o[atTop] (fun x : ℝ => x) := by
    convert hμ.add hμfloor using 1
    funext x
    exact hsum x
  rw [Asymptotics.isLittleO_iff_tendsto'] at hM
  · simpa [one_div, div_eq_mul_inv, mul_comm] using hM
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    intro h
    exact (hx.ne' h).elim

private theorem x_div_log_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
      simpa only [pow_one, one_mul, add_zero] using h
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact Set.mem_Ioi.mpr (div_pos (Real.log_pos (by linarith)) (by linarith))
  have h := tendsto_inv_nhdsGT_zero.comp hlog
  simpa only [Function.comp_def, inv_div] using h

private theorem constant_isLittleO_x_div_log :
    (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun x => x / Real.log x) := by
  exact isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp x_div_log_atTop))

private theorem weighted_hypothesis_of_divisor_asymptotic
    (hD : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ((fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) := by
  have hE : (fun x : ℝ => if 1 ≤ ⌊x⌋₊ then (1 : ℝ) else 0)
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
    apply constant_isLittleO_x_div_log.congr'
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simp [Nat.one_le_floor_iff, hx]
    · exact EventuallyEq.rfl
  convert hD.add hE using 1
  funext x
  rw [weighted_floor_a_real]
  ring

private theorem statement_of_divisor_asymptotic_and_mu_pnt
    (hD : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
        =o[atTop] (fun x : ℝ => x / Real.log x))
    (hμ : (fun x : ℝ => ∑ n ∈ range ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ)) =o[atTop] (fun x : ℝ => x)) :
    (∀ n, 0 ≤ a n)
      ∧ ((fun x : ℝ =>
            (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
              - ((1 : ℝ) * x * Real.log x
                  + (2 * Real.eulerMascheroniConstant - 1) * x))
          =o[atTop] (fun x : ℝ => x / Real.log x))
      ∧ Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  refine ⟨a_nonneg, ?_, mertens_limit_of_mu_pnt hμ⟩
  simpa only [one_mul] using weighted_hypothesis_of_divisor_asymptotic hD

private theorem statement_of_divisor_asymptotic_and_ratio_limit
    (hD : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
        =o[atTop] (fun x : ℝ => x / Real.log x))
    (hRatio : Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x)
      atTop (nhds 1)) :
    (∀ n, 0 ≤ a n)
      ∧ ((fun x : ℝ =>
            (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
              - ((1 : ℝ) * x * Real.log x
                  + (2 * Real.eulerMascheroniConstant - 1) * x))
          =o[atTop] (fun x : ℝ => x / Real.log x))
      ∧ Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  refine ⟨a_nonneg, ?_, mertens_limit_of_ratio_limit hRatio⟩
  simpa only [one_mul] using weighted_hypothesis_of_divisor_asymptotic hD

private theorem statement_of_ex28
    (hEx28 : A ~[atTop] (fun x : ℝ => x)) :
    (∀ n, 0 ≤ a n)
      ∧ ((fun x : ℝ =>
            (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
              - ((1 : ℝ) * x * Real.log x
                  + (2 * Real.eulerMascheroniConstant - 1) * x))
          =o[atTop] (fun x : ℝ => x / Real.log x))
      ∧ Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  have hratio : Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x)
      atTop (nhds 1) := by
    have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hx.ne'
    simpa only [A] using (isEquivalent_iff_tendsto_one hne).mp hEx28
  exact statement_of_divisor_asymptotic_and_ratio_limit divisor_asymptotic hratio

theorem statement :
    (∀ n, 0 ≤ a n)
      ∧ ((fun x : ℝ =>
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
              - ((1 : ℝ) * x * Real.log x
                  + (2 * Real.eulerMascheroniConstant - 1) * x))
          =o[atTop] (fun x : ℝ => x / Real.log x))
      ∧ Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  have hhyp : (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        ((1 : ℝ) * x * Real.log x +
          (2 * Real.eulerMascheroniConstant - 1) * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
    simpa only [one_mul] using weighted_hypothesis_of_divisor_asymptotic divisor_asymptotic
  have hpnt : Apostol_Ch4_Ex28.psi ~[atTop] (fun x : ℝ => x) := by
    have heq : Apostol_Ch4_Ex28.psi = Apostol_Ch4_Ex30.psi := by
      funext x
      rfl
    rw [heq]
    simpa only [Apostol_Ch4_Ex30.psi_eq_chebyshev] using NT0065_WeakPNT''
  obtain ⟨_, _, _, _, hratio⟩ := Apostol_Ch4_Ex28.statement
    a 1 (2 * Real.eulerMascheroniConstant - 1) a_nonneg A
    (fun _ => rfl) hhyp hpnt
  exact statement_of_divisor_asymptotic_and_ratio_limit divisor_asymptotic hratio

#print axioms statement


end Apostol_Ch4_Ex29
#print axioms Apostol_Ch4_Ex29.divisor_asymptotic
#print axioms Apostol_Ch4_Ex29.statement_of_ex28

