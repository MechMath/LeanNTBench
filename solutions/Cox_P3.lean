/- @problem
id:          NT-0171
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/181
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-!
Standalone reference proof for NT0171.

The integral binary quadratic form shell and reduction code below are
reused from prior NT0171 work, adapted from `solutions/Cox_P28.lean` by
the LeanNTBench contributors. The Euclidean division construction for
Z[√2] follows Mathlib's GaussianInt construction (Chris Hughes and the
Mathlib contributors), with the absolute value of the indefinite norm.
All further proof support is inlined here.

The arithmetic route is elementary: reduce discriminant -56 forms,
construct p=a²-2b² by Euclidean division, evaluate the quartic character
by quadratic reciprocity, and distinguish the two principal-genus forms
using primitive representations of p and 9p.
-/

/- Adapted from Cox_P28 by the existing LeanNTBench contributors; proof-only shell. -/

namespace Cox_P3

namespace Cox_BQF

/- FIDELITY: Mathlib (as of this Lean/Mathlib version) has no theory of integral
binary quadratic forms up to SL₂(ℤ)-equivalence (no discriminant-D form classes,
reduction theory, or form class number); `QuadraticForm R M` is the general
module-valued notion and carries none of this API. The following shell carries
the genuine defining data of Cox §2: forms `ax² + bxy + cy²` with `a b c : ℤ`,
evaluation, discriminant, primitivity, positive definiteness, the substitution
action of `SL₂(ℤ)` (proper equivalence), (proper) representation, reduced forms,
the set of classes of primitive positive definite forms of discriminant `D`, the
class number `h(D)`, and the principal form. -/

/-- An integral binary quadratic form `f(x, y) = a·x² + b·xy + c·y²`. -/
structure BQF where
  /-- coefficient of `x²` -/
  a : ℤ
  /-- coefficient of `xy` -/
  b : ℤ
  /-- coefficient of `y²` -/
  c : ℤ

/-- Evaluation: `f(x, y) = a·x² + b·xy + c·y²`. -/
def BQF.eval (f : BQF) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- The discriminant `D = b² - 4ac` of a binary quadratic form. -/
def BQF.disc (f : BQF) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- A form is primitive when its coefficients are coprime, `gcd(a, b, c) = 1`. -/
def BQF.IsPrimitive (f : BQF) : Prop :=
  Nat.gcd f.a.natAbs (Nat.gcd f.b.natAbs f.c.natAbs) = 1

/-- A form is positive definite when it takes positive values at every
`(x, y) ≠ (0, 0)` (equivalently, `a > 0` and `disc f < 0`). -/
def BQF.IsPosDef (f : BQF) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y

/-- The substitution action of `SL₂(ℤ)`: for `M = (α β; γ δ)` with `det M = 1`,
`(f.transform M)(x, y) = f(αx + βy, γx + δy)`, written out coefficientwise. -/
def BQF.transform (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : BQF where
  a := f.eval (M.1 0 0) (M.1 1 0)
  b := 2 * f.a * (M.1 0 0) * (M.1 0 1) +
        f.b * ((M.1 0 0) * (M.1 1 1) + (M.1 0 1) * (M.1 1 0)) +
        2 * f.c * (M.1 1 0) * (M.1 1 1)
  c := f.eval (M.1 0 1) (M.1 1 1)

/-- Two forms are properly equivalent when one is obtained from the other by an
`SL₂(ℤ)` substitution (Cox (2.1)–(2.2): equivalence of determinant `+1`). This is
an equivalence relation, being orbit-equality for a group action. -/
def ProperlyEquiv (f g : BQF) : Prop :=
  ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ, g = f.transform M

/-- `f` represents `m`: `f(x, y) = m` for some integers `x, y`. -/
def BQF.Represents (f : BQF) (m : ℤ) : Prop :=
  ∃ x y : ℤ, f.eval x y = m

/-- `f` properly represents `m`: `f(x, y) = m` for some coprime integers `x, y`
(`gcd(x, y) = 1`). -/
def BQF.ProperlyRepresents (f : BQF) (m : ℤ) : Prop :=
  ∃ x y : ℤ, IsCoprime x y ∧ f.eval x y = m

/-- A (primitive positive definite) form is reduced (Cox, Definition 2.7) when
`|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`. -/
def BQF.IsReduced (f : BQF) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ ((|f.b| = f.a ∨ f.a = f.c) → 0 ≤ f.b)

set_option maxHeartbeats 1200000

theorem transform_eval (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x y : ℤ) : (f.transform M).eval x y =
    f.eval (M.1 0 0*x+M.1 0 1*y) (M.1 1 0*x+M.1 1 1*y) := by
  simp only [BQF.eval,BQF.transform]
  ring
theorem transform_one (f : BQF) : f.transform 1 = f := by
  cases f
  simp [BQF.transform,BQF.eval]
theorem transform_mul (f : BQF) (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).transform N = f.transform (M*N) := by
  cases f
  simp only [BQF.transform,BQF.eval,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two]
  congr 1 <;> ring
theorem pos_transform (f : BQF) (hf : f.IsPosDef)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.transform M).IsPosDef := by
  intro x y hxy
  rw [transform_eval]
  apply hf
  by_contra hn
  push Not at hn
  have hd := M.property
  rw [Matrix.det_fin_two] at hd
  have hx : x=0 := by
    linear_combination M.1 1 1*hn.1-M.1 0 1*hn.2-x*hd
  have hy : y=0 := by
    linear_combination M.1 0 0*hn.2-M.1 1 0*hn.1-y*hd
  simp_all
theorem pos_a (f : BQF) (hf : f.IsPosDef) : 0 < f.a := by
  simpa [BQF.eval] using hf 1 0 (Or.inl (by decide))
private def shift (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1,n;0,1],by simp [Matrix.det_fin_two_of]⟩
private def swap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two_of]⟩
theorem transform_shift (f : BQF) (n : ℤ) :
    f.transform (shift n) = ⟨f.a,f.b+2*f.a*n,f.a*n^2+f.b*n+f.c⟩ := by
  simp [BQF.transform,BQF.eval,shift]
  ring
theorem transform_swap (f : BQF) :
    f.transform swap = ⟨f.c,-f.b,f.a⟩ := by
  simp [BQF.transform,BQF.eval,swap]

theorem reduced_eval_bound (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
    (x y : ℤ) : f.a*(x^2+y^2) ≤ 2*f.eval x y := by
  have hb := abs_le.mp hf.1
  have hsq1 := mul_nonneg ha.le (sq_nonneg (x+y))
  have hsq2 := mul_nonneg ha.le (sq_nonneg (x-y))
  have hc := mul_nonneg (sub_nonneg.mpr hf.2.1) (sq_nonneg y)
  by_cases hxy : 0≤x*y
  · have h := mul_nonneg (by omega : 0≤f.b+f.a) hxy
    dsimp [BQF.eval]
    nlinarith
  · have h := mul_nonneg (by omega : 0≤f.a-f.b) (by omega : 0≤-(x*y))
    dsimp [BQF.eval]
    nlinarith
theorem reduced_min (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
    (x y : ℤ) (hxy : x≠0 ∨ y≠0) : f.a≤f.eval x y := by
  have hh := reduced_eval_bound f hf ha x y
  by_cases hn : 2≤x^2+y^2
  · nlinarith
  · have hx : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg y]
    have hy : -1≤y ∧ y≤1 := by constructor <;> nlinarith [sq_nonneg x]
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    interval_cases x <;> interval_cases y <;> simp_all [BQF.eval] <;> exact hf.2.1
theorem reduced_small_rep (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
    (x y : ℤ) (he : f.eval x y=f.a) : (-1≤x ∧ x≤1) ∧ (-1≤y ∧ y≤1) := by
  have hh := reduced_eval_bound f hf ha x y
  rw [he] at hh
  have hs : x^2+y^2≤2 := by nlinarith
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
theorem transform_disc (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).disc=f.disc := by
  have hd := M.property
  rw [Matrix.det_fin_two] at hd
  have he : (f.transform M).disc=f.disc*(M.1 0 0*M.1 1 1-M.1 0 1*M.1 1 0)^2 := by
    dsimp [BQF.disc,BQF.transform,BQF.eval]
    ring
  rw [he,hd]
  ring

theorem reduced_unique (f g : BQF) (hf : f.IsReduced) (hg : g.IsReduced)
    (hfp : f.IsPosDef) (hgp : g.IsPosDef) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hM : g=f.transform M) : g=f := by
  have hfa := pos_a f hfp
  have hga := pos_a g hgp
  have hinv : f=g.transform M⁻¹ := by rw [hM,transform_mul,mul_inv_cancel,transform_one]
  have hcol (N : Matrix.SpecialLinearGroup (Fin 2) ℤ) : N.1 0 0≠0 ∨ N.1 1 0≠0 := by
    have hd := N.property
    rw [Matrix.det_fin_two] at hd
    by_contra hn
    push Not at hn
    rw [hn.1,hn.2] at hd
    norm_num at hd
  have hae : g.a=f.a := by
    have hl := reduced_min f hf hfa (M.1 0 0) (M.1 1 0) (hcol M)
    have hr := reduced_min g hg hga (M⁻¹.1 0 0) (M⁻¹.1 1 0) (hcol M⁻¹)
    have h1 : g.a=f.eval (M.1 0 0) (M.1 1 0) := by rw [hM]; rfl
    have h2 : f.a=g.eval (M⁻¹.1 0 0) (M⁻¹.1 1 0) := by rw [hinv]; rfl
    omega
  have hbounds := reduced_small_rep f hf hfa (M.1 0 0) (M.1 1 0)
    (by change (f.transform M).a=f.a; rw [←hM,hae])
  have hinvbounds := reduced_small_rep g hg hga (M⁻¹.1 0 0) (M⁻¹.1 1 0)
    (by change (g.transform M⁻¹).a=g.a; rw [←hinv,hae])
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at hinvbounds
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hinvbounds
  obtain ⟨⟨hαlo,hαhi⟩,⟨hγlo,hγhi⟩⟩ := hbounds
  have hδlo : -1≤M.1 1 1 := hinvbounds.1.1
  have hδhi : M.1 1 1≤1 := hinvbounds.1.2
  have hd := M.property
  rw [Matrix.det_fin_two] at hd
  have hb : g.b=2*f.a*M.1 0 0*M.1 0 1+f.b*(M.1 0 0*M.1 1 1+M.1 0 1*M.1 1 0)+
      2*f.c*M.1 1 0*M.1 1 1 := by rw [hM]; rfl
  have hβ : -2≤M.1 0 1 ∧ M.1 0 1≤2 := by
    have hfb := abs_le.mp hf.1
    have hgb := abs_le.mp hg.1
    rw [hae] at hgb
    interval_cases hα : M.1 0 0 <;> interval_cases hγ : M.1 1 0 <;>
      interval_cases hδ : M.1 1 1 <;> norm_num [hα,hγ,hδ] at hd
    all_goals norm_num [hα,hγ,hδ] at hb
    all_goals constructor <;> nlinarith
  obtain ⟨hβlo,hβhi⟩ := hβ
  have hbe : g.b=f.b := by
    have hfb := abs_le.mp hf.1
    have hgb := abs_le.mp hg.1
    rw [hae] at hgb
    have hfc := hf.2.1
    have hgc := hg.2.1
    have hfaeq : f.eval (M.1 0 0) (M.1 1 0)=f.a := by
      change (f.transform M).a=f.a
      rw [←hM,hae]
    have hceq : g.c=f.eval (M.1 0 1) (M.1 1 1) := by rw [hM]; rfl
    have hfs := hf.2.2
    have hgs := hg.2.2
    have hfstrict : -f.a<f.b := by
      by_contra hn
      have he : f.b = -f.a := by omega
      have hb0 := hfs (Or.inl (by rw [he,abs_neg,abs_of_pos hfa]))
      omega
    have hgstrict : -f.a<g.b := by
      by_contra hn
      have he : g.b = -g.a := by omega
      have hb0 := hgs (Or.inl (by rw [he,abs_neg,abs_of_pos hga]))
      omega
    have hfboundary : f.a≠f.c ∨ 0≤f.b := by
      by_cases he : f.a=f.c
      · exact Or.inr (hfs (Or.inr he))
      · exact Or.inl he
    have hgboundary : g.a≠g.c ∨ 0≤g.b := by
      by_cases he : g.a=g.c
      · exact Or.inr (hgs (Or.inr he))
      · exact Or.inl he
    interval_cases hα : M.1 0 0 <;> interval_cases hγ : M.1 1 0 <;>
      interval_cases hδ : M.1 1 1 <;> interval_cases hβ : M.1 0 1 <;>
        norm_num [hα,hγ,hδ,hβ] at hd
    all_goals norm_num [hα,hγ,hδ,hβ] at hb
    all_goals norm_num [hα,hγ,BQF.eval] at hfaeq
    all_goals norm_num [hβ,hδ,BQF.eval] at hceq
    all_goals omega
  have hce : g.c=f.c := by
    have hh := transform_disc f M
    rw [←hM] at hh
    dsimp [BQF.disc] at hh
    rw [hae,hbe] at hh
    nlinarith
  cases f
  cases g
  congr 1

theorem reduced_exists (f : BQF) (hf : f.IsPosDef) :
    ∃ g : BQF, g.IsReduced ∧ ProperlyEquiv f g := by
  classical
  let M := Function.argmin (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (f.transform M).a.natAbs)
  let g := f.transform M
  have hg : g.IsPosDef := pos_transform f hf M
  have hga : 0 < g.a := pos_a g hg
  have hmin (N : Matrix.SpecialLinearGroup (Fin 2) ℤ) : g.a ≤ (g.transform N).a := by
    have hn := Function.argmin_le
      (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => (f.transform M).a.natAbs) (M*N)
    change g.a.natAbs ≤ (f.transform (M*N)).a.natAbs at hn
    rw [← transform_mul] at hn
    have hnZ : (g.a.natAbs:ℤ) ≤ ((g.transform N).a.natAbs:ℤ) := by exact_mod_cast hn
    simpa only [Int.natCast_natAbs,abs_of_pos hga,abs_of_pos (pos_a _ (pos_transform g hg N))] using hnZ
  let n := (g.a-g.b)/(2*g.a)
  let h := g.transform (shift n)
  have hha : h.a=g.a := by simp [h,transform_shift]
  have hhb : h.b=g.b+2*g.a*n := by simp [h,transform_shift]
  have hh : h.IsPosDef := pos_transform g hg _
  have hbhi : h.b ≤ h.a := by
    have he := Int.mul_ediv_add_emod (g.a-g.b) (2*g.a)
    have hr := Int.emod_nonneg (g.a-g.b) (by omega : 2*g.a≠0)
    rw [hha,hhb]
    dsimp [n]
    nlinarith
  have hblo : -h.a < h.b := by
    have he := Int.mul_ediv_add_emod (g.a-g.b) (2*g.a)
    have hr := Int.emod_lt_of_pos (g.a-g.b) (by omega : 0<2*g.a)
    rw [hha,hhb]
    dsimp [n]
    nlinarith
  have hhac : h.a ≤ h.c := by
    have hhmin := hmin (shift n*swap)
    rw [← transform_mul,transform_swap] at hhmin
    simpa [h,hha] using hhmin
  have heqh : ProperlyEquiv f h := ⟨M*shift n, by rw [← transform_mul]⟩
  by_cases he : h.a=h.c ∧ h.b<0
  · refine ⟨h.transform swap,?_,?_⟩
    · rw [transform_swap]
      dsimp [BQF.IsReduced]
      exact ⟨by rw [abs_neg,abs_of_neg he.2]; omega,by omega,fun _ => by omega⟩
    · obtain ⟨N,hN⟩ := heqh
      exact ⟨N*swap,by rw [hN,transform_mul]⟩
  · refine ⟨h,⟨abs_le.mpr ⟨hblo.le,hbhi⟩,hhac,?_⟩,heqh⟩
    intro hb
    rcases hb with hb|hb
    · by_contra hn
      have hn : h.b<0 := by omega
      rw [abs_of_neg hn] at hb
      omega
    · omega

theorem coeff_dvd_transform (f : BQF) (d : ℤ)
    (ha : d∣f.a) (hb : d∣f.b) (hc : d∣f.c) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    d∣(f.transform M).a ∧ d∣(f.transform M).b ∧ d∣(f.transform M).c := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  simp only [BQF.transform,BQF.eval,ha,hb,hc]
  constructor
  · exact ⟨a*M.1 0 0^2+b*M.1 0 0*M.1 1 0+c*M.1 1 0^2,by ring⟩
  constructor
  · exact ⟨2*a*M.1 0 0*M.1 0 1+b*(M.1 0 0*M.1 1 1+M.1 0 1*M.1 1 0)+
      2*c*M.1 1 0*M.1 1 1,by ring⟩
  · exact ⟨a*M.1 0 1^2+b*M.1 0 1*M.1 1 1+c*M.1 1 1^2,by ring⟩
theorem prim_transform (f : BQF) (hf : f.IsPrimitive)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.transform M).IsPrimitive := by
  let g := f.transform M
  let d := Nat.gcd g.a.natAbs (Nat.gcd g.b.natAbs g.c.natAbs)
  have ha : (d:ℤ)∣g.a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hb : (d:ℤ)∣g.b := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hc : (d:ℤ)∣g.c := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hh := coeff_dvd_transform g d ha hb hc M⁻¹
  have he : g.transform M⁻¹=f := by dsimp [g]; rw [transform_mul,mul_inv_cancel,transform_one]
  rw [he] at hh
  have hd : d∣Nat.gcd f.a.natAbs (Nat.gcd f.b.natAbs f.c.natAbs) :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hh.1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hh.2.1) (Int.natCast_dvd.mp hh.2.2))
  change d=1
  change Nat.gcd f.a.natAbs (Nat.gcd f.b.natAbs f.c.natAbs)=1 at hf
  rw [hf] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- The primitive positive definite forms of discriminant `D`. -/
def FormsOf (D : ℤ) : Type :=
  {f : BQF // f.IsPrimitive ∧ f.IsPosDef ∧ f.disc = D}

/-- The classes of primitive positive definite forms of discriminant `D` under
proper equivalence. Since `ProperlyEquiv` is an equivalence relation (orbit
equality of a group action), `Quot` of it coincides with the genuine quotient. -/
def FormClass (D : ℤ) : Type :=
  Quot (fun f g : FormsOf D => ProperlyEquiv f.1 g.1)

/-- The class number `h(D)`: the number of classes of primitive positive definite
forms of discriminant `D` (Cox, Theorem 2.13 context; `Nat.card` is `0` when the
class set is infinite, which Theorem 2.13 rules out for `D < 0`). -/
noncomputable def classNumber (D : ℤ) : ℕ :=
  Nat.card (FormClass D)

theorem proper_refl (f : BQF) : ProperlyEquiv f f :=
  ⟨1,(transform_one f).symm⟩
theorem proper_symm {f g : BQF} (h : ProperlyEquiv f g) : ProperlyEquiv g f := by
  obtain ⟨M,rfl⟩ := h
  exact ⟨M⁻¹,by rw [transform_mul,mul_inv_cancel,transform_one]⟩
theorem proper_trans {f g h : BQF} (hfg : ProperlyEquiv f g)
    (hgh : ProperlyEquiv g h) : ProperlyEquiv f h := by
  obtain ⟨M,rfl⟩ := hfg
  obtain ⟨N,rfl⟩ := hgh
  exact ⟨M*N,(transform_mul f M N)⟩
private abbrev ReducedOf (D : ℤ) :=
  {f : BQF // f.IsPrimitive ∧ f.IsPosDef ∧ f.disc=D ∧ f.IsReduced}
private noncomputable def redRep (D : ℤ) (f : FormsOf D) : ReducedOf D := by
  let g := (reduced_exists f.1 f.2.2.1).choose
  have hg := (reduced_exists f.1 f.2.2.1).choose_spec
  let M := hg.2.choose
  have hM : g=f.1.transform M := hg.2.choose_spec
  exact ⟨g,by rw [hM]; exact prim_transform _ f.2.1 M,
    by rw [hM]; exact pos_transform _ f.2.2.1 M,
    by rw [hM,transform_disc]; exact f.2.2.2,hg.1⟩
theorem redRep_equiv (D : ℤ) (f : FormsOf D) : ProperlyEquiv f.1 (redRep D f).1 :=
  (reduced_exists f.1 f.2.2.1).choose_spec.2
theorem redRep_eq_of_equiv (D : ℤ) (f g : FormsOf D)
    (h : ProperlyEquiv f.1 g.1) : redRep D f=redRep D g := by
  apply Subtype.ext
  obtain ⟨M,hM⟩ := proper_trans (proper_trans (proper_symm (redRep_equiv D f)) h) (redRep_equiv D g)
  exact (reduced_unique _ _ (redRep D f).2.2.2.2 (redRep D g).2.2.2.2
    (redRep D f).2.2.1 (redRep D g).2.2.1 M hM).symm
private noncomputable def reducedClassEquiv (D : ℤ) : FormClass D ≃ ReducedOf D where
  toFun := Quot.lift (redRep D) (redRep_eq_of_equiv D)
  invFun f := Quot.mk _ (⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩ : FormsOf D)
  left_inv q := by
    obtain ⟨f,rfl⟩ := Quot.exists_rep q
    apply Eq.symm
    apply Quot.sound
    exact redRep_equiv D f
  right_inv f := by
    apply Subtype.ext
    change (redRep D ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩).1=f.1
    obtain ⟨M,hM⟩ := redRep_equiv D ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩
    exact reduced_unique _ _ f.2.2.2.2
      (redRep D ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩).2.2.2.2
      f.2.2.1 (redRep D ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩).2.2.1 M hM

theorem reduced_forms_minus_56
    (a b c : ℤ) (ha : 0 < a) (hac : a ≤ c)
    (hbl : -a ≤ b) (hbu : b ≤ a)
    (htie : (b = -a ∨ a = c) → 0 ≤ b)
    (hdisc : b ^ 2 - 4 * a * c = -56) :
    (a = 1 ∧ b = 0 ∧ c = 14) ∨
    (a = 2 ∧ b = 0 ∧ c = 7) ∨
    (a = 3 ∧ b = -2 ∧ c = 5) ∨
    (a = 3 ∧ b = 2 ∧ c = 5) := by
  have hprod1 : 0 ≤ a * (c - a) := mul_nonneg (by omega) (by omega)
  have hprod2 : 0 ≤ (a - b) * (a + b) := mul_nonneg (by omega) (by omega)
  have ha4 : a ≤ 4 := by nlinarith
  have hc0 : 0 ≤ c := by omega
  have hprod3 : 0 ≤ (a - 1) * c := mul_nonneg (by omega) hc0
  have hc18 : c ≤ 18 := by nlinarith
  have hb4l : -4 ≤ b := by omega
  have hb4u : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *


theorem pos_of_disc (f : BQF) (ha : 0  <  f.a) (hd : f.disc  <  0) :
    f.IsPosDef := by
  intro x y hxy
  have hid : 4*f.a*f.eval x y = (2*f.a*x+f.b*y)^2-f.disc*y^2 := by
    simp only [BQF.eval, BQF.disc]; ring
  by_cases hy : y=0
  · have hx : x≠0 := hxy.resolve_right (not_ne_iff.mpr hy)
    subst y
    simpa [BQF.eval] using mul_pos ha (sq_pos_of_ne_zero hx)
  · have h := mul_pos (neg_pos.mpr hd) (sq_pos_of_ne_zero hy)
    have := sq_nonneg (2*f.a*x+f.b*y)
    nlinarith

private def form0 : ReducedOf (-56) :=
  ⟨⟨1, 0, 14⟩, by
    refine ⟨by norm_num [BQF.IsPrimitive], pos_of_disc _ (by norm_num) (by norm_num [BQF.disc]),
      by norm_num [BQF.disc], by norm_num [BQF.IsReduced]⟩⟩
private def form1 : ReducedOf (-56) :=
  ⟨⟨2, 0, 7⟩, by
    refine ⟨by norm_num [BQF.IsPrimitive], pos_of_disc _ (by norm_num) (by norm_num [BQF.disc]),
      by norm_num [BQF.disc], by norm_num [BQF.IsReduced]⟩⟩
private def form2 : ReducedOf (-56) :=
  ⟨⟨3, -2, 5⟩, by
    refine ⟨by norm_num [BQF.IsPrimitive], pos_of_disc _ (by norm_num) (by norm_num [BQF.disc]),
      by norm_num [BQF.disc], by norm_num [BQF.IsReduced]⟩⟩
private def form3 : ReducedOf (-56) :=
  ⟨⟨3, 2, 5⟩, by
    refine ⟨by norm_num [BQF.IsPrimitive], pos_of_disc _ (by norm_num) (by norm_num [BQF.disc]),
      by norm_num [BQF.disc], by norm_num [BQF.IsReduced]⟩⟩

theorem reduced_four (f : ReducedOf (-56)) :
    f = form0 ∨ f = form1 ∨ f = form2 ∨ f = form3 := by
  have ha := pos_a f.1 f.2.2.1
  have hr := f.2.2.2.2
  have hd := f.2.2.2.1
  dsimp [BQF.IsReduced] at hr
  dsimp [BQF.disc] at hd
  have hb := abs_le.mp hr.1
  have hbl : -f.1.a ≤ f.1.b := by omega
  have hbu : f.1.b ≤ f.1.a := by omega
  have ht : (f.1.b = -f.1.a ∨ f.1.a = f.1.c) → 0 ≤ f.1.b := by
    intro hh
    apply hr.2.2
    rcases hh with hneg | heq
    · left
      rw [hneg]
      simp [abs_of_pos ha]
    · right
      exact heq
  rcases reduced_forms_minus_56 f.1.a f.1.b f.1.c ha hr.2.1 hbl hbu ht hd with
    h | h | h | h
  · left
    apply Subtype.ext
    cases f with | mk f hf =>
      cases f
      simp_all [form0]
  · right; left
    apply Subtype.ext
    cases f with | mk f hf =>
      cases f
      simp_all [form1]
  · right; right; left
    apply Subtype.ext
    cases f with | mk f hf =>
      cases f
      simp_all [form2]
  · right; right; right
    apply Subtype.ext
    cases f with | mk f hf =>
      cases f
      simp_all [form3]


theorem reduced_four_injective :
    Function.Injective (fun i : Fin 4 =>
      match i with
      | 0 => form0
      | 1 => form1
      | 2 => form2
      | 3 => form3) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [form0, form1, form2, form3]

theorem reduced_four_surjective :
    Function.Surjective (fun i : Fin 4 =>
      match i with
      | 0 => form0
      | 1 => form1
      | 2 => form2
      | 3 => form3) := by
  intro f
  rcases reduced_four f with h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩

theorem class_number_minus_56 : classNumber (-56) = 4 := by
  have hcard : Nat.card (ReducedOf (-56)) = 4 := by
    rw [← Nat.card_fin 4]
    exact Nat.card_congr (Equiv.ofBijective _
      ⟨reduced_four_injective, reduced_four_surjective⟩).symm
  simpa [classNumber, Nat.card_congr (reducedClassEquiv (-56))] using hcard


end Cox_BQF
end Cox_P3



namespace Cox_P3

theorem legendre_of_representation_aux (p : ℕ) [Fact p.Prime]
    (ha : ((-14 : ℤ) : ZMod p) ≠ 0)
    {x y : ℤ} (hy : (y : ZMod p) ≠ 0)
    (h : (p : ℤ) = x ^ 2 + 14 * y ^ 2) :
    legendreSym p (-14) = 1 := by
  apply legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero ha hy
  have hh : ((p : ℤ) : ZMod p) =
      (x : ZMod p) ^ 2 + 14 * (y : ZMod p) ^ 2 := by simpa using congrArg (fun z : ℤ => (z : ZMod p)) h
  have hp0 : ((p : ℤ) : ZMod p) = 0 := by simp
  calc
    (x : ZMod p) ^ 2 - ((-14 : ℤ) : ZMod p) * (y : ZMod p) ^ 2 =
      (x : ZMod p) ^ 2 + 14 * (y : ZMod p) ^ 2 := by ring
    _ = 0 := hh.symm.trans hp0

end Cox_P3

namespace Cox_P3

theorem y_nonzero_mod_of_representation (p : ℕ) [Fact p.Prime]
    {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 14 * y ^ 2) :
    (y : ZMod p) ≠ 0 := by
  intro hy
  have hpdivy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  have hpdivx2 : (p : ℤ) ∣ x ^ 2 := by
    have hpdivy2 : (p : ℤ) ∣ y ^ 2 := dvd_pow hpdivy (by decide : 2 ≠ 0)
    have hpdiv14y2 : (p : ℤ) ∣ 14 * y ^ 2 := dvd_mul_of_dvd_right hpdivy2 _
    have hh : x ^ 2 = (p : ℤ) - 14 * y ^ 2 := by omega
    rw [hh]
    exact dvd_sub (dvd_refl _) hpdiv14y2
  have hpdivx : (p : ℤ) ∣ x := by
    exact (Nat.prime_iff_prime_int.mp Fact.out).dvd_of_dvd_pow hpdivx2
  have hdivp2 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    have hx2 : (p : ℤ) ^ 2 ∣ x ^ 2 := pow_dvd_pow_of_dvd hpdivx _
    have hy2 : (p : ℤ) ^ 2 ∣ y ^ 2 := pow_dvd_pow_of_dvd hpdivy _
    conv_rhs => rw [h]
    exact dvd_add hx2 (dvd_mul_of_dvd_right hy2 _)
  have hsf : Squarefree (p : ℤ) := (Nat.prime_iff_prime_int.mp Fact.out).squarefree
  have hpunit : IsUnit (p : ℤ) := hsf _ (by simpa [pow_two] using hdivp2)
  exact (Nat.prime_iff_prime_int.mp Fact.out).not_unit hpunit

end Cox_P3

namespace Cox_P3

theorem p_ne_seven_of_representation (p : ℕ) [Fact p.Prime]
    {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 14 * y ^ 2) : p ≠ 7 := by
  intro hp7
  subst p
  have hy0 : y = 0 := by
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    by_contra hy
    have hy2ge : 1 ≤ y ^ 2 := by
      have : y ≤ -1 ∨ 1 ≤ y := by omega
      rcases this with h | h <;> nlinarith
    norm_num at h
    nlinarith
  have hx : x ^ 2 = 7 := by simpa [hy0] using h.symm
  have hp7prime : Prime (7 : ℤ) := by norm_num
  exact hp7prime.not_isSquare ⟨x, by simpa [pow_two] using hx.symm⟩

theorem minus_fourteen_nonzero_of_representation (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 14 * y ^ 2) :
    ((-14 : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hdiv : (p : ℤ) ∣ (-14 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (-14) p).mp hz
  have hpdiv : p ∣ 14 := by exact_mod_cast (dvd_neg.mp hdiv)
  have hp : p = 2 ∨ p = 7 := by
    have hh : p ∣ 2 * 7 := by simpa using hpdiv
    have hpprime : Nat.Prime p := Fact.out
    rcases hpprime.dvd_mul.mp hh with h2 | h7
    · exact Or.inl (Nat.le_antisymm (Nat.le_of_dvd (by decide) h2) hpprime.two_le)
    · exact Or.inr ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7 |>.resolve_left hpprime.ne_one)
  rcases hp with h2 | h7
  · rcases hodd with ⟨k, hk⟩
    omega
  · exact p_ne_seven_of_representation p h h7

theorem legendre_of_representation (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 14 * y ^ 2) :
    legendreSym p (-14) = 1 :=
  legendre_of_representation_aux p
    (minus_fourteen_nonzero_of_representation p hodd h)
    (y_nonzero_mod_of_representation p h) h

end Cox_P3

namespace Cox_P3

theorem two_square_of_quartic (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) {t : ZMod p} (ht : (t ^ 2 + 1) ^ 2 = 8) :
    IsSquare (2 : ZMod p) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rcases hodd with ⟨k, hk⟩
    have hp : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left (Fact.out : Nat.Prime p).ne_one
    omega
  refine ⟨(t ^ 2 + 1) / 2, ?_⟩
  apply (mul_left_cancel₀ (pow_ne_zero 2 htwo))
  calc
    (2 : ZMod p) ^ 2 * 2 = (t ^ 2 + 1) ^ 2 := by
      rw [ht]
      ring
    _ = (2 : ZMod p) ^ 2 * (((t ^ 2 + 1) / 2) * ((t ^ 2 + 1) / 2)) := by field_simp

end Cox_P3

namespace Cox_P3

theorem quartic_iff_nested_squares (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) :
    (∃ t : ZMod p, (t ^ 2 + 1) ^ 2 = 8) ↔
      ∃ r : ZMod p, r ^ 2 = 2 ∧ IsSquare (2 * r - 1) := by
  constructor
  · rintro ⟨t, ht⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hp : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left (Fact.out : Nat.Prime p).ne_one
      rcases hodd with ⟨k, hk⟩
      omega
    refine ⟨(t ^ 2 + 1) / 2, ?_, ⟨t, ?_⟩⟩
    · apply (mul_left_cancel₀ (pow_ne_zero 2 htwo))
      calc
        (2 : ZMod p) ^ 2 * (((t ^ 2 + 1) / 2) ^ 2) = (t ^ 2 + 1) ^ 2 := by field_simp
        _ = 8 := ht
        _ = (2 : ZMod p) ^ 2 * 2 := by ring
    · field_simp
      ring
  · rintro ⟨r, hr, ⟨t, ht⟩⟩
    refine ⟨t, ?_⟩
    have htrel : t ^ 2 + 1 = 2 * r := by linear_combination ht.symm
    rw [htrel, mul_pow, hr]
    ring

end Cox_P3



namespace Cox_P3

theorem quartic_has_four_roots (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) (hleg : legendreSym p (-14) = 1)
    {t : ZMod p} (ht : (t ^ 2 + 1) ^ 2 = 8) :
    ∃ u : ZMod p, u ^ 2 = -2 - t ^ 2 ∧ (u ^ 2 + 1) ^ 2 = 8 := by
  have hminus14 : ((-14 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 14 := by
      exact_mod_cast (dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-14) p).mp hz))
    have hpprime : Nat.Prime p := Fact.out
    have hh : p ∣ 2 * 7 := by simpa using hd
    rcases hpprime.dvd_mul.mp hh with h2 | h7
    · have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hpprime.ne_one
      rcases hodd with ⟨k, hk⟩
      omega
    · have hp7 : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7).resolve_left hpprime.ne_one
      subst p
      have : legendreSym 7 (-14) = 0 := by norm_num [legendreSym]
      omega
  obtain ⟨a, ha⟩ := (legendreSym.eq_one_iff p hminus14).mp hleg
  obtain ⟨r, hr, _⟩ := (quartic_iff_nested_squares p hodd).mp ⟨t, ht⟩
  have hrt : r * t ≠ 0 := by
    apply mul_ne_zero
    · intro hz
      rw [hz] at hr
      norm_num at hr
      have htwo : (2 : ZMod p) = 0 := by simpa using hr.symm
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp htwo
      have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : Nat.Prime p).ne_one
      rcases hodd with ⟨k, hk⟩
      omega
    · intro hz
      rw [hz] at ht
      norm_num at ht
      have hseven : (7 : ZMod p) = 0 := by
        have : (1 : ZMod p) = 8 := by simpa using ht
        linear_combination this.symm
      have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff _ _).mp hseven
      have hp7 : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd).resolve_left (Fact.out : Nat.Prime p).ne_one
      subst p
      norm_num [legendreSym] at hleg
  have htprod : t ^ 2 * (-2 - t ^ 2) = -7 := by
    calc
      t ^ 2 * (-2 - t ^ 2) = 1 - (t ^ 2 + 1) ^ 2 := by ring
      _ = -7 := by rw [ht]; ring
  have hu : (a / (r * t)) ^ 2 = -2 - t ^ 2 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hrt))
    calc
      (r * t) ^ 2 * (a / (r * t)) ^ 2 = a ^ 2 := by
        calc
          (r * t) ^ 2 * (a / (r * t)) ^ 2 =
              (r * t) ^ 2 * (a ^ 2 / (r * t) ^ 2) := by rw [div_pow]
          _ = a ^ 2 := by calc
            (r * t) ^ 2 * (a ^ 2 / (r * t) ^ 2) =
                a ^ 2 * (((r * t) ^ 2)⁻¹ * (r * t) ^ 2) := by ring
            _ = a ^ 2 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hrt), mul_one]
      _ = -14 := by simpa [pow_two] using ha.symm
      _ = (r * t) ^ 2 * (-2 - t ^ 2) := by rw [mul_pow, hr]; linear_combination (-2) * htprod
  refine ⟨a / (r * t), hu, ?_⟩
  rw [hu]
  have hh : -2 - t ^ 2 + 1 = -(t ^ 2 + 1) := by ring
  rw [hh]
  simpa only [even_two, Even.neg_pow] using ht

end Cox_P3

namespace Cox_P3

theorem quartic_factorization (p : ℕ) [Fact p.Prime]
    {t u : ZMod p} (ht : (t ^ 2 + 1) ^ 2 = 8)
    (hu : u ^ 2 = -2 - t ^ 2) (z : ZMod p) :
    (z ^ 2 + 1) ^ 2 - 8 =
      (z - t) * (z + t) * (z - u) * (z + u) := by
  have htu : t ^ 2 * u ^ 2 = -7 := by
    rw [hu]
    calc
      t ^ 2 * (-2 - t ^ 2) = 1 - (t ^ 2 + 1) ^ 2 := by ring
      _ = -7 := by rw [ht]; ring
  linear_combination (1 : ZMod p) * ht + (z ^ 2 - t ^ 2) * hu

end Cox_P3



namespace Cox_P3

open Polynomial

private noncomputable def quartic : ℤ[X] := X ^ 4 + 2 * X ^ 2 - 7

theorem quartic_coeff_zero : quartic.coeff 0 = -7 := by
  norm_num [quartic]

theorem quartic_coeff_one : quartic.coeff 1 = 0 := by
  norm_num [quartic]

theorem quartic_coeff_two : quartic.coeff 2 = 2 := by
  norm_num [quartic]

theorem quartic_coeff_three : quartic.coeff 3 = 0 := by
  norm_num [quartic]

theorem quartic_coeff_four : quartic.coeff 4 = 1 := by
  norm_num [quartic]


theorem quartic_root_relations {R : Type*} [CommRing R]
    {t u : R} (ht : (t ^ 2 + 1) ^ 2 = 8)
    (hu : u ^ 2 = -2 - t ^ 2) :
    (t * u) ^ 2 = -7 ∧ (t ^ 2 + 1) ^ 2 = 8 := by
  constructor
  · calc
      (t * u) ^ 2 = t ^ 2 * (-2 - t ^ 2) := by rw [mul_pow, hu]
      _ = 1 - (t ^ 2 + 1) ^ 2 := by ring
      _ = -7 := by rw [ht]; ring
  · exact ht

theorem subfield_sqrt_minus_fourteen {R : Type*} [CommRing R]
    {t u r : R} (ht : (t ^ 2 + 1) ^ 2 = 8)
    (hu : u ^ 2 = -2 - t ^ 2) (hr : r ^ 2 = 2) :
    (r * t * u) ^ 2 = -14 := by
  have htu := (quartic_root_relations ht hu).1
  calc
    (r * t * u) ^ 2 = r ^ 2 * (t * u) ^ 2 := by ring
    _ = -14 := by rw [hr, htu]; ring

end Cox_P3

namespace Cox_P3
namespace Cox_BQF

/-- A square root of `-14` modulo `p` supplies a positive definite form of
discriminant `-56` representing `p`.  Reduction lists all its possibilities. -/
theorem prime_represented_by_four_forms (p : ℕ) [Fact p.Prime]
    (hleg : legendreSym p (-14) = 1) :
    (∃ x y : ℤ, (p : ℤ) = x^2 + 14*y^2) ∨
    (∃ x y : ℤ, (p : ℤ) = 2*x^2 + 7*y^2) ∨
    (∃ x y : ℤ, (p : ℤ) = 3*x^2 - 2*x*y + 5*y^2) ∨
    (∃ x y : ℤ, (p : ℤ) = 3*x^2 + 2*x*y + 5*y^2) := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : IsSquare (((-14 : ℤ) : ZMod p)) := by
    apply ZMod.isSquare_of_jacobiSym_eq_one
    simpa only [← jacobiSym.legendreSym.to_jacobiSym] using hleg
  obtain ⟨r, hr⟩ := hs
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective r
  have hd : (p : ℤ) ∣ b^2 + 14 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hb]
    linear_combination -hr
  obtain ⟨c, hc⟩ := hd
  let f : BQF := ⟨p, 2*b, c⟩
  have hfd : f.disc = -56 := by
    dsimp [f, BQF.disc]
    nlinarith [hc]
  have hfp : f.IsPosDef := pos_of_disc f hp (by rw [hfd]; norm_num)
  obtain ⟨g, hg, M, hM⟩ := reduced_exists f hfp
  have hgd : g.disc = -56 := by rw [hM, transform_disc, hfd]
  have hgp : g.IsPosDef := by rw [hM]; exact pos_transform f hfp M
  have hga : 0 < g.a := pos_a g hgp
  have hback : f = g.transform M⁻¹ := by
    rw [hM, transform_mul, mul_inv_cancel, transform_one]
  have hrep : g.eval (M⁻¹.1 0 0) (M⁻¹.1 1 0) = (p : ℤ) := by
    have he := congrArg (fun k : BQF => k.eval 1 0) hback
    simpa only [transform_eval, mul_one, mul_zero, add_zero, f, BQF.eval,
      one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, mul_one] using he.symm
  have hbnd := abs_le.mp hg.1
  have htie : (g.b = -g.a ∨ g.a = g.c) → 0 ≤ g.b := by
    intro hh
    apply hg.2.2
    rcases hh with hh | hh
    · left; rw [hh, abs_neg, abs_of_pos hga]
    · exact Or.inr hh
  obtain h | h | h | h := reduced_forms_minus_56 g.a g.b g.c hga hg.2.1
    hbnd.1 hbnd.2 htie hgd
  · left
    refine ⟨M⁻¹.1 0 0, M⁻¹.1 1 0, ?_⟩
    simpa [BQF.eval, h.1, h.2.1, h.2.2] using hrep.symm
  · right; left
    refine ⟨M⁻¹.1 0 0, M⁻¹.1 1 0, ?_⟩
    simpa [BQF.eval, h.1, h.2.1, h.2.2] using hrep.symm
  · right; right; left
    refine ⟨M⁻¹.1 0 0, M⁻¹.1 1 0, ?_⟩
    simpa [BQF.eval, h.1, h.2.1, h.2.2, sub_eq_add_neg] using hrep.symm
  · right; right; right
    refine ⟨M⁻¹.1 0 0, M⁻¹.1 1 0, ?_⟩
    simpa [BQF.eval, h.1, h.2.1, h.2.2] using hrep.symm

end Cox_BQF

/-- The two forms in the other genus have odd values only in classes `3,5 mod 8`. -/
theorem nonprincipal_genus_mod_eight (x y : ℤ)
    (hodd : Odd (3*x^2 + 2*x*y + 5*y^2)) :
    (3*x^2 + 2*x*y + 5*y^2) % 8 = 3 ∨
    (3*x^2 + 2*x*y + 5*y^2) % 8 = 5 := by
  have ho := Int.odd_iff.mp hodd
  have hx0 := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  have hy0 := Int.emod_nonneg y (by decide : (8 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 8)
  have ht : (3*x^2 + 2*x*y + 5*y^2) % 8 =
      (3*(x%8)^2 + 2*(x%8)*(y%8) + 5*(y%8)^2) % 8 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  have hov : (3*x^2 + 2*x*y + 5*y^2) % 8 % 2 = 1 := by omega
  rw [ht] at hov ⊢
  interval_cases hx : x%8 <;> interval_cases hy : y%8 <;> norm_num at *

/-- The quartic root forces the principal genus, leaving exactly the two
ambiguous forms to distinguish. -/
theorem quartic_reduces_to_two_forms (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (hleg : legendreSym p (-14) = 1)
    (hroot : ∃ t : ZMod p, (t^2 + 1)^2 = 8) :
    (∃ x y : ℤ, (p : ℤ) = x^2 + 14*y^2) ∨
    (∃ x y : ℤ, (p : ℤ) = 2*x^2 + 7*y^2) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hodd
  obtain ⟨t, ht⟩ := hroot
  have hsq := two_square_of_quartic p hodd ht
  have hmod := (ZMod.exists_sq_eq_two_iff hp2).mp hsq
  have hpmod : (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 7 := by exact_mod_cast hmod
  have hoddZ : Odd (p : ℤ) := by exact_mod_cast hodd
  rcases Cox_BQF.prime_represented_by_four_forms p hleg with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨x, y, hxy⟩ := h
    have hform : (p : ℤ) = 3*x^2 + 2*x*(-y) + 5*(-y)^2 := by
      rw [hxy]; ring
    have hbad := nonprincipal_genus_mod_eight x (-y) (hform ▸ hoddZ)
    rw [← hform] at hbad
    omega
  · obtain ⟨x, y, hxy⟩ := h
    have hbad := nonprincipal_genus_mod_eight x y (hxy ▸ hoddZ)
    rw [← hxy] at hbad
    omega

end Cox_P3

namespace Cox_P3
open jacobiSym

set_option maxHeartbeats 1200000

/-- A factor of a norm from `Q(√-7)` has trivial quadratic character provided
no inert prime divides both factors.  The proof removes squares by descent. -/
theorem norm_factor_jacobi (m : ℕ) (hm : 0 < m)
    (h7 : Nat.Coprime m 7) (n B Y : ℤ)
    (heq : (m : ℤ)*n = 2*(B^2+7*Y^2))
    (hcommon : ∀ q : ℕ, q.Prime → jacobiSym (-7) q = -1 →
      q ∣ m → ¬ (q : ℤ) ∣ n) :
    jacobiSym (-7) m = 1 := by
  induction m using Nat.strong_induction_on generalizing n B Y with
  | h m ih =>
    have hcop : Int.gcd (-7) (m : ℤ) = 1 := by
      simpa [Int.gcd_def, Nat.gcd_comm] using h7
    rcases jacobiSym.eq_one_or_neg_one hcop with h | h
    · exact h
    obtain ⟨q, hq, hqm, hqj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
    haveI : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      norm_num [← legendreSym.to_jacobiSym, _root_.legendreSym] at hqj
    have hqn : ¬ (q : ℤ) ∣ n := hcommon q hq hqj hqm
    have hqint : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hqB : (q : ℤ) ∣ B^2 - (-7)*Y^2 := by
      have hdiv : (q : ℤ) ∣ 2*(B^2+7*Y^2) := by
        rw [← heq]
        exact dvd_mul_of_dvd_left (by exact_mod_cast hqm) _
      have hqnot2 : ¬ (q : ℤ) ∣ 2 := by
        intro hh
        have hh' : q ∣ 2 := by exact_mod_cast hh
        exact hq2 (((Nat.dvd_prime Nat.prime_two).mp hh').resolve_left hq.ne_one)
      convert (hqint.dvd_mul.mp hdiv).resolve_left hqnot2 using 1 <;> ring
    obtain ⟨hB, hY⟩ := jacobiSym.prime_dvd_of_eq_neg_one hqj hqB
    obtain ⟨B', hB'⟩ := hB
    obtain ⟨Y', hY'⟩ := hY
    have hsqdiv : (q : ℤ)^2 ∣ (m : ℤ)*n := by
      rw [heq, hB', hY']
      exact ⟨2*(B'^2+7*Y'^2), by ring⟩
    obtain ⟨k, hk⟩ := hqm
    have hkn : (q : ℤ) ∣ (k : ℤ)*n := by
      obtain ⟨z, hz⟩ := hsqdiv
      refine ⟨z, ?_⟩
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      apply mul_left_cancel₀ hq0
      push_cast [hk] at hz
      linear_combination hz
    have hqk : q ∣ k := by
      exact_mod_cast (hqint.dvd_mul.mp hkn).resolve_right hqn
    obtain ⟨m', hm'⟩ := hqk
    have hmm : m = q^2*m' := by rw [hk, hm']; ring
    have hm'pos : 0 < m' := by
      by_contra hh
      have : m' = 0 := by omega
      simp [this] at hmm
      omega
    have hm'lt : m' < m := by
      have : 1 < q^2 := by nlinarith [hq.two_le]
      rw [hmm]
      nlinarith
    have heq' : (m' : ℤ)*n = 2*(B'^2+7*Y'^2) := by
      have hq0 : (q : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq.ne_zero)
      apply mul_left_cancel₀ hq0
      rw [hmm, hB', hY'] at heq
      push_cast at heq
      linear_combination heq
    have hm'div : m' ∣ m := by rw [hmm]; exact dvd_mul_left _ _
    have hj' := ih m' hm'lt hm'pos (h7.of_dvd_left hm'div) n B' Y' heq'
      (fun r hr hrj hrm => hcommon r hr hrj (dvd_trans hrm hm'div))
    rw [hmm, jacobiSym.mul_right' (-7) (pow_ne_zero 2 hq.ne_zero) hm'pos.ne',
      jacobiSym.pow_right, hqj, hj'] at h
    norm_num at h

end Cox_P3


namespace Cox_P3
open jacobiSym

/-- The reciprocity law for the fundamental discriminant `-7`, including
positive even denominators (the factor at 2 is one on both sides). -/
theorem seven_reciprocity (m : ℕ) (hm : 0 < m) :
    jacobiSym (-7) m = jacobiSym (m : ℤ) 7 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k, hk⟩ := he
      have hmk : m = 2*k := by omega
      have hkpos : 0 < k := by omega
      have hklt : k < m := by omega
      rw [hmk, jacobiSym.mul_right' (-7) (by decide) hkpos.ne',
        Nat.cast_mul, jacobiSym.mul_left, ih k hklt hkpos]
      norm_num
    · have hred := jacobiSym.mod_right (-7) ho
      norm_num only [show (-7 : ℤ).natAbs = 7 from rfl] at hred
      have heq : jacobiSym (m : ℤ) 7 = jacobiSym ((m % 28 : ℕ) : ℤ) 7 := by
        apply jacobiSym.mod_left'
        push_cast
        omega
      rw [hred, heq]
      have hm28 : m%28 < 28 := Nat.mod_lt _ (by decide)
      have hm2 := Nat.odd_iff.mp ho
      have hm282 : m%28%2 = 1 := by omega
      interval_cases h : m%28 <;> norm_num at *

/-- In a primitive norm identity, an inert prime cannot divide both factors. -/
theorem primitive_norm_factor_jacobi (S T B Y X : ℤ) (hS : 0 < S)
    (hS7 : IsCoprime S 7) (heq : S*T = 2*(B^2+7*Y^2))
    (hdiff : S-T = 2*X) (hprim : IsCoprime X Y) :
    jacobiSym S 7 = 1 := by
  have hSnat : (S.toNat : ℤ) = S := Int.toNat_of_nonneg hS.le
  have hScop : Nat.Coprime S.toNat 7 := by
    have h := Int.isCoprime_iff_nat_coprime.mp hS7
    have habs : S.natAbs = S.toNat := by
      calc
        S.natAbs = (S.toNat : ℤ).natAbs := congrArg Int.natAbs hSnat.symm
        _ = S.toNat := Int.natAbs_natCast _
    simpa only [habs] using h
  have hj := norm_factor_jacobi S.toNat (Int.pos_iff_toNat_pos.mp hS) hScop T B Y
    (by simpa [hSnat] using heq) (by
      intro q hq hqj hqS hqT
      haveI : Fact q.Prime := ⟨hq⟩
      have hqint : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hq2 : ¬ (q : ℤ) ∣ 2 := by
        intro hh
        have hq2 : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp
          (by exact_mod_cast hh)).resolve_left hq.ne_one
        subst q
        norm_num [← legendreSym.to_jacobiSym, _root_.legendreSym] at hqj
      have hqS' : (q : ℤ) ∣ S := by
        rw [← hSnat]; exact_mod_cast hqS
      have hqX : (q : ℤ) ∣ X := by
        have h := dvd_sub hqS' hqT
        rw [hdiff] at h
        exact (hqint.dvd_mul.mp h).resolve_left hq2
      have hn : (q : ℤ) ∣ B^2 - (-7)*Y^2 := by
        have h := dvd_mul_of_dvd_left hqS' T
        rw [heq] at h
        convert (hqint.dvd_mul.mp h).resolve_left hq2 using 1 <;> ring
      have hqY := (jacobiSym.prime_dvd_of_eq_neg_one hqj hn).2
      exact hqint.not_unit (hprim.isUnit_of_dvd' hqX hqY))
  rw [seven_reciprocity _ (Int.pos_iff_toNat_pos.mp hS), hSnat] at hj
  exact hj

end Cox_P3

/- The Euclidean construction follows the pattern of Mathlib's GaussianInt,
by Chris Hughes and the Mathlib contributors.  Here the norm is indefinite;
rounding both rational coordinates bounds its absolute value by one half. -/
namespace Cox_P3.SqrtTwo
open Zsqrtd

abbrev R := Zsqrtd 2

local instance : Zsqrtd.Nonsquare 2 := ⟨by
  intro n he
  have hn : n ≤ 2 := by nlinarith
  interval_cases n <;> norm_num at he⟩

theorem norm_zero_iff (x : R) : x.norm = 0 ↔ x = 0 := by
  apply Zsqrtd.norm_eq_zero
  intro n hn
  have hbound : -2 ≤ n ∧ n ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hl, hu⟩ := hbound
  interval_cases n <;> norm_num at hn

noncomputable def quot (x y : R) : R :=
  ⟨round ((x * star y).re / y.norm : ℚ),
    round ((x * star y).im / y.norm : ℚ)⟩

noncomputable def rem (x y : R) : R := x-y*quot x y

theorem norm_rem_lt (x y : R) (hy : y ≠ 0) :
    (rem x y).norm.natAbs < y.norm.natAbs := by
  let A : ℚ := (x*star y).re / y.norm
  let B : ℚ := (x*star y).im / y.norm
  have hn : y.norm ≠ 0 := (norm_zero_iff y).not.mpr hy
  have hnQ : (y.norm : ℚ) ≠ 0 := by exact_mod_cast hn
  have hA := abs_sub_round A
  have hB := abs_sub_round B
  have hAsq : (A-round A)^2 ≤ (1/4 : ℚ) := by
    have h := abs_le.mp hA
    nlinarith
  have hBsq : (B-round B)^2 ≤ (1/4 : ℚ) := by
    have h := abs_le.mp hB
    nlinarith
  have hbound : |(A-round A)^2-2*(B-round B)^2| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (A-round A), sq_nonneg (B-round B)]
  have hid' (u v : ℤ) : ((x-y*⟨u,v⟩).norm : ℚ) =
      y.norm * ((A-u)^2-2*(B-v)^2) := by
    dsimp only [A, B]
    field_simp [hnQ]
    dsimp [Zsqrtd.norm]
    push_cast
    ring
  have hid : ((rem x y).norm : ℚ) =
      y.norm * ((A-round A)^2-2*(B-round B)^2) := by
    exact hid' (round A) (round B)
  have hnorm : (y.norm.natAbs : ℚ) = |(y.norm : ℚ)| := by
    simp only [Int.cast_natAbs, Int.cast_abs]
  have hrem : ((rem x y).norm.natAbs : ℚ) = |((rem x y).norm : ℚ)| := by
    simp only [Int.cast_natAbs, Int.cast_abs]
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [hrem, hnorm, hid, abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hnQ) hbound

noncomputable local instance euclidean : EuclideanDomain R :=
  { Zsqrtd.commRing, (inferInstance : Nontrivial R) with
    quotient := quot
    remainder := rem
    quotient_zero := by intro x; simp [quot, Zsqrtd.norm]; rfl
    quotient_mul_add_remainder_eq := by intro x y; dsimp [rem]; ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := norm_rem_lt
    mul_left_not_lt := by
      intro x y hy
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hn : 1 ≤ y.norm.natAbs := by
        have : y.norm ≠ 0 := (norm_zero_iff y).not.mpr hy
        exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hn) }

theorem prime_norm (p : ℕ) [hp : Fact p.Prime]
    (hsq : IsSquare (2 : ZMod p)) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a^2-2*b^2 = (p : ℤ) := by
  have hpi : ¬ Irreducible (p : R) := by
    intro hirr
    have hprime : Prime (p : R) := irreducible_iff_prime.mp hirr
    obtain ⟨r, hr⟩ := hsq
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective r
    have hkp : (p : ℤ) ∣ k^2-2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hk]
      linear_combination -hr
    have hid : (⟨k,1⟩ : R)*(⟨k,-1⟩ : R) = ((k^2-2 : ℤ) : R) := by
      rw [Zsqrtd.intCast_val]
      ext <;> simp <;> ring
    have hdiv : (p : R) ∣ (⟨k,1⟩ : R)*(⟨k,-1⟩ : R) := by
      rw [hid]
      exact (Zsqrtd.intCast_dvd_intCast _ _).mpr hkp
    have hpnot : ¬ (p : ℤ) ∣ 1 :=
      (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one
    rcases hprime.dvd_mul.mp hdiv with h | h
    · exact hpnot ((Zsqrtd.intCast_dvd _ _).mp h).2
    · apply hpnot
      exact dvd_neg.mp ((Zsqrtd.intCast_dvd _ _).mp h).2
  have hpu : ¬ IsUnit (p : R) := by
    intro hunit
    have h := Zsqrtd.norm_eq_one_iff.mpr hunit
    simp only [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h
    nlinarith [hp.out.two_le]
  have hab : ∃ u v : R, (p : R) = u*v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    simpa [irreducible_iff, hpu, not_forall, not_or] using hpi
  obtain ⟨u,v,huv,hu,hv⟩ := hab
  have hunorm : u.norm.natAbs = p :=
    ((hp.out.mul_eq_prime_sq_iff
      (mt Zsqrtd.norm_eq_one_iff.mp hu) (mt Zsqrtd.norm_eq_one_iff.mp hv)).mp (by
        have heq := congrArg (fun x : R => x.norm.natAbs) huv
        simpa [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two] using heq.symm)).1
  have hex : ∃ w : R, w.norm = (p : ℤ) := by
    have hnorm : u.norm = (p : ℤ) ∨ u.norm = -(p : ℤ) := by
      have hh := Int.natCast_natAbs u.norm
      rw [hunorm] at hh
      rcases le_total 0 u.norm with h | h
      · left; simpa [abs_of_nonneg h] using hh.symm
      · right; simpa [abs_of_nonpos h] using congrArg Neg.neg hh.symm
    rcases hnorm with h | h
    · exact ⟨u,h⟩
    · refine ⟨(⟨1,1⟩ : R)*u, ?_⟩
      rw [Zsqrtd.norm_mul, h]
      norm_num [Zsqrtd.norm]
  obtain ⟨w,hw⟩ := hex
  have heq : w.re^2-2*w.im^2 = (p : ℤ) := by simpa [Zsqrtd.norm, pow_two, mul_assoc] using hw
  have him : w.im ≠ 0 := by
    intro h0
    apply (Nat.prime_iff_prime_int.mp hp.out).not_isSquare
    refine ⟨w.re, ?_⟩
    simpa [h0, pow_two] using heq.symm
  have hre : w.re ≠ 0 := by
    intro h0
    have hpp : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    rw [h0] at heq
    nlinarith [sq_nonneg w.im]
  refine ⟨|w.re|, |w.im|, abs_pos.mpr hre, abs_pos.mpr him, ?_⟩
  simpa only [sq_abs] using heq

end Cox_P3.SqrtTwo

namespace Cox_P3
open jacobiSym
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxHeartbeats 1200000

theorem norm_two_b_nonzero (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (heq : a^2-2*b^2 = (p : ℤ)) : b ≠ 0 := by
  intro hb
  have hpint := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  apply hpint.not_isSquare
  refine ⟨a, ?_⟩
  simpa [hb, pow_two] using heq.symm

/-- A primitive representation of `d²p` determines the character of a
positive generator of a prime above `p` in `Z[√2]`. -/
theorem primitive_comparison_aux (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    {a b d X Y : ℤ} (ha : 0 < a) (hd : 0 < d)
    (hnorm : a^2-2*b^2 = (p : ℤ))
    (hrep : d^2*(p : ℤ) = X^2+14*Y^2)
    (hprim : IsCoprime X Y)
    (hd7 : (d : ZMod 7) ≠ 0) (hS7 : ((d*a+X : ℤ) : ZMod 7) ≠ 0) :
    jacobiSym (2*a+b) 7 = jacobiSym d 7 := by
  have hb := norm_two_b_nonzero p hnorm
  have hda : 0 < d*a := mul_pos hd ha
  have hpos : 0 < d*a+X := by
    have hdb : 0 < (d*b)^2 := sq_pos_of_ne_zero (mul_ne_zero hd.ne' hb)
    have hh : (d*a)^2-X^2 = 2*(d*b)^2+14*Y^2 := by
      nlinarith [hrep, congrArg (d^2*·) hnorm]
    nlinarith [sq_nonneg (d*a+X), sq_nonneg Y]
  have hcopS : IsCoprime (d*a+X) 7 := by
    exact (ZMod.coe_int_isUnit_iff_isCoprime _ 7).mp
      (isUnit_iff_ne_zero.mpr hS7) |>.symm
  have heq : (d*a+X)*(d*a-X) = 2*((d*b)^2+7*Y^2) := by
    nlinarith [hrep, congrArg (d^2*·) hnorm]
  have hJS := primitive_norm_factor_jacobi (d*a+X) (d*a-X) (d*b) Y X hpos hcopS
    heq (by ring) hprim
  have hpz : (p : ZMod 7) ≠ 0 := by
    intro hh
    have hdiv : 7 ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hh
    exact hp7 (((Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv).resolve_left (by decide)).symm
  have hc7 : ((2*a+b : ℤ) : ZMod 7) ≠ 0 := by
    intro hh
    have hnorm7 := congrArg (fun z : ℤ => (z : ZMod 7)) hnorm
    push_cast at hnorm7 hh
    have hb7 : (b : ZMod 7) = -2*a := by linear_combination hh
    rw [hb7] at hnorm7
    have hp0 : (p : ZMod 7) = 0 := by linear_combination (norm := (ring_nf; simp only [show (7 : ZMod 7) = 0 by decide, show (14 : ZMod 7) = 0 by decide, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero])) -hnorm7
    exact hpz hp0
  have hsq : IsSquare (((d*(2*a+b)*(d*a+X) : ℤ) : ZMod 7)) := by
    refine ⟨((d*a+X)+4*d*b : ℤ), ?_⟩
    have heq7 := congrArg (fun z : ℤ => (z : ZMod 7)) heq
    push_cast at heq7 ⊢
    linear_combination (norm := (ring_nf; simp only [show (7 : ZMod 7) = 0 by decide, show (14 : ZMod 7) = 0 by decide, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero])) heq7
  have hprod7 : ((d*(2*a+b)*(d*a+X) : ℤ) : ZMod 7) ≠ 0 := by
    simpa only [Int.cast_mul] using mul_ne_zero (mul_ne_zero hd7 hc7) hS7
  have hprod : jacobiSym (d*(2*a+b)*(d*a+X)) 7 = 1 := by
    rw [← legendreSym.to_jacobiSym]
    exact (_root_.legendreSym.eq_one_iff 7 hprod7).mpr hsq
  rw [jacobiSym.mul_left, jacobiSym.mul_left, hJS, mul_one] at hprod
  have hdchar : jacobiSym d 7 ^ 2 = 1 := by
    rw [← legendreSym.to_jacobiSym]
    exact _root_.legendreSym.sq_one 7 hd7
  calc
    jacobiSym (2*a+b) 7 = jacobiSym d 7 ^ 2 * jacobiSym (2*a+b) 7 := by rw [hdchar, one_mul]
    _ = jacobiSym d 7 * (jacobiSym d 7 * jacobiSym (2*a+b) 7) := by ring
    _ = jacobiSym d 7 := by rw [hprod, mul_one]

theorem primitive_comparison (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    {a b d X Y : ℤ} (ha : 0 < a) (hd : 0 < d)
    (hnorm : a^2-2*b^2 = (p : ℤ))
    (hrep : d^2*(p : ℤ) = X^2+14*Y^2)
    (hprim : IsCoprime X Y) (hd7 : (d : ZMod 7) ≠ 0) :
    jacobiSym (2*a+b) 7 = jacobiSym d 7 := by
  have ha7 : (a : ZMod 7) ≠ 0 := by
    intro hz
    have hnorm7 := congrArg (fun z : ℤ => (z : ZMod 7)) hnorm
    have hrep7 := congrArg (fun z : ℤ => (z : ZMod 7)) hrep
    push_cast at hnorm7 hrep7
    rw [hz] at hnorm7
    have hid : (X : ZMod 7)^2+2*((d*b : ℤ) : ZMod 7)^2 = 0 := by
      push_cast
      linear_combination (norm := (ring_nf; simp only [show (7 : ZMod 7) = 0 by decide, show (14 : ZMod 7) = 0 by decide, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero])) -hrep7 - (d : ZMod 7)^2*hnorm7
    have haniso : ∀ u v : ZMod 7, u^2+2*v^2 = 0 → v = 0 := by decide
    have hbz : (b : ZMod 7) = 0 := by
      have hdb := haniso _ _ hid
      push_cast at hdb
      exact (mul_eq_zero.mp hdb).resolve_left hd7
    rw [hbz] at hnorm7
    have hpz : (p : ZMod 7) = 0 := by simpa using hnorm7.symm
    have hdiv : 7 ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hpz
    exact hp7 (((Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv).resolve_left (by decide)).symm
  by_cases hs : ((d*a+X : ℤ) : ZMod 7) ≠ 0
  · exact primitive_comparison_aux p hp7 ha hd hnorm hrep hprim hd7 hs
  · have hs' : ((d*a-X : ℤ) : ZMod 7) ≠ 0 := by
      intro ht
      have hs0 := not_ne_iff.mp hs
      have hdaz : (d : ZMod 7)*(a : ZMod 7) = 0 := by
        push_cast at hs0 ht
        linear_combination (norm := (ring_nf; simp only [show (7 : ZMod 7) = 0 by decide, show (14 : ZMod 7) = 0 by decide, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero])) (4 : ZMod 7)*hs0 + (4 : ZMod 7)*ht
      exact mul_ne_zero hd7 ha7 hdaz
    apply primitive_comparison_aux p hp7 ha hd hnorm (X := -X) (Y := Y)
      (by simpa using hrep) hprim.neg_left hd7
    simpa [sub_eq_add_neg] using hs'

end Cox_P3

namespace Cox_P3
open jacobiSym

set_option maxHeartbeats 1200000

theorem jacobi_congr_dvd (x y : ℤ) (m : ℕ) (h : (m : ℤ) ∣ y-x) :
    jacobiSym x m = jacobiSym y m :=
  jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h)

theorem odd_divisor_coprime (a b c : ℕ) (hab : Nat.Coprime a b)
    (hc : Odd c) (hcdiv : c ∣ 2*a+b) : Nat.Coprime b c := by
  apply Nat.coprime_of_dvd
  intro q hq hqb hqc
  have hqsum : q ∣ 2*a+b := dvd_trans hqc hcdiv
  have hq2a : q ∣ 2*a := (Nat.dvd_add_iff_left hqb).mpr hqsum
  rcases hq.dvd_mul.mp hq2a with hq2 | hqa
  · have hqeq : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one
    subst q
    exact hc.not_two_dvd_nat hqc
  · exact hq.not_dvd_one (dvd_trans (Nat.dvd_gcd hqa hqb) (by rw [hab.gcd_eq_one]))

theorem jacobi_norm_at_b (a b p m : ℕ) (hab : Nat.Coprime a b) (hmb : m ∣ b)
    (heq : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    jacobiSym (p : ℤ) m = 1 := by
  have hcon : (m : ℤ) ∣ (a : ℤ)^2-(p : ℤ) := by
    have hmb' : (m : ℤ) ∣ (b : ℤ) := by exact_mod_cast hmb
    rw [← heq]
    convert dvd_mul_of_dvd_right (dvd_pow hmb' (by decide : 2 ≠ 0)) 2 using 1 <;> ring
  rw [jacobi_congr_dvd (p : ℤ) ((a : ℤ)^2) m hcon]
  apply jacobiSym.sq_one'
  simpa using (hab.of_dvd_right hmb).gcd_eq_one

theorem jacobi_norm_at_c (a b p m : ℕ) (hab : Nat.Coprime a b)
    (hm : Odd m) (hmc : m ∣ 2*a+b)
    (heq : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    jacobiSym (p : ℤ) m = jacobiSym (-7) m := by
  have hcon : (m : ℤ) ∣ (-7)*(b : ℤ)^2-4*(p : ℤ) := by
    have hd : (m : ℤ) ∣ (2*(a : ℤ)+(b : ℤ)) := by exact_mod_cast hmc
    rw [← heq]
    convert dvd_mul_of_dvd_left hd ((b : ℤ)-2*a) using 1 <;> ring
  have h := jacobi_congr_dvd (4*(p : ℤ)) ((-7)*(b : ℤ)^2) m hcon
  rw [jacobiSym.mul_left, jacobiSym.mul_left] at h
  have h4 : jacobiSym 4 m = 1 := by
    convert jacobiSym.sq_one' (a := 2) (b := m) ?_ using 1
    change Nat.gcd 2 m = 1
    exact hm.coprime_two_left.gcd_eq_one
  have hb : jacobiSym ((b : ℤ)^2) m = 1 := by
    apply jacobiSym.sq_one'
    simpa using (odd_divisor_coprime a b m hab hm hmc).gcd_eq_one
  simpa only [h4, hb, one_mul, mul_one] using h

/-- Positive denominators may include powers of 2 in the `p ≡ 1 mod 8` case. -/
theorem jacobi_reciprocity_one_mod_eight (p : ℕ) [Fact p.Prime] (hp : p%8 = 1)
    (m : ℕ) (hm : m ≠ 0) : jacobiSym (m : ℤ) p = jacobiSym (p : ℤ) m := by
  obtain ⟨e, n, hn, heq⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hp4 : p%4 = 1 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have h2p : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_mod_eight, hp]
    norm_num
  have hp2 : jacobiSym (p : ℤ) 2 = 1 := by
    rw [← legendreSym.to_jacobiSym]
    have hpz : (p : ZMod 2) ≠ 0 := by
      intro hh
      have hdiv : 2 ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hh
      have hmod := Nat.odd_iff.mp hpodd
      omega
    exact (_root_.legendreSym.eq_one_iff 2 (by exact_mod_cast hpz)).mpr
      (by
        have hp1 : (p : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hpodd
        simpa only [Int.cast_natCast, hp1] using (IsSquare.one (α := ZMod 2)))
  rw [heq, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
    jacobiSym.pow_left, Nat.cast_ofNat, h2p, one_pow, one_mul,
    jacobiSym.mul_right' _ (pow_ne_zero _ (by decide)) hn0,
    jacobiSym.pow_right, hp2, one_pow, one_mul]
  exact jacobiSym.quadratic_reciprocity_one_mod_four' hn hp4

end Cox_P3

namespace Cox_P3
open jacobiSym

theorem jacobi_norm_quartic_one (p a b : ℕ) [Fact p.Prime]
    (hp : p%8 = 1) (hb : 0 < b) (hab : Nat.Coprime a b)
    (heq : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    jacobiSym (-(b : ℤ)*(2*a+b)) p = jacobiSym (2*a+b) 7 := by
  have hp4 : p%4 = 1 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hcpos : 0 < 2*a+b := by omega
  obtain ⟨e,c,hc,hceq⟩ := Nat.exists_eq_two_pow_mul_odd hcpos.ne'
  have hcdiv : c ∣ 2*a+b := by rw [hceq]; exact dvd_mul_left _ _
  have h2p : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_mod_eight, hp]
    norm_num
  have h2seven : jacobiSym 2 7 = 1 := by norm_num
  have hcp : jacobiSym ((2*a+b : ℕ) : ℤ) p = jacobiSym (c : ℤ) p := by
    rw [hceq, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left]
    norm_num only [Nat.cast_ofNat, h2p, one_pow, one_mul]
  have hcseven : jacobiSym ((2*a+b : ℕ) : ℤ) 7 = jacobiSym (c : ℤ) 7 := by
    rw [hceq, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left]
    norm_num only [Nat.cast_ofNat, h2seven, one_pow, one_mul]
  have hbp : jacobiSym (b : ℤ) p = 1 := by
    rw [jacobi_reciprocity_one_mod_eight p hp b hb.ne']
    exact jacobi_norm_at_b a b p b hab (dvd_refl _) heq
  have hcp' : jacobiSym ((2*a+b : ℕ) : ℤ) p = jacobiSym ((2*a+b : ℕ) : ℤ) 7 := by
    rw [hcp, hcseven,
      jacobiSym.quadratic_reciprocity_one_mod_four' hc hp4,
      jacobi_norm_at_c a b p c hab hc hcdiv heq,
      seven_reciprocity c hc.pos]
  have hcast : (2*(a : ℤ)+b) = ((2*a+b : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, neg_mul, jacobiSym.neg _ hpodd, jacobiSym.mul_left,
    ZMod.χ₄_nat_one_mod_four hp4, hbp, hcp']
  simp

theorem jacobi_norm_quartic_seven (p a b : ℕ) [Fact p.Prime]
    (hp : p%8 = 7) (ha : Odd a) (hb : Odd b) (hab : Nat.Coprime a b)
    (heq : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    jacobiSym (-(b : ℤ)*(2*a+b)) p = jacobiSym (2*a+b) 7 := by
  have hp4 : p%4 = 3 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hc : Odd (2*a+b) := by
    rw [Nat.odd_iff] at hb ⊢
    omega
  have hbp := jacobi_norm_at_b a b p b hab (dvd_refl _) heq
  have hcp := jacobi_norm_at_c a b p (2*a+b) hab hc (dvd_refl _) heq
  rw [seven_reciprocity _ hc.pos] at hcp
  have hcast : (2*(a : ℤ)+b) = ((2*a+b : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, neg_mul, jacobiSym.neg _ hpodd, jacobiSym.mul_left,
    ZMod.χ₄_nat_three_mod_four hp4]
  have ha2 := Nat.odd_iff.mp ha
  have hb2 := Nat.odd_iff.mp hb
  have hb4 : b%4 = 1 ∨ b%4 = 3 := by omega
  rcases hb4 with hb4 | hb4
  · have hc4 : (2*a+b)%4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hb4 hpodd, hbp,
      jacobiSym.quadratic_reciprocity_three_mod_four hc4 hp4, hcp]
    ring
  · have hc4 : (2*a+b)%4 = 1 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hb4 hp4, hbp,
      jacobiSym.quadratic_reciprocity_one_mod_four hc4 hpodd, hcp]
    ring

theorem norm_two_parities (p a b : ℕ) (hp : p%8 = 1 ∨ p%8 = 7)
    (heq : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    Odd a ∧ (p%8 = 7 → Odd b) := by
  have heqNat : a^2 = p+2*b^2 := by exact_mod_cast (show (a : ℤ)^2 = p+2*(b : ℤ)^2 by linarith)
  have hmod := congrArg (fun n : ℕ => n%8) heqNat
  change a^2%8 = (p+2*b^2)%8 at hmod
  rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod] at hmod
  rw [show b^2%8 = (b%8)^2%8 from Nat.pow_mod b 2 8] at hmod
  have ha0 := Nat.mod_lt a (by decide : 0 < 8)
  have hb0 := Nat.mod_lt b (by decide : 0 < 8)
  rw [Nat.odd_iff, Nat.odd_iff]
  interval_cases ha8 : a%8 <;> interval_cases hb8 : b%8 <;>
    norm_num at hmod <;> omega

end Cox_P3

namespace Cox_P3
open jacobiSym

set_option maxHeartbeats 1600000

theorem prime_value_coprime (p : ℕ) [Fact p.Prime] (A B : ℤ) {x y : ℤ}
    (heq : (p : ℤ) = A*x^2+B*y^2) : IsCoprime x y := by
  let g := Int.gcd x y
  have hgx : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  have hgy : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  have hsq : (g : ℤ)^2 ∣ (p : ℤ) := by
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgx 2) A)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgy 2) B)
  have hunit : IsUnit (g : ℤ) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).squarefree _ (by simpa [pow_two] using hsq)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  exact_mod_cast (Int.isUnit_iff_natAbs_eq.mp hunit)

theorem norm_two_im_nonzero_mod (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (heq : a^2-2*b^2 = (p : ℤ)) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hpp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hpa : (p : ℤ) ∣ a := by
    apply hpp.dvd_of_dvd_pow (n := 2)
    have hh : a^2 = (p : ℤ)+2*b^2 := by linarith
    rw [hh]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (dvd_pow hpb (by decide : 2 ≠ 0)) _)
  have hunit : IsUnit (p : ℤ) :=
    (prime_value_coprime p 1 (-2) (x := a) (y := b) (by linarith [heq])).isUnit_of_dvd' hpa hpb
  exact hpp.not_unit hunit

theorem quartic_specific_square (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (hleg : legendreSym p (-14) = 1) {r : ZMod p} (hr : r^2 = 2) :
    (∃ t : ZMod p, (t^2+1)^2 = 8) ↔ IsSquare (2*r-1) := by
  have h14nz : (((-14 : ℤ) : ZMod p)) ≠ 0 := by
    intro hz
    have hh := (_root_.legendreSym.eq_zero_iff p (-14)).mpr hz
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    apply h14nz
    have : (((-14 : ℤ) : ZMod p)) = (2 : ZMod p)*(-7) := by norm_num
    rw [this, hz, zero_mul]
  have h7 : (-7 : ZMod p) ≠ 0 := by
    intro hz
    apply h14nz
    have : (((-14 : ℤ) : ZMod p)) = (2 : ZMod p)*(-7) := by norm_num
    rw [this, hz, mul_zero]
  have hs14 := (_root_.legendreSym.eq_one_iff p h14nz).mp hleg
  have hs2 : IsSquare (2 : ZMod p) := ⟨r, by simpa [pow_two] using hr.symm⟩
  have hs7 : IsSquare (-7 : ZMod p) := by
    convert hs14.div hs2 using 1 <;> norm_num
    field_simp [h2]
    ring
  have hprod : (2*r-1)*(-2*r-1) = -7 := by linear_combination -4*hr
  have hother : -2*r-1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact h7 hprod.symm
  rw [quartic_iff_nested_squares p hodd]
  constructor
  · rintro ⟨s, hs, hsq⟩
    have hsr : s = r ∨ s = -r := (sq_eq_sq_iff_eq_or_eq_neg).mp (hs.trans hr.symm)
    rcases hsr with rfl | rfl
    · exact hsq
    · have hsq' : IsSquare (-2*r-1) := by simpa only [mul_neg, neg_mul] using hsq
      have h := hs7.div hsq'
      rwa [← hprod, mul_div_cancel_right₀ _ hother] at h
  · intro hs
    exact ⟨r,hr,hs⟩

theorem quartic_iff_norm_character (p a b : ℕ) [Fact p.Prime]
    (hodd : Odd p) (hleg : legendreSym p (-14) = 1)
    (ha : 0 < a) (hb : 0 < b)
    (hnorm : (a : ℤ)^2-2*(b : ℤ)^2 = (p : ℤ)) :
    (∃ t : ZMod p, (t^2+1)^2 = 8) ↔ jacobiSym (2*a+b) 7 = 1 := by
  have hbz : (b : ZMod p) ≠ 0 := by
    simpa only [Int.cast_natCast] using norm_two_im_nonzero_mod p hnorm
  let r : ZMod p := -(a : ZMod p)/b
  have hr : r^2 = 2 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hnorm
    push_cast at h
    simp only [ZMod.natCast_self] at h
    dsimp [r]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hbz)).mpr
    linear_combination h
  have hprod : ((-(b : ℤ)*(2*a+b) : ℤ) : ZMod p) = (b : ZMod p)^2*(2*r-1) := by
    dsimp [r]
    push_cast
    field_simp [hbz]
    <;> ring
  have h14nz : (((-14 : ℤ) : ZMod p)) ≠ 0 := by
    intro hz
    have hh := (_root_.legendreSym.eq_zero_iff p (-14)).mpr hz
    omega
  have hspecnz : 2*r-1 ≠ 0 := by
    intro hz
    have hh : (2*r-1)*(-2*r-1) = -7 := by linear_combination -4*hr
    rw [hz, zero_mul] at hh
    apply h14nz
    have : (((-14 : ℤ) : ZMod p)) = (2 : ZMod p)*(-7) := by norm_num
    rw [this, ← hh, mul_zero]
  have hprodnz : ((-(b : ℤ)*(2*a+b) : ℤ) : ZMod p) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (pow_ne_zero 2 hbz) hspecnz
  have hsquare : IsSquare (2*r-1) ↔ IsSquare (((-(b : ℤ)*(2*a+b) : ℤ) : ZMod p)) := by
    rw [hprod]
    constructor
    · intro h
      exact IsSquare.mul (⟨(b : ZMod p), by ring⟩ : IsSquare ((b : ZMod p)^2)) h
    · intro h
      have hh := h.div (⟨(b : ZMod p), by ring⟩ : IsSquare ((b : ZMod p)^2))
      simpa only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hbz)] using hh
  have hmod : p%8 = 1 ∨ p%8 = 7 := by
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hodd
    exact (ZMod.exists_sq_eq_two_iff hp2).mp ⟨r, by simpa [pow_two] using hr.symm⟩
  have hcop : Nat.Coprime a b := by
    have h := prime_value_coprime p 1 (-2) (x := a) (y := b) (by linarith [hnorm])
    simpa using Int.isCoprime_iff_nat_coprime.mp h
  have hsymbol : jacobiSym (-(b : ℤ)*(2*a+b)) p = jacobiSym (2*a+b) 7 := by
    rcases hmod with h | h
    · exact jacobi_norm_quartic_one p a b h hb hcop hnorm
    · obtain ⟨haodd,hbodd⟩ := norm_two_parities p a b (Or.inr h) hnorm
      exact jacobi_norm_quartic_seven p a b h haodd (hbodd h) hcop hnorm
  rw [quartic_specific_square p hodd hleg hr, hsquare,
    ← _root_.legendreSym.eq_one_iff p hprodnz,
    legendreSym.to_jacobiSym, hsymbol]

end Cox_P3


namespace Cox_P3
open jacobiSym

theorem quartic_iff_norm_character_int (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) (hleg : legendreSym p (-14) = 1)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hnorm : a^2-2*b^2 = (p : ℤ)) :
    (∃ t : ZMod p, (t^2+1)^2 = 8) ↔ jacobiSym (2*a+b) 7 = 1 := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  simpa only [ha', hb'] using quartic_iff_norm_character p a.toNat b.toNat hodd hleg
    (Int.pos_iff_toNat_pos.mp ha) (Int.pos_iff_toNat_pos.mp hb)
    (by simpa only [ha', hb'] using hnorm)

theorem principal_form_mod_eight (x y : ℤ) (hodd : Odd (x^2+14*y^2)) :
    (x^2+14*y^2)%8 = 1 ∨ (x^2+14*y^2)%8 = 7 := by
  have ho := Int.odd_iff.mp hodd
  have hx0 := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  have hy0 := Int.emod_nonneg y (by decide : (8 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 8)
  have ht : (x^2+14*y^2)%8 = ((x%8)^2+14*(y%8)^2)%8 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  have hov : (x^2+14*y^2)%8%2 = 1 := by omega
  rw [ht] at hov ⊢
  interval_cases hx : x%8 <;> interval_cases hy : y%8 <;> norm_num at *

theorem three_representation_primitive (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3)
    {x y : ℤ} (hrep : (p : ℤ) = 2*x^2+7*y^2) :
    IsCoprime (2*x+7*y) (x-y) := by
  have hcxy := prime_value_coprime p 2 7 hrep
  obtain ⟨r,s,hrs⟩ := hcxy
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro q hq hqX hqY
  have hX : (q : ℤ) ∣ 2*x+7*y := Int.natCast_dvd.mpr hqX
  have hY : (q : ℤ) ∣ x-y := Int.natCast_dvd.mpr hqY
  have h9y : (q : ℤ) ∣ 9*y := by
    convert dvd_sub hX (dvd_mul_of_dvd_right hY 2) using 1 <;> ring
  have h9x : (q : ℤ) ∣ 9*x := by
    convert dvd_add hX (dvd_mul_of_dvd_right hY 7) using 1 <;> ring
  have h9 : (q : ℤ) ∣ 9 := by
    have h := dvd_add (dvd_mul_of_dvd_right h9x r) (dvd_mul_of_dvd_right h9y s)
    convert h using 1
    linear_combination -9*hrs
  have hq9 : q ∣ 3^2 := by exact_mod_cast h9
  have hq3 : q = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (hq.dvd_of_dvd_pow hq9)).resolve_left hq.ne_one
  subst q
  obtain ⟨k,hk⟩ := hY
  have hx : x = y+3*k := by omega
  have hpdiv : (3 : ℤ) ∣ (p : ℤ) := by
    rw [hrep,hx]
    exact ⟨3*y^2+4*y*k+6*k^2, by ring⟩
  have hpdivNat : 3 ∣ p := by exact_mod_cast hpdiv
  exact hp3 (((Nat.dvd_prime (Fact.out : p.Prime)).mp hpdivNat).resolve_left (by decide)).symm

theorem no_quartic_three : ¬ ∃ t : ZMod 3, (t^2+1)^2 = 8 := by decide

/-- Cox, [P3].  The proof uses Euclidean division in `Z[√2]` and rational
quadratic reciprocity, together with reduction of discriminant -56 forms. -/
theorem statement (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 14 * y ^ 2) ↔
      (legendreSym p (-14) = 1 ∧ ∃ x : ZMod p, (x ^ 2 + 1) ^ 2 = 8) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hodd
  constructor
  · rintro ⟨x,y,hrep⟩
    have hleg := legendre_of_representation p hodd hrep
    have hp7 := p_ne_seven_of_representation p hrep
    have hmod : p%8 = 1 ∨ p%8 = 7 := by
      have ho : Odd (x^2+14*y^2) := by rw [← hrep]; exact_mod_cast hodd
      have hh := principal_form_mod_eight x y ho
      rw [← hrep] at hh
      exact_mod_cast hh
    have hsq2 := (ZMod.exists_sq_eq_two_iff hp2).mpr hmod
    obtain ⟨a,b,ha,hb,hnorm⟩ := SqrtTwo.prime_norm p hsq2
    refine ⟨hleg, (quartic_iff_norm_character_int p hodd hleg ha hb hnorm).mpr ?_⟩
    have hprim := prime_value_coprime p 1 14 (x := x) (y := y) (by simpa using hrep)
    have hh := primitive_comparison p hp7 ha (d := 1) (X := x) (Y := y)
      (by norm_num) hnorm (by simpa using hrep) hprim (by decide)
    simpa using hh
  · rintro ⟨hleg,hroot⟩
    have hp7 : p ≠ 7 := by rintro rfl; norm_num [_root_.legendreSym] at hleg
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact no_quartic_three hroot
    obtain ⟨t,ht⟩ := hroot
    have hsq2 := two_square_of_quartic p hodd ht
    obtain ⟨a,b,ha,hb,hnorm⟩ := SqrtTwo.prime_norm p hsq2
    have hchar := (quartic_iff_norm_character_int p hodd hleg ha hb hnorm).mp ⟨t,ht⟩
    rcases quartic_reduces_to_two_forms p hodd hleg ⟨t,ht⟩ with h | h
    · exact h
    · obtain ⟨x,y,hrep⟩ := h
      have hprim := three_representation_primitive p hp3 hrep
      have hrep9 : (3 : ℤ)^2*(p : ℤ) = (2*x+7*y)^2+14*(x-y)^2 := by
        rw [hrep]; ring
      have hh := primitive_comparison p hp7 ha (d := 3) (X := 2*x+7*y) (Y := x-y)
        (by norm_num) hnorm hrep9 hprim (by decide)
      norm_num at hh
      omega

end Cox_P3

#print axioms Cox_P3.statement
