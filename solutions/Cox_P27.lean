/- @problem
id:          NT-0165
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P27
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P27.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/175
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Cox_P27


/- ═══════════════ Shared shell: integral binary quadratic forms (Cox, Chapter 1 §2) ═══════════════ -/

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

private theorem transform_eval (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x y : ℤ) : (f.transform M).eval x y =
    f.eval (M.1 0 0*x+M.1 0 1*y) (M.1 1 0*x+M.1 1 1*y) := by
  simp only [BQF.eval,BQF.transform]
  ring
private theorem transform_one (f : BQF) : f.transform 1 = f := by
  cases f
  simp [BQF.transform,BQF.eval]
private theorem transform_mul (f : BQF) (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).transform N = f.transform (M*N) := by
  cases f
  simp only [BQF.transform,BQF.eval,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two]
  congr 1 <;> ring
private theorem pos_transform (f : BQF) (hf : f.IsPosDef)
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
private theorem pos_a (f : BQF) (hf : f.IsPosDef) : 0 < f.a := by
  simpa [BQF.eval] using hf 1 0 (Or.inl (by decide))
private def shift (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1,n;0,1],by simp [Matrix.det_fin_two_of]⟩
private def swap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two_of]⟩
private theorem transform_shift (f : BQF) (n : ℤ) :
    f.transform (shift n) = ⟨f.a,f.b+2*f.a*n,f.a*n^2+f.b*n+f.c⟩ := by
  simp [BQF.transform,BQF.eval,shift]
  ring
private theorem transform_swap (f : BQF) :
    f.transform swap = ⟨f.c,-f.b,f.a⟩ := by
  simp [BQF.transform,BQF.eval,swap]

private theorem reduced_eval_bound (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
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
private theorem reduced_min (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
    (x y : ℤ) (hxy : x≠0 ∨ y≠0) : f.a≤f.eval x y := by
  have hh := reduced_eval_bound f hf ha x y
  by_cases hn : 2≤x^2+y^2
  · nlinarith
  · have hx : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg y]
    have hy : -1≤y ∧ y≤1 := by constructor <;> nlinarith [sq_nonneg x]
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    interval_cases x <;> interval_cases y <;> simp_all [BQF.eval] <;> exact hf.2.1
private theorem reduced_small_rep (f : BQF) (hf : f.IsReduced) (ha : 0<f.a)
    (x y : ℤ) (he : f.eval x y=f.a) : (-1≤x ∧ x≤1) ∧ (-1≤y ∧ y≤1) := by
  have hh := reduced_eval_bound f hf ha x y
  rw [he] at hh
  have hs : x^2+y^2≤2 := by nlinarith
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
private theorem transform_disc (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).disc=f.disc := by
  have hd := M.property
  rw [Matrix.det_fin_two] at hd
  have he : (f.transform M).disc=f.disc*(M.1 0 0*M.1 1 1-M.1 0 1*M.1 1 0)^2 := by
    dsimp [BQF.disc,BQF.transform,BQF.eval]
    ring
  rw [he,hd]
  ring

private theorem reduced_unique (f g : BQF) (hf : f.IsReduced) (hg : g.IsReduced)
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

private theorem reduced_exists (f : BQF) (hf : f.IsPosDef) :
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

private theorem coeff_dvd_transform (f : BQF) (d : ℤ)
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
private theorem prim_transform (f : BQF) (hf : f.IsPrimitive)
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

private theorem proper_refl (f : BQF) : ProperlyEquiv f f :=
  ⟨1,(transform_one f).symm⟩
private theorem proper_symm {f g : BQF} (h : ProperlyEquiv f g) : ProperlyEquiv g f := by
  obtain ⟨M,rfl⟩ := h
  exact ⟨M⁻¹,by rw [transform_mul,mul_inv_cancel,transform_one]⟩
private theorem proper_trans {f g h : BQF} (hfg : ProperlyEquiv f g)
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
private theorem redRep_equiv (D : ℤ) (f : FormsOf D) : ProperlyEquiv f.1 (redRep D f).1 :=
  (reduced_exists f.1 f.2.2.1).choose_spec.2
private theorem redRep_eq_of_equiv (D : ℤ) (f g : FormsOf D)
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
private theorem reduced_bounds (D : ℤ) (hD : D<0) (f : ReducedOf D) :
    (-(-D)≤f.1.a ∧ f.1.a≤-D) ∧ (-(-D)≤f.1.b ∧ f.1.b≤-D) ∧
      (-(-D)≤f.1.c ∧ f.1.c≤-D) := by
  have ha := pos_a f.1 f.2.2.1
  have hf := f.2.2.2.2
  have hd := f.2.2.2.1
  dsimp [BQF.disc] at hd
  have hb := abs_le.mp hf.1
  have hc := hf.2.1
  have hb2 : f.1.b^2≤f.1.a^2 := by nlinarith
  have hac : f.1.a^2≤f.1.a*f.1.c := by nlinarith
  have hprod : 3*f.1.a*f.1.c≤-D := by nlinarith
  have hc1 : 1≤f.1.c := by omega
  have hac1 := mul_nonneg (by omega : 0≤f.1.a-1) (by omega : 0≤f.1.c)
  have hca1 := mul_nonneg (by omega : 0≤f.1.c-1) ha.le
  constructor
  · constructor <;> nlinarith
  constructor <;> constructor <;> nlinarith
private theorem finite_reduced (D : ℤ) (hD : D<0) : Finite (ReducedOf D) := by
  let I := {z : ℤ // -(-D)≤z ∧ z≤-D}
  haveI : Finite I := (Set.finite_Icc (-(-D)) (-D)).to_subtype
  let code (f : ReducedOf D) : I×I×I :=
    ⟨⟨f.1.a,(reduced_bounds D hD f).1⟩,
     ⟨f.1.b,(reduced_bounds D hD f).2.1⟩,
     ⟨f.1.c,(reduced_bounds D hD f).2.2⟩⟩
  apply Finite.of_injective code
  intro f g h
  have ha := congrArg (fun z : I×I×I => z.1.1) h
  have hb := congrArg (fun z : I×I×I => z.2.1.1) h
  have hc := congrArg (fun z : I×I×I => z.2.2.1) h
  apply Subtype.ext
  obtain ⟨⟨a,b,c⟩,hf⟩ := f
  obtain ⟨⟨a',b',c'⟩,hg⟩ := g
  dsimp [code] at ha hb hc
  congr

end Cox_BQF
namespace Cox_P27
open Cox_BQF
/-- Cox, [P27] (Theorem 2.13). Let `D < 0` be fixed. Then the number `h(D)` of
classes of primitive positive definite forms of discriminant `D` is finite, and
furthermore `h(D)` is equal to the number of reduced forms of discriminant `D`.

(Per Cox's standing convention in §2, "reduced form" means a reduced primitive
positive definite form.) -/
theorem statement (D : ℤ) (hD : D < 0) :
    Finite (FormClass D) ∧
      classNumber D =
        Nat.card {f : BQF // f.IsPrimitive ∧ f.IsPosDef ∧ f.disc = D ∧ f.IsReduced} := by
  let e := reducedClassEquiv D
  letI := finite_reduced D hD
  exact ⟨Finite.of_injective e e.injective,Nat.card_congr e⟩

end Cox_P27

end Cox_P27

#print axioms Cox_P27.Cox_P27.statement
