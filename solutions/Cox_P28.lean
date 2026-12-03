/- @problem
id:          NT-0168
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P28
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P28.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/178
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Cox_P28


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

private theorem pos_of_disc (f : BQF) (ha : 0  <  f.a) (hd : f.disc  <  0) :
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

private def principalReduced (n : ℕ) (hn : 0 < n) : ReducedOf (-(4*(n:ℤ))) :=
  ⟨⟨1,0,n⟩, by
    refine ⟨?_, pos_of_disc _ (by norm_num) ?_, ?_, ?_⟩
    · simp [BQF.IsPrimitive]
    · simp only [BQF.disc]; norm_num; omega
    · simp [BQF.disc]
    · simp [BQF.IsReduced]; omega⟩

private theorem one_forces_a (n : ℕ) (hn : 0 < n)
    (hc : classNumber (-(4*(n:ℤ)))=1) (f : ReducedOf (-(4*(n:ℤ)))) : f.1.a=1 := by
  have hcard : Nat.card (ReducedOf (-(4*(n:ℤ))))=1 := by
    rw [← Nat.card_congr (reducedClassEquiv (-(4*(n:ℤ))))]; exact hc
  haveI := (Nat.card_eq_one_iff_unique.mp hcard).1
  have h := Subsingleton.elim f (principalReduced n hn)
  exact congrArg (fun z =>  z.1.a) h


private theorem split_non_prime_power (n : ℕ) (hn : 1 < n) (h : ¬IsPrimePow n) :
    ∃ a c : ℕ, 1 < a ∧ a < c ∧ a.Coprime c ∧ n=a*c := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  obtain ⟨e,m,hpm,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
  have he : 0 < e := by
    by_contra he
    have : e=0 := by omega
    subst e
    simp only [pow_zero,one_mul] at heq
    exact hpm (heq ▸ hpn)
  have hm : 1 < m := by
    by_contra hm
    have hm0 : m≠0 := by intro hm0; simp [hm0] at heq; omega
    have hm1 : m=1 := by omega
    apply h
    rw [isPrimePow_nat_iff]
    exact ⟨p,e,hp,he,by simpa [hm1] using heq.symm⟩
  have hpw : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  have hcop : (p^e).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
  have hne : p^e≠m := by
    intro heq
    have := hcop.eq_one_of_dvd (heq ▸ dvd_refl (p^e))
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p^e,m,hpw,hlt,hcop,heq⟩
  · exact ⟨m,p^e,hm,hgt,hcop.symm,by nlinarith [heq]⟩

private theorem primitive_coprime (a b c : ℤ) (h : a.natAbs.Coprime c.natAbs) :
    (BQF.mk a b c).IsPrimitive := by
  unfold BQF.IsPrimitive
  exact Nat.eq_one_of_dvd_one (dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))) (by rw [h.gcd_eq_one]))


private theorem one_prime_power (n : ℕ) (hn : 1 < n)
    (hc : classNumber (-(4*(n:ℤ)))=1) : IsPrimePow n := by
  by_contra h
  obtain ⟨a,c,ha,hac,hcop,heq⟩ := split_non_prime_power n hn h
  let f : ReducedOf (-(4*(n:ℤ))) := ⟨⟨a,0,c⟩, by
    refine ⟨primitive_coprime _ _ _ (by simpa using hcop),
      pos_of_disc _ (by dsimp; omega) ?_, ?_, ?_⟩
    · dsimp [BQF.disc]; have : (n:ℤ)=(a:ℤ)*c := by exact_mod_cast heq
      nlinarith
    · dsimp [BQF.disc]; have : (n:ℤ)=(a:ℤ)*c := by exact_mod_cast heq
      nlinarith
    · dsimp [BQF.IsReduced]; simp only [abs_zero]; omega⟩
  have := one_forces_a n (by omega) hc f
  change (a:ℤ)=1 at this
  omega

private theorem one_successor_prime_power (n : ℕ) (hn : 1 < n)
    (hc : classNumber (-(4*(n:ℤ)))=1) : IsPrimePow (n+1) := by
  by_contra h
  obtain ⟨a,c,ha,hac,hcop,heq⟩ := split_non_prime_power (n+1) (by omega) h
  have heq' : (n:ℤ)+1=(a:ℤ)*c := by exact_mod_cast heq
  let f : ReducedOf (-(4*(n:ℤ))) := ⟨⟨a,2,c⟩, by
    refine ⟨primitive_coprime _ _ _ (by simpa using hcop),
      pos_of_disc _ (by dsimp; omega) ?_, ?_, ?_⟩
    · dsimp [BQF.disc]; nlinarith
    · dsimp [BQF.disc]; nlinarith
    · norm_num [BQF.IsReduced]; omega⟩
  have := one_forces_a n (by omega) hc f
  change (a:ℤ)=1 at this
  omega


private theorem small_one (n : ℕ) (hn : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=7) :
    classNumber (-(4*(n:ℤ)))=1 := by
  have hn0 : 0<n := by omega
  rw [classNumber, Nat.card_congr (reducedClassEquiv (-(4*(n:ℤ))))]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨principalReduced n hn0, ?_⟩
  intro f
  obtain ⟨⟨a,b,c⟩,hprim,hpos,hdisc,hred⟩ := f
  have ha : 0<a := pos_a _ hpos
  have hb : -a≤b ∧ b≤a := abs_le.mp hred.1
  have hac : a≤c := hred.2.1
  have hsign := hred.2.2
  dsimp [BQF.disc] at hdisc
  have hbsq : b^2≤a^2 := by nlinarith
  have haa : a^2≤a*c := by nlinarith
  have habound : a≤3 := by rcases hn with rfl|rfl|rfl|rfl|rfl <;> norm_num at hdisc <;> nlinarith
  have hbbound : -3≤b ∧ b≤3 := by omega
  obtain ⟨hbl,hbu⟩ := hbbound
  interval_cases a <;> interval_cases b <;>
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> norm_num at hdisc
  all_goals try omega
  all_goals have hc : c≤28 := by nlinarith
  all_goals interval_cases c
  all_goals norm_num [BQF.IsPrimitive] at hprim
  all_goals try omega
  all_goals norm_num at hsign
  all_goals try omega
  all_goals apply Subtype.ext; rfl


private theorem not_one_mul16 (m : ℕ) (hm : 0 < m) :
    classNumber (-(4*((16*m:ℕ):ℤ)))≠1 := by
  intro hc
  let f : ReducedOf (-(4*((16*m:ℕ):ℤ))) := ⟨⟨4,4,4*(m:ℤ)+1⟩, by
    refine ⟨?_,pos_of_disc _ (by norm_num) ?_,?_,?_⟩
    · unfold BQF.IsPrimitive
      have habs : (4*(m:ℤ)+1).natAbs=4*m+1 := by omega
      simp only [habs]; norm_num
    · dsimp [BQF.disc]; push_cast; nlinarith
    · dsimp [BQF.disc]; push_cast; ring
    · norm_num [BQF.IsReduced]; omega⟩
  have := one_forces_a (16*m) (by omega) hc f
  norm_num [f] at this

private theorem not_one_pred_mul64 (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n+1=64*m) :
    classNumber (-(4*(n:ℤ)))≠1 := by
  intro hc
  have hn' : (n:ℤ)+1=64*(m:ℤ) := by exact_mod_cast hn
  let f : ReducedOf (-(4*(n:ℤ))) := ⟨⟨8,6,8*(m:ℤ)+1⟩, by
    refine ⟨?_,pos_of_disc _ (by norm_num) ?_,?_,?_⟩
    · unfold BQF.IsPrimitive
      have habs : (8*(m:ℤ)+1).natAbs=8*m+1 := by omega
      simp only [habs]; norm_num
      rw [← Nat.gcd_assoc]
      norm_num
    · dsimp [BQF.disc]; nlinarith
    · dsimp [BQF.disc]; nlinarith
    · norm_num [BQF.IsReduced]; omega⟩
  have := one_forces_a n (by omega) hc f
  norm_num [f] at this


private theorem even_prime_power (k : ℕ) (h : IsPrimePow k) (hk : 2∣k) :
    ∃ e : ℕ, 0<e ∧ k=2^e := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp h
  have hp2 : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hk)
  subst p
  exact ⟨e,he,rfl⟩

private theorem one_candidates (n : ℕ) (hn : 0<n)
    (hc : classNumber (-(4*(n:ℤ)))=1) :
    n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=7 ∨ n=8 ∨ n=15 ∨ n=31 := by
  by_cases hn1 : n=1
  · omega
  have hnp := one_prime_power n (by omega) hc
  have hnsp := one_successor_prime_power n (by omega) hc
  by_cases heven : 2∣n
  · obtain ⟨e,he,heq⟩ := even_prime_power n hnp heven
    have heb : e<4 := by
      by_contra hb
      have hex : e=4+(e-4) := by omega
      have heq' : n=16*(2^(e-4)) := by rw [heq,hex,pow_add]; norm_num
      have hcontra := not_one_mul16 (2^(e-4)) (by positivity)
      exact hcontra (heq' ▸ hc)
    interval_cases e <;> norm_num at heq <;> omega
  · have heven' : 2∣n+1 := by omega
    obtain ⟨e,he,heq⟩ := even_prime_power (n+1) hnsp heven'
    have heb : e<6 := by
      by_contra hb
      have hex : e=6+(e-6) := by omega
      have heq' : n+1=64*(2^(e-6)) := by rw [heq,hex,pow_add]; norm_num
      exact not_one_pred_mul64 (2^(e-6)) (by positivity) n heq' hc
    interval_cases e <;> norm_num at heq <;> omega


end Cox_BQF
namespace Cox_P28
open Cox_BQF
/-- Cox, [P28] (Theorem 2.18). Let `n` be a positive integer. Then `h(-4n) = 1` if
and only if `n = 1, 2, 3, 4` or `7`, where `h(D)` is the number of classes of
primitive positive definite forms of discriminant `D`. -/
theorem statement (n : ℕ) (hn : 0 < n) :
    classNumber (-(4 * (n : ℤ))) = 1 ↔
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 7) := by
  constructor
  · intro hc
    have h := one_candidates n hn hc
    rcases h with h|h|h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    all_goals subst n
    · let f : ReducedOf (-32) := ⟨⟨3,2,3⟩, by
        refine ⟨?_,pos_of_disc _ (by norm_num) ?_,?_,?_⟩ <;>
          norm_num [BQF.IsPrimitive,BQF.disc,BQF.IsReduced]⟩
      have := one_forces_a 8 (by omega) hc f
      norm_num [f] at this
    · let f : ReducedOf (-60) := ⟨⟨3,0,5⟩, by
        refine ⟨?_,pos_of_disc _ (by norm_num) ?_,?_,?_⟩ <;>
          norm_num [BQF.IsPrimitive,BQF.disc,BQF.IsReduced]⟩
      have := one_forces_a 15 (by omega) hc f
      norm_num [f] at this
    · let f : ReducedOf (-124) := ⟨⟨5,4,7⟩, by
        refine ⟨?_,pos_of_disc _ (by norm_num) ?_,?_,?_⟩ <;>
          norm_num [BQF.IsPrimitive,BQF.disc,BQF.IsReduced]⟩
      have := one_forces_a 31 (by omega) hc f
      norm_num [f] at this
  · exact small_one n

end Cox_P28

end Cox_P28
