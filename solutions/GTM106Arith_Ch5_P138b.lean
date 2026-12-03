/- @problem
id:          NT-0173
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P138b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch5_P138b.lean
status:      staging
targets:     lem_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/183
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ### The degree quadratic form and Lemma 1.2 -/

/-- A function `d : A → ℤ` on an abelian group is a **positive definite quadratic
form** when it is even (`d(-ψ) = d(ψ)`), nonnegative, vanishes only at `0`, and its
associated symmetric form `L(ψ,φ) = d(ψ-φ) - d(φ) - d(ψ)` is `ℤ`-bilinear.  This is
the hypothesis of Lemma (V.1.2) and the property (III.6.3) of the degree map. -/
structure IsPosDefQuadForm {A : Type*} [AddCommGroup A] (d : A → ℤ) : Prop where
  /-- `d` is nonnegative. -/
  nonneg : ∀ ψ, 0 ≤ d ψ
  /-- `d ψ = 0 ↔ ψ = 0`. -/
  eq_zero : ∀ ψ, d ψ = 0 ↔ ψ = 0
  /-- `d` is even: `d(-ψ) = d(ψ)`. -/
  even : ∀ ψ, d (-ψ) = d ψ
  /-- The associated form `L(ψ,φ) = d(ψ-φ)-d(φ)-d(ψ)` is additive in the first slot. -/
  bilin_left : ∀ ψ₁ ψ₂ φ,
    (d (ψ₁ + ψ₂ - φ) - d φ - d (ψ₁ + ψ₂)) =
      (d (ψ₁ - φ) - d φ - d ψ₁) + (d (ψ₂ - φ) - d φ - d ψ₂)

/-- **(V.1.2) Lemma.** Let `A` be an abelian group and `d : A → ℤ` a positive
definite quadratic form. Then for all `ψ, φ ∈ A`,
`|d(ψ-φ) - d(φ) - d(ψ)| ≤ 2√(d(φ)·d(ψ))`. -/
theorem lem_1_2 {A : Type*} [AddCommGroup A] (d : A → ℤ)
    (hd : IsPosDefQuadForm d) (ψ φ : A) :
    |((d (ψ - φ) - d φ - d ψ : ℤ) : ℝ)| ≤ 2 * Real.sqrt ((d φ : ℝ) * (d ψ : ℝ)) := by
  let B : A → A → ℤ := fun x y => d (x - y) - d y - d x
  have d0 : d (0 : A) = 0 := (hd.eq_zero 0).2 rfl
  have Bsymm (x y : A) : B x y = B y x := by
    dsimp [B]
    have heq : d (x - y) = d (y - x) := by
      rw [← neg_sub, hd.even]
    omega
  have Badd (x z y : A) : B (x + z) y = B x y + B z y := by
    exact hd.bilin_left x z y
  have Bzero (y : A) : B 0 y = 0 := by
    simp [B, d0, hd.even]
  have Bneg (x y : A) : B (-x) y = -B x y := by
    have h := Badd x (-x) y
    rw [add_neg_cancel, Bzero] at h
    omega
  have BaddRight (x y z : A) : B x (y + z) = B x y + B x z := by
    calc
      B x (y + z) = B (y + z) x := Bsymm _ _
      _ = B y x + B z x := Badd y z x
      _ = B x y + B x z := by
        rw [Bsymm y x, Bsymm z x]
  let Bhom (y : A) : A →+ ℤ :=
    { toFun := fun x => B x y
      map_zero' := Bzero y
      map_add' := fun x z => Badd x z y }
  have Bsmul (n : ℤ) (x y : A) : B (n • x) y = n * B x y := by
    change Bhom y (n • x) = n * B x y
    rw [map_zsmul]
    rfl
  have d_add (x y : A) : d (x + y) = d x + d y - B x y := by
    have hn : B x (-y) = -B x y := by
      calc
        B x (-y) = B (-y) x := Bsymm _ _
        _ = -B y x := Bneg y x
        _ = -B x y := congrArg Neg.neg (Bsymm y x)
    have h : B x (-y) = d (x + y) - d y - d x := by
      dsimp [B]
      rw [sub_neg_eq_add, hd.even]
    omega
  have Bdiag (x : A) : B x x = -2 * d x := by
    dsimp [B]
    rw [sub_self, d0]
    ring
  have d_smul_nat (x : A) (n : ℕ) : d (n • x) = (n : ℤ) ^ 2 * d x := by
    induction n with
    | zero => simp [d0]
    | succ n ih =>
      rw [succ_nsmul, d_add]
      have hbn : B (n • x) x = (n : ℤ) * B x x := by
        simpa using Bsmul (n : ℤ) x x
      rw [hbn]
      rw [Bdiag]
      push_cast at ih ⊢
      nlinarith [ih]
  have d_smul_int (x : A) (n : ℤ) : d (n • x) = n ^ 2 * d x := by
    cases n with
    | ofNat n => simpa using d_smul_nat x n
    | negSucc n =>
      rw [negSucc_zsmul, hd.even, d_smul_nat, Int.negSucc_eq]
      push_cast
      ring
  have d_combo (m n : ℤ) :
      d (m • ψ + n • φ) = m ^ 2 * d ψ + n ^ 2 * d φ - m * n * B ψ φ := by
    rw [d_add, d_smul_int, d_smul_int]
    have hcross : B (m • ψ) (n • φ) = m * n * B ψ φ := by
      have hm : B φ (m • ψ) = m * B φ ψ := by
        calc
          B φ (m • ψ) = B (m • ψ) φ := Bsymm _ _
          _ = m * B ψ φ := Bsmul m ψ φ
          _ = m * B φ ψ := congrArg (fun z => m * z) (Bsymm ψ φ)
      calc
        B (m • ψ) (n • φ) = B (n • φ) (m • ψ) := Bsymm _ _
        _ = n * B φ (m • ψ) := Bsmul n φ (m • ψ)
        _ = n * (m * B φ ψ) := congrArg (fun z => n * z) hm
        _ = m * n * B ψ φ := by rw [Bsymm φ ψ]; ring
    rw [hcross]
  have hpos (m n : ℤ) : 0 ≤ d (m • ψ + n • φ) := hd.nonneg _
  let a : ℤ := d ψ
  let c : ℤ := d φ
  let b : ℤ := B ψ φ
  have ha : 0 ≤ a := hd.nonneg ψ
  have hc : 0 ≤ c := hd.nonneg φ
  have hdet : 0 ≤ 4 * a * c - b ^ 2 := by
    by_cases ha0 : a = 0
    · have hψ : ψ = 0 := (hd.eq_zero ψ).1 ha0
      subst ψ
      simp [a, b, B, d0, hd.even]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h := hpos b (2 * a)
      rw [d_combo] at h
      dsimp [a, b, c] at h ⊢
      nlinarith
  have habs : (b : ℝ) ^ 2 ≤ 4 * (a : ℝ) * c := by
    exact_mod_cast (by linarith : b ^ 2 ≤ 4 * a * c)
  have hcR : 0 ≤ (d φ : ℝ) := by exact_mod_cast hc
  have haR : 0 ≤ (d ψ : ℝ) := by exact_mod_cast ha
  have hnonneg : 0 ≤ (d φ : ℝ) * d ψ := mul_nonneg hcR haR
  have hmain : |(b : ℝ)| ≤ 2 * Real.sqrt ((d φ : ℝ) * d ψ) := by
    rw [abs_le]
    constructor <;> nlinarith [habs, Real.sq_sqrt hnonneg, Real.sqrt_nonneg ((d φ : ℝ) * d ψ)]
  simpa [B, a, b, sub_eq_add_neg, abs_neg] using hmain

end GTM106.NumberTheoryBenchmark.Ch5
