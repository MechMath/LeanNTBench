/- @problem
id:          NT-0162
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P24.L2.5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P24_L2_5.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/172
upstream:
reviewed_by:
defects:
-/
import Mathlib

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

end Cox_BQF
namespace Cox_P24_L2_5
open Cox_BQF
/-- Cox, [P24] (Lemma 2.5). Let `D ≡ 0, 1 (mod 4)` be an integer and `m` an odd
integer relatively prime to `D`. Then `m` is properly represented by a primitive
form of discriminant `D` if and only if `D` is a quadratic residue modulo `m`
(i.e. `x² ≡ D (mod m)` has an integer solution). -/
theorem statement (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (m : ℤ) (hm : Odd m) (hcop : IsCoprime m D) :
    (∃ f : BQF, f.IsPrimitive ∧ f.disc = D ∧ f.ProperlyRepresents m) ↔
      ∃ x : ℤ, m ∣ x ^ 2 - D := by
  constructor
  · rintro ⟨f, hprim, hdisc, hrep⟩
    rcases hrep with ⟨x, y, hxy, heval⟩
    rcases hxy with ⟨u, v, huv⟩
    let r : ℤ := -v
    let s : ℤ := u
    let B : ℤ := 2 * f.a * x * r + f.b * (x * s + y * r) + 2 * f.c * y * s
    let C : ℤ := f.eval r s
    have hdet : x * s - y * r = 1 := by
      dsimp [r, s]
      nlinarith [huv]
    have hpoly : B ^ 2 - 4 * f.eval x y * C = f.disc * (x * s - y * r) ^ 2 := by
      rw [BQF.disc]
      dsimp [B, C, BQF.eval]
      ring
    rw [hdet] at hpoly
    rw [heval, hdisc] at hpoly
    refine ⟨B, ?_⟩
    refine ⟨4 * C, ?_⟩
    nlinarith [hpoly]
  · rintro ⟨x, hx⟩
    let z : ℤ := if x % 2 = D % 2 then x else x + m
    have hzpar : z % 2 = D % 2 := by
      by_cases h : x % 2 = D % 2
      · simp [z, h]
      · have hm2 : m % 2 = 1 := Int.odd_iff.mp hm
        simp only [z, if_neg h]
        rw [Int.add_emod, hm2]
        omega
    have hzroot : m ∣ z ^ 2 - D := by
      by_cases h : x % 2 = D % 2
      · simpa [z, h] using hx
      · have hdiff : m ∣ (x + m) ^ 2 - x ^ 2 := by
          refine ⟨2 * x + m, ?_⟩
          ring
        have hsum := dvd_add hx hdiff
        convert hsum using 1 <;> simp [z, h] <;> ring
    have hdiv4 : (4 : ℤ) ∣ z ^ 2 - D := by
      rcases hD with hD | hD
      · have hz2 : z % 2 = 0 := by omega
        refine ⟨(z / 2) ^ 2 - D / 4, ?_⟩
        have hz : z = 2 * (z / 2) := by
          have := Int.ediv_add_emod z 2
          omega
        have hD' : D = 4 * (D / 4) := by
          have := Int.ediv_add_emod D 4
          omega
        have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
          calc
            z ^ 2 = (2 * (z / 2)) ^ 2 := congrArg (fun t : ℤ => t ^ 2) hz
            _ = 4 * (z / 2) ^ 2 := by ring
        nlinarith [hsq, hD']
      · have hz2 : z % 2 = 1 := by omega
        refine ⟨(z / 2) ^ 2 + z / 2 - D / 4, ?_⟩
        have hz : z = 2 * (z / 2) + 1 := by
          have := Int.ediv_add_emod z 2
          omega
        have hD' : D = 4 * (D / 4) + 1 := by
          have := Int.ediv_add_emod D 4
          omega
        have hsq : z ^ 2 = 4 * (z / 2) ^ 2 + 4 * (z / 2) + 1 := by
          calc
            z ^ 2 = (2 * (z / 2) + 1) ^ 2 := congrArg (fun t : ℤ => t ^ 2) hz
            _ = 4 * (z / 2) ^ 2 + 4 * (z / 2) + 1 := by ring
        nlinarith [hsq, hD']
    let q : ℤ := (z ^ 2 - D) / m
    have hmq : m * q = z ^ 2 - D := by
      dsimp [q]
      have := Int.ediv_mul_cancel hzroot
      nlinarith
    have hmod4 : m % 4 = 1 ∨ m % 4 = 3 := by
      have hm2 : m % 2 = 1 := Int.odd_iff.mp hm
      have hlo := Int.emod_nonneg m (by norm_num : (4 : ℤ) ≠ 0)
      have hhi := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 4)
      omega
    have hcop4 : IsCoprime (4 : ℤ) m := by
      rcases hmod4 with h | h
      · refine ⟨-(m / 4), 1, ?_⟩
        have hm' : m = 4 * (m / 4) + 1 := by
          have := Int.ediv_add_emod m 4
          omega
        linarith [hm']
      · refine ⟨m / 4 + 1, -1, ?_⟩
        have hm' : m = 4 * (m / 4) + 3 := by
          have := Int.ediv_add_emod m 4
          omega
        linarith [hm']
    have h4q : (4 : ℤ) ∣ q := by
      apply hcop4.dvd_of_dvd_mul_left
      rw [hmq]
      exact hdiv4
    rcases hcop with ⟨a, b, hab⟩
    rcases hzroot with ⟨k, hk⟩
    have hcopmz : IsCoprime m z := by
      refine ⟨a - b * k, b * z, ?_⟩
      have hD' : D = z ^ 2 - m * k := by nlinarith [hk]
      rw [hD'] at hab
      calc
        (a - b * k) * m + (b * z) * z = a * m + b * (z ^ 2 - m * k) := by ring
        _ = 1 := by nlinarith [hab]
    let c : ℤ := q / 4
    have h4c : 4 * c = q := by
      dsimp [c]
      have := Int.ediv_mul_cancel h4q
      nlinarith
    let f : BQF := ⟨m, z, c⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · have hg : m.gcd z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcopmz
      have hgn : Nat.gcd m.natAbs z.natAbs = 1 := by
        simpa [Int.gcd_eq_natAbs] using hg
      change Nat.gcd m.natAbs (Nat.gcd z.natAbs c.natAbs) = 1
      rw [← Nat.gcd_assoc, hgn]
      simp
    · change z ^ 2 - 4 * m * c = D
      have hmul : 4 * m * c = m * q := by
        rw [← h4c]
        ring
      rw [hmul]
      linarith [hmq]
    · refine ⟨1, 0, ?_, ?_⟩
      · exact ⟨1, 0, by norm_num⟩
      · change m * (1 : ℤ) ^ 2 + z * 1 * 0 + c * (0 : ℤ) ^ 2 = m
        ring

end Cox_P24_L2_5
