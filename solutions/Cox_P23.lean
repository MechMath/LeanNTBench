/- @problem
id:          NT-0161
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P23
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P23.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/171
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

end Cox_BQF
namespace Cox_P23
open Cox_BQF
/-- Cox, [P23] (Lemma 2.3). A form `f(x, y)` properly represents an integer `m` if
and only if `f(x, y)` is properly equivalent to the form `mx² + Bxy + Cy²` for some
`B, C ∈ ℤ`. -/
theorem statement (f : BQF) (m : ℤ) :
    f.ProperlyRepresents m ↔ ∃ B C : ℤ, ProperlyEquiv f ⟨m, B, C⟩ := by
  constructor
  · rintro ⟨x, y, hxy, hval⟩
    rcases hxy with ⟨u, v, huv⟩
    let M : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![x, -v; y, u], by
        rw [Matrix.det_fin_two]
        norm_num
        nlinarith [huv]⟩
    refine ⟨(f.transform M).b, (f.transform M).c, ?_⟩
    refine ⟨M, ?_⟩
    cases hT : f.transform M with
    | mk a' b' c' =>
      have ha : a' = m := by
        have hta := congrArg BQF.a hT
        simp only [BQF.transform] at hta
        exact hta.symm.trans hval
      simp [ha]
  · rintro ⟨B, C, M, hM⟩
    have hval : f.eval (M.1 0 0) (M.1 1 0) = m := by
      simpa [BQF.transform] using (congrArg BQF.a hM).symm
    have hcop : IsCoprime (M.1 0 0) (M.1 1 0) := by
      refine ⟨M.1 1 1, -(M.1 0 1), ?_⟩
      have hd := M.2
      rw [Matrix.det_fin_two] at hd
      nlinarith [hd]
    exact ⟨M.1 0 0, M.1 1 0, hcop, hval⟩

end Cox_P23
