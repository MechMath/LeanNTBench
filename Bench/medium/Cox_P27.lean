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
  sorry

end Cox_P27

end Cox_P27
