/- @problem
id:          NT-0172
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P31
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P31.lean
status:      in-review
targets:     statement_i, statement_ii, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/182
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Cox_P31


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

/-- The principal form of discriminant `D ≡ 0, 1 (mod 4)`:
`x² - (D/4)·y²` when `D ≡ 0 (mod 4)`, and `x² + xy + ((1-D)/4)·y²` when
`D ≡ 1 (mod 4)`; in both cases its discriminant is `D`. -/
def principalForm (D : ℤ) : BQF :=
  if D % 4 = 0 then ⟨1, 0, -(D / 4)⟩ else ⟨1, 1, (1 - D) / 4⟩

end Cox_BQF

/- ═══════════════ [P31] Lemma 2.24 — genus theory: values of forms in (ℤ/Dℤ)*, ker χ, cosets of H ═══════════════ -/

namespace Cox_P31

open Cox_BQF

/-- The values in `(ℤ/Dℤ)*` represented by the form `f`: the units of `ℤ/Dℤ`
which are the residue class of some integer `m` represented by `f` with
`gcd(m, D) = 1`. (We realize `ℤ/Dℤ` as `ZMod D.natAbs`, which for `D ≠ 0` is the
same ring.) -/
def repValues (D : ℤ) (f : BQF) : Set (ZMod D.natAbs)ˣ :=
  {u | ∃ m : ℤ, f.Represents m ∧ IsCoprime m D ∧
        ((m : ZMod D.natAbs) = (u : ZMod D.natAbs))}

/- FIDELITY (Cox, Lemma 2.24):
* `χ : (ℤ/Dℤ)* → {±1}`, `χ([m]) = (D/m)` (Jacobi symbol), is taken as a
  hypothesized monoid homomorphism into `ℤˣ ≃ {±1}`, pinned down uniquely by the
  requirement `hχ` that on the class of any positive odd `m` coprime to `D` its
  value is the Jacobi symbol `(D/m) = jacobiSym D m`. (That such a well-defined
  homomorphism exists is Cox's preceding discussion (Lemma 1.14), not part of
  Lemma 2.24 itself; every unit class mod `D` contains a positive odd
  representative, so `hχ` determines `χ` completely.)
* Per Cox's standing convention in §2, the "form of discriminant D" in part (b)
  is a primitive positive definite form (without primitivity the set of
  represented values in `(ℤ/Dℤ)*` can be empty and the coset claim fails). -/

/-- The defining property of `χ : (ℤ/Dℤ)* → {±1}`, `χ([m]) = (D/m)`: on the class
of any positive odd `m` coprime to `D` its value is the Jacobi symbol
`(D/m) = jacobiSym D m`. Every unit class mod `D` has such a representative, so
this pins `χ` down uniquely. -/
def IsJacobiChar (D : ℤ) (χ : (ZMod D.natAbs)ˣ →* ℤˣ) : Prop :=
  ∀ m : ℕ, Odd m → IsCoprime (m : ℤ) D →
    ∀ u : (ZMod D.natAbs)ˣ, (u : ZMod D.natAbs) = (m : ZMod D.natAbs) →
      (χ u : ℤ) = jacobiSym D m

/-- Cox, [P31] (Lemma 2.24 (a)). The values in `(ℤ/Dℤ)*` represented by the
principal form of discriminant `D` form a subgroup `H ⊆ ker χ`. -/
theorem statement_i (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ) :
    ∃ H : Subgroup (ZMod D.natAbs)ˣ,
      (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D) ∧ H ≤ χ.ker := by
  sorry

/-- Cox, [P31] (Lemma 2.24 (b)). The values in `(ℤ/Dℤ)*` represented by a form
`f(x, y)` of discriminant `D` form a coset of `H` in `ker χ`, where `H` is the
subgroup of values of the principal form from part (a). -/
theorem statement_ii (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ)
    (H : Subgroup (ZMod D.natAbs)ˣ)
    (hH : (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D))
    (f : BQF) (hfprim : f.IsPrimitive) (hfpos : f.IsPosDef) (hfD : f.disc = D) :
    ∃ u₀ ∈ χ.ker, repValues D f = (fun h => u₀ * h) '' (H : Set (ZMod D.natAbs)ˣ) := by
  sorry

/-- Cox, [P31] (Lemma 2.24), both parts. -/
theorem statement (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ) :
    ∃ H : Subgroup (ZMod D.natAbs)ˣ,
      (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D) ∧ H ≤ χ.ker ∧
      ∀ f : BQF, f.IsPrimitive → f.IsPosDef → f.disc = D →
        ∃ u₀ ∈ χ.ker,
          repValues D f = (fun h => u₀ * h) '' (H : Set (ZMod D.natAbs)ˣ) := by
  sorry

end Cox_P31

end Cox_P31
