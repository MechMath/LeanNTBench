/- @problem
id:          NT-0399
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ex4_11.lean
status:      in-review
targets:     statement_a, statement_b_six, statement_b_three, statement_b_two, statement_b_trivial
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/399
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.11 (p. 161) — torsion of y² = x³ + c, c sixth-power-free ═══════════════ -/

namespace SilvermanTate_Ex4_11

/-- `c` is *sixth power free*: `p⁶ ∤ c` for all primes `p`. -/
def SixthPowerFree (c : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 6 ∣ c)

/-- The elliptic curve `C : y² = x³ + c` over `ℚ`. -/
def W (c : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (c : ℚ)⟩

/-- `Φ ⊆ C(ℚ)`: the subgroup of all points of finite order. -/
noncomputable def Φ (c : ℤ) : AddSubgroup (W c).toAffine.Point :=
  AddCommGroup.torsion (W c).toAffine.Point

/-- Exercise 4.11(a): `#Φ` divides `6`. (As in `SilvermanTate_Ex4_9.statement_a`,
`Nat.card (Φ c) ∣ 6` also asserts finiteness of `Φ`.) -/
theorem statement_a (c : ℤ) (hc : c ≠ 0) (hc6 : SixthPowerFree c) :
    Nat.card (Φ c) ∣ 6 := by
  sorry

/-- Exercise 4.11(b), first row of the table: `Φ ≅ ℤ/6ℤ` if `c = 1`. -/
theorem statement_b_six (c : ℤ) (hc : c ≠ 0) (hc6 : SixthPowerFree c)
    (h : c = 1) :
    Nonempty (Φ c ≃+ ZMod 6) := by
  sorry

/-- Exercise 4.11(b), second row of the table: `Φ ≅ ℤ/3ℤ` if `c ≠ 1` is a
square, or if `c = −432`.

FIDELITY: the book's table is read top-down (note `c = 1` is both a square and
a cube, so the case order matters); this row applies when `c ≠ 1` and (`c` is a
perfect square or `c = −432`). -/
theorem statement_b_three (c : ℤ) (hc : c ≠ 0) (hc6 : SixthPowerFree c)
    (h1 : c ≠ 1) (h : (∃ k : ℤ, c = k ^ 2) ∨ c = -432) :
    Nonempty (Φ c ≃+ ZMod 3) := by
  sorry

/-- Exercise 4.11(b), third row of the table: `Φ ≅ ℤ/2ℤ` if `c ≠ 1` is a cube.

FIDELITY: following the table's top-down precedence, this row carries the guard
that the previous row does not apply (`c` is not a square and `c ≠ −432`); for
sixth-power-free `c ≠ 1` the guard is automatic (an integer that is both a
square and a cube is a sixth power), but we transcribe the precedence
faithfully. -/
theorem statement_b_two (c : ℤ) (hc : c ≠ 0) (hc6 : SixthPowerFree c)
    (h1 : c ≠ 1) (h3 : ¬ ((∃ k : ℤ, c = k ^ 2) ∨ c = -432))
    (h : ∃ k : ℤ, c = k ^ 3) :
    Nonempty (Φ c ≃+ ZMod 2) := by
  sorry

/-- Exercise 4.11(b), last row of the table: `Φ = {O}` otherwise (i.e. when
`c ≠ 1`, `c` is neither a square nor `−432`, and `c` is not a cube). -/
theorem statement_b_trivial (c : ℤ) (hc : c ≠ 0) (hc6 : SixthPowerFree c)
    (h1 : c ≠ 1) (h3 : ¬ ((∃ k : ℤ, c = k ^ 2) ∨ c = -432))
    (h2 : ¬ ∃ k : ℤ, c = k ^ 3) :
    Φ c = ⊥ := by
  sorry

end SilvermanTate_Ex4_11
