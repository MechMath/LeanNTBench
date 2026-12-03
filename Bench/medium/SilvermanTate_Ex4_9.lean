/- @problem
id:          NT-0400
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ex4_9.lean
status:      in-review
targets:     statement_a, statement_b_four, statement_b_square, statement_b_otherwise
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/400
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.9 (p. 160) — torsion of y² = x³ + bx, b fourth-power-free ═══════════════ -/

namespace SilvermanTate_Ex4_9

/-- `b` is *fourth power free*: `p⁴ ∤ b` for all primes `p`. -/
def FourthPowerFree (b : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ b)

/-- The elliptic curve `C : y² = x³ + bx` over `ℚ`. -/
def W (b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, (b : ℚ), 0⟩

/-- `Φ ⊆ C(ℚ)`: the subgroup of all points of finite order. -/
noncomputable def Φ (b : ℤ) : AddSubgroup (W b).toAffine.Point :=
  AddCommGroup.torsion (W b).toAffine.Point

/-- Exercise 4.9(a): `#Φ` divides `4`.

FIDELITY: `Nat.card (Φ b) ∣ 4` forces `Nat.card (Φ b) ∈ {1, 2, 4}`; in
particular (`Nat.card` of an infinite type being `0`, and `0 ∤ 4`) it asserts
the finiteness of `Φ` together with the divisibility, exactly as the book's
`#Φ ∣ 4` does. -/
theorem statement_a (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b) :
    Nat.card (Φ b) ∣ 4 := by
  sorry

/-- Exercise 4.9(b), first row of the table: `Φ ≅ ℤ/4ℤ` if `b = 4`. -/
theorem statement_b_four (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h : b = 4) :
    Nonempty (Φ b ≃+ ZMod 4) := by
  sorry

/-- Exercise 4.9(b), second row of the table: `Φ ≅ ℤ/2ℤ ⊕ ℤ/2ℤ` if `−b` is a
perfect square.

FIDELITY: the table is read top-down, so this row carries the guard `b ≠ 4`;
the guard is in fact vacuous (`−4` is not a square), but we transcribe the
table's precedence faithfully. -/
theorem statement_b_square (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h4 : b ≠ 4) (h : ∃ k : ℤ, -b = k ^ 2) :
    Nonempty (Φ b ≃+ (ZMod 2 × ZMod 2)) := by
  sorry

/-- Exercise 4.9(b), last row of the table: `Φ ≅ ℤ/2ℤ` otherwise (i.e. when
`b ≠ 4` and `−b` is not a perfect square). -/
theorem statement_b_otherwise (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h4 : b ≠ 4) (h : ¬ ∃ k : ℤ, -b = k ^ 2) :
    Nonempty (Φ b ≃+ ZMod 2) := by
  sorry

end SilvermanTate_Ex4_9
