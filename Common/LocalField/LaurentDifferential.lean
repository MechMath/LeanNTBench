import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
Coordinate definitions for continuous differentials over κ((T)), with the
uniformizer T fixed. A differential is represented by its coefficient of dT.
These are the right-hand-side objects of Neukirch V.3, Exercise 7 (NT-0345).
No reciprocity symbol or residue formula theorem is assumed or defined here.
-/

namespace LeanNTBench.LocalField

noncomputable section

variable (κ : Type*) [Field κ]

/-- Continuous differentials in the chosen Laurent coordinate, represented as f dT.
This is not the unrestricted module of algebraic Kähler differentials. -/
abbrev LaurentDifferential := LaurentSeries κ

/-- Formal differentiation in the chosen uniformizer. -/
def differential (a : LaurentSeries κ) : LaurentDifferential κ :=
  LaurentSeries.derivative κ a

/-- The logarithmic differential da/a of a nonzero Laurent series. -/
def logarithmicDifferential (a : (LaurentSeries κ)ˣ) : LaurentDifferential κ :=
  differential κ (a : LaurentSeries κ) / (a : LaurentSeries κ)

/-- Residue of f dT is the coefficient of T⁻¹ in f. -/
def residue (ω : LaurentDifferential κ) : κ := ω.coeff (-1)

/-- The residue-field trace of x da/a. This defines only the explicit expression
to be compared with the independently constructed Artin–Schreier symbol. -/
def traceResidue (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) κ]
    [FiniteDimensional (ZMod p) κ] (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) : ZMod p :=
  Algebra.trace (ZMod p) κ (residue κ (x * logarithmicDifferential κ a))

end

end LeanNTBench.LocalField
