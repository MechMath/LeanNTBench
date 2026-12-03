/- @problem
id:          NT-0289
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/299
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex1




namespace Sec7

namespace IV_7_ex1

variable {X : Type*} [AddCommGroup X]

/-- The subquotient `ker f / im g` (more precisely `ker f / (im g ∩ ker f)`;
under the standing hypothesis `f ∘ g = 0` one has `im g ⊆ ker f`, so this is the
group whose order is the index `(ker f : im g)` of the book). -/
abbrev qModule (f g : X →+ X) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- The quotient `q_{f,g}(X) = (ker f : im g) / (ker g : im f)`, as a rational
number (`Nat.card` of the two subquotients; junk value if either is infinite). -/
noncomputable def q (f g : X →+ X) : ℚ :=
  (Nat.card (qModule f g) : ℚ) / (Nat.card (qModule g f) : ℚ)

/-- `q_{f,g}(X)` is **defined**: both indices `(ker f : im g)` and
`(ker g : im f)` are finite. -/
def QDefined (f g : X →+ X) : Prop :=
  Finite (qModule f g) ∧ Finite (qModule g f)

/-- **IV.§7, Exercise 1** (p. 314). "Let `f, g` be endomorphisms of an abelian
group `A` such that `f ∘ g = g ∘ f = 0`. Make sense of the following statement.
The quotient `q_{f,g}(A) = (ker f : im g)/(ker g : im f)` is multiplicative."

We make sense of the statement exactly as the book does for the Herbrand quotient
in (7.3): for every short exact sequence `0 → A → B → C → 0` of abelian groups
equipped with endomorphisms `f, g` (with `f∘g = g∘f = 0`) compatible with the
maps of the sequence, one has

  `q_{f,g}(B) = q_{f,g}(A) · q_{f,g}(C)`

*in the sense that, whenever two of the three quotients are defined, so is the
third, and the identity holds*. -/
theorem statement
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    -- the short exact sequence 0 → A → B → C → 0
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    -- the endomorphisms f, g on each term, with f∘g = g∘f = 0
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    -- compatibility of f and g with the maps of the sequence
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π) :
    -- whenever two of the three quotients are defined, so is the third,
    -- and q_{f,g}(B) = q_{f,g}(A) · q_{f,g}(C)
    (QDefined fA gA → QDefined fC gC →
      QDefined fB gB ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fA gA → QDefined fB gB →
      QDefined fC gC ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fB gB → QDefined fC gC →
      QDefined fA gA ∧ q fB gB = q fA gA * q fC gC) := by
  sorry

end IV_7_ex1

end Sec7

end Neukirch_ANT_IV_7_Ex1
