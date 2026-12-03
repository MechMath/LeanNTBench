/- @problem
id:          NT-0290
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/300
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex2




namespace Sec7

namespace IV_7_ex2

variable {X : Type*} [AddCommGroup X]

/-- The subquotient `ker f / (im g ∩ ker f)` of exercise 1 (duplicated locally). -/
abbrev qModule (f g : X →+ X) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- `q_{f,g}(X) = (ker f : im g)/(ker g : im f)` of exercise 1 (duplicated locally). -/
noncomputable def q (f g : X →+ X) : ℚ :=
  (Nat.card (qModule f g) : ℚ) / (Nat.card (qModule g f) : ℚ)

/-- `q_{f,g}(X)` is defined: both subquotients are finite (as in exercise 1). -/
def QDefined (f g : X →+ X) : Prop :=
  Finite (qModule f g) ∧ Finite (qModule g f)

/-- `q_{0,f}` is the quotient `q_{f,g}` of exercise 1 with first endomorphism `0`
and second endomorphism `f`: `q_{0,f}(X) = (ker 0 : im f)/(ker f : im 0)`, i.e.
`(X : fX) / #(ker f)`. (Note `0 ∘ f = f ∘ 0 = 0` holds automatically.) -/
noncomputable def q0 (f : X →+ X) : ℚ := q (0 : X →+ X) f

/-- `q_{0,f}(X)` is defined (both indices finite). -/
def Q0Defined (f : X →+ X) : Prop := QDefined (0 : X →+ X) f

/-- **IV.§7, Exercise 2** (p. 314). "Let `f, g` be two commuting endomorphisms
of an abelian group `A`. Show that `q_{0,gf}(A) = q_{0,g}(A) q_{0,f}(A)`,
provided all quotients are defined."

Here `gf` is the composite `g ∘ f` (which equals `f ∘ g` by commutativity). -/
theorem statement {A : Type*} [AddCommGroup A]
    (f g : A →+ A) (hcomm : f.comp g = g.comp f)
    (hgf : Q0Defined (g.comp f)) (hg : Q0Defined g) (hf : Q0Defined f) :
    q0 (g.comp f) = q0 g * q0 f := by
  sorry

end IV_7_ex2

end Sec7

end Neukirch_ANT_IV_7_Ex2
