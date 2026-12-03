/- @problem
id:          NT-0315
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex16
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex16.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/325
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.FrobeniusCharacter

namespace Neukirch_ANT_IV_6_Ex16
namespace Sec6B.IV_6_ex16
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Neukirch IV.6 Exercise 16, printed p. 309.
An unramified connected cover is Galois. Its deck group is identified
with Z/fZ by the character actually induced by the normalized degree d,
and Frobenius is the inverse image of 1 under this character.
The quotient equation specifies d, rather than merely requiring that
some lift have a generating degree. -/
theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hunram : Unramified G d hd f x) :
    IsGaloisMap G f ∧
    ∃ (e : ↥(deck G f) ≃* Multiplicative (ZMod (inertiaDeg G d f x)))
      (φ : ↥(deck G f)),
      IsInducedDegreeCharacter G d f x e.toMonoidHom ∧
      e φ = Multiplicative.ofAdd (1 : ZMod (inertiaDeg G d f x)) := by
  sorry

end Sec6B.IV_6_ex16
end Neukirch_ANT_IV_6_Ex16
