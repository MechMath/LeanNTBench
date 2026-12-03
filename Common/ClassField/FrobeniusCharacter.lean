import Common.ClassField.DegreeModulation

/-! The character of an unramified finite G-set cover induced by d.
This specifies the actual character; existence and bijectivity remain targets. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B.IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A character on the deck group is induced by the normalized degree.
For σ in the base-point stabilizer, its degree modulo d(G_x) is the
base absolute residue degree times the character's residue class.
The natural representative of a ZMod class merely makes this formula
explicit; changing it by a multiple of f gives the same quotient class. -/
def IsInducedDegreeCharacter (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (χ : ↥(deck G f) →* Multiplicative (ZMod (inertiaDeg G d f x))) : Prop :=
  ∀ (ε : ↥(deck G f)) (σ : G), σ ∈ MulAction.stabilizer G (f.1 x) →
    ε.val x = σ • x →
    (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ dImg G d x) =
      QuotientAddGroup.mk (absoluteDegree G d (f.1 x) •
        ((Multiplicative.toAdd (χ ε)).val : ZHatModel))

end DegreeModulation
end LeanNTBench.ClassField
