import Common.ClassField.TransferLaws

/-! The object part of the fundamental-group abelianization modulation.
For a finite continuous G-set, take the finite product of the topological
abelianizations of stabilizers of chosen orbit representatives. This is an
actual group construction; no modulation or structure equations are inputs. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev orbitIndex (X : BSet G) := MulAction.orbitRel.Quotient G X.carrier

noncomputable def orbitRepresentative (X : BSet G) (o : orbitIndex G X) : X.carrier :=
  Quotient.out o

/-- The orbit map induced by an equivariant map of finite G-sets. -/
def orbitIndexMap {X Y : BSet G} (f : X ⟶ Y) : orbitIndex G X → orbitIndex G Y :=
  Quotient.map f.1 (by
    intro a b hab
    obtain ⟨g, hg⟩ := hab
    exact ⟨g, (f.2 g b).symm.trans (congrArg f.1 hg)⟩)

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_mk {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    orbitIndexMap G f (Quotient.mk _ x) = Quotient.mk _ (f.1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_id (X : BSet G) :
    orbitIndexMap G (𝟙 X) = id := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitIndexMap_comp {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    orbitIndexMap G (f ≫ g) = orbitIndexMap G g ∘ orbitIndexMap G f := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitRepresentative_map_related {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    MulAction.orbitRel G Y.carrier
      (f.1 (orbitRepresentative G X o))
      (orbitRepresentative G Y (orbitIndexMap G f o)) := by
  apply Quotient.exact
  change Quotient.mk _ (f.1 (Quotient.out o)) =
    Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
  rw [Quotient.out_eq]
  change orbitIndexMap G f (Quotient.mk _ (Quotient.out o)) = _
  rw [Quotient.out_eq]

/-- Finite products and sums coincide here, since the underlying G-set is finite. -/
abbrev orbitAbelianization (X : BSet G) :=
  ∀ o : orbitIndex G X,
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o)))

noncomputable def orbitAbelianizationObj (X : BSet G) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (orbitAbelianization G X)

omit [IsTopologicalGroup G] in
theorem orbitIndex_subsingleton (X : BSet G) (hX : IsConn G X) :
    Subsingleton (orbitIndex G X) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply Quotient.sound
      obtain ⟨g, hg⟩ := hX.2 b a
      exact ⟨g, hg⟩

/-- On a connected object, evaluation identifies the product with its sole
stabilizer abelianization. Identifying this representative with any chosen
point is a separate conjugation construction. -/
noncomputable def connectedOrbitEvaluation (X : BSet G) (hX : IsConn G X)
    (o : orbitIndex G X) :
    orbitAbelianization G X ≃+
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G X o))) := by
  letI := orbitIndex_subsingleton G X hX
  letI : Unique (orbitIndex G X) := ⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩
  exact AddEquiv.piUnique (fun o =>
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o))))

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
