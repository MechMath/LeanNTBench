import Common.ClassField.OrbitDecomposition

/-! Connected orbit subobjects of finite continuous G-sets, used to reduce
the concrete modulation's structural identities to pointed connected pieces. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

noncomputable def orbitSubobject (X : BSet G) (o : orbitIndex G X) : BSet G where
  carrier := MulAction.orbit G o.out
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

def orbitSubobjectInclusion (X : BSet G) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

theorem orbitSubobject_connected (X : BSet G) (o : orbitIndex G X) :
    IsConn G (orbitSubobject G X o) := by
  constructor
  · exact ⟨⟨o.out, MulAction.mem_orbit_self _⟩⟩
  · intro a b
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    change s • o.out = a.1 at hs
    change t • o.out = b.1 at ht
    refine ⟨t * s⁻¹, Subtype.ext ?_⟩
    change (t * s⁻¹) • a.1 = b.1
    rw [mul_smul, ← hs, inv_smul_smul, ht]

@[simp] theorem orbitSubobjectInclusion_injective (X : BSet G) (o : orbitIndex G X) :
    Function.Injective (orbitSubobjectInclusion G X o).1 := Subtype.val_injective

theorem orbitSubobjectInclusion_orbit (X : BSet G) (o : orbitIndex G X)
    (x : (orbitSubobject G X o).carrier) :
    (Quotient.mk _ ((orbitSubobjectInclusion G X o).1 x) : orbitIndex G X) = o := by
  calc
    Quotient.mk _ x.1 = Quotient.mk _ o.out := Quotient.sound x.2
    _ = o := Quotient.out_eq o

/-- Inclusion of an orbit sends its unique orbit index to the original one. -/
theorem orbitSubobjectInclusion_index (X : BSet G) (o : orbitIndex G X)
    (p : orbitIndex G (orbitSubobject G X o)) :
    orbitIndexMap G (orbitSubobjectInclusion G X o) p = o := by
  induction p using Quotient.inductionOn with | h x =>
    exact orbitSubobjectInclusion_orbit G X o x

/-- Every equivariant map restricts to the corresponding connected orbits. -/
def orbitSubobjectMap {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ orbitSubobject G Y (orbitIndexMap G f o) :=
  ⟨fun x => ⟨f.1 x.1, by
      change MulAction.orbitRel G Y.carrier (f.1 x.1)
        (Quotient.out (orbitIndexMap G f o))
      apply Quotient.exact
      change (Quotient.mk _ (f.1 x.1) : orbitIndex G Y) =
        Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
      rw [Quotient.out_eq]
      change orbitIndexMap G f (Quotient.mk _ x.1) = orbitIndexMap G f o
      exact congrArg (orbitIndexMap G f) (orbitSubobjectInclusion_orbit G X o x)⟩,
    fun s x => Subtype.ext (f.2 s x.1)⟩

theorem orbitSubobjectMap_square {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobjectMap G f o ≫ orbitSubobjectInclusion G Y (orbitIndexMap G f o) =
      orbitSubobjectInclusion G X o ≫ f := rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
