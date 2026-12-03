import Common.ClassField.OrbitAbelianization

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

theorem orbitIndexMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) : Function.Injective (orbitIndexMap G f) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply Quotient.sound
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact ⟨g, hf ((f.2 g b).trans hg)⟩

theorem orbitIndexMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Function.Surjective (orbitIndexMap G f) := by
  intro o
  induction o using Quotient.inductionOn with | h y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- Disjoint invariant subobjects induce disjoint sets of orbits. -/
theorem orbitIndexMap_disjoint {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (a : orbitIndex G X) (b : orbitIndex G Y) :
    orbitIndexMap G i a ≠ orbitIndexMap G j b := by
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact h.2.2.2 a (g • b) ((j.2 g b).trans hg).symm

/-- Every orbit of a disjoint union comes from one of its two summands. -/
theorem orbitIndexMap_cover {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (o : orbitIndex G Z) :
    (∃ a, orbitIndexMap G i a = o) ∨ (∃ b, orbitIndexMap G j b = o) := by
  induction o using Quotient.inductionOn with | h z =>
    obtain (⟨x, rfl⟩ | ⟨y, rfl⟩) := h.2.2.1 z
    · exact Or.inl ⟨Quotient.mk _ x, rfl⟩
    · exact Or.inr ⟨Quotient.mk _ y, rfl⟩

/-- An equivariant injection preserves the stabilizer exactly. -/
theorem stabilizer_eq_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) = MulAction.stabilizer G x := by
  ext g
  change g • f.1 x = f.1 x ↔ g • x = x
  rw [← f.2]
  exact hf.eq_iff

/-- The orbit set of a disjoint union is the disjoint union of orbit sets. -/
noncomputable def orbitIndexDisjointUnionEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    orbitIndex G X ⊕ orbitIndex G Y ≃ orbitIndex G Z :=
  Equiv.ofBijective (Sum.elim (orbitIndexMap G i) (orbitIndexMap G j)) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (orbitIndexMap_injective G i h.1 hab)
        | inr b => exact False.elim (orbitIndexMap_disjoint G i j h a b hab)
      | inr a =>
        cases b with
        | inl b => exact False.elim (orbitIndexMap_disjoint G i j h b a hab.symm)
        | inr b => exact congrArg Sum.inr (orbitIndexMap_injective G j h.2.1 hab)
    · intro z
      obtain (⟨a, ha⟩ | ⟨b, hb⟩) := orbitIndexMap_cover G i j h z
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
