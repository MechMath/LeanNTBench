import Mathlib

/-!
# Objects for p-primary Pontryagin duality

The coefficient group is the actual quotient Q_p/Z_p, with its quotient topology.
The dual has the compact-open topology supplied by `ContinuousAddMonoidHom`.
The pro-p predicate describes compact Hausdorff totally disconnected additive
 groups whose quotients by open subgroups are finite p-groups.
No duality theorem is assumed or proved here.
-/
namespace LeanNTBench.Iwasawa

/-- The additive coefficient group Q_p/Z_p with the quotient topology. -/
abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ PadicInt.Coe.ringHom.range.toAddSubgroup

/-- The quotient topology on Q_p/Z_p is discrete because Z_p is open in Q_p. -/
instance (p : ℕ) [Fact p.Prime] : DiscreteTopology (QpZp p) := by
  apply QuotientAddGroup.discreteTopology
  change IsOpen (Set.range ((↑) : ℤ_[p] → ℚ_[p]))
  exact PadicInt.isOpenEmbedding_coe.isOpen_range

/-- The compact-open group of continuous additive maps into Q_p/Z_p. -/
abbrev PPrimaryDual (p : ℕ) [Fact p.Prime] (A : Type*)
    [AddCommGroup A] [TopologicalSpace A] :=
  ContinuousAddMonoidHom A (QpZp p)

/-- A pro-p abelian group, described by its finite open-subgroup quotients. -/
structure IsProPAddGroup (p : ℕ) (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] : Prop where
  topologicalGroup : IsTopologicalAddGroup A
  compact : CompactSpace A
  hausdorff : T2Space A
  totallyDisconnected : TotallyDisconnectedSpace A
  finite_quotients : ∀ U : OpenAddSubgroup A,
    Finite (A ⧸ U.toAddSubgroup) ∧
      IsPGroup p (Multiplicative (A ⧸ U.toAddSubgroup))

end LeanNTBench.Iwasawa
