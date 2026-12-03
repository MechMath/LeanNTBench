import Common.Iwasawa.DiscreteDual

set_option autoImplicit false

/-!
# Continuous first cohomology with discrete coefficients

The underlying objects are continuous inhomogeneous one-cocycles and
one-coboundaries. The action is supplied as actual additive maps; these
definitions remain meaningful without packaging or assuming continuity of
the action. For continuous actions the intersection with cocycles is the
usual coboundary group. No cohomology computation is assumed or proved.
-/
namespace LeanNTBench.Iwasawa

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]

/-- Continuous one-cocycles, where the coefficient group has discrete topology. -/
def continuousOneCocycles (ρ : G → A →+ A) : AddSubgroup (G → A) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  exact
    { carrier := {f | Continuous f ∧ ∀ g h, f (g * h) = f g + ρ g (f h)}
      zero_mem' := ⟨continuous_const, by intro g h; simp⟩
      add_mem' := by
        intro f g hf hg
        refine ⟨hf.1.add hg.1, ?_⟩
        intro x y
        simp only [Pi.add_apply, hf.2, hg.2, map_add]
        abel
      neg_mem' := by
        intro f hf
        refine ⟨hf.1.neg, ?_⟩
        intro x y
        simp only [Pi.neg_apply, hf.2, map_neg]
        abel }

/-- The inhomogeneous one-coboundary of an element. -/
def oneCoboundary (ρ : G → A →+ A) : A →+ (G → A) where
  toFun a g := ρ g a - a
  map_zero' := by ext g; simp
  map_add' := by intro a b; ext g; simp only [map_add, Pi.add_apply]; abel

/-- Continuous H1, with actual cocycles modulo coboundaries. -/
abbrev ContinuousH1 (ρ : G → A →+ A) :=
  continuousOneCocycles ρ ⧸
    (oneCoboundary ρ).range.addSubgroupOf (continuousOneCocycles ρ)

/-- The subgroup of elements fixed by the whole group. -/
def fixedSubgroup (ρ : G → A →+ A) : AddSubgroup A where
  carrier := {a | ∀ g, ρ g a = a}
  zero_mem' := by intro g; exact map_zero _
  add_mem' := by intro a b ha hb g; rw [map_add, ha, hb]
  neg_mem' := by intro a ha g; rw [map_neg, ha]

/-- Actual continuous first cohomology of a Z_p-action on a discrete group. -/
abbrev ZpAction.H1 {p : ℕ} [Fact p.Prime] (ρ : ZpAction p A) :=
  ContinuousH1 (fun g => (ρ.toHom g).toAddMonoidHom)

end LeanNTBench.Iwasawa
