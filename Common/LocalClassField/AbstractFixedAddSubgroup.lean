/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Kummer/Abstract/KummerDelta.lean.
-/
import Common.LocalClassField.AbstractExtensionSubgroup
import Common.LocalClassField.IntegralRepUniverse
import Mathlib.RepresentationTheory.Rep.Basic

namespace KummerTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

/-- Elements of the actual representation fixed by a closed subgroup. -/
def ambientFixedAddSubgroup (A : Rep ℤ G) (H : ClosedSubgroup G) :
    AddSubgroup A.V := by
  exact
    { carrier := {a | ∀ h : H.toSubgroup, A.ρ h.1 a = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb h
        rw [map_add, ha h, hb h]
      neg_mem' := by
        intro a ha h
        rw [map_neg, ha h] }

@[simp]
theorem mem_ambientFixedAddSubgroup_iff
    (A : Rep ℤ G) (H : ClosedSubgroup G) (a : A.V) :
    a ∈ ambientFixedAddSubgroup A H ↔
      ∀ h : H.toSubgroup, A.ρ h.1 a = a :=
  Iff.rfl

end KummerTheory
