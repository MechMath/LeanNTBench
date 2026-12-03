/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RepresentationTheory.Rep.Basic
import Common.LocalClassField.AbstractDegreeFields

/-! The actual absolute Galois group and its multiplicative coefficient
representation, in the chosen separable closure. Adapted from
`IntrinsicAbsoluteData.lean` and `AbsoluteUnitsFixedField.lean` in the
n-yamaguchi ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section

variable (K : Type) [Field K]

/-- The absolute Galois group of the chosen separable closure. -/
abbrev concreteAbsoluteGalois := SeparableClosure K ≃ₐ[K] SeparableClosure K

/-- The actual action on units of the separable closure, written additively. -/
abbrev concreteAbsoluteUnits : Rep ℤ (concreteAbsoluteGalois K) :=
  Rep.ofAlgebraAutOnUnits K (SeparableClosure K)

/-- The closed subgroup fixing an actual intermediate field. -/
def concreteClosedFixingSubgroup
    (L : IntermediateField K (SeparableClosure K)) :
    ClosedSubgroup (concreteAbsoluteGalois K) :=
  ⟨L.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed L⟩

/-- The abstract base is the full absolute Galois group, realized as the
fixing subgroup of the bottom intermediate field. -/
def concreteAbsoluteBase : ClosedSubgroup (concreteAbsoluteGalois K) :=
  concreteClosedFixingSubgroup K ⊥

theorem concreteAbsoluteBase_eq_base :
    concreteAbsoluteBase K = baseField (concreteAbsoluteGalois K) := by
  apply ClosedSubgroup.ext
  simp [concreteAbsoluteBase, concreteClosedFixingSubgroup,
    IntermediateField.fixingSubgroup_bot, baseField]

end

end ClassFormation
