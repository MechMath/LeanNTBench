/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/TateComparison.lean for Mathlib v4.29.1.
-/
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-! Boundary-degree Tate groups of finite cyclic representations. -/

noncomputable section

namespace LeanNTBench.LocalClassField

universe u

/-- `Ĥ⁰(G,A)` as `Aᴳ/N(A)` for a chosen cyclic generator. -/
abbrev tateHZero {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) :=
  (Rep.FiniteCyclicGroup.normHomCompSub A g).homology

/-- `Ĥ⁻¹(G,A)` as `ker(N)/(g-1)A` for a chosen cyclic generator. -/
abbrev tateHMinusOne {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) :=
  (Rep.FiniteCyclicGroup.subCompNormHom A g).homology

end LeanNTBench.LocalClassField
