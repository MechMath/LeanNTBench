import Mathlib

/-! Statement objects for maximal abelian extensions inside a chosen ambient
field. The carrier is the compositum of actual finite abelian extensions;
no class field theory or Galois-group computation is assumed. -/

namespace LeanNTBench.FieldTheory

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The maximal abelian algebraic extension of K contained in Ω, defined as
the compositum of its finite abelian Galois intermediate extensions. -/
noncomputable def maximalAbelianExtension : IntermediateField K Ω :=
  sSup {E : IntermediateField K Ω | FiniteDimensional K E ∧ IsAbelianGalois K E}

end LeanNTBench.FieldTheory
