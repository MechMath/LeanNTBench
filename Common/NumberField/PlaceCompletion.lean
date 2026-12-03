import Mathlib

/-! Finite and infinite places of a number field with their actual Mathlib
completions and canonical scalar embeddings. -/

namespace LeanNTBench.NumberField

open _root_.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- All places, represented by nonzero finite primes and infinite places. -/
abbrev Place := IsDedekindDomain.HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

namespace Place

/-- The actual completion at a finite or infinite place. -/
abbrev Completion (v : Place K) : Type _ :=
  match v with
  | .inl w => w.adicCompletion K
  | .inr w => w.Completion

noncomputable instance (v : Place K) : Field (Completion K v) :=
  match v with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

noncomputable instance (v : Place K) : Algebra K (Completion K v) :=
  match v with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

end Place
end LeanNTBench.NumberField
