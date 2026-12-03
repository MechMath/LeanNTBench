import Mathlib

universe u

namespace AM_8_ex2

/-- **A&M, Chapter 8, Exercise 2.** "Let `A` be a Noetherian ring. Prove that the
following are equivalent: (i) `A` is Artinian; (ii) `Spec(A)` is discrete and
finite; (iii) `Spec(A)` is discrete."

`Spec(A)` is `PrimeSpectrum A` with its Zariski topology. -/
theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] :
    [IsArtinianRing A,
     DiscreteTopology (PrimeSpectrum A) ∧ Finite (PrimeSpectrum A),
     DiscreteTopology (PrimeSpectrum A)].TFAE := by
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h
      letI : IsArtinianRing A := h
      exact ⟨inferInstance, inferInstance⟩
    · rintro ⟨h, _⟩
      exact (isArtinianRing_iff_krullDimLE_zero (R := A)).2
        ((PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero (R := A)).mp h).2
  tfae_have 2 ↔ 3 := by
    constructor
    · exact And.left
    · intro h
      exact ⟨h, finite_of_compact_of_discrete⟩
  tfae_finish

end AM_8_ex2
