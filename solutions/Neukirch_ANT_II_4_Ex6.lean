import Mathlib

namespace II_4_ex6

open WittVector IsLocalRing

theorem statement (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] :
    IsDiscreteValuationRing (WittVector p k) ∧
      IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) ∧
      Nonempty (ResidueField (WittVector p k) ≃+* k) := by
  have hp_irr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  have hmax : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    hp_irr.maximalIdeal_eq
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hmax]
    exact inferInstance
  · refine ⟨(Ideal.quotEquivOfEq hmax).trans WittVector.quotientPEquiv⟩

end II_4_ex6
