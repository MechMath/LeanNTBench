import Mathlib

namespace AM_3_ex15

theorem statement_a {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → (Fin n → A))
    (hgen : Submodule.span A (Set.range x) = ⊤) :
    ∃ b : Module.Basis (Fin n) A (Fin n → A), ⇑b = x := by
  by_cases hA : Nontrivial A
  · letI : Nontrivial A := hA
    have hcard : Fintype.card (Fin n) = Module.finrank A (Fin n → A) := by
      rw [Module.finrank_pi]
    refine ⟨basisOfTopLeSpanOfCardEqFinrank x (le_of_eq hgen.symm) hcard, ?_⟩
    simp
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    refine ⟨Pi.basisFun A (Fin n), ?_⟩
    funext i
    exact Subsingleton.elim _ _

theorem statement_b {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    (s : Set (Fin n → A)) (hgen : Submodule.span A s = ⊤) :
    (n : ℕ∞) ≤ s.encard := by
  by_contra h
  have hslt : s.encard < (n : ℕ∞) := lt_of_not_ge h
  have hsfin : s.Finite := Set.finite_of_encard_le_coe hslt.le
  letI : Fintype s := hsfin.fintype
  have hspan : Submodule.span A (Set.range (fun y : s => (y : Fin n → A))) = ⊤ := by
    simpa using hgen
  have hcard : n ≤ Fintype.card s := by
    have hdim := finrank_le_of_span_eq_top (R := A) hspan
    simpa [Module.finrank_pi] using hdim
  have hsencard : s.encard = (Fintype.card s : ℕ∞) := by
    rw [hsfin.encard_eq_coe_toFinset_card]
    simp
  have hc : (n : ℕ∞) ≤ s.encard := by
    rw [hsencard]
    exact_mod_cast hcard
  exact (not_lt_of_ge hc) hslt

end AM_3_ex15
