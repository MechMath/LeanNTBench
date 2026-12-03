import Mathlib

namespace AlgNTex_3_1_5

/-- Show that the set of algebraic numbers is countable and the set of
    transcendental numbers is uncountable. -/
theorem algNTex_3_1_5 :
    Set.Countable {x : ℂ | IsAlgebraic ℚ x} ∧ ¬ Set.Countable {x : ℂ | Transcendental ℚ x} := by
  constructor
  · exact Algebraic.countable ℚ ℂ
  · intro ht
    have ha : Set.Countable {x : ℂ | IsAlgebraic ℚ x} := Algebraic.countable ℚ ℂ
    have hu : Set.Countable (({x : ℂ | IsAlgebraic ℚ x} : Set ℂ) ∪
        {x : ℂ | Transcendental ℚ x}) := ha.union ht
    have heq : ({x : ℂ | IsAlgebraic ℚ x} : Set ℂ) ∪
        {x : ℂ | Transcendental ℚ x} = Set.univ := by
      ext x
      simp [Transcendental, or_not]
    rw [heq] at hu
    exact not_countable_complex hu

end AlgNTex_3_1_5
