/- @problem
id:          NT-9013
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.5.3
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_5_3.lean
status:      accepted
targets:     algNTex_2_5_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/77 https://github.com/ahhwuhu/LeanANT/pull/197
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import NT9013Mordell

namespace AlgNTex_2_5_3

abbrev algNTex_2_5_3_solution : Set (ℤ × ℤ) :=
  {(4, 3), (-4, 3), (58, 15), (-58, 15)}

/-- The integer solutions of `x² + 11 = y³`. -/
theorem algNTex_2_5_3 (x y : ℤ) :
    (x, y) ∈ algNTex_2_5_3_solution ↔ x ^ 2 + 11 = y ^ 3 := by
  constructor
  · intro h
    simp only [algNTex_2_5_3_solution, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    rcases h with h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num
  · intro h
    rcases NT9013ProofSupport.solution_candidates h with h | h | h | h
    all_goals simp [algNTex_2_5_3_solution, h.1, h.2]

end AlgNTex_2_5_3
