import Mathlib

namespace AlgNTex_9_3_1

/-- There are infinitely many primes at which 2 has quadratic character -1. -/
theorem algNTex_9_3_1 : {p : ℕ | p.Prime ∧ jacobiSym 2 p = -1}.Infinite := by
  have h : {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 8]}.Infinite :=
    Nat.infinite_setOf_prime_and_modEq (by norm_num) (by norm_num)
  apply h.mono
  intro p hp
  rcases hp with ⟨hprime, hmod⟩
  have hp8 : p % 8 = 3 := by simpa [Nat.ModEq] using hmod
  have hpodd : Odd p := by
    apply hprime.odd_of_ne_two
    intro heq
    subst p
    norm_num at hp8
  refine ⟨hprime, ?_⟩
  rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hp8, Nat.odd_iff.mp hpodd]

end AlgNTex_9_3_1
