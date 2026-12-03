import Mathlib

open scoped BigOperators

/-! ### Exercise 1.25 -/
namespace ENT_1_ex25

/-- (J&J, Ex 1.25, first part)
"Show that if $a$ and $b$ are coprime positive integers, then every integer
$c \ge ab$ has the form $ax + by$ where $x$ and $y$ are non-negative integers." -/
theorem statement_a (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (c : ℕ) (hc : a * b ≤ c) :
    ∃ x y : ℕ, c = a * x + b * y := by
  by_cases hA : a = 1
  · subst a
    exact ⟨c, 0, by simp⟩
  by_cases hB : b = 1
  · subst b
    exact ⟨0, c, by simp⟩
  have hA' : 1 < a := by omega
  have hB' : 1 < b := by omega
  have hF := (frobeniusNumber_iff.mp (frobeniusNumber_pair hab hA' hB')).2
  have hmn : a + b ≤ a * b := Nat.add_le_mul hA' hB'
  have hcF : a * b - a - b < c := by omega
  have hmem : c ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := hF c hcF
  rw [AddSubmonoid.mem_closure_pair] at hmem
  rcases hmem with ⟨x, y, hxy⟩
  exact ⟨x, y, by simpa [nsmul_eq_mul, Nat.mul_comm] using hxy.symm⟩

/-- (J&J, Ex 1.25, second part)
"Show that the integer $ab - a - b$ does not have this form."

Stated over `ℤ` (with the representing coefficients still non-negative
integers) because `ab - a - b` can be negative — e.g. for `a = b = 1` — and
`ℕ`-truncated subtraction would falsify the statement there. -/
theorem statement_b (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, (a : ℤ) * b - a - b = a * x + b * y := by
  by_cases hA : a = 1
  · subst a
    rintro ⟨x, y, h⟩
    norm_num at h
    have hn : 0 ≤ (x : ℤ) + (b : ℤ) * y := by positivity
    omega
  by_cases hB : b = 1
  · subst b
    rintro ⟨x, y, h⟩
    norm_num at h
    have hn : 0 ≤ (a : ℤ) * x + y := by positivity
    omega
  have hA' : 1 < a := by omega
  have hB' : 1 < b := by omega
  let n : ℕ := a * b - a - b
  have hmn : a + b ≤ a * b := Nat.add_le_mul hA' hB'
  have hncast : (n : ℤ) = (a : ℤ) * b - a - b := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : b ≤ a * b - a)]
    rw [Nat.cast_sub (by omega : a ≤ a * b)]
    simp
  intro hex
  rcases hex with ⟨x, y, hxy⟩
  have hnat : n = a * x + b * y := by
    apply Int.natCast_inj.mp
    rw [hncast]
    exact hxy
  have hF := (frobeniusNumber_iff.mp (frobeniusNumber_pair hab hA' hB')).1
  have hmem : n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
    rw [AddSubmonoid.mem_closure_pair]
    refine ⟨x, y, ?_⟩
    simpa [nsmul_eq_mul, Nat.mul_comm] using hnat.symm
  exact hF hmem

end ENT_1_ex25
