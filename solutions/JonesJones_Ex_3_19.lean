import Mathlib

open scoped BigOperators

/-! ### Exercise 3.19 -/
namespace ENT_3_ex19

/-- (J&J, Ex 3.19)
"An integer is square-free if it is a product of distinct primes. Show that
for each integer $k \ge 1$ there is a set of $k$ consecutive integers, none of
which is square-free."

Mathlib's `Squarefree` on `ℕ` agrees with the book's notion for positive
integers.  The condition `1 ≤ m` rules out the degenerate witness `m = 0`
(Mathlib counts `0` as not squarefree, but `0` is not "a product of primes
each occurring twice" in the book's intended sense). -/
theorem statement (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i < k, ¬ Squarefree (m + i) := by
  let p : ℕ → ℕ := fun i => Nat.nth Nat.Prime i
  let s : ℕ → ℕ := fun i => p i ^ 2
  let a : ℕ → ℕ := fun i => s i - i % s i
  have hp (i : ℕ) : Nat.Prime (p i) := by
    exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  have hs (i : ℕ) : s i ≠ 0 := by
    dsimp [s, p]
    have := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
    exact pow_ne_zero 2 (Nat.Prime.ne_zero this)
  have hpair : (List.range k).Pairwise (Function.onFun Nat.Coprime s) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_range]
    have hij' : i.val < j.val := Fin.lt_def.mp hij
    have hne : p i.val ≠ p j.val := by
      intro heq
      have : i.val = j.val := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective heq
      omega
    exact Nat.coprime_pow_primes 2 2 (hp i.val) (hp j.val) hne
  let crt := Nat.chineseRemainderOfList a s (List.range k) hpair
  let m : ℕ := crt
  have hcrt (i : ℕ) (hi : i < k) : m ≡ a i [MOD s i] := by
    dsimp [m, crt]
    exact crt.property i (List.mem_range.mpr hi)
  have hmod (i : ℕ) (hi : i < k) : m + i ≡ 0 [MOD s i] := by
    have hcancel : a i + i % s i = s i := by
      dsimp [a]
      exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt i (Nat.pos_of_ne_zero (hs i))))
    have ha := hcrt i hi
    have hi' : i ≡ i % s i [MOD s i] := (Nat.mod_modEq i (s i)).symm
    have hz : a i + i % s i ≡ 0 [MOD s i] := by
      rw [hcancel]
      simp [Nat.ModEq]
    exact (ha.add hi').trans hz
  have hbad (i : ℕ) (hi : i < k) : ¬ Squarefree (m + i) := by
    apply (Nat.squarefree_iff_prime_squarefree).not.mpr
    intro hsfree
    have hd : s i ∣ m + i := Nat.dvd_of_mod_eq_zero (by
      simpa [Nat.ModEq] using hmod i hi)
    exact hsfree (p i) (hp i) (by
      dsimp [s, p] at hd ⊢
      simpa [pow_two] using hd)
  by_cases hk1 : k = 1
  · refine ⟨4, by omega, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    apply (Nat.squarefree_iff_prime_squarefree).not.mpr
    intro hsf
    exact hsf 2 Nat.prime_two (by norm_num [pow_two])
  · have hk2 : 2 ≤ k := by omega
    have hpos : 1 ≤ m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      have h1 := hcrt 1 (by omega)
      rw [hm0] at h1
      norm_num [a, s, p, Nat.nth_prime_one_eq_three, Nat.ModEq] at h1
    exact ⟨m, hpos, hbad⟩

end ENT_3_ex19
