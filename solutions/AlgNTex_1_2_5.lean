import Mathlib

namespace AlgNTex_1_2_5

open Polynomial

private lemma exists_eval_ne_zero (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ t : ℤ, p.eval t ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (Polynomial.zero_of_eval_zero p h)

private lemma exists_eval_ne_zero_and_ne (f : ℤ[X]) (hf : 0 < f.natDegree)
    (a M c : ℤ) (hM : M ≠ 0) :
    ∃ t : ℤ, f.eval (a + M * t) ≠ 0 ∧
      f.eval (a + M * t) ≠ c ∧ f.eval (a + M * t) ≠ -c := by
  let g : ℤ[X] := f.comp (C a + C M * X)
  have hl : (C a + C M * X : ℤ[X]).natDegree = 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp [hM]
    · simp [hM]
  have hgdeg : 0 < g.natDegree := by
    change 0 < (f.comp (C a + C M * X)).natDegree
    rw [natDegree_comp, hl, mul_one]
    exact hf
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hgdeg
  have hgc : g - C c ≠ 0 := by
    intro h
    have heq : g = C c := sub_eq_zero.mp h
    simp [heq] at hgdeg
  have hgmc : g + C c ≠ 0 := by
    intro h
    have heq : g = C (-c) := by
      apply eq_of_sub_eq_zero
      simpa only [map_neg, sub_neg_eq_add] using h
    simp [heq] at hgdeg
  obtain ⟨t, ht⟩ := exists_eval_ne_zero (g * (g - C c) * (g + C c))
    (mul_ne_zero (mul_ne_zero hg0 hgc) hgmc)
  simp only [eval_mul, eval_sub, eval_add, eval_C] at ht
  have h0 : g.eval t ≠ 0 := by
    intro hz
    exact ht (by simp [hz])
  have hc : g.eval t - c ≠ 0 := by
    intro hz
    exact ht (by simp [hz])
  have hmc : g.eval t + c ≠ 0 := by
    intro hz
    exact ht (by simp [hz])
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [g, eval_comp] using h0
  · intro he
    exact hc (by simpa [g, eval_comp, he])
  · intro he
    exact hmc (by simpa [g, eval_comp, he])

/-- Schur's theorem: a nonconstant integer polynomial has roots modulo infinitely many primes. -/
theorem algNTex_1_2_5 (f : ℤ[X]) (h_nonconst : 0 < f.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ f.eval x}.Infinite := by
  classical
  let S : Set ℕ := {p | p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ f.eval x}
  change S.Infinite
  by_contra hfin
  have hS : S.Finite := Set.not_infinite.mp hfin
  have hf0 : f ≠ 0 := by
    intro he
    simp [he] at h_nonconst
  obtain ⟨a, ha⟩ := exists_eval_ne_zero f hf0
  let c : ℤ := f.eval a
  have hc : c ≠ 0 := ha
  let N : ℤ := ∏ p ∈ hS.toFinset, (p : ℤ)
  have hN : N ≠ 0 := by
    dsimp [N]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime : p.Prime := (hS.mem_toFinset.mp hp).1
    exact_mod_cast hprime.ne_zero
  let M := c * N
  have hM : M ≠ 0 := mul_ne_zero hc hN
  obtain ⟨t, hy0, hyc, hymc⟩ := exists_eval_ne_zero_and_ne f h_nonconst a M c hM
  let y := f.eval (a + M * t)
  have hdiv : M ∣ y - c := by
    have h := Polynomial.sub_dvd_eval_sub (a + M * t) a f
    have hd : M ∣ (a + M * t) - a := by
      convert dvd_mul_right M t using 1 <;> ring
    exact dvd_trans hd h
  obtain ⟨k, hk⟩ := hdiv
  have hy : y = c * (1 + N * k) := by
    dsimp [M] at hk
    dsimp [y, c] at hk ⊢
    nlinarith [hk]
  let z : ℤ := 1 + N * k
  have hz0 : z ≠ 0 := by
    intro he
    apply hy0
    simp [y, hy, z, he]
  have hz1 : z ≠ 1 := by
    intro he
    apply hyc
    simp [y, hy, z, he]
  have hzm1 : z ≠ -1 := by
    intro he
    apply hymc
    simp [y, hy, z, he]
  have hzabs : z.natAbs ≠ 1 := by
    intro he
    have hsq : z ^ 2 = 1 := by
      exact (Int.natAbs_eq_iff_sq_eq (a := z) (b := 1)).mp (by simpa using he)
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact hz1 h
    · exact hzm1 h
  obtain ⟨p, hpprime, hpzabs⟩ := Nat.exists_prime_and_dvd hzabs
  have hpz : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hpzabs
  have hpy : (p : ℤ) ∣ y := by
    rw [hy]
    exact dvd_mul_of_dvd_right hpz c
  have hpS : p ∈ S := ⟨hpprime, ⟨a + M * t, hpy⟩⟩
  have hpN : (p : ℤ) ∣ N := by
    dsimp [N]
    apply Finset.dvd_prod_of_mem
    exact hS.mem_toFinset.mpr hpS
  have hpone : (p : ℤ) ∣ 1 := by
    have : (p : ℤ) ∣ N * k := dvd_mul_of_dvd_left hpN k
    have := dvd_sub hpz this
    simpa [z] using this
  exact hpprime.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp hpone))

end AlgNTex_1_2_5
