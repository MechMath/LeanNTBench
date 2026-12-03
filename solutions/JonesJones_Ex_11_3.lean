import Mathlib

open scoped BigOperators
open Filter Topology

namespace ENT_11_ex3

lemma leg_bounds (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 = c ^ 2) :
    b ≤ a ^ 2 ∧ c ≤ a ^ 2 + (a ^ 2) ^ 2 := by
  have hbc : b < c := by
    by_contra hn
    have hcb : c ≤ b := by omega
    have hp := Nat.pow_le_pow_left hcb 2
    nlinarith
  have hb1 : b + 1 ≤ c := by omega
  have hp := Nat.pow_le_pow_left hb1 2
  have hbnd : b ≤ a ^ 2 := by nlinarith
  have hc1 : 1 ≤ c := by omega
  have hcle : c ≤ c ^ 2 := by nlinarith
  have hbb : b ^ 2 ≤ (a ^ 2) ^ 2 := Nat.pow_le_pow_left hbnd 2
  constructor
  · exact hbnd
  · nlinarith

theorem statement (k : ℤ) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 ∧
      ((t.1 : ℤ) = k ∨ (t.2.1 : ℤ) = k ∨ (t.2.2 : ℤ) = k)}.Finite := by
  let K := k.toNat
  let M := K + K ^ 2 + (K ^ 2) ^ 2
  apply Set.Finite.subset
    ((Set.finite_Icc 0 M).prod ((Set.finite_Icc 0 M).prod (Set.finite_Icc 0 M)))
  intro t ht
  rcases ht with ⟨ha, hb, hc, heq, hcontains⟩
  have hKcast : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK : K ≤ M := by dsimp [M]; omega
  have hK2 : K ^ 2 ≤ M := by dsimp [M]; omega
  have hKc : K ^ 2 + (K ^ 2) ^ 2 ≤ M := by dsimp [M]; omega
  have hcoords : t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M := by
    rcases hcontains with hA | hB | hC
    · have hA' : t.1 = K := by
        apply Int.ofNat.inj
        calc
          (t.1 : ℤ) = k := hA
          _ = (K : ℤ) := hKcast.symm
      rcases leg_bounds t.1 t.2.1 t.2.2 ha hb hc heq with ⟨hbb, hcc⟩
      rw [hA'] at hbb hcc
      constructor
      · omega
      constructor
      · exact le_trans hbb hK2
      · exact le_trans hcc hKc
    · have hB' : t.2.1 = K := by
        apply Int.ofNat.inj
        calc
          (t.2.1 : ℤ) = k := hB
          _ = (K : ℤ) := hKcast.symm
      have hsym : t.2.1 ^ 2 + t.1 ^ 2 = t.2.2 ^ 2 := by nlinarith [heq]
      rcases leg_bounds t.2.1 t.1 t.2.2 hb ha hc hsym with ⟨haa, hcc⟩
      rw [hB'] at haa hcc
      constructor
      · exact le_trans haa hK2
      constructor
      · omega
      · exact le_trans hcc hKc
    · have hC' : t.2.2 = K := by
        apply Int.ofNat.inj
        calc
          (t.2.2 : ℤ) = k := hC
          _ = (K : ℤ) := hKcast.symm
      have hac : t.1 < t.2.2 := by
        by_contra hn
        have hca : t.2.2 ≤ t.1 := by omega
        have hp := Nat.pow_le_pow_left hca 2
        nlinarith
      have hbc : t.2.1 < t.2.2 := by
        by_contra hn
        have hcb : t.2.2 ≤ t.2.1 := by omega
        have hp := Nat.pow_le_pow_left hcb 2
        nlinarith
      rw [hC'] at hac hbc
      exact ⟨le_trans (Nat.le_of_lt hac) hK, le_trans (Nat.le_of_lt hbc) hK, by rw [hC']; exact hK⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  rcases hcoords with ⟨h1, h2, h3⟩
  exact ⟨⟨by omega, h1⟩, ⟨⟨by omega, h2⟩, ⟨by omega, h3⟩⟩⟩

end ENT_11_ex3
