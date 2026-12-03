import Mathlib

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

def H (x : ℚ) : ℕ := max x.num.natAbs x.den

namespace Ex_3_1a

theorem statement (κ : ℕ) :
    {x : ℚ | H x ≤ κ}.Finite ∧ {x : ℚ | H x ≤ κ}.ncard ≤ 2 * κ ^ 2 + κ := by
  classical
  let A : Finset ℤ := Finset.Icc (-(κ : ℤ)) (κ : ℤ)
  let B : Finset ℕ := Finset.Icc 1 κ
  let P : Finset (ℤ × ℕ) := A ×ˢ B
  let f : ℤ × ℕ → ℚ := fun p => (p.1 : ℚ) / p.2
  let S : Set ℚ := {x | H x ≤ κ}
  have hsub : S ⊆ (P.image f : Finset ℚ) := by
    intro x hx
    have hnum : x.num.natAbs ≤ κ := (Nat.le_max_left _ _).trans hx
    have hden : x.den ≤ κ := (Nat.le_max_right _ _).trans hx
    have hsq : x.num * x.num ≤ (κ : ℤ) * κ := by
      have hcast : x.num.natAbs ≤ Int.natAbs (κ : ℤ) := by simpa using hnum
      exact (Int.natAbs_le_iff_mul_self_le).mp hcast
    have hnumlo : -(κ : ℤ) ≤ x.num := by nlinarith
    have hnumhi : x.num ≤ (κ : ℤ) := by nlinarith
    have hdenpos : 1 ≤ x.den := x.den_pos
    have hp : (x.num, x.den) ∈ P := by
      simp only [P, Finset.mem_product, A, B, Finset.mem_Icc]
      exact ⟨⟨hnumlo, hnumhi⟩, ⟨hdenpos, hden⟩⟩
    refine Finset.mem_image.mpr ⟨(x.num, x.den), hp, ?_⟩
    simp only [f]
    exact Rat.num_div_den x
  have hfinite : S.Finite := (P.image f).finite_toSet.subset hsub
  have hcard : S.ncard ≤ (P.image f).card := by
    calc
      S.ncard ≤ ((P.image f : Finset ℚ) : Set ℚ).ncard := Set.ncard_le_ncard hsub (P.image f).finite_toSet
      _ = (P.image f).card := by exact Set.ncard_coe_finset _
  have hA : A.card = 2 * κ + 1 := by
    have hAint : (A.card : ℤ) = 2 * (κ : ℤ) + 1 := by
      change ((Finset.Icc (-(κ : ℤ)) (κ : ℤ)).card : ℤ) = _
      rw [Int.card_Icc_of_le _ _ (by omega)]
      ring
    exact_mod_cast hAint
  have hB : B.card = κ := by simp [B, Nat.card_Icc]
  have hbound : (P.image f).card ≤ 2 * κ ^ 2 + κ := by
    calc
      (P.image f).card ≤ P.card := Finset.card_image_le
      _ = A.card * B.card := Finset.card_product A B
      _ = (2 * κ + 1) * κ := by rw [hA, hB]
      _ = 2 * κ ^ 2 + κ := by ring
  exact ⟨hfinite, hcard.trans hbound⟩

end Ex_3_1a

end SilvermanTate.RationalPoints.Ch3
