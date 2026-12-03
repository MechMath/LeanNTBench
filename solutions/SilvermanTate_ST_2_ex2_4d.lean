import Mathlib

namespace ST_2_ex2_4d

theorem statement (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1} + 1 = p + 1 := by
  classical
  let F := ZMod p
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar F ≠ 2 := by
    change ringChar (ZMod p) ≠ 2
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hcard4 : Fintype.card F % 4 = 3 := by
    simpa [F, ZMod.card] using hp4
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hchar]
    exact ZMod.χ₄_nat_three_mod_four hcard4
  let f : F → ℤ := fun x => quadraticChar F (x ^ 3 + x)
  have hcharSum : (∑ x : F, f x) = 0 := by
    have hswap : (∑ x : F, f x) = ∑ x : F, f (-x) := by
      exact Fintype.sum_equiv (Equiv.neg F) f (fun x => f (-x)) (by intro x; simp)
    have hterm (x : F) : f (-x) = -f x := by
      calc
        f (-x) = quadraticChar F ((-x) ^ 3 + (-x)) := rfl
        _ = quadraticChar F (-(x ^ 3 + x)) := by congr 1; ring
        _ = quadraticChar F ((-1) * (x ^ 3 + x)) := by congr 1; ring
        _ = quadraticChar F (-1) * f x := by rw [map_mul]
        _ = -f x := by rw [hneg]; simp
    have hanti : (∑ x : F, f x) = -(∑ x : F, f x) := by
      calc
        (∑ x : F, f x) = ∑ x : F, f (-x) := hswap
        _ = ∑ x : F, -f x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hterm x
        _ = -(∑ x : F, f x) := by rw [Finset.sum_neg_distrib]
    linarith
  have hroot (x : F) :
      (Fintype.card {y : F // y ^ 2 = x ^ 3 + x} : ℤ) =
        quadraticChar F (x ^ 3 + x) + 1 := by
    simpa only [Set.toFinset_card] using (quadraticChar_card_sqrts hchar (x ^ 3 + x))
  have hsumcards :
      (∑ x : F, (Fintype.card {y : F // y ^ 2 = x ^ 3 + x} : ℤ)) = p := by
    calc
      _ = ∑ x : F, (quadraticChar F (x ^ 3 + x) + 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hroot x
      _ = p := by
        rw [Finset.sum_add_distrib]
        have hc : (∑ x : F, quadraticChar F (x ^ 3 + x)) = 0 := by
          simpa [f] using hcharSum
        rw [hc]
        simp [F, ZMod.card]
  let e : (Σ x : F, {y : F // y ^ 2 = x ^ 3 + x}) ≃
      {P : F × F // P.2 ^ 2 = P.1 ^ 3 + P.1} := {
    toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
    invFun := fun P => ⟨P.1.1, ⟨P.1.2, P.2⟩⟩
    left_inv := by intro q; cases q; rfl
    right_inv := by intro P; apply Subtype.ext; rfl
  }
  have hnat :
      (∑ x : F, Fintype.card {y : F // y ^ 2 = x ^ 3 + x}) = p := by
    exact_mod_cast hsumcards
  have hsol : Nat.card {P : F × F // P.2 ^ 2 = P.1 ^ 3 + P.1} = p := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sigma]
    exact hnat
  have : Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1} = p := by
    simpa [F] using hsol
  omega

end ST_2_ex2_4d
