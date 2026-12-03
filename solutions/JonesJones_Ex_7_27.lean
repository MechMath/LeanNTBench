import Mathlib

open scoped BigOperators

namespace ENT_7_ex27

theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p (a : ℤ) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hsum : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 :=
    quadraticChar_sum_zero hchar
  have herase : ∑ a ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) a = 0 := by
    have hh := (Finset.add_sum_erase Finset.univ
      (fun a : ZMod p => quadraticChar (ZMod p) a) (Finset.mem_univ (0 : ZMod p))).trans hsum
    simpa [quadraticChar_zero] using hh
  rw [← herase]
  refine Finset.sum_bij' (s := Finset.Icc 1 (p - 1))
    (t := Finset.univ.erase (0 : ZMod p))
    (f := fun a : ℕ => legendreSym p (a : ℤ))
    (g := fun a : ZMod p => quadraticChar (ZMod p) a)
    (fun a _ => (a : ZMod p)) (fun a _ => a.val) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_erase, Finset.mem_univ]
    constructor
    · intro hz
      have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp hz
      have hp_le : p ≤ a := Nat.le_of_dvd (by omega) hd
      omega
    · trivial
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ] at ha
    rcases ha with ⟨ha, _⟩
    have hvalpos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => by
      apply ha
      rw [← ZMod.natCast_zmod_val a, hv]
      simp)
    simp only [Finset.mem_Icc]
    constructor
    · exact hvalpos
    · have hv := a.val_lt
      omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simpa using (Nat.mod_eq_of_lt (show a < p by omega))
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ] at ha
    simp
  · intro a ha
    simp [legendreSym]

theorem statement_b (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (∑ a ∈ (Finset.Icc 1 (p - 1)).filter (fun a : ℕ => legendreSym p (a : ℤ) = 1), a)
      ≡ 0 [MOD p] := by
  let A := (Finset.Icc 1 (p - 1)).filter (fun a : ℕ => legendreSym p (a : ℤ) = 1)
  let B := Finset.univ.filter (fun z : ZMod p => quadraticChar (ZMod p) z = 1)
  let S : ZMod p := ∑ z ∈ B, z
  have htransport : (∑ a ∈ A, (a : ZMod p)) = S := by
    dsimp [S]
    refine Finset.sum_bij' (s := A) (t := B)
      (f := fun a : ℕ => (a : ZMod p)) (g := fun z : ZMod p => z)
      (fun a _ => (a : ZMod p)) (fun z _ => z.val) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [legendreSym] using ha.2
    · intro z hz
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hz0 : z ≠ 0 := by
        intro hz0
        simp [hz0] at hz
      have hvalpos : 0 < z.val := Nat.pos_of_ne_zero (fun hv => by
        apply hz0
        rw [← ZMod.natCast_zmod_val z, hv]
        simp)
      have hvalle : z.val ≤ p - 1 := Nat.le_pred_of_lt z.val_lt
      simp only [A, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hvalpos, hvalle⟩, ?_⟩
      simpa [legendreSym] using hz
    · intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at ha
      simpa using (Nat.mod_eq_of_lt (show a < p by omega))
    · intro z hz
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ZMod.natCast_zmod_val z
    · intro a ha
      simp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have h4 : quadraticChar (ZMod p) (4 : ZMod p) = 1 := by
    have hh := quadraticChar_sq_one' (F := ZMod p) h2
    convert hh using 1; norm_num [pow_two]
  have hp4 : p ≠ 4 := by
    intro he
    subst p
    have hbad : ¬ Nat.Prime 4 := by norm_num
    exact hbad Fact.out
  have h4nz : (4 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by omega) hd
    have : p = 4 := by omega
    exact hp4 this
  have hinv : quadraticChar (ZMod p) ((4 : ZMod p)⁻¹) = 1 := by
    have hm := map_mul (quadraticChar (ZMod p)) (4 : ZMod p) ((4 : ZMod p)⁻¹)
    rw [mul_inv_cancel₀ h4nz, map_one, h4] at hm
    simpa using hm.symm
  have hpres : ∀ z ∈ B, (4 : ZMod p) * z ∈ B := by
    intro z hz
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [map_mul, h4, hz]
    simp
  have hinj : Set.InjOn (fun z : ZMod p => (4 : ZMod p) * z) (B : Set (ZMod p)) := by
    intro x hx y hy hxy
    exact mul_left_cancel₀ h4nz hxy
  have hsurj : ∀ z ∈ B, ∃ x, ∃ (_ : x ∈ B), (4 : ZMod p) * x = z := by
    intro z hz
    refine ⟨(4 : ZMod p)⁻¹ * z, ?_, ?_⟩
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [map_mul, hinv, hz]
      simp
    · simp [h4nz]
  have hperm : (∑ z ∈ B, (4 : ZMod p) * z) = ∑ z ∈ B, z := by
    apply Finset.sum_bij (fun z _ => (4 : ZMod p) * z)
    · exact hpres
    · exact hinj
    · exact hsurj
    · intro z hz
      rfl
  have hsumzero : S = 0 := by
    have hperm' : (4 : ZMod p) * S = S := by
      simpa [S, Finset.mul_sum] using hperm
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have hp_le : p ≤ 3 := Nat.le_of_dvd (by omega) hd
      omega
    have hmul : (3 : ZMod p) * S = 0 := by
      calc
        (3 : ZMod p) * S = (4 : ZMod p) * S - S := by ring
        _ = S - S := by rw [hperm']
        _ = 0 := by simp
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact (h3 hzero).elim
    · exact hzero
  have hcastzero : (∑ a ∈ A, a : ZMod p) = 0 := by
    rw [htransport, hsumzero]
  apply Nat.modEq_zero_iff_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff (∑ a ∈ A, a) p).mp
  simpa [Nat.cast_sum] using hcastzero

end ENT_7_ex27
