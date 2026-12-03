import Mathlib

namespace Apostol_Ch6_Ex16

noncomputable def chiVal {k : ℕ} (χ : DirichletCharacter ℂ k) (n : ℕ) : ℂ :=
  χ (n : ZMod k)

private def residueEquiv (k : ℕ) (hk : 0 < k) :
    {n // n ∈ Finset.Icc 1 k} ≃ ZMod k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine
   { toFun := fun n => (n.1 : ZMod k)
     invFun := fun z => ⟨if z.val = 0 then k else z.val, ?_⟩
     left_inv := ?_
     right_inv := ?_ }
  · simp only [Finset.mem_Icc]
    split_ifs with hz
    · exact ⟨hk, le_rfl⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hz, Nat.le_of_lt z.val_lt⟩
  · intro n
    apply Subtype.ext
    simp only
    have hn := (Finset.mem_Icc.mp n.2)
    split_ifs with hz
    · have hkn : k ∣ n.1 := Nat.dvd_of_mod_eq_zero (by simpa [ZMod.val_natCast] using hz)
      exact Nat.le_antisymm (Nat.le_of_dvd hn.1 hkn) hn.2
    · rw [ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (lt_of_le_of_ne hn.2 (by
        intro hnk
        apply hz
        simpa [hnk] using (ZMod.val_natCast (n := k) k)))
  · intro z
    apply ZMod.val_injective
    simp only
    split_ifs with hz
    · simp [hz]
    · simp

private lemma t_mul {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℕ → ℤ)
    (ht : ∀ n : ℕ, (t n : ℂ) = chiVal χ n) (a n : ℕ) :
    t (a * n) = t a * t n := by
  apply Int.cast_injective (α := ℂ)
  simpa [chiVal, Int.cast_mul, ht] using (map_mul χ (a : ZMod k) (n : ZMod k)).symm

private lemma first_congruence {k : ℕ} (hk : 0 < k)
    (χ : DirichletCharacter ℂ k) (t : ℕ → ℤ)
    (ht : ∀ n : ℕ, (t n : ℂ) = chiVal χ n)
    (S : ℤ) (hS : S = ∑ n ∈ Finset.Icc 1 k, (n : ℤ) * t n)
    (a : ℕ) (ha : Nat.Coprime a k) :
    (a : ℤ) * t a * S ≡ S [ZMOD k] := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [hS]
  push_cast
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  have htmul (n : ℕ) : (t (a * n) : ZMod k) = (t a : ZMod k) * (t n : ZMod k) := by
    rw [t_mul χ t ht]
    exact Int.cast_mul _ _
  conv_lhs =>
    enter [2, n]
    rw [show (a : ZMod k) * (t a : ZMod k) * (n : ZMod k) * (t n : ZMod k) =
      (a : ZMod k) * (n : ZMod k) * ((t a : ZMod k) * (t n : ZMod k)) by ring]
    rw [← htmul]
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime a ha
  let e := residueEquiv k hk
  change (∑ n ∈ Finset.Icc 1 k, ((a : ZMod k) * n * t (a * n))) =
    ∑ n ∈ Finset.Icc 1 k, ((n : ZMod k) * t n)
  rw [← Finset.sum_attach (s := Finset.Icc 1 k)
    (f := fun n => ((a : ZMod k) * n * t (a * n)))]
  rw [← Finset.sum_attach (s := Finset.Icc 1 k)
    (f := fun n => ((n : ZMod k) * t n))]
  change (∑ n : {n // n ∈ Finset.Icc 1 k},
      ((a : ZMod k) * n.1 * t (a * n.1))) =
    ∑ n : {n // n ∈ Finset.Icc 1 k}, ((n.1 : ZMod k) * t n.1)
  rw [show (∑ n : {n // n ∈ Finset.Icc 1 k},
      ((a : ZMod k) * n.1 * t (a * n.1))) =
      ∑ z : ZMod k, ((a : ZMod k) * (e.symm z).1 * t (a * (e.symm z).1)) by
        exact (e.symm.sum_comp _).symm]
  rw [show (∑ n : {n // n ∈ Finset.Icc 1 k}, ((n.1 : ZMod k) * t n.1)) =
      ∑ z : ZMod k, (((e.symm z).1 : ZMod k) * t (e.symm z).1) by
        exact (e.symm.sum_comp _).symm]
  let m : ZMod k ≃ ZMod k := Units.mulLeft u
  rw [show (∑ z : ZMod k, (((e.symm z).1 : ZMod k) * t (e.symm z).1)) =
      ∑ z : ZMod k, (((e.symm (m z)).1 : ZMod k) * t (e.symm (m z)).1) by
        exact (m.sum_comp _).symm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_univ] at hn
  dsimp only [Function.comp_apply]
  have heval (z : ZMod k) : ((e.symm z).1 : ZMod k) = z := by
    change e (e.symm z) = z
    exact e.apply_symm_apply z
  have ht_periodic {r s : ℕ} (hrs : (r : ZMod k) = s) : t r = t s := by
    apply Int.cast_injective (α := ℂ)
    rw [ht, ht, chiVal, chiVal, hrs]
  rw [heval, heval]
  change (a : ZMod k) * n * (t (a * (e.symm n).1) : ZMod k) =
    (m n) * (t ((e.symm (m n)).1) : ZMod k)
  have hm : m n = (a : ZMod k) * n := by rfl
  rw [hm]
  congr 1
  exact congrArg (fun z : ℤ => (z : ZMod k))
    (ht_periodic (by rw [Nat.cast_mul, heval, heval]))

private lemma char_value_eq_one_or_neg_one {k a : ℕ} (hkpos : 0 < k)
    (χ : DirichletCharacter ℂ k) (t : ℕ → ℤ)
    (ht : ∀ n : ℕ, (t n : ℂ) = chiVal χ n)
    (ha : Nat.Coprime a k) : t a = 1 ∨ t a = -1 := by
  letI : NeZero k := ⟨Nat.ne_of_gt hkpos⟩
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime a ha
  let b := (u⁻¹ : ZMod k).val
  have hab : (a * b : ZMod k) = 1 := by
    change (u : ZMod k) * (((u⁻¹ : ZMod k).val : ℕ) : ZMod k) = 1
    rw [ZMod.natCast_zmod_val]
    simp
  have hmul : t a * t b = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, ht, ht, chiVal, chiVal, ← map_mul, hab, map_one]
    norm_num
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmul

theorem statement {k : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ k)
    (t : ℕ → ℤ) (ht : ∀ n : ℕ, (t n : ℂ) = chiVal χ n)
    (S : ℤ) (hS : S = ∑ n ∈ Finset.Icc 1 k, (n : ℤ) * t n) :
    (∀ a : ℕ, Nat.Coprime a k → (a : ℤ) * t a * S ≡ S [ZMOD k]) ∧
      (12 * S ≡ 0 [ZMOD (k : ℤ)]) := by
  have hfirst := first_congruence hk χ t ht S hS
  refine ⟨hfirst, ?_⟩
  obtain ⟨α, q, hqodd, hkfac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hk)
  have hcop : Nat.Coprime (2 ^ α) q := by
    exact hqodd.coprime_two_left.pow_left α
  let a := (Nat.chineseRemainder hcop 3 2).1
  have ha2 : a ≡ 3 [MOD 2 ^ α] := (Nat.chineseRemainder hcop 3 2).2.1
  have haq : a ≡ 2 [MOD q] := (Nat.chineseRemainder hcop 3 2).2.2
  have ha2cop : Nat.Coprime a (2 ^ α) := by
    have h3 : Nat.Coprime 3 (2 ^ α) := by
      exact (Nat.Coprime.pow_right α (by decide : Nat.Coprime 3 2))
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd := Nat.gcd_dvd_left a (2 ^ α)
    have ha2' : a ≡ 3 [MOD Nat.gcd a (2 ^ α)] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_right a (2 ^ α)) ha2
    have hm := (Nat.modEq_zero_iff_dvd.mpr hd).symm.trans ha2'
    have hg3 : Nat.gcd a (2 ^ α) ∣ 3 := Nat.modEq_zero_iff_dvd.mp hm.symm
    exact (Nat.dvd_gcd hg3 (Nat.gcd_dvd_right a (2 ^ α))).trans h3.gcd_eq_one.dvd
  have haqcop : Nat.Coprime a q := by
    rw [← ZMod.isUnit_iff_coprime]
    rw [← ZMod.natCast_eq_natCast_iff] at haq
    rw [haq]
    exact ZMod.isUnit_iff_coprime 2 q |>.mpr hqodd.coprime_two_left
  have hak : Nat.Coprime a k := by rw [hkfac]; exact ha2cop.mul_right haqcop
  have haCong := hfirst a hak
  have hta := char_value_eq_one_or_neg_one hk χ t ht hak
  rw [hkfac]
  rcases hta with hta | hta
  · rw [hta] at haCong
    simp only [mul_one] at haCong
    have h2 : (2 ^ α : ℤ) ∣ 12 * S := by
      by_cases hα : α < 3
      · have hd : (2 ^ α : ℤ) ∣ 12 := by
          have : α = 0 ∨ α = 1 ∨ α = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        exact dvd_mul_of_dvd_left hd S
      · have hc := haCong.of_dvd (by simp [hkfac] : (2 ^ α : ℤ) ∣ k)
        have ha2i : (a : ℤ) ≡ 3 [ZMOD (2 ^ α : ℤ)] := by exact_mod_cast ha2
        have hc' : (2 ^ α : ℤ) ∣ 2 * S := by
          rw [← Int.modEq_zero_iff_dvd]
          calc
            2 * S = 3 * S - S := by ring
            _ ≡ (a : ℤ) * S - S [ZMOD (2 ^ α : ℤ)] :=
              (ha2i.mul_right S).symm.sub Int.ModEq.rfl
            _ ≡ S - S [ZMOD (2 ^ α : ℤ)] := hc.sub (Int.ModEq.rfl : S ≡ S [ZMOD _])
            _ = 0 := sub_self S
        convert dvd_mul_of_dvd_right hc' 6 using 1 <;> ring
    have hq : (q : ℤ) ∣ 12 * S := by
      have hc := haCong.of_dvd (by simp [hkfac] : (q : ℤ) ∣ k)
      have haqi : (a : ℤ) ≡ 2 [ZMOD (q : ℤ)] := by exact_mod_cast haq
      have hc' : (q : ℤ) ∣ S := by
        rw [← Int.modEq_zero_iff_dvd]
        calc
          S = 2 * S - S := by ring
          _ ≡ (a : ℤ) * S - S [ZMOD (q : ℤ)] :=
            (haqi.mul_right S).symm.sub Int.ModEq.rfl
          _ ≡ S - S [ZMOD (q : ℤ)] := hc.sub (Int.ModEq.rfl : S ≡ S [ZMOD _])
          _ = 0 := sub_self S
      exact dvd_mul_of_dvd_right hc' 12
    rw [Int.modEq_zero_iff_dvd]
    exact hcop.isCoprime.mul_dvd h2 hq
  · rw [hta] at haCong
    simp only [mul_neg, mul_one, neg_mul] at haCong
    have h2 : (2 ^ α : ℤ) ∣ 12 * S := by
      by_cases hα : α < 3
      · have hd : (2 ^ α : ℤ) ∣ 12 := by
          have : α = 0 ∨ α = 1 ∨ α = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        exact dvd_mul_of_dvd_left hd S
      · have hc := haCong.of_dvd (by simp [hkfac] : (2 ^ α : ℤ) ∣ k)
        have hcneg : (a : ℤ) * S ≡ -S [ZMOD (2 ^ α : ℤ)] := by
          convert hc.neg using 1 <;> ring
        have ha2i : (a : ℤ) ≡ 3 [ZMOD (2 ^ α : ℤ)] := by exact_mod_cast ha2
        have hc' : (2 ^ α : ℤ) ∣ 4 * S := by
          rw [← Int.modEq_zero_iff_dvd]
          calc
            4 * S = 3 * S + S := by ring
            _ ≡ (a : ℤ) * S + S [ZMOD (2 ^ α : ℤ)] :=
              (ha2i.mul_right S).symm.add (Int.ModEq.rfl : S ≡ S [ZMOD _])
            _ ≡ -(S) + S [ZMOD (2 ^ α : ℤ)] :=
              hcneg.add (Int.ModEq.rfl : S ≡ S [ZMOD _])
            _ = 0 := neg_add_cancel S
        convert dvd_mul_of_dvd_right hc' 3 using 1 <;> ring
    have hq : (q : ℤ) ∣ 12 * S := by
      have hc := haCong.of_dvd (by simp [hkfac] : (q : ℤ) ∣ k)
      have hcneg : (a : ℤ) * S ≡ -S [ZMOD (q : ℤ)] := by
        convert hc.neg using 1 <;> ring
      have haqi : (a : ℤ) ≡ 2 [ZMOD (q : ℤ)] := by exact_mod_cast haq
      have hc' : (q : ℤ) ∣ 3 * S := by
        rw [← Int.modEq_zero_iff_dvd]
        calc
          3 * S = 2 * S + S := by ring
          _ ≡ (a : ℤ) * S + S [ZMOD (q : ℤ)] :=
            (haqi.mul_right S).symm.add (Int.ModEq.rfl : S ≡ S [ZMOD _])
          _ ≡ -(S) + S [ZMOD (q : ℤ)] :=
            hcneg.add (Int.ModEq.rfl : S ≡ S [ZMOD _])
          _ = 0 := neg_add_cancel S
      convert dvd_mul_of_dvd_right hc' 4 using 1 <;> ring
    rw [Int.modEq_zero_iff_dvd]
    exact hcop.isCoprime.mul_dvd h2 hq

end Apostol_Ch6_Ex16
