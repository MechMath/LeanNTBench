/- @problem
id:          NT-0258
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_6_12.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/268
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 6.12 -/
namespace ENT_6_ex12

private lemma pow_dvd_sq_sub_one {a n : ℕ} (hn : 2 ≤ n) (ha : a % 2 = 1)
    (h : 2 ^ n ∣ a ^ 2 - 1) : 2 ^ (n - 1) ∣ a - 1 ∨ 2 ^ (n - 1) ∣ a + 1 := by
  let k := a / 2
  have hae : a = 2 * k + 1 := by
    dsimp [k]
    omega
  have hfac : a ^ 2 - 1 = 4 * (k * (k + 1)) := by
    have hle : 1 ≤ a ^ 2 := by nlinarith
    have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel hle
    have hpoly : a ^ 2 = 4 * (k * (k + 1)) + 1 := by
      rw [hae]
      ring
    omega
  have hnexp : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hprod : 2 ^ (n - 2) ∣ k * (k + 1) := by
    rw [hfac, hnexp] at h
    exact Nat.dvd_of_mul_dvd_mul_left (k := 4) (by norm_num) (by simpa [mul_assoc] using h)
  have hleft : a - 1 = 2 * k := by rw [hae]; omega
  have hright : a + 1 = 2 * (k + 1) := by rw [hae]; omega
  by_cases hk : 2 ∣ k
  · have hkn : ¬ 2 ∣ k + 1 := by
      intro hh
      have hkm := (Nat.dvd_iff_mod_eq_zero).mp hk
      have hknm := (Nat.dvd_iff_mod_eq_zero).mp hh
      omega
    have hdiv : 2 ^ (n - 2) ∣ k := by
      apply Nat.prime_two.prime.pow_dvd_of_dvd_mul_left (n - 2) hkn
      simpa [mul_comm] using hprod
    left
    rw [hleft, show n - 1 = (n - 2) + 1 by omega, pow_succ]
    simpa [mul_comm] using Nat.mul_dvd_mul_left 2 hdiv
  · have hdiv : 2 ^ (n - 2) ∣ k + 1 := by
      apply Nat.prime_two.prime.pow_dvd_of_dvd_mul_left (n - 2) hk
      simpa using hprod
    right
    rw [hright, show n - 1 = (n - 2) + 1 by omega, pow_succ]
    simpa [mul_comm] using Nat.mul_dvd_mul_left 2 hdiv

private lemma natCast_ne_one_of_lt {m n : ℕ} (hn : n < m) (hne : n ≠ 1)
    (hm : 1 < m) : (n : ZMod m) ≠ 1 := by
  intro h
  apply hne
  have hmod : n ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff n 1 m).mp (by simpa using h)
  exact Nat.ModEq.eq_of_lt_of_lt hmod hn (by omega : (1 : ℕ) < m)

/-- (J&J Ex 6.12)
"Show that in $U_{2^e}$ ($e \ge 3$), the elements of order $2$ are
$2^{e-1} \pm 1$ and $-1$." -/
theorem statement (e : ℕ) (he : 3 ≤ e) (u : (ZMod (2 ^ e))ˣ) :
    orderOf u = 2 ↔
      (u : ZMod (2 ^ e)) = 2 ^ (e - 1) + 1 ∨
      (u : ZMod (2 ^ e)) = 2 ^ (e - 1) - 1 ∨
      (u : ZMod (2 ^ e)) = -1 := by
  let m := 2 ^ e
  let P := 2 ^ (e - 1)
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hPge : 4 ≤ P := by
    dsimp [P]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmodulus : m = 2 * P := by
    change 2 ^ e = 2 * 2 ^ (e - 1)
    calc
      2 ^ e = 2 ^ ((e - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (e - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (e - 1) := by ring
  have h1m : 1 < m := by rw [hmodulus]; omega
  letI : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  have hnegcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    rw [ZMod.natCast_self]
    simp
  constructor
  · intro horder
    have hdata := (orderOf_eq_iff (by norm_num : 0 < 2)).mp horder
    have hnot : u ≠ 1 := by
      intro hh
      have := hdata.2 1 (by norm_num) (by norm_num)
      exact this (by simpa using hh)
    have hrootU : ((u : ZMod m) ^ 2) = 1 := by
      simpa using congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hdata.1
    let a := ((u : ZMod m).val)
    have huval : (u : ZMod m) = (a : ZMod m) := by
      dsimp [a]
      exact (ZMod.natCast_zmod_val (u : ZMod m)).symm
    have hroot : (a : ZMod m) ^ 2 = 1 := by simpa [huval] using hrootU
    have hodd : a % 2 = 1 := by
      have hcop : a.Coprime 2 := by
        apply (Nat.coprime_pow_right_iff (by omega : 0 < e) a 2).mp
        simpa [m] using ZMod.val_coe_unit_coprime u
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
    have hcastpow : ((a ^ 2 : ℕ) : ZMod m) = 1 := by
      simpa only [Nat.cast_pow] using hroot
    have hmod : a ^ 2 ≡ 1 [MOD m] := by
      exact (ZMod.natCast_eq_natCast_iff (a ^ 2) 1 m).mp (by
        simpa only [Nat.cast_one] using hcastpow)
    have ha1 : 1 ≤ a ^ 2 := by
      have ha0 : 0 < a := by omega
      have := pow_pos ha0 2
      omega
    have hdiv : 2 ^ e ∣ a ^ 2 - 1 := by
      simpa [m] using (Nat.modEq_iff_dvd' ha1).mp hmod.symm
    have hsplit := pow_dvd_sq_sub_one (a := a) (n := e) (by omega) hodd hdiv
    have halt : a < m := by dsimp [m]; exact ZMod.val_lt (u : ZMod (2 ^ e))
    have hPform : P = 2 ^ (e - 1) := rfl
    rcases hsplit with hleft | hright
    · have hqdiv : P ∣ a - 1 := by simpa [P] using hleft
      rcases hqdiv with ⟨q, hq⟩
      have haq : a = P * q + 1 := by omega
      have hqbound : q < 2 := by
        by_contra hq'
        have hq2 : 2 ≤ q := by omega
        have hh := Nat.mul_le_mul_left P hq2
        rw [hmodulus] at halt
        omega
      rcases (show q = 0 ∨ q = 1 by omega) with hq0 | hq1
      · have haeq : a = 1 := by rw [haq, hq0]; simp
        have huone : (u : ZMod m) = 1 := by rw [huval, haeq]; norm_num
        exfalso
        exact hnot (Units.ext huone)
      · left
        rw [huval, haq, hq1]
        simp [P]
    · have hqdiv : P ∣ a + 1 := by simpa [P] using hright
      rcases hqdiv with ⟨q, hq⟩
      have hqbound : q ≤ 2 := by
        by_contra hq'
        have hq3 : 3 ≤ q := by omega
        have hh := Nat.mul_le_mul_left P hq3
        rw [hmodulus] at halt
        omega
      have hqpos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        subst q
        simp at hq
      rcases (show q = 1 ∨ q = 2 by omega) with hq1 | hq2
      · right
        left
        have haeq : a = P - 1 := by
          have hq' : a + 1 = P := by simpa [hq1] using hq
          have hp' : P - 1 + 1 = P := Nat.sub_add_cancel (by omega)
          omega
        rw [huval, haeq]
        simpa [P]
      · right
        right
        have haeq : a = m - 1 := by
          have hq' : a + 1 = 2 * P := by simpa [hq2, mul_comm] using hq
          rw [hmodulus]
          omega
        rw [huval, haeq]
        exact hnegcast
  · intro h
    have hPpow : P = 2 * 2 ^ (e - 2) := by
      dsimp [P]
      rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
      ring
    have h2Pzero : (2 : ZMod m) * (P : ZMod m) = 0 := by
      calc
        (2 : ZMod m) * (P : ZMod m) = ((2 * P : ℕ) : ZMod m) := by norm_cast
        _ = (m : ZMod m) := by rw [hmodulus]
        _ = 0 := ZMod.natCast_self m
    have hPcast : (P : ZMod m) = 2 * (2 ^ (e - 2) : ZMod m) := by
      rw [hPpow]
      norm_cast
    have hP2 : (P : ZMod m) ^ 2 = 0 := by
      calc
        (P : ZMod m) ^ 2 = (2 ^ (e - 2) : ZMod m) * ((2 : ZMod m) * (P : ZMod m)) := by
          rw [hPcast]
          ring
        _ = 0 := by rw [h2Pzero]; ring
    have hplus : ((P + 1 : ℕ) : ZMod m) ^ 2 = 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        ((P : ZMod m) + 1) ^ 2 = (P : ZMod m) ^ 2 + 2 * (P : ZMod m) + 1 := by ring
        _ = 1 := by rw [hP2, h2Pzero]; ring
    have hminus : ((P - 1 : ℕ) : ZMod m) ^ 2 = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P)]
      calc
        ((P : ZMod m) - (↑(1 : ℕ) : ZMod m)) ^ 2 =
            (P : ZMod m) ^ 2 - 2 * (P : ZMod m) + 1 := by ring
        _ = 1 := by rw [hP2, h2Pzero]; ring
    have hneg : (-1 : ZMod m) ^ 2 = 1 := by ring
    have hplus_ne : ((P + 1 : ℕ) : ZMod m) ≠ 1 := by
      apply natCast_ne_one_of_lt (m := m) (n := P + 1)
      · rw [hmodulus]
        omega
      · omega
      · exact h1m
    have hminus_ne : ((P - 1 : ℕ) : ZMod m) ≠ 1 := by
      apply natCast_ne_one_of_lt (m := m) (n := P - 1)
      · rw [hmodulus]
        omega
      · omega
      · exact h1m
    have hneg_ne : (-1 : ZMod m) ≠ 1 := by
      rw [← hnegcast]
      apply natCast_ne_one_of_lt (m := m) (n := m - 1)
      · omega
      · omega
      · exact h1m
    rcases h with h | h | h
    · have hroot : (u : ZMod m) ^ 2 = 1 := by
        rw [h]
        simpa [P] using hplus
      have hrootU : u ^ 2 = 1 := by
        apply Units.ext
        exact hroot
      have hnot : u ≠ 1 := by
        intro hu
        have hv : (u : ZMod m) = ((P + 1 : ℕ) : ZMod m) := by simpa [P] using h
        exact hplus_ne (hv.symm.trans (congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hu))
      apply (orderOf_eq_iff (by norm_num : 0 < 2)).2
      refine ⟨hrootU, ?_⟩
      intro k hk hkpos
      have : k = 1 := by omega
      subst k
      simpa using hnot
    · have hroot : (u : ZMod m) ^ 2 = 1 := by
        rw [h]
        simpa [P] using hminus
      have hrootU : u ^ 2 = 1 := by
        apply Units.ext
        exact hroot
      have hnot : u ≠ 1 := by
        intro hu
        have hv : (u : ZMod m) = ((P - 1 : ℕ) : ZMod m) := by simpa [P] using h
        exact hminus_ne (hv.symm.trans (congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hu))
      apply (orderOf_eq_iff (by norm_num : 0 < 2)).2
      refine ⟨hrootU, ?_⟩
      intro k hk hkpos
      have : k = 1 := by omega
      subst k
      simpa using hnot
    · have hroot : (u : ZMod m) ^ 2 = 1 := by rw [h]; exact hneg
      have hrootU : u ^ 2 = 1 := by
        apply Units.ext
        exact hroot
      have hnot : u ≠ 1 := by
        intro hu
        exact hneg_ne (h.symm.trans (congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hu))
      apply (orderOf_eq_iff (by norm_num : 0 < 2)).2
      refine ⟨hrootU, ?_⟩
      intro k hk hkpos
      have : k = 1 := by omega
      subst k
      simpa using hnot

end ENT_6_ex12
