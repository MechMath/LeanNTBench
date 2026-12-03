/- Reference solution for NT-0259. -/
import Mathlib

open scoped BigOperators

/-! ### Exercise 6.9 -/
namespace ENT_6_ex9

private lemma key (k : ℕ) : ((4 : ℤ) ^ (3^k)) ≡ (1 + (3 : ℤ)^(k+1)) [ZMOD (3 : ℤ) ^ (k+2)] := by
  induction k with
  | zero => norm_num [Int.ModEq]
  | succ k ih =>
    let x : ℤ := (4 : ℤ) ^ (3^k)
    let y : ℤ := 1 + (3 : ℤ)^(k+1)
    have hm : (3 : ℤ)^(k+2) ∣ x-y := by
      have hm0 := Int.modEq_iff_dvd.mp ih
      simpa [x,y] using dvd_neg.mpr hm0
    have h3xy : (3 : ℤ) ∣ x-y := dvd_trans (by
      refine ⟨(3:ℤ)^(k+1), ?_⟩
      rw [show (3:ℤ)^(k+2) = 3 * (3:ℤ)^(k+1) by rw [pow_succ]; ring]) hm
    have h3y : (3 : ℤ) ∣ y-1 := by
      refine ⟨(3:ℤ)^k, ?_⟩
      simp [y, pow_succ]
      ring
    have h3x : (3 : ℤ) ∣ x-1 := by
      have h := dvd_add h3xy h3y
      convert h using 1 <;> ring
    have h3S : (3 : ℤ) ∣ x^2 + x*y + y^2 := by
      obtain ⟨a, ha⟩ := h3x
      obtain ⟨b, hb⟩ := h3y
      refine ⟨3*a^2 + 3*a*b + 3*b^2 + 3*a + 3*b + 1, ?_⟩
      have hx : x = 1 + 3*a := by linarith [ha]
      have hy : y = 1 + 3*b := by linarith [hb]
      rw [hx, hy]
      ring
    have hcube : (3 : ℤ)^(k+2) * 3 ∣ x^3-y^3 := by
      rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring]
      obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := h3S
      refine ⟨a*b, ?_⟩
      rw [ha,hb]
      ring
    have htail : (3 : ℤ)^(k+2) * 3 ∣ y^3 - (1 + (3 : ℤ)^(k+2)) := by
      have hfactor : y^3 - (1 + (3 : ℤ)^(k+2)) = (3 : ℤ)^(2*k+2) * (3 + (3:ℤ)^(k+1)) := by
        dsimp [y]
        rw [show (3 : ℤ)^(k+2) = 3^(k+1)*3 by rw [pow_succ]]
        ring
      rw [hfactor]
      refine ⟨(3:ℤ)^k * (1 + (3:ℤ)^k), ?_⟩
      rw [pow_add]
      ring
    have hfinal : (3 : ℤ)^(k+2) * 3 ∣ x^3 - (1 + (3 : ℤ)^(k+2)) := by
      have := dvd_add hcube htail
      convert this using 1 <;> ring
    have hm' : (3 : ℤ)^(k+3) = (3 : ℤ)^(k+2) * 3 := by rw [pow_succ]
    apply Int.modEq_iff_dvd.mpr
    convert dvd_neg.mpr hfinal using 1
    · dsimp [x]
      rw [pow_succ]
      congr 1
      ring

/-- (J&J Ex 6.9)
"Show that $2$ is a primitive root mod $(3^e)$ for all $e \ge 1$."
A primitive root mod `n` is an element of multiplicative order φ(n). -/
theorem statement (e : ℕ) (he : 1 ≤ e) :
    orderOf (2 : ZMod (3 ^ e)) = Nat.totient (3 ^ e) := by
  have hp : Nat.Prime 3 := by norm_num
  by_cases he1 : e = 1
  · subst e
    have ho : orderOf (2 : ZMod 3) = 2 := by
      apply orderOf_eq_prime
      · decide
      · decide
    rw [Nat.totient_prime_pow hp (by omega)]
    norm_num at ho ⊢
    exact ho
  · have he2 : 2 ≤ e := by omega
    let k := e - 2
    have hk : e = k + 2 := by dsimp [k]; omega
    let N := 2 * 3^(e-1)
    have hphi : Nat.totient (3^e) = N := by
      rw [Nat.totient_prime_pow hp (by omega)]
      dsimp [N]
      ring
    have hcop : Nat.Coprime 2 (3^e) := by
      apply Nat.Coprime.pow_right
      norm_num
    have hpower : (2 : ZMod (3^e)) ^ N = 1 := by
      have hu := ZMod.pow_totient (ZMod.unitOfCoprime 2 hcop)
      have hcoe := congrArg (fun z : (ZMod (3^e))ˣ => (z : ZMod (3^e))) hu
      have hc : ((↑(ZMod.unitOfCoprime 2 hcop) : ZMod (3^e)) ^ Nat.totient (3^e)) = 1 := by
        simpa only [map_pow] using hcoe
      have hc' : (2 : ZMod (3^e)) ^ Nat.totient (3^e) = 1 := by
        simpa [ZMod.coe_unitOfCoprime] using hc
      rw [← hphi]
      exact hc'
    have hN2 : N / 2 = 3^(e-1) := by simp [N]
    have hN3 : N / 3 = 2 * 3^k := by
      have he1' : e - 1 = k + 1 := by omega
      dsimp [N]
      rw [he1', pow_succ]
      rw [show 2 * (3^k * 3) = (2 * 3^k) * 3 by ring]
      exact Nat.mul_div_left (2 * 3^k) (by norm_num)
    have hnot2 : (2 : ZMod (3^e)) ^ (N/2) ≠ 1 := by
      intro hh
      have hd : 3 ∣ 3^e := dvd_pow_self 3 (by omega)
      have hmod : 2^(N/2) ≡ 1 [MOD 3^e] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa [Nat.cast_pow] using hh
      have hmod3 := Nat.ModEq.of_dvd hd hmod
      have hodd : Odd (3^(e-1)) := Odd.pow (by norm_num : Odd 3)
      obtain ⟨q, hq⟩ := hodd
      have h2 : 2^2 ≡ 1 [MOD 3] := by norm_num [Nat.ModEq]
      have h2q : 2^(2*q) ≡ 1 [MOD 3] := by
        calc
          2^(2*q) = (2^2)^q := by rw [pow_mul]
          _ ≡ 1^q [MOD 3] := h2.pow q
          _ = 1 := by norm_num
      have hred : 2^(3^(e-1)) ≡ 2 [MOD 3] := by
        calc
          2^(3^(e-1)) = 2^(2*q+1) := by rw [hq]
          _ = 2^(2*q) * 2 := by rw [pow_add]; norm_num
          _ ≡ 1 * 2 [MOD 3] := Nat.ModEq.mul h2q (Nat.ModEq.refl 2)
          _ = 2 := by norm_num
      have hmod3' : 2^(3^(e-1)) ≡ 1 [MOD 3] := by simpa [hN2] using hmod3
      have hcontr : 1 ≡ 2 [MOD 3] := hmod3'.symm.trans hred
      have : 1 % 3 = 2 % 3 := hcontr
      norm_num at this
    have hnot3 : (2 : ZMod (3^e)) ^ (N/3) ≠ 1 := by
      intro hh
      have hh4 : (4 : ZMod (3^e)) ^ (3^k) = 1 := by
        have hh' : (2 : ZMod (3^e)) ^ (2 * 3^k) = 1 := by simpa [hN3] using hh
        calc
          (4 : ZMod (3^e)) ^ (3^k) = ((2 : ZMod (3^e)) ^ 2) ^ (3^k) := by norm_num
          _ = (2 : ZMod (3^e)) ^ (2 * 3^k) := by rw [pow_mul]
          _ = 1 := hh'
      have hc : ((4 : ℤ) ^ (3^k)) ≡ 1 [ZMOD (3:ℤ)^e] := by
        have hNat : (4^(3^k) : ℕ) ≡ 1 [MOD 3^e] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          simpa [Nat.cast_pow] using hh4
        simpa [Nat.cast_pow] using (Int.natCast_modEq_iff.mpr hNat)
      have hkey : ((4 : ℤ) ^ (3^k)) ≡ 1 + (3 : ℤ)^(k+1) [ZMOD (3:ℤ)^e] := by
        simpa [hk] using key k
      have htrans := Int.ModEq.trans hkey.symm hc
      have hdvd : (3:ℤ)^e ∣ (3:ℤ)^(k+1) := by
        have hh' : (1 + (3:ℤ)^(k+1)) ≡ 1 [ZMOD (3:ℤ)^e] := htrans
        have hd := Int.modEq_iff_dvd.mp hh'
        have hd' : (3:ℤ)^e ∣ -(3:ℤ)^(k+1) := by simpa using hd
        exact dvd_neg.mp hd' 
      have hnat : 3^e ∣ 3^(k+1) := Int.natCast_dvd_natCast.mp hdvd
      have hle : e ≤ k+1 :=
        (Nat.pow_dvd_pow_iff_le_right (x := 3) (by norm_num)).mp hnat
      rw [hk] at hle
      omega
    have hdiv : ∀ p : ℕ, p.Prime → p ∣ N → (2 : ZMod (3^e)) ^ (N / p) ≠ 1 := by
      intro p hpP hpd
      have hmul := (Nat.Prime.dvd_mul hpP).mp (by simpa [N] using hpd)
      rcases hmul with htwo | hthree
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp htwo
        subst p
        simpa [hN2] using hnot2
      · have h3 : p ∣ 3 := Nat.Prime.dvd_of_dvd_pow hpP hthree
        have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpP hp).mp h3
        subst p
        simpa [hN3] using hnot3
    have horder : orderOf (2 : ZMod (3^e)) = N :=
      orderOf_eq_of_pow_and_pow_div_prime (by dsimp [N]; positivity) hpower hdiv
    rw [hphi]
    exact horder

end ENT_6_ex9
