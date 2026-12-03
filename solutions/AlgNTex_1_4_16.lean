/- @problem
id:          NT-9007
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.4.16
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_4_16.lean
status:      accepted
targets:     algNTex_1_4_16
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/69 https://github.com/ahhwuhu/LeanANT/pull/157
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_4_16

open Finset

private theorem coprime_sum_factor (p : ℕ) (hp : p.Prime)
    (x y : ℤ) (hxy : IsCoprime x y) (hpn : ¬ (p : ℤ) ∣ x - y) :
    IsCoprime (x - y) (∑ i ∈ range p, x ^ i * y ^ (p - 1 - i)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply isCoprime_of_prime_dvd
  · rintro ⟨h, _⟩
    exact hpn (h ▸ dvd_zero _)
  · intro l hl hld hls
    have hlx : ¬ l ∣ x := by
      intro hx
      have hy : l ∣ y := by
        have := dvd_sub hx hld
        simpa using this
      exact hl.not_dvd_one (hxy.isUnit_of_dvd' hx hy |>.dvd)
    have hlp : ¬ l ∣ (p : ℤ) := by
      intro hlp
      have hass := hl.associated_of_dvd hpz hlp
      exact hpn ((hass.dvd_iff_dvd_left).mp hld)
    exact not_dvd_geom_sum₂ hl hld hlx hlp hls

private theorem sum_is_pow (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (x y z : ℤ) (hxy : IsCoprime x y) (hpn : ¬ (p : ℤ) ∣ x + y)
    (he : x ^ p + y ^ p + z ^ p = 0) : ∃ a : ℤ, x + y = a ^ p := by
  let S : ℤ := ∑ i ∈ range p, x ^ i * (-y) ^ (p - 1 - i)
  have hc : IsCoprime (x + y) S := by
    simpa [S] using coprime_sum_factor p hp x (-y) hxy.neg_right (by simpa using hpn)
  have heq : (x + y) * S = (-z) ^ p := by
    have h := geom_sum₂_mul x (-y) p
    simp only [ho.neg_pow, sub_neg_eq_add] at h ⊢
    dsimp [S]
    nlinarith [h]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow (hc.isUnit_of_dvd' (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _)) heq
  rcases Int.associated_iff.mp ha with ha | ha
  · exact ⟨a, ha.symm⟩
  · refine ⟨-a, ?_⟩
    rw [ho.neg_pow, ha]
    ring

private theorem factor_is_pow (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (x y z : ℤ) (hxy : IsCoprime x y) (hpn : ¬ (p : ℤ) ∣ x + y)
    (he : x ^ p + y ^ p + z ^ p = 0) :
    ∃ a : ℤ, (∑ i ∈ range p, x ^ i * (-y) ^ (p - 1 - i)) = a ^ p := by
  let S : ℤ := ∑ i ∈ range p, x ^ i * (-y) ^ (p - 1 - i)
  have hc : IsCoprime (x + y) S := by
    simpa [S] using coprime_sum_factor p hp x (-y) hxy.neg_right (by simpa using hpn)
  have heq : S * (x + y) = (-z) ^ p := by
    have h := geom_sum₂_mul x (-y) p
    simp only [ho.neg_pow, sub_neg_eq_add] at h ⊢
    dsimp [S]
    linarith
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow
    (hc.symm.isUnit_of_dvd' (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _)) heq
  rcases Int.associated_iff.mp ha with ha | ha
  · exact ⟨a, ha.symm⟩
  · refine ⟨-a, ?_⟩
    rw [ho.neg_pow, ha]
    ring

private theorem power_sign (p q : ℕ) [Fact q.Prime] (hrel : q = 2 * p + 1)
    (hp : p ≠ 0) (a : ZMod q) : a ^ p = 0 ∨ a ^ p = 1 ∨ a ^ p = -1 := by
  by_cases ha : a = 0
  · simp [ha, hp]
  · right
    apply sq_eq_one_iff.mp
    rw [← pow_mul, show p * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha

private theorem prime_not_dvd_sum (p : ℕ) [Fact p.Prime]
    (x y z : ℤ) (he : x ^ p + y ^ p + z ^ p = 0)
    (hz : ¬ (p : ℤ) ∣ z) : ¬ (p : ℤ) ∣ x + y := by
  intro hxy
  have he' : (x : ZMod p) ^ p + (y : ZMod p) ^ p + (z : ZMod p) ^ p = 0 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod p)) he
  simp only [ZMod.pow_card] at he'
  have hh : (x : ZMod p) + y = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x+y) p).mpr hxy
  rw [hh, zero_add] at he'
  exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp he')

private theorem impossible_q_dvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hrel : q = 2 * p + 1) (x y z : ℤ)
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (he : x ^ p + y ^ p + z ^ p = 0) (hqz : (q : ℤ) ∣ z) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := sum_is_pow p hp ho x z y hxz
    (prime_not_dvd_sum p x z y (by linarith) hy) (by linarith)
  obtain ⟨b, hb⟩ := sum_is_pow p hp ho y z x hyz
    (prime_not_dvd_sum p y z x (by linarith) hx) (by linarith)
  obtain ⟨c, hc⟩ := factor_is_pow p hp ho x y z hxy
    (prime_not_dvd_sum p x y z he hz) he
  have hzq : (z : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mpr hqz
  have hxa : (x : ZMod q) = (a : ZMod q) ^ p := by
    have hh : (x : ZMod q) + z = (a : ZMod q) ^ p := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) ha
    simpa [hzq] using hh
  have hyb : (y : ZMod q) = (b : ZMod q) ^ p := by
    have hh : (y : ZMod q) + z = (b : ZMod q) ^ p := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) hb
    simpa [hzq] using hh
  have hxq : (x : ZMod q) ≠ 0 := by
    intro h
    have hd := hxz.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp h) hqz
    exact (Nat.prime_iff_prime_int.mp hq).not_unit hd
  have hsx : (x : ZMod q) = 1 ∨ (x : ZMod q) = -1 := by
    have hh := power_sign p q hrel hp.ne_zero (a : ZMod q)
    rw [← hxa] at hh
    exact hh.resolve_left hxq
  have hxp : (x : ZMod q) ^ p = x := by rcases hsx with h | h <;> simp [h, ho.neg_one_pow]
  have hyp : (y : ZMod q) ^ p = y := by
    have hh := power_sign p q hrel hp.ne_zero (b : ZMod q)
    rw [← hyb] at hh
    rcases hh with h | h | h <;> simp [h, hp.ne_zero, ho.neg_one_pow]
  have hsum : (x : ZMod q) + y = 0 := by
    have hh : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) he
    simpa [hxp, hyp, hzq, hp.ne_zero] using hh
  have hny : -(y : ZMod q) = x := by linear_combination -hsum
  have hcq : (c : ZMod q) ^ p = p := by
    have hh : (∑ i ∈ range p, (x : ZMod q) ^ i * (-(y : ZMod q)) ^ (p - 1 - i)) =
        (c : ZMod q) ^ p := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) hc
    rw [hny, geom_sum₂_self] at hh
    have hev : Even (p - 1) := by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
    have hpow : (x : ZMod q) ^ (p - 1) = 1 := by
      rcases hsx with h | h <;> simp [h, hev.neg_one_pow]
    simpa [hpow] using hh.symm
  have hs := power_sign p q hrel hp.ne_zero (c : ZMod q)
  rw [hcq] at hs
  have hpq : p < q := by omega
  have hn0 : (p : ZMod q) ≠ 0 := by
    intro hh
    have := (ZMod.natCast_eq_zero_iff p q).mp hh
    exact (Nat.not_dvd_of_pos_of_lt hp.pos hpq) this
  have hn1 : (p : ZMod q) ≠ 1 := by
    intro hh
    have hv := congrArg ZMod.val hh
    have hh1 : p = 1 := by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hpq, ZMod.val_one] using hv
    exact hp.ne_one hh1
  have hnneg : (p : ZMod q) ≠ -1 := by
    intro hh
    have hzero : ((p + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [hh]; ring
    have hd := (ZMod.natCast_eq_zero_iff (p+1) q).mp hzero
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hp.two_le; omega : p+1<q)) hd
  exact hs.elim hn0 (fun h => h.elim hn1 hnneg)

private theorem q_dvd_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hrel : q = 2 * p + 1) (x y z : ℤ)
    (he : x ^ p + y ^ p + z ^ p = 0) :
    (q : ℤ) ∣ x ∨ (q : ℤ) ∣ y ∨ (q : ℤ) ∣ z := by
  letI : Fact q.Prime := ⟨hq⟩
  by_contra! h
  have hxq : (x : ZMod q) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.1
  have hyq : (y : ZMod q) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.2.1
  have hzq : (z : ZMod q) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.2.2
  have hsx := (power_sign p q hrel hp.ne_zero (x : ZMod q)).resolve_left (pow_ne_zero _ hxq)
  have hsy := (power_sign p q hrel hp.ne_zero (y : ZMod q)).resolve_left (pow_ne_zero _ hyq)
  have hsz := (power_sign p q hrel hp.ne_zero (z : ZMod q)).resolve_left (pow_ne_zero _ hzq)
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp hh
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hp.two_le; omega : 3 < q)) hd
  have hh : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) he
  rcases hsx with hx | hx <;> rcases hsy with hy | hy <;> rcases hsz with hz | hz
  all_goals rw [hx, hy, hz] at hh
  all_goals first
    | exact h3 (by linear_combination hh)
    | exact h3 (by linear_combination -hh)
    | exact one_ne_zero (by linear_combination hh)
    | exact one_ne_zero (by linear_combination -hh)

private theorem primitive_impossible (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hrel : q = 2 * p + 1) (x y z : ℤ)
    (hg : Finset.gcd {x,y,z} id = 1)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (he : x ^ p + y ^ p + z ^ p = 0) : False := by
  have hxy := isCoprime_of_gcd_eq_one_of_FLT hg he
  have hxz : IsCoprime x z := isCoprime_of_gcd_eq_one_of_FLT
    (by convert hg using 2; ext a; simp; tauto) (by linarith : x^p+z^p+y^p=0)
  have hyz : IsCoprime y z := isCoprime_of_gcd_eq_one_of_FLT
    (by convert hg using 2; ext a; simp; tauto) (by linarith : y^p+z^p+x^p=0)
  rcases q_dvd_one p q hp hq hrel x y z he with hd | hd | hd
  · exact impossible_q_dvd p q hp hq ho hrel y z x hyz hxy.symm hxz.symm hy hz hx
      (by linarith) hd
  · exact impossible_q_dvd p q hp hq ho hrel x z y hxz hxy hyz.symm hx hz hy
      (by linarith) hd
  · exact impossible_q_dvd p q hp hq ho hrel x y z hxy hxz hyz hx hy hz he hd

/-- (Sophie Germain's Trick) Let p be a prime such that $2p+ 1=q>3$ is also prime.
 Show that $x^{p}+y^{p}+z^{p}=0$ has no integral solutions with $p \nmid xyz$. -/
theorem algNTex_1_4_16 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h_rel : q = 2 * p + 1) :
  ∀ (x y z : ℤ), x^p + y^p + z^p = 0 → (p:ℤ) ∣ x * y * z := by
  intro x y z he
  by_cases hp2 : p = 2
  · subst p
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    simp [hx0]
  have ho : Odd p := hp.odd_of_ne_two hp2
  by_contra hnot
  have hx : ¬ (p : ℤ) ∣ x := fun h => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y) z)
  have hy : ¬ (p : ℤ) ∣ y := fun h => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) z)
  have hz : ¬ (p : ℤ) ∣ z := fun h => hnot (dvd_mul_of_dvd_right h (x*y))
  have hx0 : x ≠ 0 := by intro h; exact hx (h ▸ dvd_zero _)
  let d : ℤ := Finset.gcd {x,y,z} id
  obtain ⟨a, ha⟩ : d ∣ x := Finset.gcd_dvd (by simp)
  obtain ⟨b, hb⟩ : d ∣ y := Finset.gcd_dvd (by simp)
  obtain ⟨c, hc⟩ : d ∣ z := Finset.gcd_dvd (by simp)
  have hd0 : d ≠ 0 := by intro h; apply hx0; simpa [h] using ha
  have hea : a^p+b^p+c^p=0 := by
    rw [ha, hb, hc, mul_pow, mul_pow, mul_pow] at he
    have hh : d^p * (a^p+b^p+c^p) = 0 := by nlinarith [he]
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero p hd0)
  have hdnorm : normalize d = d := Finset.normalize_gcd
  have hdg : d = normalize d * Finset.gcd {a,b,c} id := by
    rw [← Finset.gcd_mul_left, Finset.gcd_eq_gcd_image]
    simp only [Finset.image_insert, Finset.image_singleton, id_eq, ← ha, ← hb, ← hc]
    rfl
  have hg : Finset.gcd {a,b,c} id = 1 := by
    apply mul_left_cancel₀ hd0
    rw [mul_one, ← hdnorm, ← hdg]
    exact hdnorm.symm
  have hpa : ¬ (p : ℤ) ∣ a := fun h => hx (ha ▸ dvd_mul_of_dvd_right h d)
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hy (hb ▸ dvd_mul_of_dvd_right h d)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hz (hc ▸ dvd_mul_of_dvd_right h d)
  exact primitive_impossible p q hp hq ho h_rel a b c hg hpa hpb hpc hea

end AlgNTex_1_4_16
