/- @problem
id:          NT-0264
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_10.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/274
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 6.10 -/
namespace ENT_6_ex10

/-- (J&J Ex 6.10)
"Find an integer which is a primitive root mod $(7^e)$ for all $e \ge 1$."
Answer: `3` works (it is a primitive root mod 7 and mod 49, hence mod every
$7^e$). -/
theorem statement :
    ∀ e : ℕ, 1 ≤ e → orderOf (3 : ZMod (7 ^ e)) = Nat.totient (7 ^ e) := by
  intro e he
  have hp : Nat.Prime 7 := by norm_num
  have he0 : 0 < e := by omega
  let n := e - 1
  have hn : n + 1 = e := by dsimp [n]; omega
  letI : NeZero (7 ^ e) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hpow : orderOf ((3 : ZMod (7 ^ e)) ^ 6) = 7 ^ n := by
    rw [show (3 : ZMod (7 ^ e)) ^ 6 = (1 + (7 : ℤ) * 104 : ZMod (7 ^ e)) by norm_num]
    rw [← hn]
    convert ZMod.orderOf_one_add_mul_prime hp (by norm_num) (104 : ℤ) (by norm_num) n using 1 <;> norm_num
  let u : (ZMod (7 ^ e))ˣ := ZMod.unitOfCoprime 3 (by
    have h : Nat.Coprime 3 7 := by norm_num
    exact (Nat.coprime_pow_right_iff he0 3 7).2 h)
  have huval : (u : ZMod (7 ^ e)) = 3 := by
    change (3 : ZMod (7 ^ e)) = 3
    norm_num
  have hd : 7 ∣ 7 ^ e := by
    rw [← hn]
    exact dvd_pow_self 7 (Nat.succ_ne_zero n)
  have h37 : Nat.Coprime 3 7 := by norm_num
  let v : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 h37
  have hmap : ZMod.unitsMap hd u = v := by
    apply Units.ext
    simp only [ZMod.unitsMap_val]
    rw [huval]
    change (ZMod.cast (3 : ZMod (7 ^ e)) : ZMod 7) = (3 : ZMod 7)
    exact ZMod.cast_natCast hd 3
  have hv : orderOf v = 6 := by
    rw [← orderOf_units]
    change orderOf (3 : ZMod 7) = 6
    rw [orderOf_eq_iff (by norm_num : 0 < 6)]
    constructor
    · change (3 : ZMod 7) ^ 6 = 1
      decide
    · intro m hm hm0
      interval_cases m <;> decide
  have h6 : 6 ∣ orderOf u := by
    have h := orderOf_map_dvd (ZMod.unitsMap hd) u
    rw [hmap, hv] at h
    exact h
  have hpowu : orderOf (u ^ 6) = 7 ^ n := by
    calc
      orderOf (u ^ 6) = orderOf ((u : ZMod (7 ^ e)) ^ 6) := by
        rw [← orderOf_units]
        simp
      _ = orderOf ((3 : ZMod (7 ^ e)) ^ 6) := by rw [huval]
      _ = 7 ^ n := hpow
  have hq : 7 ^ n ∣ orderOf u := by
    have h := orderOf_pow_dvd (x := u) 6
    rw [hpowu] at h
    exact h
  have hcop : Nat.Coprime 6 (7 ^ n) := by
    exact (by norm_num : Nat.Coprime 6 7).pow_right n
  have hprod : 6 * 7 ^ n ∣ orderOf u := hcop.mul_dvd_of_dvd_of_dvd h6 hq
  have hupper : orderOf u ∣ 6 * 7 ^ n := by
    calc
      orderOf u ∣ Fintype.card (ZMod (7 ^ e))ˣ := orderOf_dvd_card
      _ = Nat.totient (7 ^ e) := ZMod.card_units_eq_totient (7 ^ e)
      _ = 7 ^ n * 6 := by rw [← hn, Nat.totient_prime_pow_succ hp n]
      _ = 6 * 7 ^ n := by ring
  have huorder : orderOf u = 6 * 7 ^ n := Nat.dvd_antisymm hupper hprod
  calc
    orderOf (3 : ZMod (7 ^ e)) = orderOf u := by rw [← huval, orderOf_units]
    _ = Nat.totient (7 ^ e) := by rw [huorder, ← hn, Nat.totient_prime_pow_succ hp n]; ring

end ENT_6_ex10
