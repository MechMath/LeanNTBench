import Mathlib

open scoped Classical

/-! ### Exercise 10.14 -/
namespace Apostol_Ch10_Ex14

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 14.  Let `m > 1` and let `p₁, …, p_k` be the distinct prime divisors
of `φ(m)`.  If `(g, m) = 1` then `g` is a primitive root of `m` if, and only if,
`g` does not satisfy any of the congruences `g^{φ(m)/pᵢ} ≡ 1 (mod m)`
(`i = 1, …, k`).

The set of distinct prime divisors of `φ(m)` is `(Nat.totient m).primeFactors`.

In LaTeX: for `(g,m)=1`, `g` is a primitive root of `m` `\iff`
`g^{\varphi(m)/p} \not\equiv 1 \pmod m` for every prime `p \mid \varphi(m)`.

(Apostol Ch.10, Ex. 14) -/
theorem statement (m : ℕ) (hm : 1 < m) (g : ℕ) (hcop : Nat.Coprime g m) :
    IsPrimitiveRootMod m g hcop ↔
      ∀ p ∈ (Nat.totient m).primeFactors,
        ¬ (g ^ (Nat.totient m / p) ≡ 1 [MOD m]) := by
  classical
  have hm0 : m ≠ 0 := by omega
  letI : NeZero m := ⟨hm0⟩
  let n := Nat.totient m
  let U := ZMod.unitOfCoprime g hcop
  have hn : 0 < n := (Nat.totient_pos).2 (by omega)
  have hn0 : n ≠ 0 := hn.ne'
  have hcard : Fintype.card (ZMod m)ˣ = n := by
    simpa [n] using (ZMod.card_units_eq_totient m)
  have hpow : U ^ n = 1 := by
    apply (orderOf_dvd_iff_pow_eq_one).mp
    rw [← hcard]
    exact orderOf_dvd_card
  have hmod_iff (k : ℕ) : U ^ k = 1 ↔ (g ^ k ≡ 1 [MOD m]) := by
    constructor
    · intro hk
      have hval : ((U ^ k : (ZMod m)ˣ) : ZMod m) = 1 := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) hk
      have hcast : ((g ^ k : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        simpa [U, ZMod.coe_unitOfCoprime, Nat.cast_pow] using hval
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    · intro hk
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
      apply Units.ext
      simpa [U, ZMod.coe_unitOfCoprime, Nat.cast_pow] using hcast
  constructor
  · intro hprim p hp hcong
    have horder : orderOf U = n := by
      change expMod m g hcop = Nat.totient m at hprim
      simpa [expMod, U, n] using hprim
    have hpinfo := Nat.mem_primeFactors.mp hp
    have hpprime : p.Prime := hpinfo.1
    have hpdiv : p ∣ n := hpinfo.2.1
    have hunitpow : U ^ (n / p) = 1 := (hmod_iff _).2 hcong
    have hdiv : n ∣ n / p := by
      rw [← horder]
      rw [← horder] at hunitpow
      exact (orderOf_dvd_iff_pow_eq_one).2 hunitpow
    have hle : n ≤ n / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hpdiv) hpprime.pos) hdiv
    exact (not_le_of_gt (Nat.div_lt_self hn hpprime.one_lt)) hle
  · intro hnot
    have hd : ∀ p : ℕ, p.Prime → p ∣ n → U ^ (n / p) ≠ 1 := by
      intro p hpprime hpdiv hpowp
      have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpprime, hpdiv, hn0⟩
      exact hnot p hpf ((hmod_iff _).mp hpowp)
    have horder : orderOf U = n := orderOf_eq_of_pow_and_pow_div_prime hn hpow hd
    change expMod m g hcop = Nat.totient m
    simpa [expMod, U, n] using horder

end Apostol_Ch10_Ex14
