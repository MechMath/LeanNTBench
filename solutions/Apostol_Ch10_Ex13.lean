/- @problem
id:          NT-0050
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch10_Ex13.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/59
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.13 -/
namespace Apostol_Ch10_Ex13

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 13.  Let `p` be an odd prime.  For `(h, p) = 1` put
`S(h) = {hⁿ : 1 ≤ n ≤ p-1, (n, p-1) = 1}`.  (If `h` is a primitive root of `p`
the numbers in `S(h)` are distinct mod `p` — they are in fact the primitive
roots of `p`.)  Then there exists an integer `h`, *not* a primitive root of `p`,
such that the numbers in `S(h)` are distinct mod `p` if, and only if,
`p ≡ 3 (mod 4)`.

The distinctness of `S(h)` is expressed as: for exponents `n₁, n₂` in the index
set `{1 ≤ n ≤ p-1 : (n, p-1) = 1}`, `h^{n₁} ≡ h^{n₂} (mod p)` forces `n₁ = n₂`.

In LaTeX: `\bigl(\exists h,\ (h,p)=1,\ h \text{ not a primitive root of } p,\
S(h) \text{ distinct mod } p\bigr) \iff p \equiv 3 \pmod 4`.

(Apostol Ch.10, Ex. 13) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ (h : ℕ) (hcop : Nat.Coprime h p),
        (¬ IsPrimitiveRootMod p h hcop) ∧
        (∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ p - 1 → Nat.Coprime n₁ (p - 1) →
          1 ≤ n₂ → n₂ ≤ p - 1 → Nat.Coprime n₂ (p - 1) →
          h ^ n₁ ≡ h ^ n₂ [MOD p] → n₁ = n₂)) ↔
      p ≡ 3 [MOD 4] := by
  classical
  have hp1 : 1 < p := hp.one_lt
  let N := p - 1
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNgt1 : 1 < N := by
    dsimp [N]
    rcases hodd with ⟨k, hk⟩
    omega
  have hNne : N ≠ 0 := hNpos.ne'
  letI : NeZero N := ⟨hNne⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (1 < N) := ⟨hNgt1⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = N := by
    dsimp [N]
    exact (Nat.prime_iff_card_units p).mp hp
  have hpow_mod (a : ℕ) (ha : Nat.Coprime a p) (i j : ℕ) :
      (ZMod.unitOfCoprime a ha) ^ i = (ZMod.unitOfCoprime a ha) ^ j ↔
        a ^ i ≡ a ^ j [MOD p] := by
    constructor
    · intro h
      have hv := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h
      have hc : ((a ^ i : ℕ) : ZMod p) = ((a ^ j : ℕ) : ZMod p) := by
        simpa [ZMod.coe_unitOfCoprime, Nat.cast_pow] using hv
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
    · intro h
      have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      apply Units.ext
      simpa [ZMod.coe_unitOfCoprime, Nat.cast_pow] using hc
  have hstrict_totient {d : ℕ} (hd : d ∣ N) (hproper : d ≠ N)
      (hfour : 4 ∣ N) : d.totient < N.totient := by
    have hdpos : 0 < d := by
      by_contra hz
      have : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hz)
      subst d
      have hNzero : N = 0 := by simpa using hd
      exact hNne hNzero
    let k := N / d
    have hNk : N = d * k := by
      dsimp [k]
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel hd).symm
    have hkne : k ≠ 1 := by
      intro hk
      apply hproper
      simp [hNk, hk]
    have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd hNpos hd) hdpos
    have hkgt : 1 < k := by omega
    by_cases hk2 : k = 2
    · have hN2 : N = 2 * d := by rw [hNk, hk2, Nat.mul_comm]
      have hdEven : 2 ∣ d := by
        have : 2 * 2 ∣ 2 * d := by simpa [hN2] using hfour
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
      rw [hN2, Nat.totient_mul_of_prime_of_dvd Nat.prime_two hdEven]
      have hdphi : 0 < d.totient := Nat.totient_pos.mpr hdpos
      omega
    · have hkphi : 1 < k.totient := by
        have hkphiPos : 0 < k.totient := Nat.totient_pos.mpr hkpos
        have hkphiNe : k.totient ≠ 1 := by
          intro heq
          have hcases := (Nat.totient_eq_one_iff).mp heq
          rcases hcases with h | h <;> omega
        omega
      have hsuper := Nat.totient_super_multiplicative d k
      rw [← hNk] at hsuper
      have hdphi : 0 < d.totient := Nat.totient_pos.mpr hdpos
      have hphi2 : d.totient < 2 * d.totient := by omega
      have hmul : 2 * d.totient ≤ d.totient * k.totient := by
        have hmul' := Nat.mul_le_mul_left d.totient (show 2 ≤ k.totient by omega)
        simpa [Nat.mul_comm d.totient 2] using hmul'
      exact lt_of_lt_of_le hphi2 (hmul.trans hsuper)
  constructor
  · rintro ⟨h, hcop, hnotprim, hdistinct⟩
    by_contra hnot3
    have hNfour : 4 ∣ N := by
      dsimp [N]
      have hmod : p % 4 ≠ 3 := by
        intro hh
        apply hnot3
        simpa [Nat.ModEq] using hh
      have hpmod : p % 4 = 1 := by
        have hpodd' : p % 2 = 1 := (Nat.odd_iff).mp hodd
        omega
      omega
    let U := ZMod.unitOfCoprime h hcop
    let d := orderOf U
    have hddiv : d ∣ N := by
      change orderOf U ∣ N
      rw [← hcard]
      exact orderOf_dvd_card
    have hdne : d ≠ N := by
      intro heq
      apply hnotprim
      change expMod p h hcop = Nat.totient p
      dsimp [expMod]
      simpa [d, N, Nat.totient_prime hp] using heq
    have hdpos : 0 < d := by dsimp [d]; exact orderOf_pos U
    letI : NeZero d := ⟨hdpos.ne'⟩
    have hredinj : Function.Injective
        (Units.map ((ZMod.castHom (n := N) (m := d) hddiv (ZMod d)).toMonoidHom)) := by
      intro a b hab
      have hred : (a.val.val : ZMod d) = (b.val.val : ZMod d) := by
        have hc := congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) hab
        change ((ZMod.castHom hddiv (ZMod d)) a.val) =
          ((ZMod.castHom hddiv (ZMod d)) b.val) at hc
        rw [ZMod.castHom_apply, ZMod.cast_eq_val,
          ZMod.castHom_apply, ZMod.cast_eq_val] at hc
        exact hc
      have hcongd : a.val.val ≡ b.val.val [MOD d] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hred
      have hpow : U ^ a.val.val = U ^ b.val.val := by
        rcases le_total a.val.val b.val.val with hab' | hba'
        · have hdiv : d ∣ b.val.val - a.val.val :=
            (Nat.modEq_iff_dvd' hab').mp hcongd
          have hone : U ^ (b.val.val - a.val.val) = 1 :=
            (orderOf_dvd_iff_pow_eq_one).mp hdiv
          calc
            U ^ a.val.val = U ^ a.val.val * U ^ (b.val.val - a.val.val) := by
              rw [hone]
              simp
            _ = U ^ (a.val.val + (b.val.val - a.val.val)) := by rw [← pow_add]
            _ = U ^ b.val.val := by
              congr 1
              calc
                a.val.val + (b.val.val - a.val.val) =
                    (b.val.val - a.val.val) + a.val.val := Nat.add_comm _ _
                _ = b.val.val := Nat.sub_add_cancel hab'
        · have hdiv : d ∣ a.val.val - b.val.val :=
            (Nat.modEq_iff_dvd' hba').mp hcongd.symm
          have hone : U ^ (a.val.val - b.val.val) = 1 :=
            (orderOf_dvd_iff_pow_eq_one).mp hdiv
          calc
            U ^ a.val.val = U ^ (b.val.val + (a.val.val - b.val.val)) := by
              congr 1
              calc
                a.val.val = (a.val.val - b.val.val) + b.val.val :=
                  (Nat.sub_add_cancel hba').symm
                _ = b.val.val + (a.val.val - b.val.val) := Nat.add_comm _ _
            _ = U ^ b.val.val * U ^ (a.val.val - b.val.val) := by rw [pow_add]
            _ = U ^ b.val.val := by rw [hone]; simp
      have hcongp : h ^ a.val.val ≡ h ^ b.val.val [MOD p] :=
        (hpow_mod h hcop _ _).mp hpow
      have hx := hdistinct a.val.val b.val.val
      have haunit : Nat.Coprime a.val.val N := by
        apply (ZMod.isUnit_iff_coprime _ _).mp
        rw [ZMod.natCast_zmod_val]
        exact a.isUnit
      have hbunit : Nat.Coprime b.val.val N := by
        apply (ZMod.isUnit_iff_coprime _ _).mp
        rw [ZMod.natCast_zmod_val]
        exact b.isUnit
      have hapos : 1 ≤ a.val.val := by
        have : a.val.val ≠ 0 := by
          intro hz
          have ha0 : (a.val : ZMod N) = 0 := (ZMod.val_eq_zero a.val).mp hz
          exact (Units.ne_zero a) ha0
        omega
      have hbpos : 1 ≤ b.val.val := by
        have : b.val.val ≠ 0 := by
          intro hz
          have hb0 : (b.val : ZMod N) = 0 := (ZMod.val_eq_zero b.val).mp hz
          exact (Units.ne_zero b) hb0
        omega
      have habound : a.val.val ≤ N := Nat.le_of_lt (ZMod.val_lt _)
      have hbbound : b.val.val ≤ N := Nat.le_of_lt (ZMod.val_lt _)
      have hxeq := hx hapos habound haunit hbpos hbbound hbunit hcongp
      apply Units.ext
      apply ZMod.val_injective
      exact hxeq
    have hcardle := Fintype.card_le_of_injective _ hredinj
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hcardle
    have hlt := hstrict_totient hddiv hdne hNfour
    omega
  · intro hmod
    have hpmod : p % 4 = 3 := by
      simpa [Nat.ModEq] using hmod
    let d := N / 2
    have hNdecomp : N = 2 * d := by
      dsimp [N, d]
      omega
    have hdodd : Odd d := by
      rw [Nat.odd_iff]
      have : N % 4 = 2 := by dsimp [N]; omega
      dsimp [d]
      omega
    have hNeven : 2 ∣ N := by omega
    haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let U := g ^ 2
    have horderG : orderOf g = N := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have horderU : orderOf U = d := by
      dsimp [U]
      rw [orderOf_pow, horderG]
      have hggcd : Nat.gcd N 2 = 2 := Nat.gcd_eq_right hNeven
      rw [hggcd, hNdecomp]
      simp [d]
    let h := U.val.val
    have hcop : Nat.Coprime h p := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rw [ZMod.natCast_zmod_val]
      exact U.isUnit
    have hU : ZMod.unitOfCoprime h hcop = U := by
      apply Units.ext
      simp [h, ZMod.coe_unitOfCoprime]
    have hnotprim : ¬ IsPrimitiveRootMod p h hcop := by
      intro hh
      have : d = N := by
        change expMod p h hcop = Nat.totient p at hh
        dsimp [expMod] at hh
        rw [hU, horderU, Nat.totient_prime hp] at hh
        exact hh
      have hsmall : d < N := by rw [hNdecomp]; omega
      omega
    refine ⟨h, hcop, hnotprim, ?_⟩
    intro n₁ n₂ hn₁ hn₁N hcn₁ hn₂ hn₂N hcn₂ hcong
    have hpow : U ^ n₁ = U ^ n₂ := by
      rw [← hU]
      exact (hpow_mod h hcop _ _).mpr hcong
    rcases le_total n₁ n₂ with hle | hle
    · have hdiffone : U ^ (n₂ - n₁) = 1 := by
        rw [pow_sub U hle, hpow]
        simp
      have hdvd : d ∣ n₂ - n₁ := by
        rw [← horderU]
        exact (orderOf_dvd_iff_pow_eq_one).mpr hdiffone
      have hn₁odd : Odd n₁ := (Nat.coprime_two_right).mp
        (Nat.Coprime.of_dvd_right hNeven hcn₁)
      have hn₂odd : Odd n₂ := (Nat.coprime_two_right).mp
        (Nat.Coprime.of_dvd_right hNeven hcn₂)
      have heven : 2 ∣ n₂ - n₁ := by
        apply Nat.dvd_of_mod_eq_zero
        have hn₁mod : n₁ % 2 = 1 := (Nat.odd_iff).mp hn₁odd
        have hn₂mod : n₂ % 2 = 1 := (Nat.odd_iff).mp hn₂odd
        omega
      have hcopd : Nat.Coprime d 2 := by
        exact (Nat.coprime_two_right).2 hdodd
      have hNdiv : N ∣ n₂ - n₁ := by
        rw [hNdecomp]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopd.symm heven hdvd
      have hdifflt : n₂ - n₁ < N := by omega
      have : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hNdiv hdifflt
      omega
    · have hdiffone : U ^ (n₁ - n₂) = 1 := by
        rw [pow_sub U hle, hpow.symm]
        simp
      have hdvd : d ∣ n₁ - n₂ := by
        rw [← horderU]
        exact (orderOf_dvd_iff_pow_eq_one).mpr hdiffone
      have hn₁odd : Odd n₁ := (Nat.coprime_two_right).mp
        (Nat.Coprime.of_dvd_right hNeven hcn₁)
      have hn₂odd : Odd n₂ := (Nat.coprime_two_right).mp
        (Nat.Coprime.of_dvd_right hNeven hcn₂)
      have heven : 2 ∣ n₁ - n₂ := by
        apply Nat.dvd_of_mod_eq_zero
        have hn₁mod : n₁ % 2 = 1 := (Nat.odd_iff).mp hn₁odd
        have hn₂mod : n₂ % 2 = 1 := (Nat.odd_iff).mp hn₂odd
        omega
      have hcopd : Nat.Coprime d 2 := by
        exact (Nat.coprime_two_right).2 hdodd
      have hNdiv : N ∣ n₁ - n₂ := by
        rw [hNdecomp]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopd.symm heven hdvd
      have hdifflt : n₁ - n₂ < N := by omega
      have : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hNdiv hdifflt
      omega

end Apostol_Ch10_Ex13
