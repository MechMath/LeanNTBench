/- @problem
id:          NT-0037
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex18
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex18.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/46
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex18

/-- The value of a Dirichlet character `χ` mod `k` at a natural number `n`. -/
noncomputable def chiVal {k : ℕ} (χ : DirichletCharacter ℂ k) (n : ℕ) : ℂ :=
  χ (n : ZMod k)

/-- Exercise 6.18 (a). Let `f` be a Dirichlet character mod `k`. If `k` is
squarefree, then `k` is the smallest positive period of `f`: `f` is periodic
mod `k`, and `k ∣ k'` for every period `k'`.

(Apostol Ch.6, Ex. 18a) -/
theorem statement_a {k : ℕ} (hk : 0 < k) (hsqfree : Squarefree k)
    (χ : DirichletCharacter ℂ k) :
    (∀ m n : ℕ, m ≡ n [MOD k] → chiVal χ m = chiVal χ n) ∧
      (∀ k' : ℕ, 0 < k' →
        (∀ m n : ℕ, m ≡ n [MOD k'] → chiVal χ m = chiVal χ n) →
        k ∣ k') := by
  constructor
  · intro m n hmn
    unfold chiVal
    congr 1
    exact (ZMod.natCast_eq_natCast_iff m n k).2 hmn
  · intro k' hk' hper
    have hprime : ∀ p, p.Prime → p ∣ k → p ∣ k' := by
      intro p hp hpk
      by_contra hpnot
      have hpdecomp : p * (k / p) = k := Nat.mul_div_cancel' hpk
      have hcop : p.Coprime (k / p) := by
        apply Nat.coprime_of_squarefree_mul
        simpa [hpdecomp] using hsqfree
      let a : ℕ := p - k' % p
      let crt := Nat.chineseRemainder hcop a 1
      let n : ℕ := crt
      have hrem_ne : k' % p ≠ 0 := by
        intro hz
        exact hpnot ((Nat.dvd_iff_mod_eq_zero).2 hz)
      have hrem_lt := Nat.mod_lt k' hp.pos
      have ha0 : 0 < a := by dsimp [a]; omega
      have hap : a < p := by dsimp [a]; omega
      have hnmodp : n % p = a := by
        have h := crt.property.1
        simpa [n, Nat.ModEq, Nat.mod_eq_of_lt hap] using h
      have hnmodd : n % (k / p) = 1 % (k / p) := by
        have h := crt.property.2
        simpa [n, Nat.ModEq] using h
      have hnk : n.Coprime k := by
        apply Nat.coprime_of_dvd
        intro q hq hqk hqn
        by_cases hqp : q = p
        · subst q
          have : n % p = 0 := (Nat.dvd_iff_mod_eq_zero).1 hqk
          rw [hnmodp] at this
          omega
        · have hqdiv : q ∣ k / p := by
            have hmul : q ∣ p * (k / p) := by rw [hpdecomp]; exact hqn
            rcases hq.dvd_mul.mp hmul with hq_p | hq_d
            · exact False.elim (hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 hq_p))
            · exact hq_d
          have hqterm : q ∣ (k / p) * (n / (k / p)) :=
            dvd_mul_of_dvd_left hqdiv _
          have hdpos : 0 < k / p := by
            apply Nat.pos_of_ne_zero
            intro h
            apply (ne_of_gt hk)
            rw [← hpdecomp, h]
            simp
          have hdgt : 1 < k / p := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hdpos hqdiv)
          have hneq : n = 1 % (k / p) + (k / p) * (n / (k / p)) := by
            have he := Nat.mod_add_div n (k / p)
            rw [hnmodd] at he
            omega
          rw [hneq] at hqk
          have hqone : q ∣ 1 := by
            have hqrem : q ∣ 1 % (k / p) := (Nat.dvd_add_left hqterm).1 hqk
            simpa [Nat.mod_eq_of_lt hdgt] using hqrem
          exact hq.not_dvd_one hqone
      have hpdiv : p ∣ n + k' := by
        have haeq : a + k' = p * (k' / p + 1) := by
          dsimp [a]
          have hdecomp := Nat.mod_add_div k' p
          calc
            p - k' % p + k' = (p - k' % p) + (k' % p + p * (k' / p)) := by
              congr 1
              exact hdecomp.symm
            _ = ((p - k' % p) + k' % p) + p * (k' / p) := by omega
            _ = p + p * (k' / p) := by rw [Nat.sub_add_cancel hrem_lt.le]
            _ = p * (k' / p + 1) := by rw [Nat.mul_add]; omega
        have hzero : (a + k') % p = 0 := by
          rw [haeq, Nat.mul_add]
          simp [Nat.mul_mod_right]
        have hnzero : (n + k') % p = 0 := by
          calc
            (n + k') % p = (n % p + k' % p) % p := Nat.add_mod n k' p
            _ = (a % p + k' % p) % p := by rw [hnmodp, Nat.mod_eq_of_lt hap]
            _ = (a + k') % p := (Nat.add_mod a k' p).symm
            _ = 0 := hzero
        exact (Nat.dvd_iff_mod_eq_zero).2 hnzero
      have hnonunit : ¬ IsUnit ((n + k' : ℕ) : ZMod k) := by
        rw [ZMod.isUnit_iff_coprime]
        intro h
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpdiv, hpk⟩) h
      have hunit : IsUnit (n : ZMod k) := (ZMod.isUnit_iff_coprime _ _).2 hnk
      have hval : χ (n : ZMod k) ≠ 0 := by
        rw [χ.toUnitHom_eq_char' hunit]
        exact (χ.toUnitHom hunit.unit).ne_zero
      have hzero : χ ((n + k' : ℕ) : ZMod k) = 0 := χ.map_nonunit hnonunit
      have heq : χ (n : ZMod k) = χ ((n + k' : ℕ) : ZMod k) := by
        simpa [chiVal] using hper n (n + k') (by simp [Nat.ModEq])
      exact hval (heq.trans hzero)
    have hfac : ∀ n : ℕ, Squarefree n → (∀ p, p.Prime → p ∣ n → p ∣ k') → n ∣ k' := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hsf hpr
        by_cases hn1 : n = 1
        · simp [hn1]
        have hn0 : n ≠ 0 := hsf.ne_zero
        have hnlt : 1 < n := by omega
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (ne_of_gt hnlt)
        have hpdecomp : p * (n / p) = n := Nat.mul_div_cancel' hpn
        have hcop : p.Coprime (n / p) := by
          apply Nat.coprime_of_squarefree_mul
          simpa [hpdecomp] using hsf
        have hsfdiv : Squarefree (n / p) := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpn)
        have hdivlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
        have hnby : n / p ∣ k' := ih (n / p) hdivlt hsfdiv (by
          intro q hq hqd
          exact hpr q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hpn)))
        have hpp : p ∣ k' := hpr p hp hpn
        have hmul : p * (n / p) ∣ k' := hcop.mul_dvd_of_dvd_of_dvd hpp hnby
        simpa [hpdecomp] using hmul
    exact hfac k hsqfree hprime

/-- Exercise 6.18 (b). Give an example of a Dirichlet character mod `k` for which
`k` is not the smallest positive period. (Existence: some modulus `k`, some
character `χ` mod `k`, and a smaller period `0 < k' < k` that is also a period
of `χ`.)

(Apostol Ch.6, Ex. 18b) -/
theorem statement_b :
    ∃ (k : ℕ) (_ : 0 < k) (χ : DirichletCharacter ℂ k) (k' : ℕ),
      0 < k' ∧ k' < k ∧
      (∀ m n : ℕ, m ≡ n [MOD k'] → chiVal χ m = chiVal χ n) := by
  refine ⟨4, by norm_num, 1, 2, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m n hmn
    have hodd : Odd m ↔ Odd n := by
      have hmod : m % 2 = n % 2 := by simpa [Nat.ModEq] using hmn
      constructor
      · intro hm
        rw [Nat.odd_iff] at hm ⊢
        rw [← hmod]
        exact hm
      · intro hn
        rw [Nat.odd_iff] at hn ⊢
        rw [hmod]
        exact hn
    have hc4 (x : ℕ) : x.Coprime 4 ↔ Odd x := by
      have hc2 : x.Coprime 4 ↔ x.Coprime 2 := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using
          (Nat.coprime_pow_right_iff (n := 2) (by norm_num) x 2)
      rw [hc2, Nat.coprime_two_right]
    have hu : IsUnit (m : ZMod 4) ↔ IsUnit (n : ZMod 4) := by
      rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime, hc4, hc4]
      exact hodd
    by_cases hm : IsUnit (m : ZMod 4)
    · have hn : IsUnit (n : ZMod 4) := hu.mp hm
      simp [chiVal, MulChar.one_apply hm, MulChar.one_apply hn]
    · have hn : ¬ IsUnit (n : ZMod 4) := fun h => hm (hu.mpr h)
      simp [chiVal, hm, hn, MulChar.map_nonunit]

end Apostol_Ch6_Ex18
