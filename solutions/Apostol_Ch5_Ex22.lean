/- @problem
id:          NT-0033
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex22
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex22.lean
status:      staging
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/42
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 22 -/

namespace Apostol_Ch5_Ex22

private theorem half_factorial_sq (p q : ℕ) (hp : p.Prime)
    (hp1 : p ≡ 1 [MOD 4]) (hq : q = (p - 1) / 2) :
    (((q.factorial : ℕ) : ZMod p) ^ 2) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : p % 4 = 1 := hp1
  have hpq : p = 2 * q + 1 := by omega
  have hqe : Even q := by
    refine ⟨p / 4, ?_⟩
    omega
  have hfac : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hn : (∏ i ∈ Finset.Ico 1 p, i) = Nat.factorial (p - 1) := by
    simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp.ne_zero)] using
      (Finset.prod_Ico_id_eq_factorial (p - 1))
  have htot : (∏ i ∈ Finset.Ico 1 p, (i : ZMod p)) = -1 := by
    rw [← Finset.prod_natCast, hn]
    exact hfac
  have hsplit :
      (∏ i ∈ Finset.Ico 1 (q + 1), (i : ZMod p)) *
        (∏ i ∈ Finset.Ico (q + 1) p, (i : ZMod p)) =
      ∏ i ∈ Finset.Ico 1 p, (i : ZMod p) := by
    exact Finset.prod_Ico_consecutive _ (by omega) (by omega)
  have hlow : (∏ i ∈ Finset.Ico 1 (q + 1), (i : ZMod p)) =
      (q.factorial : ZMod p) := by
    rw [← Finset.prod_natCast, Finset.prod_Ico_id_eq_factorial]
  have hhigh :
      (∏ i ∈ Finset.Ico (q + 1) p, (i : ZMod p)) =
        (∏ i ∈ Finset.Ico 1 (q + 1), (-(i : ZMod p))) := by
    have hinterval : Finset.Ico (p + 1 - (q + 1)) (p + 1 - 1) =
        Finset.Ico (q + 1) p := by
      ext i
      simp only [Finset.mem_Ico]
      omega
    rw [← hinterval, ← Finset.prod_Ico_reflect (fun i : ℕ => (i : ZMod p)) 1
      (m := q + 1) (n := p) (by omega)]
    apply Finset.prod_congr rfl
    intro i hi
    have hiq : i < q + 1 := (Finset.mem_Ico.mp hi).2
    have hip : i ≤ p := by
      calc
        i ≤ q := Nat.le_of_lt_succ hiq
        _ ≤ p := by omega
    rw [Nat.cast_sub hip]
    simp
  have hnegprod :
      (∏ i ∈ Finset.Ico 1 (q + 1), (-(i : ZMod p))) =
        (-1 : ZMod p) ^ q * (∏ i ∈ Finset.Ico 1 (q + 1), (i : ZMod p)) := by
    calc
      _ = ∏ i ∈ Finset.Ico 1 (q + 1), ((-1 : ZMod p) * (i : ZMod p)) := by
        apply Finset.prod_congr rfl
        intro i hi
        ring
      _ = (∏ i ∈ Finset.Ico 1 (q + 1), (-1 : ZMod p)) *
          (∏ i ∈ Finset.Ico 1 (q + 1), (i : ZMod p)) := Finset.prod_mul_distrib
      _ = _ := by simp [Nat.card_Ico]
  have hqpow : (-1 : ZMod p) ^ q = 1 := by
    rcases hqe with ⟨k, rfl⟩
    simp
  rw [hhigh, hnegprod, hqpow] at hsplit
  rw [hlow, htot] at hsplit
  simpa [pow_two] using hsplit

/-- **Exercise 22 (a)** (Apostol Ch.5, Ex. 22a).
Let `p` be a prime, `p ≡ 1 (mod 4)`, let `q = (p-1)/2`, and let `a = q!`.
Prove that there exist positive integers `x` and `y` satisfying `0 < x < √p` and
`0 < y < √p` such that `a²x² − y² ≡ 0 (mod p)`. -/
theorem statement_a (p : ℕ) (hp : p.Prime) (hp1 : p ≡ 1 [MOD 4]) (q : ℕ)
    (hq : q = (p - 1) / 2) (a : ℤ) (ha : a = (q.factorial : ℤ)) :
    ∃ x y : ℤ, 0 < x ∧ (x : ℝ) < Real.sqrt p ∧ 0 < y ∧ (y : ℝ) < Real.sqrt p ∧
      a ^ 2 * x ^ 2 - y ^ 2 ≡ 0 [ZMOD (p : ℤ)] := by
  have hpmod : p % 4 ≠ 3 := by
    have : p % 4 = 1 := hp1
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) hpmod
  have hvu : v ^ 2 + u ^ 2 = p := by simpa [Nat.add_comm] using huv
  have huPos : 0 < u := by
    by_contra h
    have : u = 0 := by omega
    subst u
    have : p = v ^ 2 := by nlinarith [hvu]
    apply hp.not_isSquare
    exact ⟨v, by nlinarith⟩
  have hvPos : 0 < v := by
    by_contra h
    have : v = 0 := by omega
    subst v
    have : p = u ^ 2 := by nlinarith [hvu]
    apply hp.not_isSquare
    exact ⟨u, by nlinarith⟩
  have huvR : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast huv
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hvPos
  have huLt : (u : ℝ) < Real.sqrt p := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [huvR, hvR]
  have huR' : 0 < (u : ℝ) := by exact_mod_cast huPos
  have hvLt : (v : ℝ) < Real.sqrt p := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [huvR, huR']
  have hroot := half_factorial_sq p q hp hp1 hq
  have haeq : a = (q.factorial : ℤ) := ha
  have hcon : (a : ZMod p) ^ 2 = -1 := by
    rw [haeq]
    exact_mod_cast hroot
  have hrepr : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    have : ((u ^ 2 + v ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [huv]
      simp
    norm_cast at this ⊢
  refine ⟨(u : ℤ), (v : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast huPos
  · exact huLt
  · exact_mod_cast hvPos
  · exact hvLt
  · change (a ^ 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) % (p : ℤ) = 0 % (p : ℤ)
    have : ((a ^ 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hcon]
      calc
        _ = -((u : ZMod p) ^ 2 + (v : ZMod p) ^ 2) := by ring
        _ = 0 := by rw [hrepr]; ring
    rw [Int.zero_emod, ← Int.dvd_iff_emod_eq_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

/-- **Exercise 22 (b)** (Apostol Ch.5, Ex. 22b).
For the `x` and `y` in part (a), prove that `p = x² + y²`.  (This shows that every
prime `p ≡ 1 (mod 4)` is the sum of two squares.)

Formalization: we carry the part-(a) hypotheses on `p, q, a` and on the witnesses
`x, y` (positivity, the `< √p` bounds, and `a²x² − y² ≡ 0 (mod p)`), and conclude
`p = x² + y²`, faithfully tying the conclusion to "the `x` and `y` in part (a)". -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hp1 : p ≡ 1 [MOD 4]) (q : ℕ)
    (hq : q = (p - 1) / 2) (a : ℤ) (ha : a = (q.factorial : ℤ))
    (x y : ℤ) (hx0 : 0 < x) (hxlt : (x : ℝ) < Real.sqrt p)
    (hy0 : 0 < y) (hylt : (y : ℝ) < Real.sqrt p)
    (hcong : a ^ 2 * x ^ 2 - y ^ 2 ≡ 0 [ZMOD (p : ℤ)]) :
    (p : ℤ) = x ^ 2 + y ^ 2 := by
  have hroot := half_factorial_sq p q hp hp1 hq
  have hcon : (a : ZMod p) ^ 2 = -1 := by
    rw [ha]
    exact_mod_cast hroot
  have hdiv : (p : ℤ) ∣ a ^ 2 * x ^ 2 - y ^ 2 := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    simpa [Int.ModEq] using hcong
  have hsumMod : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have hZ : ((a ^ 2 * x ^ 2 - y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
    have heq : (a : ZMod p) ^ 2 * (x : ZMod p) ^ 2 - (y : ZMod p) ^ 2 = 0 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow] using hZ
    have hneg : -((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
      calc
        _ = (a : ZMod p) ^ 2 * (x : ZMod p) ^ 2 - (y : ZMod p) ^ 2 := by
          rw [hcon]
          ring
        _ = 0 := heq
    exact neg_eq_zero.mp hneg
  have hsumDiv : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hsumMod
  have hx2 : x ^ 2 < (p : ℤ) := by
    have hxR : (x : ℝ) ^ 2 < (p : ℝ) := by
      have hx0R : 0 ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hx0)
      have hsqrt0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      have hsq := (sq_lt_sq₀ hx0R hsqrt0).2 hxlt
      simpa [Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))] using hsq
    exact_mod_cast hxR
  have hy2 : y ^ 2 < (p : ℤ) := by
    have hyR : (y : ℝ) ^ 2 < (p : ℝ) := by
      have hy0R : 0 ≤ (y : ℝ) := by exact_mod_cast (le_of_lt hy0)
      have hsqrt0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      have hsq := (sq_lt_sq₀ hy0R hsqrt0).2 hylt
      simpa [Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))] using hsq
    exact_mod_cast hyR
  have hsumPos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsumLt : x ^ 2 + y ^ 2 < 2 * (p : ℤ) := by omega
  rcases hsumDiv with ⟨k, hk⟩
  have hkone : k = 1 := by
    rw [hk] at hsumPos hsumLt
    nlinarith [hp.pos]
  rw [hkone] at hk
  simpa [mul_one] using hk.symm

/-- **Exercise 22 (c)** (Apostol Ch.5, Ex. 22c).
Prove that no prime `p ≡ 3 (mod 4)` is the sum of two squares. -/
theorem statement_c (p : ℕ) (hp : p.Prime) (hp3 : p ≡ 3 [MOD 4]) :
    ¬ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, hxy⟩
  have hsquare (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd z with he | ho
    · rcases he with ⟨k, rfl⟩
      left
      apply Int.dvd_iff_emod_eq_zero.mp
      refine ⟨k ^ 2, ?_⟩
      ring
    · right
      exact Int.sq_mod_four_eq_one_of_odd ho
  have hpmod : (p : ℤ) % 4 = 3 := by exact_mod_cast hp3
  have heq : (p : ℤ) % 4 = (x ^ 2 + y ^ 2) % 4 := congrArg (fun z : ℤ => z % 4) hxy
  rw [Int.add_emod] at heq
  rw [hpmod] at heq
  rcases hsquare x with hx | hx <;> rcases hsquare y with hy | hy
  all_goals rw [hx, hy] at heq <;> norm_num at heq

end Apostol_Ch5_Ex22
