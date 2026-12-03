/-
Copyright (c) 2026 Alexandre Linhares.
MIT licensed; see solutions/third_party/Wolstenholme-LICENSE.txt.
Proof support adapted from ARGO-LABORATORY/Wolstenholme_1862,
commit faed4b4abac78b0549921fc9dc5c801bebc43b29, sections 1–3.
https://github.com/ARGO-LABORATORY/Wolstenholme_1862/tree/faed4b4abac78b0549921fc9dc5c801bebc43b29
-/
import Mathlib
set_option maxHeartbeats 1200000
namespace WolstenholmeProof
open Finset
/-- The sum over {1,...,p-1} (as naturals cast to ZMod p) equals the sum
over all nonzero elements of ZMod p. -/
private lemma sum_Icc_eq_sum_erase_zero {p : Nat} [hp : Fact (Nat.Prime p)] (k : Nat) :
    ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)) ^ k =
    ∑ x ∈ univ.erase (0 : ZMod p), x ^ k := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  apply sum_nbij (fun (j : ℕ) => ((j : ℕ) : ZMod p))
  · intro j hj
    have hj' := mem_Icc.mp hj
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h; rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have hj₁' := mem_Icc.mp hj₁; have hj₂' := mem_Icc.mp hj₂
    have := congr_arg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast,
         Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro x hx
    have hx' := (mem_erase.mp hx).1
    exact ⟨ZMod.val x,
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun hv =>
        hx' ((ZMod.val_eq_zero x).mp hv)),
        Nat.le_sub_one_of_lt (ZMod.val_lt x)⟩,
      ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

-- ═══════════════════════════════════════════════════════════════
-- §2. Power sum vanishing in ZMod p and ℤ
-- ═══════════════════════════════════════════════════════════════

/-- In ZMod p (p prime), ∑_{j=1}^{p-1} j^k = 0 for 1 ≤ k ≤ p-2.
Proof: multiply by g^k - 1 where g is a primitive root; the sum is
invariant under x ↦ g·x (a permutation of ZMod p), so (g^k-1)·S = 0,
and g^k ≠ 1 since orderOf g = p-1 doesn't divide k. -/
lemma sum_pow_Icc_zmod_eq_zero {p : Nat} [hp : Fact (Nat.Prime p)] (k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)) ^ k = 0 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [sum_Icc_eq_sum_erase_zero k]
  have hsplit : ∑ x : ZMod p, x ^ k =
      (0 : ZMod p) ^ k + ∑ x ∈ univ.erase (0 : ZMod p), x ^ k :=
    (add_sum_erase _ _ (mem_univ 0)).symm
  rw [zero_pow (by omega), zero_add] at hsplit
  rw [← hsplit]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    have hall : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
      intro x; obtain ⟨n, hn⟩ := hg x; exact ⟨n, by exact_mod_cast hn⟩
    rw [orderOf_eq_card_of_forall_mem_zpowers hall,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hgk_ne : g ^ k ≠ 1 := by
    intro h; have := orderOf_dvd_of_pow_eq_one h; rw [hord] at this
    have : p - 1 ≤ k := Nat.le_of_dvd (by omega) this; omega
  have hgvk_sub_ne : (g : ZMod p) ^ k - 1 ≠ 0 := by
    intro h; apply hgk_ne; ext; rw [Units.val_pow_eq_pow_val, Units.val_one, sub_eq_zero.mp h]
  have hperm : Function.Bijective ((g : ZMod p) * ·) :=
    (mul_left_surjective₀ (Units.ne_zero g)).bijective_of_finite
  have hshift : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [mul_sum]; simp_rw [← mul_pow]
    exact sum_equiv (Equiv.ofBijective _ hperm) (by intro _; simp) (by intro _ _; rfl)
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left hgvk_sub_ne

/-- p divides ∑_{j=1}^{p-1} j^k in ℤ, for 1 ≤ k ≤ p-2 and prime p. -/
lemma sum_pow_dvd (p : Nat) (hp : Nat.Prime p) (k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    (p : ℤ) ∣ ∑ j ∈ Icc 1 (p - 1), ((j : ℤ)) ^ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  push_cast
  exact sum_pow_Icc_zmod_eq_zero k hk1 hk2

-- ═══════════════════════════════════════════════════════════════
-- §3. Wolstenholme harmonic sum — p² | ∑ (p-1)!/j for p ≥ 5
-- ═══════════════════════════════════════════════════════════════

private lemma sum_invol_reindex (p : Nat) (hp5 : p ≥ 5) (f : ℕ → ℤ) :
    ∑ j ∈ Icc 1 (p - 1), f (p - j) =
    ∑ j ∈ Icc 1 (p - 1), f j := by
  apply sum_nbij (fun j => p - j)
  · intro j hj; rw [mem_Icc] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ (h : p - j₁ = p - j₂)
    simp only [coe_Icc, Set.mem_Icc] at hj₁ hj₂; omega
  · intro j hj; simp only [coe_Icc, Set.mem_Icc, Set.mem_image] at hj ⊢
    exact ⟨p - j, by omega, by omega⟩
  · intro j hj; rfl

lemma harmonic_sum_dvd_sq (p : Nat) (hp : Nat.Prime p) (hp5 : p ≥ 5) :
    (p : ℤ) ^ 2 ∣ ∑ j ∈ Icc 1 (p - 1),
      ∏ k ∈ (Icc 1 (p - 1)).erase j, (k : ℤ) := by
  set s := Icc 1 (p - 1)
  set f : ℕ → ℤ := fun j => ∏ k ∈ s.erase j, (k : ℤ)
  set P : ℤ := ∏ k ∈ s, (k : ℤ)
  -- Step 1: 2·S₁ = ∑(f j + f(p-j)) via the involution j ↦ p-j
  have h_reindex : ∑ j ∈ s, f (p - j) = ∑ j ∈ s, f j := sum_invol_reindex p hp5 f
  have h_2S : 2 * ∑ j ∈ s, f j = ∑ j ∈ s, (f j + f (p - j)) := by
    rw [sum_add_distrib, h_reindex, two_mul]
  -- Step 2: p | each (f j + f(p-j)) via pairing identity + coprimality
  have h_p_dvd_pair : ∀ j ∈ s, (p : ℤ) ∣ (f j + f (p - j)) := by
    intro j hj
    have hj' := mem_Icc.mp hj
    have hpj : p - j ∈ s := mem_Icc.mpr (by omega)
    have h1 : (j : ℤ) * f j = P := mul_prod_erase s (fun k => (k : ℤ)) hj
    have h2 : ((p : ℤ) - j) * f (p - j) = P := by
      rw [← show ((p - j : ℕ) : ℤ) = (p : ℤ) - (j : ℤ) from by omega]
      exact mul_prod_erase s (fun k => (k : ℤ)) hpj
    have hpair : (j : ℤ) * ((p : ℤ) - j) * (f j + f (p - j)) = (p : ℤ) * P := by
      nlinarith [h1, h2]
    have hcop : IsCoprime ((j : ℤ) * ((p : ℤ) - j)) (p : ℤ) := by
      rw [show (j : ℤ) * ((p : ℤ) - j) = ((j * (p - j) : ℕ) : ℤ) from by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ p)]]
      exact_mod_cast (by
        apply Nat.Coprime.mul_left
        · exact (hp.coprime_iff_not_dvd.mpr (fun h =>
            absurd (Nat.le_of_dvd (by omega) h) (by omega))).symm
        · exact (hp.coprime_iff_not_dvd.mpr (fun h =>
            absurd (Nat.le_of_dvd (by omega) h) (by omega))).symm
        : Nat.Coprime (j * (p - j)) p).isCoprime
    exact hcop.symm.dvd_of_dvd_mul_left ⟨P, by linarith⟩
  -- Step 3: 2·S₁ = p · G for some G
  obtain ⟨G, hG⟩ : (p : ℤ) ∣ 2 * ∑ j ∈ s, f j := h_2S ▸ dvd_sum h_p_dvd_pair
  -- Step 4: p | G (the mathematical heart — G ≡ -P·∑j^{p-3} ≡ 0 mod p)
  have h_p_dvd_G : (p : ℤ) ∣ G := by
    set Q : ℕ → ℤ := fun j => (f j + f (p - j)) / (p : ℤ)
    have hQ_exact : ∀ j ∈ s, (p : ℤ) * Q j = f j + f (p - j) := by
      intro j hj
      show (p : ℤ) * ((f j + f (p - j)) / (p : ℤ)) = f j + f (p - j)
      rw [mul_comm]; exact Int.ediv_mul_cancel (h_p_dvd_pair j hj)
    have h_sum_Q : (p : ℤ) * G = (p : ℤ) * ∑ j ∈ s, Q j := by
      rw [← hG, h_2S]
      rw [show ∑ j ∈ s, (f j + f (p - j)) = ∑ j ∈ s, (p : ℤ) * Q j from
        sum_congr rfl (fun j hj => (hQ_exact j hj).symm)]
      rw [← mul_sum]
    have hG_eq : G = ∑ j ∈ s, Q j :=
      mul_left_cancel₀ (show (p : ℤ) ≠ 0 from by exact_mod_cast hp.ne_zero) h_sum_Q
    have hQ_rel : ∀ j ∈ s, (j : ℤ) * ((p : ℤ) - j) * Q j = P := by
      intro j hj
      have hj' := mem_Icc.mp hj
      have hpj : p - j ∈ s := mem_Icc.mpr (by omega)
      have h1 : (j : ℤ) * f j = P := mul_prod_erase s (fun k => (k : ℤ)) hj
      have h2 : ((p : ℤ) - j) * f (p - j) = P := by
        rw [← show ((p - j : ℕ) : ℤ) = (p : ℤ) - (j : ℤ) from by omega]
        exact mul_prod_erase s (fun k => (k : ℤ)) hpj
      have hpQ := (hQ_exact j hj).symm
      have hpair : (j : ℤ) * ((p : ℤ) - j) * ((p : ℤ) * Q j) = (p : ℤ) * P := by
        rw [← hpQ]; nlinarith [h1, h2]
      exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 from by exact_mod_cast hp.ne_zero)
        (by linarith)
    rw [hG_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hP_fact : P = ((p - 1).factorial : ℤ) := by
      show ∏ k ∈ Icc 1 (p - 1), (k : ℤ) = ((p - 1).factorial : ℤ)
      suffices h : ∀ n : ℕ, (Nat.factorial n : ℤ) = ∏ k ∈ Icc 1 n, (k : ℤ) from
        (h _).symm
      intro n; induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, ih,
          show Icc 1 (m + 1) = cons (m + 1) (Icc 1 m) (by simp) from by
            ext x; simp [mem_Icc]; omega,
          prod_cons]
    have hP_wilson : ((P : ℤ) : ZMod p) = -1 := by
      rw [hP_fact]; push_cast; exact ZMod.wilsons_lemma p
    have hj_ne_zero : ∀ j ∈ s, ((j : ℤ) : ZMod p) ≠ 0 := by
      intro j hj
      have hj' := mem_Icc.mp hj
      rw [Ne, Int.cast_natCast, CharP.cast_eq_zero_iff (ZMod p) p]
      intro hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hQ_zmod : ∀ j ∈ s, ((Q j : ℤ) : ZMod p) = ((j : ℤ) : ZMod p) ^ (p - 3) := by
      intro j hj
      have hj' := mem_Icc.mp hj
      have hrel := hQ_rel j hj
      have hcast : ((j : ℤ) : ZMod p) * (((p : ℤ) - (j : ℤ)) : ZMod p) * ((Q j : ℤ) : ZMod p) =
          ((P : ℤ) : ZMod p) := by
        have := congr_arg (Int.cast : ℤ → ZMod p) hrel
        push_cast at this ⊢; exact this
      have hp_cast : ((p : ℤ) : ZMod p) = 0 := by simp
      rw [show ((p : ℤ) - (j : ℤ) : ZMod p) = -(((j : ℤ) : ZMod p)) from by
        push_cast; simp] at hcast
      rw [hP_wilson] at hcast
      have h1 : ((j : ℤ) : ZMod p) ^ 2 * ((Q j : ℤ) : ZMod p) = 1 := by
        have : -(((j : ℤ) : ZMod p) ^ 2 * ((Q j : ℤ) : ZMod p)) = -1 := by
          have := hcast; ring_nf at this ⊢; exact this
        exact neg_eq_iff_eq_neg.mp this |>.symm ▸ neg_neg 1
      have hj_ne := hj_ne_zero j hj
      have key : ((j : ℤ) : ZMod p) ^ 2 * ((j : ℤ) : ZMod p) ^ (p - 3) = 1 := by
        rw [← pow_add, show 2 + (p - 3) = p - 1 from by omega, Int.cast_natCast]
        exact ZMod.pow_card_sub_one_eq_one (by rwa [Int.cast_natCast] at hj_ne)
      exact mul_left_cancel₀ (pow_ne_zero 2 hj_ne) (h1.trans key.symm)
    rw [Int.cast_sum]
    rw [show (∑ j ∈ s, ((Q j : ℤ) : ZMod p)) = ∑ j ∈ s, ((j : ℤ) : ZMod p) ^ (p - 3) from
      sum_congr rfl hQ_zmod]
    push_cast
    exact sum_pow_Icc_zmod_eq_zero (p - 3) (by omega) (by omega)
  -- Step 5: p² | 2·S₁, then gcd(2,p)=1 gives p² | S₁
  have h_p2_dvd_2S : (p : ℤ) ^ 2 ∣ 2 * ∑ j ∈ s, f j :=
    hG ▸ by rw [sq]; exact mul_dvd_mul_left (p : ℤ) h_p_dvd_G
  exact (by
    exact_mod_cast (by rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr (fun h =>
      by have := Nat.le_of_dvd (by omega) h; omega) : Nat.Coprime 2 p).isCoprime.pow_right
    : IsCoprime (2 : ℤ) ((p : ℤ) ^ 2)).symm.dvd_of_dvd_mul_left h_p2_dvd_2S



lemma harmonic_num_dvd_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ)^2 ∣ (∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / k).num := by
  let s := Icc 1 (p - 1)
  let P : ℤ := ∏ k ∈ s, (k : ℤ)
  let S : ℤ := ∑ j ∈ s, ∏ k ∈ s.erase j, (k : ℤ)
  let H : ℚ := ∑ k ∈ s, (1 : ℚ) / k
  have hPS : (P : ℚ) * H = S := by
    dsimp [H, S]
    rw [mul_sum, Int.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (mem_Icc.mp hj).1
      exact_mod_cast (show j ≠ 0 by omega)
    have hmul : (j : ℚ) * (∏ k ∈ s.erase j, (k : ℤ) : ℤ) = P := by
      exact_mod_cast (mul_prod_erase s (fun k => (k : ℤ)) hj)
    field_simp
    linarith
  have hrel : P * H.num = S * (H.den : ℤ) := by
    have h := congrArg (fun x : ℚ => x * H.den) hPS
    rw [← H.num_div_den] at h
    have hd : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_ne_zero
    field_simp at h
    have h' : P * H.num = (H.den : ℤ) * S := by exact_mod_cast h
    simpa [mul_comm] using h'
  have hcop : IsCoprime (p : ℤ) P := by
    apply IsCoprime.prod_right
    intro j hj
    have hjb := mem_Icc.mp hj
    exact_mod_cast (hp.coprime_iff_not_dvd.mpr (by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega)).isCoprime
  have hd : (p : ℤ)^2 ∣ S := harmonic_sum_dvd_sq p hp hp5
  exact (hcop.pow_left).dvd_of_dvd_mul_left (hrel.symm ▸ dvd_mul_of_dvd_left hd _)

end WolstenholmeProof
/- @problem
id:          NT-0256
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_4_3.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/266
upstream:
reviewed_by:
defects:
-/


namespace JonesJones_Ex_4_3



open scoped BigOperators


/-! ### Exercise 4.3 -/
namespace ENT_4_ex3

/-- (J&J, Ex 4.3, first part)
"Prove that if $p$ is an odd prime then the numerator of the rational number
$r = 1 + \frac12 + \frac13 + \cdots + \frac{1}{p-1}$ (in reduced form) is
divisible by $p$."

`Rat.num` is the numerator of the reduced form. -/
theorem statement_a (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
    (p : ℤ) ∣ (∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k).num := by
  by_cases hp3 : p = 3
  · subst p
    norm_num [Finset.sum_Icc_succ_top]
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hodd
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hd := WolstenholmeProof.harmonic_num_dvd_sq p hp (by have := hp.two_le; omega)
  exact dvd_trans (dvd_pow_self (p : ℤ) (by norm_num : 2 ≠ 0)) hd

/-- (J&J, Ex 4.3, second part)
"…prove that if $p > 3$ then it is divisible by $p^2$ (Wolstenholme's
Theorem)." -/
theorem statement_b (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    (p : ℤ) ^ 2 ∣ (∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k).num := by
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  exact WolstenholmeProof.harmonic_num_dvd_sq p hp (by omega)

end ENT_4_ex3

end JonesJones_Ex_4_3
