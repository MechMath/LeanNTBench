/- @problem
id:          NT-0133
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.7
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_7.lean
status:      in-review
targets:     prop_6_3_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/143
upstream:
reviewed_by:
defects:
-/
/- NT-0133: complete standalone proof of Brinon–Conrad Proposition 6.3.7.
Reuses the earlier NT0133 contributors' arithmetic and period-ring proofs,
identified by BEGIN/END source markers; the compact theta nonvanishing argument
is reused from the verified NT0110 standalone proof. The 2026-10-21 completion
proves general-base Tate H0 via Ax approximation and bounded trace projectors.
-/
import Mathlib
import Common.PAdicHodge.DeRhamStatement
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false


/- BEGIN NT0133GeneralCyclotomicScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

/-- The cyclotomic character of the actual completed algebraic closure action. -/
def generalCyclotomicCharacter :
    (Algebraic K ≃ₐ[K] Algebraic K) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Completed K) p).comp (completedGaloisHom K)

omit [Fact (‖(p : K)‖ < 1)] in theorem completedGaloisAut_rootOfUnity
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ)
    (z : Completed K) (hz : z ^ p ^ n = 1) :
    completedGaloisAut K σ z =
      z ^ ((generalCyclotomicCharacter K p σ).val.toZModPow n).val := by
  haveI : NeZero (p : Completed K) :=
    ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  haveI : ∀ i : ℕ, HasEnoughRootsOfUnity (Completed K) (p ^ i) :=
    fun _ => inferInstance
  exact cyclotomicCharacter.spec p (completedGaloisAut K σ) z hz

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133GeneralCyclotomicScratch -/


/- BEGIN NT0133CyclotomicRootNormScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

private theorem NT0133CyclotomicRootNormScratch_norm_geom_sum_le_one
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (z : C) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ i ∈ Finset.range m, z ^ i‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      ‖(∑ i ∈ Finset.range m, z ^ i) + z ^ m‖ ≤
          max ‖∑ i ∈ Finset.range m, z ^ i‖ ‖z ^ m‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by simp [hz, ih]

theorem norm_one_sub_pow_le
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (z : C) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖1 - z ^ m‖ ≤ ‖z - 1‖ := by
  rw [norm_sub_rev, ← geom_sum_mul z m, norm_mul]
  calc
    ‖∑ i ∈ Finset.range m, z ^ i‖ * ‖z - 1‖ ≤ 1 * ‖z - 1‖ :=
      mul_le_mul_of_nonneg_right (NT0133CyclotomicRootNormScratch_norm_geom_sum_le_one C z hz m) (norm_nonneg _)
    _ = ‖z - 1‖ := one_mul _

theorem primitive_prime_root_sub_one_norm_pow
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    [CharZero C] (p : ℕ) (hp : p.Prime)
    (z : C) (hz : IsPrimitiveRoot z p) :
    ‖z - 1‖ ^ (p - 1) = ‖(p : C)‖ := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hznorm : ‖z‖ = 1 := by
    have hh : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hp0).mp hh
  have hfac (k : ℕ) (hk : 1 ≤ k) (hkp : k < p) :
      ‖1 - z ^ k‖ = ‖z - 1‖ := by
    have hc : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
      intro hd
      exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) hkp)).symm
    obtain ⟨l, -, hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
    have hpow : (z ^ k) ^ l = z := by
      rw [← pow_mul, ← pow_mod_orderOf, ← hz.eq_orderOf, hl, pow_one]
    have hzknorm : ‖z ^ k‖ = 1 := by rw [norm_pow, hznorm, one_pow]
    apply le_antisymm
    · exact norm_one_sub_pow_le C z hznorm k
    · calc
        ‖z - 1‖ = ‖1 - (z ^ k) ^ l‖ := by rw [hpow, norm_sub_rev]
        _ ≤ ‖z ^ k - 1‖ := norm_one_sub_pow_le C (z ^ k) hzknorm l
        _ = ‖1 - z ^ k‖ := norm_sub_rev _ _
  have horder : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp0)
  have hz' : IsPrimitiveRoot z (p - 1 + 1) := by simpa [horder] using hz
  have hprod := hz'.prod_one_sub_pow_eq_order
  have hnormprod :
      ‖∏ k ∈ Finset.range (p - 1), (1 - z ^ (k + 1))‖ = ‖(p : C)‖ := by
    rw [hprod]
    norm_cast
    rw [horder]
  rw [norm_prod] at hnormprod
  have hterms :
      (∏ k ∈ Finset.range (p - 1), ‖1 - z ^ (k + 1)‖) =
        ∏ _k ∈ Finset.range (p - 1), ‖z - 1‖ := by
    apply Finset.prod_congr rfl
    intro k hk
    exact hfac (k + 1) (by omega) (by
      have := Finset.mem_range.mp hk
      omega)
  rw [hterms] at hnormprod
  simpa using hnormprod

theorem primitive_prime_square_root_sub_one_norm_gt
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    [CharZero C] (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (z : C) (hz : IsPrimitiveRoot z (p ^ 2)) :
    ‖(p : C)‖ < ‖z - 1‖ := by
  let r : ℝ := ‖(p : C)‖
  have hrpos : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr (by exact_mod_cast hp.ne_zero)
  have hrlt : r < 1 := hpnorm
  have hm2 : 3 ≤ p ^ 2 - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hsq : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hnzero : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hznorm : ‖z‖ = 1 := by
    have hh : ‖z‖ ^ (p ^ 2) = 1 := by
      rw [← norm_pow, hz.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hnzero).mp hh
  have hsum (m : ℕ) : ‖∑ i ∈ Finset.range m, z ^ i‖ ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖(∑ i ∈ Finset.range m, z ^ i) + z ^ m‖ ≤
            max ‖∑ i ∈ Finset.range m, z ^ i‖ ‖z ^ m‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := by simp [hznorm, ih]
  have hfactor (k : ℕ) : ‖1 - z ^ (k + 1)‖ ≤ ‖z - 1‖ := by
    rw [norm_sub_rev, ← geom_sum_mul z (k + 1), norm_mul]
    calc
      ‖∑ i ∈ Finset.range (k + 1), z ^ i‖ * ‖z - 1‖ ≤
          1 * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_right (hsum (k + 1)) (norm_nonneg _)
      _ = ‖z - 1‖ := one_mul _
  have horder : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnzero)
  have hz' : IsPrimitiveRoot z (p ^ 2 - 1 + 1) := by simpa [horder] using hz
  have hprod := hz'.prod_one_sub_pow_eq_order
  have hnormprod :
      ‖∏ k ∈ Finset.range (p ^ 2 - 1), (1 - z ^ (k + 1))‖ = r ^ 2 := by
    rw [hprod]
    norm_cast
    rw [horder]
    simp [r, norm_pow]
  by_contra hneg
  have hsmall : ‖z - 1‖ ≤ r := le_of_not_gt hneg
  have hbound : r ^ 2 ≤ r ^ (p ^ 2 - 1) := by
    rw [← hnormprod, norm_prod]
    calc
      ∏ k ∈ Finset.range (p ^ 2 - 1), ‖1 - z ^ (k + 1)‖ ≤
          ∏ _k ∈ Finset.range (p ^ 2 - 1), r := by
        apply Finset.prod_le_prod
        · intro k hk
          exact norm_nonneg _
        · intro k hk
          exact (hfactor k).trans hsmall
      _ = r ^ (p ^ 2 - 1) := by simp
  have hstrict : r ^ (p ^ 2 - 1) < r ^ 2 := by
    calc
      r ^ (p ^ 2 - 1) ≤ r ^ 3 :=
        pow_le_pow_of_le_one hrpos.le hrlt.le hm2
      _ = r ^ 2 * r := by ring
      _ < r ^ 2 * 1 := mul_lt_mul_of_pos_left hrlt (pow_pos hrpos 2)
      _ = r ^ 2 := by ring
  exact (not_le_of_gt hstrict) hbound

private theorem NT0133CyclotomicRootNormScratch_norm_sum_le_one
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    {α : Type*} (s : Finset α) (f : α → C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc
      ‖f a + ∑ i ∈ s, f i‖ ≤ max ‖f a‖ ‖∑ i ∈ s, f i‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hf a (Finset.mem_insert_self ..))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem NT0133CyclotomicRootNormScratch_norm_nat_cast_le_one
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (n : ℕ) : ‖(n : C)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private theorem NT0133CyclotomicRootNormScratch_norm_prime_pow_sub_one_le_max
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (x : C) (hx : ‖x‖ ≤ 1) :
    ‖(1 + x) ^ p - 1‖ ≤ max (‖x‖ ^ p) (‖(p : C)‖ * ‖x‖) := by
  let R : C := ∑ k ∈ Finset.Ioo 0 p,
    x ^ (p - k - 1) * ((p.choose k / p : ℕ) : C)
  have hR : ‖R‖ ≤ 1 := by
    apply NT0133CyclotomicRootNormScratch_norm_sum_le_one C
    intro k hk
    rw [norm_mul, norm_pow]
    calc
      ‖x‖ ^ (p - k - 1) * ‖((p.choose k / p : ℕ) : C)‖ ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
          (NT0133CyclotomicRootNormScratch_norm_nat_cast_le_one C _) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have heq : (1 + x) ^ p - 1 = x ^ p + (p : C) * x * R := by
    rw [add_pow_prime_eq hp (1 : C) x]
    simp only [one_pow, one_mul, R]
    ring
  rw [heq]
  calc
    ‖x ^ p + (p : C) * x * R‖ ≤ max ‖x ^ p‖ ‖(p : C) * x * R‖ :=
      IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max (‖x‖ ^ p) (‖(p : C)‖ * ‖x‖) := by
      rw [norm_pow, norm_mul, norm_mul]
      exact max_le_max le_rfl
        (by calc
          ‖(p : C)‖ * ‖x‖ * ‖R‖ ≤ ‖(p : C)‖ * ‖x‖ * 1 :=
            mul_le_mul_of_nonneg_left hR (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := mul_one _)

theorem norm_prime_pow_sub_one_eq
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (x : C) (hx : ‖x‖ ≤ 1)
    (hdom : ‖(p : C)‖ < ‖x‖ ^ (p - 1)) :
    ‖(1 + x) ^ p - 1‖ = ‖x‖ ^ p := by
  let R : C := ∑ k ∈ Finset.Ioo 0 p,
    x ^ (p - k - 1) * ((p.choose k / p : ℕ) : C)
  have hR : ‖R‖ ≤ 1 := by
    apply NT0133CyclotomicRootNormScratch_norm_sum_le_one C
    intro k hk
    rw [norm_mul, norm_pow]
    calc
      ‖x‖ ^ (p - k - 1) * ‖((p.choose k / p : ℕ) : C)‖ ≤
          1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
            (NT0133CyclotomicRootNormScratch_norm_nat_cast_le_one C _) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have heq : (1 + x) ^ p - 1 = x ^ p + (p : C) * x * R := by
    rw [add_pow_prime_eq hp (1 : C) x]
    simp only [one_pow, one_mul, R]
    ring
  have hrem : ‖(p : C) * x * R‖ < ‖x ^ p‖ := by
    rw [norm_mul, norm_mul, norm_pow]
    have hxp : 0 < ‖x‖ := by
      by_contra hn
      have hz : ‖x‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
      have hpone : 0 < p - 1 := by have := hp.two_le; omega
      rw [hz, zero_pow (ne_of_gt hpone)] at hdom
      exact (not_lt_of_ge (norm_nonneg _)) hdom
    calc
      ‖(p : C)‖ * ‖x‖ * ‖R‖ ≤ ‖(p : C)‖ * ‖x‖ * 1 :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖(p : C)‖ * ‖x‖ := mul_one _
      _ < ‖x‖ ^ (p - 1) * ‖x‖ := mul_lt_mul_of_pos_right hdom hxp
      _ = ‖x‖ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  rw [heq]
  have hle := IsUltrametricDist.norm_add_le_max (x ^ p) ((p : C) * x * R)
  have hrev := IsUltrametricDist.norm_add_le_max
    (x ^ p + (p : C) * x * R) (-(p : C) * x * R)
  have hge : ‖x ^ p‖ ≤ ‖x ^ p + (p : C) * x * R‖ := by
    have hh : (x ^ p + (p : C) * x * R) + (-(p : C) * x * R) = x ^ p := by ring
    have hn : ‖-(p : C) * x * R‖ = ‖(p : C) * x * R‖ := by
      calc
        ‖-(p : C) * x * R‖ = ‖-((p : C) * x * R)‖ := by congr 1; ring
        _ = _ := norm_neg _
    rw [hh, hn] at hrev
    by_contra hnot
    have hlt : ‖x ^ p + (p : C) * x * R‖ < ‖x ^ p‖ := lt_of_not_ge hnot
    have hmax : max ‖x ^ p + (p : C) * x * R‖ ‖(p : C) * x * R‖ < ‖x ^ p‖ :=
      max_lt hlt hrem
    exact (not_le_of_gt hmax) hrev
  rw [norm_pow] at hge
  apply le_antisymm _ hge
  calc
    ‖x ^ p + (p : C) * x * R‖ ≤ max ‖x ^ p‖ ‖(p : C) * x * R‖ := hle
    _ = ‖x‖ ^ p := by rw [max_eq_left_of_lt hrem, norm_pow]

theorem cyclotomic_root_norm_step
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (z w : C)
    (hw : ‖w‖ = 1) (hzw : w ^ p = z)
    (hz1 : ‖z - 1‖ ≤ ‖w - 1‖)
    (r₁ : ℝ) (hr₁pos : 0 < r₁) (hr₁lt : r₁ < 1)
    (hr₁pow : r₁ ^ (p - 1) = ‖(p : C)‖)
    (hzlarge : r₁ ≤ ‖z - 1‖) :
    r₁ < ‖w - 1‖ ∧ ‖z - 1‖ = ‖w - 1‖ ^ p := by
  let s := ‖w - 1‖
  have hsle : s ≤ 1 := by
    dsimp [s]
    calc
      ‖w - 1‖ ≤ max ‖w‖ ‖(-1 : C)‖ := by
        simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max w (-1)
      _ = 1 := by simp [hw]
  have hsp : 0 < s := lt_of_lt_of_le hr₁pos (hzlarge.trans hz1)
  have hpone : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hpowlt : r₁ ^ p < r₁ := by
    calc
      r₁ ^ p = r₁ * ‖(p : C)‖ := by
        rw [← hr₁pow]
        calc
          r₁ ^ p = r₁ ^ (p - 1 + 1) := by congr 1; omega
          _ = r₁ ^ (p - 1) * r₁ := pow_succ _ _
          _ = _ := mul_comm _ _
      _ < r₁ * 1 := mul_lt_mul_of_pos_left
        (by rw [← hr₁pow]; exact pow_lt_one₀ hr₁pos.le hr₁lt hpone) hr₁pos
      _ = r₁ := mul_one _
  have hslarge : r₁ < s := by
    by_contra hn
    have hseq : s = r₁ := le_antisymm (le_of_not_gt hn) (hzlarge.trans hz1)
    have hbound := NT0133CyclotomicRootNormScratch_norm_prime_pow_sub_one_le_max C p hp (w - 1) hsle
    have heq : (1 + (w - 1)) ^ p - 1 = z - 1 := by
      have hsimple : (1 : C) + (w - 1) = w := by ring
      rw [hsimple, hzw]
    rw [heq] at hbound
    have hh : max (s ^ p) (‖(p : C)‖ * s) = r₁ ^ p := by
      rw [hseq, ← hr₁pow]
      have hmul : r₁ ^ (p - 1) * r₁ = r₁ ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      rw [hmul, max_self]
    change ‖z - 1‖ ≤ max (s ^ p) (‖(p : C)‖ * s) at hbound
    rw [hh] at hbound
    exact (not_le_of_gt (lt_of_lt_of_le hpowlt hzlarge)) hbound
  have hdom : ‖(p : C)‖ < s ^ (p - 1) := by
    rw [← hr₁pow]
    exact pow_lt_pow_left₀ hslarge hr₁pos.le hpone
  refine ⟨hslarge, ?_⟩
  have h := norm_prime_pow_sub_one_eq C p hp (w - 1) hsle hdom
  simpa [hzw, s] using h

theorem cyclotomic_root_norm_recursion
    (C : Type*) [NontriviallyNormedField C] [IsUltrametricDist C]
    [CharZero C] (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (z : ℕ → C)
    (hprimitive : ∀ n, IsPrimitiveRoot (z (n + 1)) (p ^ (n + 1)))
    (hcompatible : ∀ n, z (n + 2) ^ p = z (n + 1)) :
    ∀ n, ‖z 1 - 1‖ ≤ ‖z (n + 1) - 1‖ ∧
      ‖z (n + 1) - 1‖ = ‖z (n + 2) - 1‖ ^ p := by
  let r₁ := ‖z 1 - 1‖
  have hr₁pos : 0 < r₁ := by
    dsimp [r₁]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr
      ((hprimitive 0).ne_one (by simpa using hp.one_lt)))
  have hr₁pow : r₁ ^ (p - 1) = ‖(p : C)‖ := by
    simpa [r₁] using primitive_prime_root_sub_one_norm_pow C p hp (z 1)
      (by simpa using hprimitive 0)
  have hr₁lt : r₁ < 1 := by
    by_contra hn
    have hpow : 1 ≤ r₁ ^ (p - 1) := one_le_pow₀ (le_of_not_gt hn)
    exact (not_le_of_gt (hr₁pow.trans_lt hpnorm)) hpow
  have hnorm (n : ℕ) : ‖z (n + 1)‖ = 1 := by
    have hz := (hprimitive n).pow_eq_one
    have he : ‖z (n + 1)‖ ^ (p ^ (n + 1)) = 1 := by
      rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).mp he
  have step (n : ℕ) (hlower : r₁ ≤ ‖z (n + 1) - 1‖) :
      r₁ < ‖z (n + 2) - 1‖ ∧
      ‖z (n + 1) - 1‖ = ‖z (n + 2) - 1‖ ^ p := by
    have hweak : ‖z (n + 1) - 1‖ ≤ ‖z (n + 2) - 1‖ := by
      rw [← hcompatible n]
      simpa only [norm_sub_rev] using
        norm_one_sub_pow_le C (z (n + 2)) (hnorm (n + 1)) p
    exact cyclotomic_root_norm_step C p hp _ _ (hnorm (n + 1))
      (hcompatible n) hweak r₁ hr₁pos hr₁lt hr₁pow hlower
  intro n
  induction n with
  | zero =>
    exact ⟨le_rfl, (step 0 le_rfl).2⟩
  | succ n ih =>
    have hs := step n ih.1
    exact ⟨hs.1.le, (step (n + 1) hs.1.le).2⟩

end LeanNTBench.PAdicHodge


/- END NT0133CyclotomicRootNormScratch -/


/- BEGIN solutions.ProofSupport.NT0133PeriodDomain: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Domain facts for the actual tilt and rational Witt vectors, used only
inside the proof of NT-0133. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

instance nt0133TiltDomain : IsDomain (Tilt C p) := by
  exact @PreTilt.isDomain C _ (Valued.v : Valuation C ℝ≥0) (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers _) p _ _

instance nt0133AInfDomain : IsDomain (AInf C p) := inferInstance

instance nt0133AInfInvertPDomain : IsDomain (AInfInvertP C p) := by
  apply IsLocalization.isDomain_localization
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))

/-- Any two actual generators of the rational theta kernel differ by a unit. -/
theorem nt0133ThetaGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated a.val b.val := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  exact a.property.symm.trans b.property

/-- Their images in the theta-adic completion still differ by a unit. -/
theorem nt0133CompletedGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated (toDeRhamPlus C p a.val) (toDeRhamPlus C p b.val) := by
  obtain ⟨u, hu⟩ := nt0133ThetaGeneratorsAssociated C p a b
  exact ⟨u.map (toDeRhamPlus C p), by
    simpa only [Units.coe_map, map_mul] using congrArg (toDeRhamPlus C p) hu⟩

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133PeriodDomain -/


/- BEGIN solutions.ProofSupport.NT0133ThetaKernelElement: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! A concrete, nonzero element in the kernel of Fontaine's actual theta map. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- The element `[p^flat] - p` of Fontaine's integral period ring. -/
def explicitThetaKernelElement : AInf C p :=
  WittVector.teichmuller p (tiltPreimage C p (p : Integers C)) - p

theorem theta_explicitThetaKernelElement :
    theta C p (explicitThetaKernelElement C p) = 0 := by
  simp [explicitThetaKernelElement, theta_teichmuller, sharp_tiltPreimage]

omit [IsAlgClosed C] in
private theorem NT0133ThetaKernelElement_solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero : sharp C p 0 = 0 := by
  change (Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)})) 0 = 0
  exact map_zero _

theorem explicitThetaKernelElement_ne_zero :
    explicitThetaKernelElement C p ≠ 0 := by
  intro h
  have hcoeff := congrArg (WittVector.constantCoeff (p := p) (R := Tilt C p)) h
  have hflat : tiltPreimage C p (p : Integers C) = 0 := by
    simpa [explicitThetaKernelElement, map_sub, map_natCast,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero] using hcoeff
  have hp : (p : Integers C) = 0 := by
    calc
      (p : Integers C) = sharp C p (tiltPreimage C p (p : Integers C)) :=
        (sharp_tiltPreimage C p _).symm
      _ = sharp C p 0 := congrArg (sharp C p) hflat
      _ = 0 := NT0133ThetaKernelElement_solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero C p
  exact (Fact.out : Valued.v (p : C) ≠ 0) (by simpa using congrArg Subtype.val hp)

/-- The explicit kernel element is primitive for the Witt-vector `p`-adic
filtration. This is stronger than nonvanishing after inverting `p`. -/
theorem explicitThetaKernelElement_not_mem_span_p :
    explicitThetaKernelElement C p ∉
      Ideal.span {(p : AInf C p)} := by
  intro hmem
  have hcoeff := (WittVector.mem_span_p_iff_coeff_zero_eq_zero
    (explicitThetaKernelElement C p)).mp hmem
  change (WittVector.constantCoeff (p := p) (R := Tilt C p))
    (explicitThetaKernelElement C p) = 0 at hcoeff
  have hflat : tiltPreimage C p (p : Integers C) = 0 := by
    simpa [explicitThetaKernelElement, map_sub, map_natCast,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero] using hcoeff
  have hp : (p : Integers C) = 0 := by
    calc
      (p : Integers C) = sharp C p (tiltPreimage C p (p : Integers C)) :=
        (sharp_tiltPreimage C p _).symm
      _ = sharp C p 0 := congrArg (sharp C p) hflat
      _ = 0 := NT0133ThetaKernelElement_solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero C p
  exact (Fact.out : Valued.v (p : C) ≠ 0) (by simpa using congrArg Subtype.val hp)

/-- The same concrete element, now in the rational period ring. -/
def explicitThetaQKernelElement : AInfInvertP C p :=
  algebraMap (AInf C p) (AInfInvertP C p) (explicitThetaKernelElement C p)

theorem thetaQ_explicitThetaQKernelElement :
    thetaQ C p (explicitThetaQKernelElement C p) = 0 := by
  unfold explicitThetaQKernelElement thetaQ
  rw [IsLocalization.Away.lift_eq]
  simp [theta_explicitThetaKernelElement]

theorem explicitThetaQKernelElement_ne_zero :
    explicitThetaQKernelElement C p ≠ 0 := by
  have hj : Function.Injective
      (algebraMap (AInf C p) (AInfInvertP C p)) := by
    apply IsLocalization.injective (M := Submonoid.powers (p : AInf C p))
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))
  intro h
  apply explicitThetaKernelElement_ne_zero C p
  apply hj
  exact h.trans (map_zero _).symm

theorem explicitThetaQKernelElement_mem_ker :
    explicitThetaQKernelElement C p ∈ RingHom.ker (thetaQ C p) :=
  thetaQ_explicitThetaQKernelElement C p

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133ThetaKernelElement -/


/- BEGIN solutions.ProofSupport.NT0133TiltReductionKernel: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Valuation facts for the concrete `p^flat` used in the theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
local instance : Algebra (Integers C) C :=
  ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra

private def NT0133TiltReductionKernel_pRoot : Integers C := integerRootTower C p (p : Integers C) 1

private theorem NT0133TiltReductionKernel_pRoot_pow : NT0133TiltReductionKernel_pRoot C p ^ p = (p : Integers C) := by
  exact integerRootTower_compatible C p (p : Integers C) 0

private theorem NT0133TiltReductionKernel_pRoot_valuation_pow :
    Valued.v ((NT0133TiltReductionKernel_pRoot C p : Integers C) : C) ^ p = Valued.v (p : C) := by
  rw [← map_pow]
  exact congrArg (fun x : C => Valued.v x)
    (congrArg Subtype.val (NT0133TiltReductionKernel_pRoot_pow C p))

private theorem NT0133TiltReductionKernel_pRoot_valuation_gt_p :
    Valued.v (p : C) < Valued.v ((NT0133TiltReductionKernel_pRoot C p : Integers C) : C) := by
  have hpos : 0 < Valued.v ((NT0133TiltReductionKernel_pRoot C p : Integers C) : C) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have := NT0133TiltReductionKernel_pRoot_valuation_pow C p
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero] at this
    exact (Fact.out : Valued.v (p : C) ≠ 0) this.symm
  have hlt : Valued.v ((NT0133TiltReductionKernel_pRoot C p : Integers C) : C) < 1 := by
    apply lt_of_pow_lt_pow_left₀ p zero_le_one
    simpa [NT0133TiltReductionKernel_pRoot_valuation_pow C p] using
      (Fact.out : Valued.v (p : C) < 1)
  rw [← NT0133TiltReductionKernel_pRoot_valuation_pow C p]
  exact pow_lt_self_of_lt_one₀ hpos hlt (Fact.out : p.Prime).one_lt

theorem pFlat_coeff_one_ne_zero :
    PreTilt.coeff 1 (tiltPreimage C p (p : Integers C)) ≠ 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (NT0133TiltReductionKernel_pRoot C p) : ModP (Integers C) p) ≠ 0
  exact (ModP.v_p_lt_val
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mp
      (NT0133TiltReductionKernel_pRoot_valuation_gt_p C p)

theorem pFlat_valuation :
    Valued.v (tiltPreimage C p (p : Integers C) : Tilt C p) =
      Valued.v (p : C) := by
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p
    (tiltPreimage C p (p : Integers C)) = _
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p)
    (tiltPreimage C p (p : Integers C)) 1 (pFlat_coeff_one_ne_zero C p)
  rw [hval]
  change ModP.preVal C (Valued.v : Valuation C ℝ≥0) (Integers C) p
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (NT0133TiltReductionKernel_pRoot C p)) ^ p ^ 1 = _
  have hcoeff := pFlat_coeff_one_ne_zero C p
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (NT0133TiltReductionKernel_pRoot C p) : ModP (Integers C) p) ≠ 0 at hcoeff
  have hpre := @ModP.preVal_mk C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p (NT0133TiltReductionKernel_pRoot C p) hcoeff
  rw [hpre]
  simpa only [pow_one] using NT0133TiltReductionKernel_pRoot_valuation_pow C p

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- Vanishing in `O_C/p` imposes the precise valuation bound needed for
divisibility by `p^flat` in the tilt. -/
theorem coeff_zero_val_le_p (x : Tilt C p)
    (hx : PreTilt.coeff 0 x = 0) :
    Valued.v x ≤ Valued.v (p : C) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Perfection.ext h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x n hn
  have hane : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) a :
      ModP (Integers C) p) ≠ 0 := ha ▸ hn
  have hpre := @ModP.preVal_mk C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p a hane
  have hvx : Valued.v x = Valued.v (a : C) ^ p ^ n := by
    change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x = _
    rw [hval, ← ha, hpre]
    rfl
  have hpow : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (a ^ p ^ n) :
      ModP (Integers C) p) = 0 := by
    rw [map_pow, ha]
    simpa only [PreTilt.coeff_def] using
      (Perfection.coeffMonoidHom_pow_p_pow_self x n).trans hx
  by_contra hle
  have hgt : Valued.v (p : C) < Valued.v x := lt_of_not_ge hle
  have hpowne : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (a ^ p ^ n) : ModP (Integers C) p) ≠ 0 :=
    (ModP.v_p_lt_val
      (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mp
      (by
        change Valued.v (p : C) < Valued.v ((a : C) ^ p ^ n)
        rwa [map_pow, ← hvx])
  exact hpowne hpow

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem coeff_ne_zero_p_lt_val (x : Tilt C p)
    (hx : PreTilt.coeff 0 x ≠ 0) :
    Valued.v (p : C) < Valued.v x := by
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x 0 hx
  have hgt := (ModP.v_p_lt_preVal
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mpr hx
  change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x > _
  rw [hval, pow_zero, pow_one]
  exact hgt

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem coeff_zero_iff_val_le_p (x : Tilt C p) :
    PreTilt.coeff 0 x = 0 ↔ Valued.v x ≤ Valued.v (p : C) := by
  refine ⟨coeff_zero_val_le_p C p x, fun hval => ?_⟩
  by_contra hcoeff
  exact (not_lt_of_ge hval) (coeff_ne_zero_p_lt_val C p x hcoeff)

theorem pFlat_coeff_zero :
    PreTilt.coeff 0 (tiltPreimage C p (p : Integers C)) = 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (p : Integers C) : ModP (Integers C) p) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem pFlat_span_le_reduction_ker :
    Ideal.span {tiltPreimage C p (p : Integers C)} ≤
      RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact pFlat_coeff_zero C p

theorem tiltReduction_surjective :
    Function.Surjective (PreTilt.coeff (O := Integers C) (p := p) 0) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨tiltPreimage C p a, rfl⟩

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem tiltReduction_mem_ker_iff (x : Tilt C p) :
    x ∈ RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) ↔
      Valued.v x ≤ Valued.v (p : C) :=
  coeff_zero_iff_val_le_p C p x

omit [IsAlgClosed C] in
/-- The valuation of a tilt element equals the valuation of its untilt.
This supplies exact compatible lifts for division in the tilt. -/
theorem tilt_value_eq_sharp (x : Tilt C p) :
    Valued.v x = Valued.v ((sharp C p x : Integers C) : C) := by
  by_cases hx : x = 0
  · subst x
    change Valued.v (0 : Tilt C p) = Valued.v
      ((Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)}) 0 : Integers C) : C)
    simp
  · obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
      by_contra! hall
      exact hx (Perfection.ext hall)
    let y := ((frobeniusEquiv (Tilt C p) p).symm^[n]) x
    have hy : Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (sharp C p y) =
        PreTilt.coeff n x := by
      simp [sharp, y]
    have hv : Valuation.Integers (Valued.v : Valuation C ℝ≥0) (Integers C) :=
      Valuation.integer.integers _
    change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x = _
    rw [PreTilt.valAux_eq hv hn, ← hy, ModP.preVal_mk hv (hy.symm ▸ hn), ← map_pow]
    have hpow : sharp C p y ^ p ^ n = sharp C p x :=
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n
    rw [← map_pow, hpow]
    rfl

private def NT0133TiltReductionKernel_exactRoot (x : Tilt C p) (n : ℕ) : Integers C :=
  sharp C p (((frobeniusEquiv (Tilt C p) p).symm^[n]) x)

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_exactRoot_pow (x : Tilt C p) (n : ℕ) :
    NT0133TiltReductionKernel_exactRoot C p x n ^ p ^ n = sharp C p x :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_exactRoot_compatible (x : Tilt C p) (n : ℕ) :
    NT0133TiltReductionKernel_exactRoot C p x (n + 1) ^ p = NT0133TiltReductionKernel_exactRoot C p x n := by
  unfold NT0133TiltReductionKernel_exactRoot
  rw [Function.iterate_succ_apply']
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv (Tilt C p) p).apply_symm_apply _

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_exactRoot_coeff (x : Tilt C p) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (NT0133TiltReductionKernel_exactRoot C p x n) =
      PreTilt.coeff n x := by
  simp [NT0133TiltReductionKernel_exactRoot, sharp]

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_exactRoot_nonzero {x : Tilt C p} (hx : x ≠ 0) (n : ℕ) :
    NT0133TiltReductionKernel_exactRoot C p x n ≠ 0 := by
  intro hz
  have hpow := NT0133TiltReductionKernel_exactRoot_pow C p x n
  rw [hz, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hpow
  have hval := tilt_value_eq_sharp C p x
  rw [hpow.symm] at hval
  simp only [Subring.coe_zero, map_zero] at hval
  exact hx ((@PreTilt.map_eq_zero C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x).mp hval)

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_exactRoot_dvd_of_val_le {x t : Tilt C p}
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    NT0133TiltReductionKernel_exactRoot C p t n ∣ NT0133TiltReductionKernel_exactRoot C p x n := by
  have hpow : Valued.v ((NT0133TiltReductionKernel_exactRoot C p x n : Integers C) : C) ^ p ^ n ≤
      Valued.v ((NT0133TiltReductionKernel_exactRoot C p t n : Integers C) : C) ^ p ^ n := by
    rw [← map_pow, ← map_pow]
    change Valued.v (((NT0133TiltReductionKernel_exactRoot C p x n ^ p ^ n : Integers C) : C)) ≤
      Valued.v (((NT0133TiltReductionKernel_exactRoot C p t n ^ p ^ n : Integers C) : C))
    rw [NT0133TiltReductionKernel_exactRoot_pow, NT0133TiltReductionKernel_exactRoot_pow]
    simpa only [← tilt_value_eq_sharp C p] using hval
  have hroot := le_of_pow_le_pow_left₀
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero) (zero_le _) hpow
  exact (Valuation.integer.integers
    (Valued.v : Valuation C ℝ≥0)).le_iff_dvd.mp hroot

private def NT0133TiltReductionKernel_rootQuotient (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) : Integers C :=
  (NT0133TiltReductionKernel_exactRoot_dvd_of_val_le C p hval n).choose

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_rootQuotient_spec (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    NT0133TiltReductionKernel_exactRoot C p x n = NT0133TiltReductionKernel_exactRoot C p t n * NT0133TiltReductionKernel_rootQuotient C p x t hval n :=
  (NT0133TiltReductionKernel_exactRoot_dvd_of_val_le C p hval n).choose_spec

omit [IsAlgClosed C] in
private theorem NT0133TiltReductionKernel_rootQuotient_compatible (x t : Tilt C p)
    (ht : t ≠ 0) (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    NT0133TiltReductionKernel_rootQuotient C p x t hval (n + 1) ^ p =
      NT0133TiltReductionKernel_rootQuotient C p x t hval n := by
  have hnext := congrArg (fun z : Integers C => z ^ p)
    (NT0133TiltReductionKernel_rootQuotient_spec C p x t hval (n + 1))
  change NT0133TiltReductionKernel_exactRoot C p x (n + 1) ^ p =
    (NT0133TiltReductionKernel_exactRoot C p t (n + 1) * NT0133TiltReductionKernel_rootQuotient C p x t hval (n + 1)) ^ p at hnext
  rw [mul_pow, NT0133TiltReductionKernel_exactRoot_compatible C p x n,
    NT0133TiltReductionKernel_exactRoot_compatible C p t n, NT0133TiltReductionKernel_rootQuotient_spec C p x t hval n] at hnext
  exact mul_left_cancel₀ (NT0133TiltReductionKernel_exactRoot_nonzero C p ht n) hnext.symm

omit [IsAlgClosed C] in
/-- The actual integral tilt is a valuation ring: a valuation inequality gives
a quotient constructed from exact compatible untilt root towers. -/
theorem tilt_dvd_of_val_le {x t : Tilt C p} (ht : t ≠ 0)
    (hval : Valued.v x ≤ Valued.v t) : t ∣ x := by
  let y : Tilt C p :=
    ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (NT0133TiltReductionKernel_rootQuotient C p x t hval n), by
      intro n
      rw [← map_pow, NT0133TiltReductionKernel_rootQuotient_compatible C p x t ht hval n]⟩
  refine ⟨y, ?_⟩
  apply Perfection.ext
  intro n
  change PreTilt.coeff n x = PreTilt.coeff n t * PreTilt.coeff n y
  rw [← NT0133TiltReductionKernel_exactRoot_coeff C p x n, ← NT0133TiltReductionKernel_exactRoot_coeff C p t n]
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
    (NT0133TiltReductionKernel_exactRoot C p x n) =
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (NT0133TiltReductionKernel_exactRoot C p t n) *
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (NT0133TiltReductionKernel_rootQuotient C p x t hval n)
  rw [← map_mul, ← NT0133TiltReductionKernel_rootQuotient_spec C p x t hval n]

theorem pFlat_ne_zero : tiltPreimage C p (p : Integers C) ≠ 0 := by
  intro hz
  have hcoeff := pFlat_coeff_one_ne_zero C p
  rw [hz, map_zero] at hcoeff
  exact hcoeff rfl

/-- The actual reduction kernel in the integral tilt is generated by the
compatible `p`-root tower. -/
theorem tiltReduction_ker_eq_span_pFlat :
    RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) =
      Ideal.span {tiltPreimage C p (p : Integers C)} := by
  apply le_antisymm
  · intro x hx
    have hval : Valued.v x ≤
        Valued.v (tiltPreimage C p (p : Integers C) : Tilt C p) := by
      rw [pFlat_valuation C p]
      exact (tiltReduction_mem_ker_iff C p x).mp hx
    exact Ideal.mem_span_singleton.mpr
      (tilt_dvd_of_val_le C p (pFlat_ne_zero C p) hval)
  · exact pFlat_span_le_reduction_ker C p

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133TiltReductionKernel -/


/- BEGIN solutions.ProofSupport.NT0133ThetaKernelLifting: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! The first `p`-adic division step for the actual Fontaine theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- Every theta-kernel element admits one division step by `[p^flat]-p`,
with the remainder again in the theta kernel and divisible by `p`. -/
theorem thetaKernel_oneStep (w : AInf C p) (hw : theta C p w = 0) :
    ∃ u v : AInf C p,
      w = explicitThetaKernelElement C p * u + p * v ∧ theta C p v = 0 := by
  have hzero : PreTilt.coeff 0 (w.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta]
    change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})) (theta C p w) = 0
    simp [hw]
  have hker : w.coeff 0 ∈
      RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) := hzero
  rw [tiltReduction_ker_eq_span_pFlat C p] at hker
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hker
  let u : AInf C p := WittVector.teichmuller p a
  have hcoeff :
      (WittVector.constantCoeff (p := p) (R := Tilt C p))
        (w - explicitThetaKernelElement C p * u) = 0 := by
    simp [u, explicitThetaKernelElement, map_sub, map_mul,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero, ha]
  have hmem : w - explicitThetaKernelElement C p * u ∈
      Ideal.span {(p : AInf C p)} :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hcoeff
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨u, v, ?_, ?_⟩
  · linear_combination hv
  · have htheta := congrArg (theta C p) hv
    simp only [map_sub, map_mul, map_natCast, hw,
      theta_explicitThetaKernelElement C p, zero_mul, sub_zero] at htheta
    have hp : (p : Integers C) ≠ 0 := by
      intro hz
      exact (Fact.out : Valued.v (p : C) ≠ 0)
        (by simpa using congrArg Subtype.val hz)
    exact (mul_eq_zero.mp htheta.symm).resolve_left hp

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133ThetaKernelLifting -/


/- BEGIN solutions.ProofSupport.NT0133ThetaPrincipal: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Principal generation of the integral Fontaine theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

private abbrev NT0133ThetaPrincipal_pIdeal : Ideal (AInf C p) := Ideal.span {(p : AInf C p)}
private abbrev NT0133ThetaPrincipal_thetaKernel : Ideal (AInf C p) := RingHom.ker (theta C p)

private def NT0133ThetaPrincipal_thetaKernelMul : AInf C p →ₗ[AInf C p] NT0133ThetaPrincipal_thetaKernel C p :=
  { toFun := fun u => ⟨explicitThetaKernelElement C p * u, by
      change theta C p (explicitThetaKernelElement C p * u) = 0
      simp [theta_explicitThetaKernelElement]
    ⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [mul_add]
    map_smul' := by
      intro a x
      apply Subtype.ext
      simp [mul_assoc, mul_comm] }

private instance NT0133ThetaPrincipal_thetaKernel_hausdorff :
    IsHausdorff (NT0133ThetaPrincipal_pIdeal C p) (NT0133ThetaPrincipal_thetaKernel C p) := by
  constructor
  intro x hx
  apply Subtype.ext
  haveI : IsHausdorff (NT0133ThetaPrincipal_pIdeal C p) (AInf C p) := inferInstance
  apply (IsHausdorff.haus (I := NT0133ThetaPrincipal_pIdeal C p)
    (inferInstance : IsHausdorff (NT0133ThetaPrincipal_pIdeal C p) (AInf C p)) (x : AInf C p))
  intro n
  have hmem : (x : AInf C p) ∈
      (NT0133ThetaPrincipal_pIdeal C p) ^ n • (⊤ : Submodule (AInf C p) (AInf C p)) := by
    have hxmem : x ∈ (NT0133ThetaPrincipal_pIdeal C p) ^ n •
        (⊤ : Submodule (AInf C p) (NT0133ThetaPrincipal_thetaKernel C p)) := by
      simpa only [SModEq.sub_mem, sub_zero] using hx n
    have hsub := (Submodule.mem_smul_top_iff
      (I := (NT0133ThetaPrincipal_pIdeal C p) ^ n)
      ((NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) x).mp hxmem
    exact (Submodule.smul_mono le_rfl le_top) hsub
  simpa only [SModEq.sub_mem, sub_zero] using hmem

private theorem NT0133ThetaPrincipal_thetaKernelMul_surjective_mod_p :
    Function.Surjective
      ((Submodule.mkQ ((NT0133ThetaPrincipal_pIdeal C p) •
        (⊤ : Submodule (AInf C p) (NT0133ThetaPrincipal_thetaKernel C p)))).comp
          (NT0133ThetaPrincipal_thetaKernelMul C p)) := by
  intro w
  obtain ⟨z, rfl⟩ :=
    (Submodule.Quotient.mk_surjective
      ((NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (NT0133ThetaPrincipal_thetaKernel C p)))) w
  obtain ⟨u, v, huv, hv⟩ := thetaKernel_oneStep C p z.val z.property
  refine ⟨u, ?_⟩
  apply (Submodule.Quotient.eq
    ((NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (NT0133ThetaPrincipal_thetaKernel C p)))).mpr
  rw [← neg_sub z (NT0133ThetaPrincipal_thetaKernelMul C p u)]
  apply Submodule.neg_mem
  change z - NT0133ThetaPrincipal_thetaKernelMul C p u ∈
    (NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (NT0133ThetaPrincipal_thetaKernel C p))
  apply (Submodule.mem_smul_top_iff
    (I := NT0133ThetaPrincipal_pIdeal C p)
    ((NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) _).mpr
  have hvker : v ∈ NT0133ThetaPrincipal_thetaKernel C p := hv
  have hp : (p : AInf C p) ∈ NT0133ThetaPrincipal_pIdeal C p := Ideal.mem_span_singleton_self _
  have hpv : (p : AInf C p) * v ∈
      (NT0133ThetaPrincipal_pIdeal C p) • ((NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) := by
    exact Submodule.smul_mem_smul hp hvker
  convert hpv using 1
  change (z : AInf C p) - explicitThetaKernelElement C p * u = (p : AInf C p) * v
  rw [huv]
  ring

theorem theta_ker_eq_span_explicit :
    RingHom.ker (theta C p) = Ideal.span {explicitThetaKernelElement C p} := by
  have hsurj : Function.Surjective (NT0133ThetaPrincipal_thetaKernelMul C p) :=
    surjective_of_mkQ_comp_surjective
      (I := NT0133ThetaPrincipal_pIdeal C p) (NT0133ThetaPrincipal_thetaKernelMul_surjective_mod_p C p)
  apply le_antisymm
  · intro w hw
    obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
    exact Ideal.mem_span_singleton.mpr ⟨u, (congrArg Subtype.val hu).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact theta_explicitThetaKernelElement C p

/-- After inverting `p`, the actual rational theta kernel is generated by
the image of the same explicit element. -/
theorem thetaQ_ker_eq_span_explicit :
    RingHom.ker (thetaQ C p) =
      Ideal.span {explicitThetaQKernelElement C p} := by
  let j := algebraMap (AInf C p) (AInfInvertP C p)
  have hj (w : AInf C p) : thetaQ C p (j w) = (theta C p w : C) := by
    change thetaQ C p (algebraMap (AInf C p) (AInfInvertP C p) w) = _
    unfold thetaQ
    rw [IsLocalization.Away.lift_eq]
    rfl
  apply le_antisymm
  · intro z hz
    let s := IsLocalization.Away.sec (p : AInf C p) z
    have hs : z * j ((p : AInf C p) ^ s.2) = j s.1 :=
      IsLocalization.Away.sec_spec (p : AInf C p) z
    have htheta := congrArg (thetaQ C p) hs
    rw [map_mul, hj, hj, hz, zero_mul] at htheta
    have hw : theta C p s.1 = 0 := by
      apply Subtype.ext
      simpa using htheta.symm
    have hker : s.1 ∈ Ideal.span {explicitThetaKernelElement C p} := by
      rw [← theta_ker_eq_span_explicit C p]
      exact hw
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hker
    have hunit : IsUnit (j ((p : AInf C p) ^ s.2)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (p : AInf C p)).pow s.2
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    apply Ideal.mem_span_singleton.mpr
    refine ⟨j u * v, ?_⟩
    have hzu : z * j ((p : AInf C p) ^ s.2) =
        explicitThetaQKernelElement C p * j u := by
      rw [hs, hu, map_mul]
      rfl
    calc
      z = z * (j ((p : AInf C p) ^ s.2) * v) := by rw [hv, mul_one]
      _ = (z * j ((p : AInf C p) ^ s.2)) * v := by ring
      _ = explicitThetaQKernelElement C p * (j u * v) := by rw [hzu]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact explicitThetaQKernelElement_mem_ker C p

theorem explicitThetaQKernelElement_mem_generators :
    explicitThetaQKernelElement C p ∈ thetaKernelGenerators C p :=
  thetaQ_ker_eq_span_explicit C p

theorem thetaKernelGenerators_nonempty :
    (thetaKernelGenerators C p).Nonempty :=
  ⟨explicitThetaQKernelElement C p,
    explicitThetaQKernelElement_mem_generators C p⟩

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133ThetaPrincipal -/


/- BEGIN solutions.ProofSupport.NT0133DeRhamNondegenerate: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Nonvanishing of the actual theta generator in the de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

theorem explicitThetaQKernelElement_not_unit :
    ¬ IsUnit (explicitThetaQKernelElement C p) := by
  intro hu
  have hmap := hu.map (thetaQ C p)
  rw [thetaQ_explicitThetaQKernelElement C p] at hmap
  exact not_isUnit_zero hmap

theorem explicitThetaQKernelElement_pow_not_mem_next (n : ℕ) :
    (explicitThetaQKernelElement C p) ^ n ∉
      (RingHom.ker (thetaQ C p)) ^ (n + 1) := by
  intro hmem
  rw [thetaQ_ker_eq_span_explicit C p, Ideal.span_singleton_pow] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hx : explicitThetaQKernelElement C p ^ n ≠ 0 :=
    pow_ne_zero n (explicitThetaQKernelElement_ne_zero C p)
  have hunit : IsUnit (explicitThetaQKernelElement C p) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨u, ?_⟩
    have h := hu
    rw [pow_succ, mul_assoc] at h
    apply mul_left_cancel₀ hx
    calc
      explicitThetaQKernelElement C p ^ n *
          (explicitThetaQKernelElement C p * u) =
        explicitThetaQKernelElement C p ^ n := h.symm
      _ = explicitThetaQKernelElement C p ^ n * 1 := (mul_one _).symm
  exact explicitThetaQKernelElement_not_unit C p hunit

theorem completedThetaGenerator_pow_ne_zero (n : ℕ) :
    (toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n ≠ 0 := by
  intro hz
  have hproj := congrArg (deRhamProjection C p (n + 1)) hz
  have hmem : (explicitThetaQKernelElement C p) ^ n ∈
      (RingHom.ker (thetaQ C p)) ^ (n + 1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [deRhamProjection, toDeRhamPlus,
      AdicCompletion.evalₐ_of, map_pow] using hproj
  exact explicitThetaQKernelElement_pow_not_mem_next C p n hmem

theorem completedThetaGenerator_ne_zero :
    toDeRhamPlus C p (explicitThetaQKernelElement C p) ≠ 0 := by
  simpa only [pow_one] using completedThetaGenerator_pow_ne_zero C p 1

theorem nativeInvertedSubmonoid_no_zero :
    (0 : deRhamPlus C p) ∉ nativeInvertedSubmonoid C p := by
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have hpow (x : deRhamPlus C p) (hx : x ∈ nativeInvertedSubmonoid C p) :
      ∃ n : ℕ, Associated x (t ^ n) := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨1, ?_⟩
        simpa only [pow_one, t] using
          nt0133CompletedGeneratorsAssociated C p ⟨a, ha⟩
            ⟨explicitThetaQKernelElement C p,
              explicitThetaQKernelElement_mem_generators C p⟩
    | one => exact ⟨0, by simp [t]⟩
    | mul x y hx hy ihx ihy =>
        obtain ⟨n, hn⟩ := ihx
        obtain ⟨m, hm⟩ := ihy
        exact ⟨n + m, by simpa only [pow_add] using Associated.mul_mul hn hm⟩
  intro hz
  obtain ⟨n, hn⟩ := hpow 0 hz
  have hzero : t ^ n = 0 := (associated_zero_iff_eq_zero _).mp hn.symm
  exact (completedThetaGenerator_pow_ne_zero C p n) hzero

theorem deRhamGeneratorLocalization_nontrivial :
    Nontrivial (deRhamGeneratorLocalization C p) := by
  constructor
  refine ⟨0, 1, ?_⟩
  intro h
  have hmap :
      (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) 1 =
        (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) 0 := by
    simpa using h.symm
  obtain ⟨m, hm⟩ :=
    (IsLocalization.eq_iff_exists (nativeInvertedSubmonoid C p)
      (deRhamGeneratorLocalization C p)).mp hmap
  have hm0 : (m : deRhamPlus C p) = 0 := by simpa using hm
  exact nativeInvertedSubmonoid_no_zero C p (hm0 ▸ m.property)

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133DeRhamNondegenerate -/


/- BEGIN solutions.ProofSupport.NT0133CompletedLocal: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Residue and local structure of the actual de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

theorem deRhamReduction_surjective :
    Function.Surjective (deRhamReduction C p) := by
  intro y
  obtain ⟨x, hx⟩ := thetaQ_surjective C p y
  exact ⟨toDeRhamPlus C p x,
    (deRhamReduction_toDeRhamPlus C p x).trans hx⟩

theorem deRhamReduction_ker_maximal :
    (RingHom.ker (deRhamReduction C p)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (deRhamReduction_surjective C p)

/-- The residue of the actual completed ring is the untilt field. -/
def deRhamResidueEquiv :
    deRhamPlus C p ⧸ RingHom.ker (deRhamReduction C p) ≃+* C :=
  (deRhamReduction C p).quotientKerEquivOfSurjective
    (deRhamReduction_surjective C p)

private theorem NT0133CompletedLocal_ker_evalOne_eq_mapped_ideal
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom =
      I.map (algebraMap R (AdicCompletion I R)) := by
  have heval : (AdicCompletion.eval I R 1).ker =
      I • (⊤ : Submodule R (AdicCompletion I R)) := by
    simpa using (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := 1) hI).symm
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ↔
    x ∈ (I.map (algebraMap R (AdicCompletion I R))).restrictScalars R
  rw [← Ideal.smul_top_eq_map, ← heval, LinearMap.mem_ker, RingHom.mem_ker]
  have hfac : Function.Injective
      (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)) := by
    change Function.Injective
      (Ideal.quotientEquivAlgOfEq R (pow_one I) :
        R ⧸ I ^ 1 →ₐ[R] R ⧸ I)
    exact (Ideal.quotientEquivAlgOfEq R (pow_one I)).injective
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  change (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp))
      ((AdicCompletion.evalₐ I 1) x) = 0 ↔ (AdicCompletion.eval I R 1) x = 0
  simp only [AdicCompletion.evalₐ, AlgHom.comp_apply]
  rw [← map_zero (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)), hfac.eq_iff]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp))
      ((AdicCompletion.eval I R 1) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R 1) x = 0
  exact hquot.eq_iff

theorem deRhamReduction_ker_eq_span_explicit :
    RingHom.ker (deRhamReduction C p) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := NT0133CompletedLocal_ker_evalOne_eq_mapped_ideal I hI
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  ext x
  have hinj : Function.Injective (RingHom.kerLift (thetaQ C p)) :=
    RingHom.kerLift_injective _
  change (RingHom.kerLift (thetaQ C p))
    (AdicCompletion.evalOneₐ I x) = 0 ↔
      x ∈ Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)}
  rw [← map_zero (RingHom.kerLift (thetaQ C p)), hinj.eq_iff]
  exact Ideal.ext_iff.mp (hker.trans hmap) x

theorem deRhamPlus_isAdicComplete :
    IsAdicComplete (RingHom.ker (deRhamReduction C p)) (deRhamPlus C p) := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hcomplete : IsAdicComplete
      (I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p))) (deRhamPlus C p) :=
    (IsAdicComplete.map_algebraMap_iff I (deRhamPlus C p)).2
      (AdicCompletion.isAdicComplete (M :=
      AInfInvertP C p) hI)
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmap, ← deRhamReduction_ker_eq_span_explicit C p] at hcomplete
  exact hcomplete

instance (priority := 100) deRhamPlus_isLocalRing : IsLocalRing (deRhamPlus C p) := by
  exact @isLocalRing_of_isAdicComplete_maximal (deRhamPlus C p) _
    (RingHom.ker (deRhamReduction C p))
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p)

theorem deRhamPlus_isUnit_iff_reduction_ne_zero (x : deRhamPlus C p) :
    IsUnit x ↔ deRhamReduction C p x ≠ 0 := by
  simpa [RingHom.mem_ker] using
    (@isUnit_iff_notMem_of_isAdicComplete_maximal (deRhamPlus C p) _
      (RingHom.ker (deRhamReduction C p))
      (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) x)

private theorem NT0133CompletedLocal_unit_pow_decomposition_of_complete_principal
    {R : Type*} [CommRing R] (m : Ideal R) [m.IsMaximal]
    [IsAdicComplete m R] (t : R) (hm : m = Ideal.span {t})
    {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = t ^ n * u := by
  classical
  have hsome : ∃ n : ℕ, x ∉ m ^ (n + 1) := by
    by_contra h
    push Not at h
    apply hx
    apply IsHausdorff.haus (I := m) (M := R) inferInstance x
    intro n
    have hxmem : x ∈ m ^ n := by
      cases n with
      | zero => simp
      | succ k => simpa only [Nat.succ_eq_add_one] using h k
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hxmem
  let n := Nat.find hsome
  have hn : x ∉ m ^ (n + 1) := Nat.find_spec hsome
  have hmem : x ∈ m ^ n := by
    cases hncase : Nat.find hsome with
    | zero => simp [n, hncase]
    | succ k =>
      have hk : x ∈ m ^ (k + 1) :=
        not_not.mp (Nat.find_min hsome (by simpa only [hncase] using Nat.lt_succ_self k))
      simpa only [n, hncase, Nat.succ_eq_add_one] using hk
  rw [hm, Ideal.span_singleton_pow] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have huunit : IsUnit u := by
    apply (isUnit_iff_notMem_of_isAdicComplete_maximal m u).2
    intro hum
    apply hn
    rw [hm, Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hm ▸ hum)
    refine ⟨v, ?_⟩
    calc
      x = t ^ n * u := hu
      _ = t ^ n * (t * v) := by rw [hv]
      _ = t ^ (n + 1) * v := by rw [pow_succ, mul_assoc]
  exact ⟨n, u, huunit, hu⟩

theorem deRhamPlus_unit_pow_decomposition {x : deRhamPlus C p} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : deRhamPlus C p), IsUnit u ∧
      x = (toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n * u := by
  let m := RingHom.ker (deRhamReduction C p)
  exact @NT0133CompletedLocal_unit_pow_decomposition_of_complete_principal (deRhamPlus C p) _ m
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) _
    (deRhamReduction_ker_eq_span_explicit C p) x hx

instance (priority := 100) deRhamPlus_isDomain : IsDomain (deRhamPlus C p) := by
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have ht (n : ℕ) : t ^ n ≠ 0 := completedThetaGenerator_pow_ne_zero C p n
  have hzero : NoZeroDivisors (deRhamPlus C p) := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha
    obtain ⟨k, v, hv, hbv⟩ := deRhamPlus_unit_pow_decomposition C p hb
    have hpowunit : t ^ (n + k) * (u * v) = 0 := by
      simpa [t, hau, hbv, pow_add, mul_comm, mul_left_comm, mul_assoc] using hab
    obtain ⟨w, hw⟩ := (hu.mul hv).exists_right_inv
    have hpowzero : t ^ (n + k) = 0 := by
      calc
        t ^ (n + k) = t ^ (n + k) * 1 := (mul_one _).symm
        _ = t ^ (n + k) * ((u * v) * w) := by rw [hw]
        _ = 0 := by rw [← mul_assoc, hpowunit, zero_mul]
    exact (ht (n + k) hpowzero).elim
  have hnontrivial : Nontrivial (deRhamPlus C p) := by
    exact ⟨⟨0, 1, by simpa only [pow_zero] using (ht 0).symm⟩⟩
  letI : NoZeroDivisors (deRhamPlus C p) := hzero
  letI : Nontrivial (deRhamPlus C p) := hnontrivial
  exact NoZeroDivisors.to_isDomain (deRhamPlus C p)

theorem deRhamPlus_isDiscreteValuationRing :
    IsDiscreteValuationRing (deRhamPlus C p) := by
  letI : IsLocalRing (deRhamPlus C p) := deRhamPlus_isLocalRing C p
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have hmax : IsLocalRing.maximalIdeal (deRhamPlus C p) = Ideal.span {t} := by
    calc
      IsLocalRing.maximalIdeal (deRhamPlus C p) =
          RingHom.ker (deRhamReduction C p) :=
        (IsLocalRing.eq_maximalIdeal (deRhamReduction_ker_maximal C p)).symm
      _ = Ideal.span {t} := deRhamReduction_ker_eq_span_explicit C p
  have ht : Irreducible t :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t
      (completedThetaGenerator_ne_zero C p) hmax
  have hfactor : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization
      (deRhamPlus C p) := by
    refine ⟨t, ht, ?_⟩
    intro x hx
    obtain ⟨n, u, hu, hxu⟩ := deRhamPlus_unit_pow_decomposition C p hx
    exact ⟨n, hxu ▸ associated_mul_unit_right (t ^ n) u hu⟩
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfactor

theorem nativeCompletedThetaGenerator_mem :
    toDeRhamPlus C p (explicitThetaQKernelElement C p) ∈
      nativeInvertedSubmonoid C p := by
  apply Submonoid.subset_closure
  exact ⟨explicitThetaQKernelElement C p,
    explicitThetaQKernelElement_mem_generators C p, rfl⟩

theorem deRhamGeneratorLocalization_isField :
    IsField (deRhamGeneratorLocalization C p) := by
  let R := deRhamPlus C p
  let S := deRhamGeneratorLocalization C p
  let M := nativeInvertedSubmonoid C p
  letI : Nontrivial S := deRhamGeneratorLocalization_nontrivial C p
  refine ⟨exists_pair_ne S, mul_comm, ?_⟩
  intro z hz
  obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj M z
  have hsunit : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have ha : a ≠ 0 := by
    intro ha0
    have hz0 : z * algebraMap R S s = 0 := by simpa [ha0] using hzs
    apply hz
    exact hsunit.mul_right_inj.mp (by simpa [mul_comm] using hz0)
  obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha
  have htunit : IsUnit (algebraMap R S
      (toDeRhamPlus C p (explicitThetaQKernelElement C p))) :=
    IsLocalization.map_units S
      ⟨_, nativeCompletedThetaGenerator_mem C p⟩
  have haunit : IsUnit (algebraMap R S a) := by
    rw [hau, map_mul, map_pow]
    exact (htunit.pow n).mul (hu.map (algebraMap R S))
  have hzunit : IsUnit z := by
    apply isUnit_of_mul_isUnit_left
    rw [hzs]
    exact haunit
  exact hzunit.exists_right_inv

private theorem NT0133CompletedLocal_ker_eval_eq_mapped_pow
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  have heval : (AdicCompletion.eval I R n).ker =
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := n) hI).symm
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalₐ I n).toRingHom ↔
    x ∈ ((I.map (algebraMap R (AdicCompletion I R))) ^ n).restrictScalars R
  rw [← Ideal.map_pow, ← Ideal.smul_top_eq_map, ← heval,
    LinearMap.mem_ker, RingHom.mem_ker]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp))
      ((AdicCompletion.eval I R n) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R n) x = 0
  exact hquot.eq_iff

theorem deRhamProjectiveFiltration_eq_adic (n : ℕ) :
    deRhamProjectiveFiltration C p n = deRhamAdicFiltration C p n := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := NT0133CompletedLocal_ker_eval_eq_mapped_pow I hI n
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      RingHom.ker (deRhamReduction C p) := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simpa only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span,
      Set.image_singleton] using (deRhamReduction_ker_eq_span_explicit C p).symm
  change RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
    (RingHom.ker (deRhamReduction C p)) ^ n
  rw [hker, ← hmap]

theorem deRhamProjectiveFiltration_eq_span_explicit_pow (n : ℕ) :
    deRhamProjectiveFiltration C p n =
      Ideal.span {(toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n} := by
  rw [deRhamProjectiveFiltration_eq_adic C p n]
  change (RingHom.ker (deRhamReduction C p)) ^ n = _
  rw [deRhamReduction_ker_eq_span_explicit C p, Ideal.span_singleton_pow]

theorem deRhamGeneratorLocalization_isFractionRing :
    IsFractionRing (deRhamPlus C p) (deRhamGeneratorLocalization C p) := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  let R := deRhamPlus C p
  let S := deRhamGeneratorLocalization C p
  let M := nativeInvertedSubmonoid C p
  apply IsLocalization.of_le M (nonZeroDivisors R)
  · intro a ha
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro ha0
    exact nativeInvertedSubmonoid_no_zero C p (ha0 ▸ ha)
  · intro a ha
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha0
    have htunit : IsUnit (algebraMap R S
        (toDeRhamPlus C p (explicitThetaQKernelElement C p))) :=
      IsLocalization.map_units S
        ⟨_, nativeCompletedThetaGenerator_mem C p⟩
    rw [hau, map_mul, map_pow]
    exact (htunit.pow n).mul (hu.map (algebraMap R S))

/-- The generator localization is canonically the fraction field of the completion. -/
def deRhamFractionEquiv :
    deRhamTotalQuotient C p ≃ₐ[deRhamPlus C p]
      deRhamGeneratorLocalization C p := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  letI : IsFractionRing (deRhamPlus C p)
      (deRhamGeneratorLocalization C p) :=
    deRhamGeneratorLocalization_isFractionRing C p
  exact IsLocalization.algEquiv (nonZeroDivisors (deRhamPlus C p)) _ _

theorem toGeneratorDeRham_injective :
    Function.Injective
      (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  letI : IsFractionRing (deRhamPlus C p)
      (deRhamGeneratorLocalization C p) :=
    deRhamGeneratorLocalization_isFractionRing C p
  exact IsFractionRing.injective _ _

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- END solutions.ProofSupport.NT0133CompletedLocal -/


/- BEGIN NT0133GeneralCyclotomicPeriodScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

private theorem NT0133GeneralCyclotomicPeriodScratch_primitive_pth_root {n : ℕ} {z w : Completed K}
    (hz : IsPrimitiveRoot z (p^(n+1))) (hw : w^p=z) :
    IsPrimitiveRoot w (p^(n+2)) := by
  have hp : p.Prime := Fact.out
  have hw1 : w^(p^(n+2))=1 := by
    rw [show p^(n+2)=p*p^(n+1) by ring, pow_mul,hw,hz.pow_eq_one]
  have hd := orderOf_dvd_of_pow_eq_one hw1
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hnj : n+1 < j := by
    by_contra! h
    have hpow : w^(p^(n+1))=1 :=
      orderOf_dvd_iff_pow_eq_one.mp (he ▸ Nat.pow_dvd_pow p h)
    have hzpow : z^(p^n)=1 := by
      rw [←hw,←pow_mul,←pow_succ']
      exact hpow
    exact hz.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
      (Nat.pow_lt_pow_right hp.one_lt (by omega)) hzpow
  have hj' : j=n+2 := by omega
  exact IsPrimitiveRoot.iff_orderOf.mpr (he.trans (by rw [hj']))

def primitiveGeneralCyclotomicTower :
    (n : ℕ) → {z : Completed K // IsPrimitiveRoot z (p^(n+1))}
  | 0 => by
    haveI : NeZero (p : Completed K) :=
      ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
    let h := HasEnoughRootsOfUnity.exists_primitiveRoot (Completed K) p
    exact ⟨h.choose,by simpa using h.choose_spec⟩
  | n+1 =>
    let h := IsAlgClosed.exists_pow_nat_eq (primitiveGeneralCyclotomicTower n).val
      (Fact.out : p.Prime).pos
    ⟨h.choose, NT0133GeneralCyclotomicPeriodScratch_primitive_pth_root K p
      (primitiveGeneralCyclotomicTower n).property h.choose_spec⟩

def generalCyclotomicRoot : ℕ → Completed K
  | 0 => 1
  | n+1 => (primitiveGeneralCyclotomicTower K p n).val

@[simp] theorem generalCyclotomicRoot_zero :
    generalCyclotomicRoot K p 0 = 1 := rfl

theorem generalCyclotomicRoot_primitive (n : ℕ) :
    IsPrimitiveRoot (generalCyclotomicRoot K p n) (p^n) := by
  cases n with
  | zero => simp [generalCyclotomicRoot]
  | succ n => exact (primitiveGeneralCyclotomicTower K p n).property

theorem generalCyclotomicRoot_compatible (n : ℕ) :
    generalCyclotomicRoot K p (n+1)^p = generalCyclotomicRoot K p n := by
  cases n with
  | zero => simpa [generalCyclotomicRoot] using
      (primitiveGeneralCyclotomicTower K p 0).property.pow_eq_one
  | succ n =>
    exact (IsAlgClosed.exists_pow_nat_eq (primitiveGeneralCyclotomicTower K p n).val
      (Fact.out : p.Prime).pos).choose_spec

theorem galois_generalCyclotomicRoot
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    completedGaloisAut K σ (generalCyclotomicRoot K p n) =
      generalCyclotomicRoot K p n ^
        ((generalCyclotomicCharacter K p σ).val.toZModPow n).val := by
  apply completedGaloisAut_rootOfUnity K p σ n
  exact (generalCyclotomicRoot_primitive K p n).pow_eq_one

theorem generalCyclotomicRoot_valuation (n : ℕ) :
    Valued.v (generalCyclotomicRoot K p n) = 1 := by
  have he : (Valued.v (generalCyclotomicRoot K p n) : ℝ≥0)^(p^n)=1 := by
    rw [←map_pow,(generalCyclotomicRoot_primitive K p n).pow_eq_one,map_one]
  exact (pow_eq_one_iff_of_nonneg (zero_le _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp he

def generalCyclotomicIntegerRoot (n : ℕ) : ValuedFontaine.Integers (Completed K) :=
  ⟨generalCyclotomicRoot K p n, by
    change Valued.v (generalCyclotomicRoot K p n) ≤ 1
    rw [generalCyclotomicRoot_valuation]⟩

theorem generalCyclotomicIntegerRoot_compatible (n : ℕ) :
    generalCyclotomicIntegerRoot K p (n+1)^p =
      generalCyclotomicIntegerRoot K p n :=
  Subtype.ext (generalCyclotomicRoot_compatible K p n)

def generalCyclotomicEpsilon : ValuedFontaine.Tilt (Completed K) p :=
  ⟨fun n => Ideal.Quotient.mk
      (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
      (generalCyclotomicIntegerRoot K p n), by
    intro n
    rw [← map_pow, generalCyclotomicIntegerRoot_compatible]⟩

def generalCyclotomicTeichmuller : ValuedFontaine.AInf (Completed K) p :=
  WittVector.teichmuller p (generalCyclotomicEpsilon K p)

theorem generalCyclotomicEpsilon_ne_one : generalCyclotomicEpsilon K p ≠ 1 := by
  intro heq
  have hcoeff := congrArg
    (Perfection.coeff (ModP (ValuedFontaine.Integers (Completed K)) p) p 2) heq
  have hm : Ideal.Quotient.mk
      (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
      (generalCyclotomicIntegerRoot K p 2) = 1 := by
    simpa [generalCyclotomicEpsilon] using hcoeff
  have hroot : generalCyclotomicIntegerRoot K p 2 - 1 ∈
      Ideal.span {(p : ValuedFontaine.Integers (Completed K))} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_sub, map_one, sub_self] using congrArg
      (fun x : ModP (ValuedFontaine.Integers (Completed K)) p => x - 1) hm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hroot
  have hnorma : ‖(a : Completed K)‖ ≤ 1 := by
    exact a.property
  have hnormp : ‖(p : Completed K)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K (Completed K)) p, norm_algebraMap']
  have hle : ‖generalCyclotomicRoot K p 2 - 1‖ ≤ ‖(p : Completed K)‖ := by
    have hh := congrArg (fun x : ValuedFontaine.Integers (Completed K) =>
      (x : Completed K)) ha
    change generalCyclotomicRoot K p 2 - 1 =
      (p : Completed K) * (a : Completed K) at hh
    calc
      ‖generalCyclotomicRoot K p 2 - 1‖ =
          ‖(p : Completed K)‖ * ‖(a : Completed K)‖ := by rw [hh, norm_mul]
      _ ≤ ‖(p : Completed K)‖ * 1 :=
        mul_le_mul_of_nonneg_left hnorma (norm_nonneg _)
      _ = ‖(p : Completed K)‖ := mul_one _
  have hgt := primitive_prime_square_root_sub_one_norm_gt
    (Completed K) p (Fact.out : p.Prime)
    (hnormp.symm ▸ (Fact.out : ‖(p : K)‖ < 1))
    (generalCyclotomicRoot K p 2)
    (by simpa using generalCyclotomicRoot_primitive K p 2)
  exact not_lt_of_ge hle hgt

theorem galois_generalCyclotomicEpsilon_coeff
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
        (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p)) =
    (Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^
        ((generalCyclotomicCharacter K p σ).val.toZModPow n).val := by
  change ValuedFontaine.valuedAutomorphismModP (Completed K) p
      (completedGaloisValuedHom K σ)
      (Ideal.Quotient.mk (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
        (generalCyclotomicIntegerRoot K p n)) = _
  rw [ValuedFontaine.valuedAutomorphismModP_mk]
  rw [← map_pow]
  exact congrArg
    (fun z : ValuedFontaine.Integers (Completed K) =>
      Ideal.Quotient.mk
        (Ideal.span {(p : ValuedFontaine.Integers (Completed K))}) z)
    (Subtype.ext (galois_generalCyclotomicRoot K p σ n))

@[simp] theorem sharp_generalCyclotomicEpsilon :
    ValuedFontaine.sharp (Completed K) p (generalCyclotomicEpsilon K p) = 1 := by
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨generalCyclotomicIntegerRoot K p n, rfl, ?_⟩
  have he : generalCyclotomicIntegerRoot K p n ^ p^n = 1 :=
    Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
  rw [he]
  rfl

@[simp] theorem theta_generalCyclotomicTeichmuller :
    ValuedFontaine.theta (Completed K) p
      (generalCyclotomicTeichmuller K p) = 1 := by
  exact (ValuedFontaine.theta_teichmuller (Completed K) p _).trans
    (sharp_generalCyclotomicEpsilon K p)

variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : CharZero (CoefficientField K p) :=
  (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance

def generalRationalToAInfInvertP :
    ℚ →+* ValuedFontaine.AInfInvertP (Completed K) p :=
  (cohenToAInfInvertP K p).comp
    (algebraMap ℚ (CoefficientField K p))

def generalCyclotomicLogArgument :
    ValuedFontaine.AInfInvertP (Completed K) p :=
  algebraMap (ValuedFontaine.AInf (Completed K) p)
    (ValuedFontaine.AInfInvertP (Completed K) p)
    (generalCyclotomicTeichmuller K p - 1)

theorem generalCyclotomicLogArgument_mem :
    generalCyclotomicLogArgument K p ∈
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) := by
  change ValuedFontaine.thetaQ (Completed K) p
    (generalCyclotomicLogArgument K p) = 0
  unfold ValuedFontaine.thetaQ generalCyclotomicLogArgument
  rw [IsLocalization.Away.lift_eq]
  change ((ValuedFontaine.theta (Completed K) p
    (generalCyclotomicTeichmuller K p - 1) :
      ValuedFontaine.Integers (Completed K)) : Completed K) = 0
  rw [map_sub,theta_generalCyclotomicTeichmuller,map_one,sub_self]
  rfl

theorem generalCyclotomicLogArgument_ne_zero :
    generalCyclotomicLogArgument K p ≠ 0 := by
  have hteich : generalCyclotomicTeichmuller K p - 1 ≠ 0 := by
    intro hzero
    have hh := congrArg
      (WittVector.constantCoeff (p := p)
        (R := ValuedFontaine.Tilt (Completed K) p)) hzero
    have heq : generalCyclotomicEpsilon K p = 1 :=
      sub_eq_zero.mp (by
        simpa [generalCyclotomicTeichmuller, map_sub,
          WittVector.teichmuller_coeff_zero] using hh)
    exact generalCyclotomicEpsilon_ne_one K p heq
  have hinj : Function.Injective
      (algebraMap (ValuedFontaine.AInf (Completed K) p)
        (ValuedFontaine.AInfInvertP (Completed K) p)) := by
    apply IsLocalization.injective
      (M := Submonoid.powers (p : ValuedFontaine.AInf (Completed K) p))
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero n (WittVector.p_nonzero p
        (ValuedFontaine.Tilt (Completed K) p)))
  simpa only [generalCyclotomicLogArgument, map_zero] using hinj.ne hteich

def generalCyclotomicLogPartial (n : ℕ) :
    ValuedFontaine.AInfInvertP (Completed K) p :=
  ∑ k ∈ Finset.range n,
    generalRationalToAInfInvertP K p ((-1 : ℚ)^k / (k+1)) *
      generalCyclotomicLogArgument K p^(k+1)

def generalCyclotomicLogCauchy :
    AdicCompletion.AdicCauchySequence
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p))
      (ValuedFontaine.AInfInvertP (Completed K) p) :=
  AdicCompletion.AdicCauchySequence.mk _ _
    (generalCyclotomicLogPartial K p) (by
      intro n
      let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
      have hpow : generalCyclotomicLogArgument K p^(n+1) ∈ I^n :=
        Ideal.pow_le_pow_right (Nat.le_succ n)
          (Ideal.pow_mem_pow (generalCyclotomicLogArgument_mem K p) _)
      have hmem := (I^n).mul_mem_left
        (generalRationalToAInfInvertP K p ((-1 : ℚ)^n / (n+1))) hpow
      simpa [SModEq.sub_mem,generalCyclotomicLogPartial,Finset.sum_range_succ,I]
        using (I^n).neg_mem hmem)

def generalCyclotomicPeriod :
    ValuedFontaine.deRhamPlus (Completed K) p :=
  AdicCompletion.mk _ _ (generalCyclotomicLogCauchy K p)

theorem generalCyclotomicPeriod_projection (n : ℕ) :
    ValuedFontaine.deRhamProjection (Completed K) p n
      (generalCyclotomicPeriod K p) =
      Ideal.Quotient.mk
        ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p))^n)
        (generalCyclotomicLogPartial K p n) := rfl

theorem generalCyclotomicPeriod_reduction_zero :
    ValuedFontaine.deRhamReduction (Completed K) p
      (generalCyclotomicPeriod K p) = 0 := by
  have hproj := generalCyclotomicPeriod_projection K p 1
  have hpartial : generalCyclotomicLogPartial K p 1 =
      generalCyclotomicLogArgument K p := by
    simp [generalCyclotomicLogPartial, generalRationalToAInfInvertP]
  rw [hpartial] at hproj
  have hzero : ValuedFontaine.deRhamProjection (Completed K) p 1
      (generalCyclotomicPeriod K p) = 0 := by
    rw [hproj]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [show RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) ^ 1 =
        RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) by simp]
      exact generalCyclotomicLogArgument_mem K p)
  have hmem : generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 1 := hzero
  rw [← ValuedFontaine.deRhamReductionIdeal_eq_projective_one] at hmem
  exact hmem

theorem generalCyclotomicPeriod_projection_two :
    ValuedFontaine.deRhamProjection (Completed K) p 2
      (generalCyclotomicPeriod K p) =
    ValuedFontaine.deRhamProjection (Completed K) p 2
      (ValuedFontaine.toDeRhamPlus (Completed K) p
        (generalCyclotomicLogArgument K p)) := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  have hsq : generalCyclotomicLogArgument K p ^ 2 ∈ I ^ 2 :=
    Ideal.pow_mem_pow (generalCyclotomicLogArgument_mem K p) 2
  have hpartial : generalCyclotomicLogPartial K p 2 =
      generalCyclotomicLogArgument K p +
        generalRationalToAInfInvertP K p ((-1 : ℚ) / 2) *
          generalCyclotomicLogArgument K p ^ 2 := by
    simp [generalCyclotomicLogPartial, Finset.sum_range_succ]
    norm_num
  rw [generalCyclotomicPeriod_projection, hpartial]
  change Ideal.Quotient.mk (I ^ 2) _ = Ideal.Quotient.mk (I ^ 2) _
  change Ideal.Quotient.mk (I ^ 2) _ =
    Ideal.Quotient.mk (I ^ 2) (algebraMap _ _ (generalCyclotomicLogArgument K p))
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [map_add]
  have hh : Ideal.Quotient.mk (I ^ 2)
      (generalRationalToAInfInvertP K p ((-1 : ℚ) / 2) *
        generalCyclotomicLogArgument K p ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((I ^ 2).mul_mem_left _ hsq)
  rw [hh, add_zero]

theorem galois_generalRationalToAInfInvertP
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (q : ℚ) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ)
      (generalRationalToAInfInvertP K p q) =
        generalRationalToAInfInvertP K p q := by
  unfold generalRationalToAInfInvertP
  exact galois_cohenToAInfInvertP K p σ _

theorem galois_generalCyclotomicLogPartial
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ)
      (generalCyclotomicLogPartial K p n) =
    ∑ k ∈ Finset.range n,
      generalRationalToAInfInvertP K p ((-1 : ℚ)^k / (k+1)) *
        (ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
          (completedGaloisValuedHom K σ)
          (generalCyclotomicLogArgument K p))^(k+1) := by
  simp [generalCyclotomicLogPartial, map_sum, map_mul, map_pow,
    galois_generalRationalToAInfInvertP K p]

theorem galois_generalCyclotomicPeriod_projection
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    ValuedFontaine.deRhamProjection (Completed K) p n
      (deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p)) =
    Ideal.Quotient.mk
      ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p))^n)
      (ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ)
        (generalCyclotomicLogPartial K p n)) := by
  change ValuedFontaine.deRhamProjection (Completed K) p n
    (ValuedFontaine.valuedAutomorphismDeRhamPlusMap (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicPeriod K p)) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlusMap_projection,
    generalCyclotomicPeriod_projection]
  exact ValuedFontaine.valuedAutomorphismDeRhamLevel_mk (Completed K) p _ n _

theorem generalCyclotomicPeriod_mem_square_iff :
    generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 ↔
    generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  change ValuedFontaine.deRhamProjection (Completed K) p 2
    (generalCyclotomicPeriod K p) = 0 ↔ _
  rw [generalCyclotomicPeriod_projection_two]
  change AdicCompletion.evalₐ
    (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) 2
    (AdicCompletion.of _ _ (generalCyclotomicLogArgument K p)) = 0 ↔ _
  rw [AdicCompletion.evalₐ_of]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem generalCyclotomicPeriod_unit_multiple_of_not_square
    (hprimitive : generalCyclotomicLogArgument K p ∉
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2) :
    ∃ u : ValuedFontaine.deRhamPlus (Completed K) p,
      IsUnit u ∧
      generalCyclotomicPeriod K p =
        ValuedFontaine.toDeRhamPlus (Completed K) p
          (ValuedFontaine.explicitThetaQKernelElement (Completed K) p) * u := by
  let I := RingHom.ker (ValuedFontaine.deRhamReduction (Completed K) p)
  let θ := ValuedFontaine.toDeRhamPlus (Completed K) p
    (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)
  have ht : generalCyclotomicPeriod K p ∈ I :=
    generalCyclotomicPeriod_reduction_zero K p
  rw [show I = Ideal.span {θ} from
    ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p,
    Ideal.mem_span_singleton] at ht
  obtain ⟨u, hu⟩ := ht
  refine ⟨u, ?_, hu⟩
  apply (ValuedFontaine.deRhamPlus_isUnit_iff_reduction_ne_zero (Completed K) p u).mpr
  intro hzero
  have huI : u ∈ I := hzero
  have hθI : θ ∈ I := by
    rw [show I = Ideal.span {θ} from
      ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p]
    exact Ideal.mem_span_singleton_self θ
  have hsq : θ * u ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hθI huI
  have ht2 : generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
    rw [ValuedFontaine.deRhamProjectiveFiltration_eq_adic]
    exact hu ▸ hsq
  exact hprimitive ((generalCyclotomicPeriod_mem_square_iff K p).mp ht2)

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133GeneralCyclotomicPeriodScratch -/


/- BEGIN NT0133CyclotomicEisensteinScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

open Polynomial

/-- The shifted degree-`p` polynomial defining the next cyclotomic level. -/
private noncomputable def NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial {R : Type*} [CommRing R]
    (p : ℕ) (ζ : R) : R[X] := (X + 1) ^ p - C ζ

private theorem NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_monic
    {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) (hp : 0 < p) (ζ : R) :
    (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ).Monic := by
  unfold NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial
  apply Polynomial.Monic.sub_of_left ((monic_X_add_C (1 : R)).pow p)
  apply Polynomial.degree_lt_degree
  simpa only [natDegree_C, natDegree_pow_X_add_C] using hp

private theorem NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_natDegree
    {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) (hp : 0 < p) (ζ : R) :
    (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ).natDegree = p := by
  unfold NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simpa only [map_one] using natDegree_pow_X_add_C (R := R) p (1 : R)
  · have hpow : ((X + 1 : R[X]) ^ p).natDegree = p := by
      simpa only [map_one] using natDegree_pow_X_add_C (R := R) p (1 : R)
    simpa only [natDegree_C, hpow] using hp

theorem cyclotomicStepPolynomial_eisenstein
    {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) (hp : p.Prime)
    (P : Ideal R) (hP : P ≠ ⊤) (hpmem : (p : R) ∈ P)
    (ζ : R) (hconst : 1 - ζ ∈ P) (hnotSq : 1 - ζ ∉ P ^ 2) :
    (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ).IsEisensteinAt P := by
  have hmonic := NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_monic p hp.pos ζ
  apply hmonic.isEisensteinAt_of_mem_of_notMem hP
  · intro k hk
    rw [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_natDegree p hp.pos ζ] at hk
    by_cases hk0 : k = 0
    · subst k
      simpa [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial, coeff_sub, coeff_X_add_one_pow] using hconst
    have hdiv : p ∣ p.choose k := hp.dvd_choose_self hk0 hk
    obtain ⟨d, hd⟩ := hdiv
    have hC : (C ζ).coeff k = 0 := by simp [coeff_C, hk0]
    rw [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial, coeff_sub, hC, sub_zero,
      coeff_X_add_one_pow, hd, Nat.cast_mul]
    simpa only [mul_comm] using P.mul_mem_left (d : R) hpmem
  · simpa [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial, coeff_sub, coeff_X_add_one_pow]
      using hnotSq

theorem cyclotomicStepPolynomial_root_derivative
    {R : Type*} [CommRing R] (p : ℕ) (ζ ξ : R) (hξ : ξ ^ p = ζ) :
    (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ).eval (ξ - 1) = 0 ∧
      (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ).derivative.eval (ξ - 1) =
        (p : R) * ξ ^ (p - 1) := by
  constructor
  · simp [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial, eval_sub, eval_pow, hξ]
  · simp [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial, derivative_sub, derivative_pow,
      eval_mul, eval_pow]

theorem cyclotomicStepPolynomial_irreducible
    {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) (hp : p.Prime)
    (P : Ideal R) (hP : P.IsPrime) (hpmem : (p : R) ∈ P)
    (ζ : R) (hconst : 1 - ζ ∈ P) (hnotSq : 1 - ζ ∉ P ^ 2) :
    Irreducible (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p ζ) := by
  have hE := cyclotomicStepPolynomial_eisenstein p hp P hP.ne_top
    hpmem ζ hconst hnotSq
  exact hE.irreducible hP
    (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_monic p hp.pos ζ).isPrimitive
    (by rw [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_natDegree p hp.pos ζ]; exact hp.pos)

theorem cyclotomicStepPolynomial_irreducible_fraction
    {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p : ℕ) (hp : p.Prime)
    (P : Ideal R) (hP : P.IsPrime) (hpmem : (p : R) ∈ P)
    (ζ : R) (hconst : 1 - ζ ∈ P) (hnotSq : 1 - ζ ∉ P ^ 2) :
    Irreducible (NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial p
      (algebraMap R K ζ)) := by
  have hmonic := NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial_monic p hp.pos ζ
  have hirr := cyclotomicStepPolynomial_irreducible p hp P hP
    hpmem ζ hconst hnotSq
  have hmap := (hmonic.irreducible_iff_irreducible_map_fraction_map
    (K := K)).mp hirr
  simpa [NT0133CyclotomicEisensteinScratch_cyclotomicStepPolynomial] using hmap

/-- The first cyclotomic step remains Eisenstein after extending integer
coefficients to a ring where `p` is a uniformizer. -/
theorem firstCyclotomic_eisenstein
    {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] (P : Ideal R) (hP : P ≠ ⊤)
    (hpmem : (p : R) ∈ P) (hpnotSq : (p : R) ∉ P ^ 2) :
    (((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom R)).IsEisensteinAt P := by
  let f : ℤ[X] := (cyclotomic p ℤ).comp (X + 1)
  have hf := cyclotomic_comp_X_add_one_isEisensteinAt p
  have hmonic : f.Monic := by
    dsimp [f]
    convert (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by
      intro h
      rw [natDegree_X_add_C] at h
      exact zero_ne_one h.symm)
  have hmapmonic : (f.map (Int.castRingHom R)).Monic := hmonic.map _
  apply hmapmonic.isEisensteinAt_of_mem_of_notMem hP
  · intro k hk
    rw [hmonic.natDegree_map] at hk
    have hmem := hf.mem hk
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    change f.coeff k = _ at hd
    rw [coeff_map, hd, map_mul]
    convert P.mul_mem_right ((Int.castRingHom R) d) hpmem using 1
    simp
  · have hconst : f.coeff 0 = (p : ℤ) := by
      simp [f, coeff_zero_eq_eval_zero, cyclotomic_prime,
        eval_finset_sum, eval_pow]
    simpa [coeff_map, hconst] using hpnotSq

theorem firstCyclotomic_eisenstein_of_irreducible
    {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] (hpR : Irreducible (p : R)) :
    (((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom R)).IsEisensteinAt
      (Ideal.span {(p : R)}) := by
  have hnotUnit : ¬IsUnit (p : R) := hpR.not_isUnit
  have hnotSq : (p : R) ∉ (Ideal.span {(p : R)}) ^ 2 := by
    intro h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    have hle : 2 ≤ 1 :=
      (pow_dvd_pow_iff hpR.ne_zero hnotUnit).mp
        (by simpa only [pow_one] using h)
    omega
  apply firstCyclotomic_eisenstein p _
  · intro h
    exact hnotUnit (Ideal.span_singleton_eq_top.mp h)
  · exact Ideal.mem_span_singleton_self _
  · exact hnotSq

theorem firstCyclotomic_eisenstein_witt
    (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] :
    (((cyclotomic p ℤ).comp (X + 1)).map
      (Int.castRingHom (WittVector p k))).IsEisensteinAt
        (Ideal.span {(p : WittVector p k)}) :=
  firstCyclotomic_eisenstein_of_irreducible p (WittVector.irreducible p)

theorem firstCyclotomic_irreducible_fraction_witt
    (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] :
    Irreducible ((((cyclotomic p ℤ).comp (X + 1)).map
      (Int.castRingHom (WittVector p k))).map
        (algebraMap (WittVector p k) (ValuedFontaine.WittCoefficientField p k))) := by
  let R := WittVector p k
  let F := ValuedFontaine.WittCoefficientField p k
  let q : R[X] := ((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom R)
  have hP : (Ideal.span {(p : R)}).IsPrime :=
    (Ideal.span_singleton_prime (WittVector.irreducible p).ne_zero).2
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (WittVector.irreducible p))
  have hE : q.IsEisensteinAt (Ideal.span {(p : R)}) :=
    firstCyclotomic_eisenstein_witt p
  have hmonic : q.Monic := by
    dsimp [q]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by
      intro h
      rw [natDegree_X_add_C] at h
      exact zero_ne_one h.symm)
  have hpos : 0 < q.natDegree := by
    dsimp [q]
    rw [(by
      convert (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm) :
          ((cyclotomic p ℤ).comp (X + 1)).Monic).natDegree_map]
    rw [natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one,
      natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  have hirr : Irreducible q := hE.irreducible hP hmonic.isPrimitive hpos
  exact (hmonic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr

/-- An Eisenstein generator over a DVR with a finite separable power basis
already generates the integral closure. The discriminant needs no explicit
formula: its nonvanishing and DVR factorization suffice. -/
theorem integral_mem_adjoin_of_eisenstein_uniformizer
    {R K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsFractionRing R K]
    [Algebra.IsSeparable K L]
    (π : R) (hπ : Prime π)
    (hfactor : ∀ d : R, d ≠ 0 → ∃ (n : ℕ) (u : Rˣ), d = π ^ n * u)
    (B : PowerBasis K L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    {z : L} (hz : IsIntegral R z) :
    z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
  letI := B.finite
  let D : K := Algebra.discr K B.basis
  have hDint : IsIntegral R D :=
    Algebra.discr_isIntegral K (fun i => by
      simpa only [B.basis_eq_pow] using hB.pow i.val)
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hDint
  have hDne : D ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have hdne : d ≠ 0 := by
    intro h
    apply hDne
    simpa [h] using hd.symm
  obtain ⟨n, u, hu⟩ := hfactor d hdne
  have hdisc : D • z ∈ Algebra.adjoin R ({B.gen} : Set L) :=
    Algebra.discr_mul_isIntegral_mem_adjoin K hB hz
  have hdiscR : d • z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L, hd]
    simpa only [Algebra.smul_def] using hdisc
  have hpow : π ^ n • z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
    have hunit := (Algebra.adjoin R ({B.gen} : Set L)).smul_mem hdiscR (↑(u⁻¹) : R)
    rw [hu] at hunit
    have hcancel : (↑(u⁻¹) : R) * (π ^ n * (u : R)) = π ^ n := by
      calc
        _ = ((↑(u⁻¹) : R) * u) * π ^ n := by ring
        _ = π ^ n := by simp [← Units.val_mul]
    simpa only [smul_smul, hcancel] using hunit
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    hπ hB hz hpow hE

theorem integral_mem_adjoin_of_eisenstein_witt
    (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p]
    {L : Type*} [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p k) L]
    [Algebra (WittVector p k) L]
    [IsScalarTower (WittVector p k) (ValuedFontaine.WittCoefficientField p k) L]
    [Algebra.IsSeparable (ValuedFontaine.WittCoefficientField p k) L]
    (B : PowerBasis (ValuedFontaine.WittCoefficientField p k) L)
    (hB : IsIntegral (WittVector p k) B.gen)
    (hE : (minpoly (WittVector p k) B.gen).IsEisensteinAt
      (Ideal.span {(p : WittVector p k)}))
    {z : L} (hz : IsIntegral (WittVector p k) z) :
    z ∈ Algebra.adjoin (WittVector p k) ({B.gen} : Set L) := by
  apply integral_mem_adjoin_of_eisenstein_uniformizer
    (π := (p : WittVector p k))
  · exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (WittVector.irreducible p)
  · intro d hd
    exact WittVector.exists_eq_pow_p_mul' d hd
  · exact hB
  · exact hE
  · exact hz

theorem trace_eq_zero_of_nontrivial_eigenvalue
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E ≃ₐ[F] E) (ω : F) (hω : ω ≠ 1) (x : E)
    (hx : γ x = ω • x) : Algebra.trace F E x = 0 := by
  have htrace := Algebra.trace_eq_of_algEquiv γ x
  rw [hx, map_smul] at htrace
  have hmul : (ω - 1) * Algebra.trace F E x = 0 := by
    calc
      (ω - 1) * Algebra.trace F E x =
          ω * Algebra.trace F E x - Algebra.trace F E x := by ring
      _ = 0 := by simpa only [smul_eq_mul] using sub_eq_zero.mpr htrace
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω)

theorem trace_pow_eq_zero_of_cyclic_eigenvalue
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E ≃ₐ[F] E) (ω : F) (x : E)
    (hx : γ x = ω • x) (j : ℕ) (hωj : ω ^ j ≠ 1) :
    Algebra.trace F E (x ^ j) = 0 := by
  apply trace_eq_zero_of_nontrivial_eigenvalue γ (ω ^ j) hωj
  rw [map_pow, hx, _root_.smul_pow]

theorem trace_adjoin_divisible_of_trace_powers
    {R F E : Type*} [CommRing R] [Field F] [Field E]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [Module.Finite F E]
    (p : ℕ) (x : E)
    (hpow : ∀ j : ℕ, ∃ c : R,
      Algebra.trace F E (x ^ j) = (p : F) * algebraMap R F c)
    {z : E} (hz : z ∈ Algebra.adjoin R ({x} : Set E)) :
    ∃ c : R, Algebra.trace F E z = (p : F) * algebraMap R F c := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P, rfl⟩ := hz
  classical
  choose c hc using hpow
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * c j, ?_⟩
  change Algebra.trace F E (aeval x P) = _
  rw [aeval_eq_sum_range, map_sum, map_sum]
  simp_rw [LinearMap.map_smul_of_tower, hc]
  simp_rw [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def]
  ring

theorem trace_powers_divisible_of_cyclic_root
    {R F E : Type*} [CommRing R] [Field F] [Field E]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [FiniteDimensional F E]
    (p : ℕ) [Fact p.Prime] (hrank : Module.finrank F E = p)
    (x : E) (β : R) (hxpow : x ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ x = ω • x) (j : ℕ) :
    ∃ c : R, Algebra.trace F E (x ^ j) =
      (p : F) * algebraMap R F c := by
  by_cases hj : p ∣ j
  · obtain ⟨q, rfl⟩ := hj
    refine ⟨β ^ q, ?_⟩
    rw [mul_comm p q, pow_mul, show (x ^ q) ^ p = (x ^ p) ^ q by
      rw [← pow_mul, ← pow_mul, mul_comm], hxpow, ← map_pow,
      IsScalarTower.algebraMap_apply R F E]
    rw [Algebra.trace_algebraMap, hrank]
    simp [nsmul_eq_mul]
  · refine ⟨0, ?_⟩
    have hωj : ω ^ j ≠ 1 := by
      intro h
      exact hj ((hω.pow_eq_one_iff_dvd j).mp h)
    rw [trace_pow_eq_zero_of_cyclic_eigenvalue γ ω x hγ j hωj]
    simp

theorem normalizedTrace_integral_of_cyclic_eisenstein
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [IsFractionRing R F]
    [Algebra.IsSeparable F E]
    (π : R) (hπ : Prime π)
    (hfactor : ∀ d : R, d ≠ 0 → ∃ (n : ℕ) (u : Rˣ), d = π ^ n * u)
    (p : ℕ) [Fact p.Prime] (B : PowerBasis F E)
    (hrank : Module.finrank F E = p)
    (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    (β : R) (hxpow : B.gen ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ B.gen = ω • B.gen)
    {z : E} (hz : IsIntegral R z) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  letI := B.finite
  have hzAdjoin := integral_mem_adjoin_of_eisenstein_uniformizer
    π hπ hfactor B hB hE hz
  obtain ⟨c, hc⟩ := trace_adjoin_divisible_of_trace_powers p B.gen
    (trace_powers_divisible_of_cyclic_root p hrank B.gen β hxpow ω hω γ hγ)
    hzAdjoin
  refine ⟨c, ?_⟩
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, hc, hrank]
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [smul_eq_mul, hp0]

theorem normalizedTrace_integral_of_cyclic_eisenstein_dvr
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R]
    [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [IsFractionRing R F]
    [Algebra.IsSeparable F E]
    (π : R) (hπ : Irreducible π)
    (p : ℕ) [Fact p.Prime] (B : PowerBasis F E)
    (hrank : Module.finrank F E = p)
    (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    (β : R) (hxpow : B.gen ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ B.gen = ω • B.gen)
    {z : E} (hz : IsIntegral R z) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  apply normalizedTrace_integral_of_cyclic_eisenstein
    π (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ)
    (fun d hd => by
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hπ
      exact ⟨n, u, by simpa [mul_comm] using hu⟩)
    p B hrank hB hE β hxpow ω hω γ hγ hz


end LeanNTBench.PAdicHodge


/- END NT0133CyclotomicEisensteinScratch -/


/- BEGIN NT0133CyclotomicFieldsScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

/-- The actual `p^n`-cyclotomic field inside the completed algebraic closure. -/
def generalCyclotomicField (n : ℕ) : IntermediateField (CoefficientField K p) (Completed K) :=
  IntermediateField.adjoin (CoefficientField K p) {generalCyclotomicRoot K p n}

def generalCyclotomicFieldRoot (n : ℕ) : generalCyclotomicField K p n :=
  ⟨generalCyclotomicRoot K p n,
    IntermediateField.subset_adjoin (CoefficientField K p)
      {generalCyclotomicRoot K p n} (Set.mem_singleton _)⟩

theorem generalCyclotomicFieldRoot_primitive (n : ℕ) :
    IsPrimitiveRoot (generalCyclotomicFieldRoot K p n) (p ^ n) := by
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact generalCyclotomicRoot_primitive K p n

instance generalCyclotomicField_isCyclotomicExtension (n : ℕ) [NeZero (p ^ n)] :
    IsCyclotomicExtension {p ^ n} (CoefficientField K p)
      (generalCyclotomicField K p n) := by
  change IsCyclotomicExtension {p ^ n} (CoefficientField K p)
    (IntermediateField.adjoin (CoefficientField K p)
      {generalCyclotomicRoot K p n}).toSubalgebra
  have hrootAlg : IsAlgebraic (CoefficientField K p) (generalCyclotomicRoot K p n) := by
    apply IsAlgebraic.of_pow (NeZero.pos (p ^ n))
    simpa [(generalCyclotomicRoot_primitive K p n).pow_eq_one] using
      (isAlgebraic_algebraMap (A := Completed K) (1 : CoefficientField K p))
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hrootAlg]
  exact (generalCyclotomicRoot_primitive K p n).adjoin_isCyclotomicExtension
    (CoefficientField K p)

instance generalCyclotomicField_finiteDimensional (n : ℕ) [NeZero (p ^ n)] :
    FiniteDimensional (CoefficientField K p) (generalCyclotomicField K p n) :=
  IsCyclotomicExtension.finiteDimensional {p ^ n} _ _

def generalCyclotomicFieldPowerBasis (n : ℕ) [NeZero (p ^ n)] :
    PowerBasis (CoefficientField K p) (generalCyclotomicField K p n) :=
  (generalCyclotomicFieldRoot_primitive K p n).powerBasis _

@[simp] theorem generalCyclotomicFieldPowerBasis_gen (n : ℕ) [NeZero (p ^ n)] :
    (generalCyclotomicFieldPowerBasis K p n).gen = generalCyclotomicFieldRoot K p n := by
  simp [generalCyclotomicFieldPowerBasis]

/-- Each cyclotomic level embeds into the next one, since the lower root is a
power of the higher root.  This is the concrete tower map used by trace
descent. -/
theorem generalCyclotomicField_le_succ (n : ℕ) :
    generalCyclotomicField K p n ≤ generalCyclotomicField K p (n + 1) := by
  unfold generalCyclotomicField
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst z
  rw [← generalCyclotomicRoot_compatible K p n]
  exact IntermediateField.pow_mem _
    (IntermediateField.subset_adjoin (CoefficientField K p)
      {generalCyclotomicRoot K p (n + 1)} (Set.mem_singleton _)) p

def generalCyclotomicFieldInclusion (n : ℕ) :
    generalCyclotomicField K p n →ₐ[CoefficientField K p]
      generalCyclotomicField K p (n + 1) :=
  IntermediateField.inclusion (generalCyclotomicField_le_succ K p n)

theorem generalCyclotomicFieldRoot_pow (n : ℕ) :
    (generalCyclotomicFieldRoot K p (n + 1)) ^ p =
      generalCyclotomicFieldInclusion K p n (generalCyclotomicFieldRoot K p n) := by
  apply Subtype.ext
  exact generalCyclotomicRoot_compatible K p n


end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicFieldsScratch -/


/- BEGIN NT0133ActualCyclotomicTower: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance : IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))

/-- The actual compositum `K(ζ_{p^n})` inside the fixed completed algebraic
closure. -/
def actualCyclotomicField (n : ℕ) : IntermediateField K (Completed K) :=
  IntermediateField.adjoin K {generalCyclotomicRoot K p n}

def actualCyclotomicFieldRoot (n : ℕ) : actualCyclotomicField K p n :=
  ⟨generalCyclotomicRoot K p n,
    IntermediateField.subset_adjoin K {generalCyclotomicRoot K p n}
      (Set.mem_singleton _)⟩

theorem actualCyclotomicFieldRoot_primitive (n : ℕ) :
    IsPrimitiveRoot (actualCyclotomicFieldRoot K p n) (p ^ n) := by
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact generalCyclotomicRoot_primitive K p n

theorem actualCyclotomicField_le_succ (n : ℕ) :
    actualCyclotomicField K p n ≤ actualCyclotomicField K p (n + 1) := by
  unfold actualCyclotomicField
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst z
  rw [← generalCyclotomicRoot_compatible K p n]
  exact IntermediateField.pow_mem _
    (IntermediateField.subset_adjoin K {generalCyclotomicRoot K p (n + 1)}
      (Set.mem_singleton _)) p

def actualCyclotomicFieldInclusion (n : ℕ) :
    actualCyclotomicField K p n →ₐ[K] actualCyclotomicField K p (n + 1) :=
  IntermediateField.inclusion (actualCyclotomicField_le_succ K p n)

theorem actualCyclotomicFieldRoot_pow (n : ℕ) :
    (actualCyclotomicFieldRoot K p (n + 1)) ^ p =
      actualCyclotomicFieldInclusion K p n
        (actualCyclotomicFieldRoot K p n) := by
  apply Subtype.ext
  exact generalCyclotomicRoot_compatible K p n

instance actualCyclotomicField_isCyclotomicExtension (n : ℕ)
    [NeZero (p ^ n)] :
    IsCyclotomicExtension {p ^ n} K (actualCyclotomicField K p n) := by
  change IsCyclotomicExtension {p ^ n} K
    (IntermediateField.adjoin K {generalCyclotomicRoot K p n}).toSubalgebra
  have hrootAlg : IsAlgebraic K (generalCyclotomicRoot K p n) := by
    apply IsAlgebraic.of_pow (NeZero.pos (p ^ n))
    simpa [(generalCyclotomicRoot_primitive K p n).pow_eq_one] using
      (isAlgebraic_algebraMap (A := Completed K) (1 : K))
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hrootAlg]
  exact (generalCyclotomicRoot_primitive K p n).adjoin_isCyclotomicExtension K

instance actualCyclotomicField_finiteDimensional (n : ℕ)
    [NeZero (p ^ n)] :
    FiniteDimensional K (actualCyclotomicField K p n) :=
  IsCyclotomicExtension.finiteDimensional {p ^ n} _ _

/-- The image of the actual base field as an intermediate field over the
Cohen coefficient field. -/
def cohenBaseField : IntermediateField (CoefficientField K p) (Completed K) :=
  (IsScalarTower.toAlgHom (CoefficientField K p) K (Completed K)).fieldRange

instance cohenBaseField_finiteDimensional :
    FiniteDimensional (CoefficientField K p) (cohenBaseField K p) := by
  letI : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
  exact Module.Finite.equiv
    (AlgEquiv.ofInjectiveField
      (IsScalarTower.toAlgHom (CoefficientField K p) K (Completed K))).toLinearEquiv

/-- The restricted actual cyclotomic field is exactly the compositum of the
embedded base field and the pure Cohen-base cyclotomic field. -/
theorem actualCyclotomicField_restrictScalars_eq_sup (n : ℕ) :
    IntermediateField.restrictScalars (CoefficientField K p)
      (actualCyclotomicField K p n) =
      cohenBaseField K p ⊔ generalCyclotomicField K p n := by
  let F := CoefficientField K p
  let z := generalCyclotomicRoot K p n
  let f : K →ₐ[F] Completed K := IsScalarTower.toAlgHom F K (Completed K)
  let e : K ≃ₐ[F] f.fieldRange := AlgEquiv.ofInjectiveField f
  change (IntermediateField.adjoin K {z}).restrictScalars F =
    f.fieldRange ⊔ IntermediateField.adjoin F {z}
  calc
    (IntermediateField.adjoin K {z}).restrictScalars F =
        (IntermediateField.adjoin f.fieldRange {z}).restrictScalars F := by
      apply IntermediateField.restrictScalars_adjoin_of_algEquiv e
      ext x
      rfl
    _ = f.fieldRange ⊔ IntermediateField.adjoin F {z} :=
      IntermediateField.restrictScalars_adjoin_eq_sup (F := F) f.fieldRange
        ({z} : Set (Completed K))

/-- The pure Cohen-base cyclotomic field embeds into the actual compositum
`K(ζ_{p^n})`. -/
theorem generalCyclotomicField_le_actual_restrictScalars (n : ℕ) :
    generalCyclotomicField K p n ≤
      IntermediateField.restrictScalars (CoefficientField K p)
        (actualCyclotomicField K p n) := by
  unfold generalCyclotomicField actualCyclotomicField
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst z
  exact IntermediateField.subset_adjoin K {generalCyclotomicRoot K p n}
    (Set.mem_singleton _)

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualCyclotomicTower -/


/- BEGIN NT0133CohenBaseIntegers: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- The actual base integer ring is the integral closure of its Witt
coefficient ring in the actual base field. -/
instance cohenBaseIntegers_isIntegralClosure :
    IsIntegralClosure (baseIntegers K) (CoefficientRing K p) K := by
  letI : Algebra.IsIntegral (CoefficientRing K p) (baseIntegers K) :=
    Algebra.IsIntegral.of_finite (CoefficientRing K p) (baseIntegers K)
  letI : IsIntegrallyClosed (baseIntegers K) := inferInstance
  exact IsIntegralClosure.of_isIntegrallyClosed
    (baseIntegers K) (CoefficientRing K p) K

instance cohenBaseIntegers_isDedekindDomain :
    IsDedekindDomain (baseIntegers K) := inferInstance

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CohenBaseIntegers -/


/- BEGIN NT0133EisensteinLocalScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

open Polynomial

namespace LeanNTBench.PAdicHodge

theorem eisenstein_powerBasis_isLocal
    {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (B : PowerBasis R S)
    (hE : (minpoly R B.gen).IsEisensteinAt (IsLocalRing.maximalIdeal R)) :
    IsLocalRing S := by
  let P := IsLocalRing.maximalIdeal R
  haveI : Module.Finite R S := B.finite
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hgen (M : Ideal S) [hM : M.IsMaximal] : B.gen ∈ M := by
    have hMP : M.comap (algebraMap R S) = P :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hPow : B.gen ^ (minpoly R B.gen).natDegree ∈
        Ideal.map (algebraMap R S) P := by
      apply hE.isWeaklyEisensteinAt.pow_natDegree_le_of_aeval_zero_of_monic_mem_map
        (minpoly.aeval R B.gen) (minpoly.monic B.isIntegral_gen) _
      simp [minpoly.monic B.isIntegral_gen]
    have hMap : Ideal.map (algebraMap R S) P ≤ M := by
      rw [Ideal.map_le_iff_le_comap, hMP]
    exact hM.isPrime.mem_of_pow_mem _ (hMap hPow)
  have hunique (M N : Ideal S) (hM : M.IsMaximal) (hN : N.IsMaximal) : M = N := by
    letI : M.IsMaximal := hM
    letI : N.IsMaximal := hN
    have hMP : M.comap (algebraMap R S) = P :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hNP : N.comap (algebraMap R S) = P :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal N)
    apply le_antisymm
    · intro a ha
      obtain ⟨f, rfl⟩ := B.exists_eq_aeval' a
      have hconst : (algebraMap R S) (f.coeff 0) ∈ M := by
        have hpoly : (aeval B.gen) f = B.gen * (aeval B.gen) f.divX +
            (algebraMap R S) (f.coeff 0) := by
          calc
            (aeval B.gen) f = (aeval B.gen) (X * f.divX + C (f.coeff 0)) :=
              congrArg _ (X_mul_divX_add f).symm
            _ = _ := by
              rw [map_add, map_mul, aeval_X, aeval_C]
        rw [hpoly] at ha
        have hmul : B.gen * (aeval B.gen) f.divX ∈ M := M.mul_mem_right _ (hgen M)
        simpa only [add_sub_cancel_left] using M.sub_mem ha hmul
      have hcoeff : f.coeff 0 ∈ P := by
        rw [← hMP, Ideal.mem_comap]
        exact hconst
      have hpoly : (aeval B.gen) f = B.gen * (aeval B.gen) f.divX +
          (algebraMap R S) (f.coeff 0) := by
        calc
          (aeval B.gen) f = (aeval B.gen) (X * f.divX + C (f.coeff 0)) :=
            congrArg _ (X_mul_divX_add f).symm
          _ = _ := by
            rw [map_add, map_mul, aeval_X, aeval_C]
      rw [hpoly]
      apply N.add_mem (N.mul_mem_right _ (hgen N))
      rw [← Ideal.mem_comap, hNP]
      exact hcoeff
    · intro a ha
      obtain ⟨f, rfl⟩ := B.exists_eq_aeval' a
      have hpoly : (aeval B.gen) f = B.gen * (aeval B.gen) f.divX +
          (algebraMap R S) (f.coeff 0) := by
        calc
          (aeval B.gen) f = (aeval B.gen) (X * f.divX + C (f.coeff 0)) :=
            congrArg _ (X_mul_divX_add f).symm
          _ = _ := by
            rw [map_add, map_mul, aeval_X, aeval_C]
      rw [hpoly] at ha ⊢
      have hconst : (algebraMap R S) (f.coeff 0) ∈ N :=
        by
          have hmul : B.gen * (aeval B.gen) f.divX ∈ N := N.mul_mem_right _ (hgen N)
          simpa only [add_sub_cancel_left] using N.sub_mem ha hmul
      have hcoeff : f.coeff 0 ∈ P := by
        rw [← hNP, Ideal.mem_comap]
        exact hconst
      apply M.add_mem (M.mul_mem_right _ (hgen M))
      rw [← Ideal.mem_comap, hMP]
      exact hcoeff
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  exact IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => hunique N M hN hM⟩

theorem eisenstein_powerBasis_isDVR
    {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [IsDedekindDomain S]
    (B : PowerBasis R S)
    (hE : (minpoly R B.gen).IsEisensteinAt (IsLocalRing.maximalIdeal R)) :
    IsDiscreteValuationRing S := by
  let P := IsLocalRing.maximalIdeal R
  letI : IsLocalRing S := eisenstein_powerBasis_isLocal B hE
  haveI : Module.Finite R S := B.finite
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hgen : B.gen ∈ IsLocalRing.maximalIdeal S := by
    have hPow : B.gen ^ (minpoly R B.gen).natDegree ∈
        Ideal.map (algebraMap R S) P := by
      apply hE.isWeaklyEisensteinAt.pow_natDegree_le_of_aeval_zero_of_monic_mem_map
        (minpoly.aeval R B.gen) (minpoly.monic B.isIntegral_gen) _
      simp [minpoly.monic B.isIntegral_gen]
    have hMap : Ideal.map (algebraMap R S) P ≤ IsLocalRing.maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      have hcomap := IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := R) (S := S) (IsLocalRing.maximalIdeal S))
      simpa [P] using le_of_eq hcomap.symm
    exact (IsLocalRing.maximalIdeal.isMaximal S).isPrime.mem_of_pow_mem _ (hMap hPow)
  have hgen0 : B.gen ≠ 0 := by
    intro hg
    have hnot := hE.notMem
    have hzero : (minpoly R B.gen).coeff 0 = 0 := by
      have haeval := minpoly.aeval R B.gen
      have hmap : (algebraMap R S) ((minpoly R B.gen).coeff 0) = 0 := by
        rw [← eval₂_at_zero, ← aeval_def]
        conv_lhs => rw [← hg]
        exact haeval
      exact (FaithfulSMul.algebraMap_injective R S) (by simpa using hmap)
    exact hnot (by rw [hzero]; exact (P ^ 2).zero_mem)
  exact IsDiscreteValuationRing.mk (by
    intro hbot
    have : B.gen ∈ (⊥ : Ideal S) := by rw [← hbot]; exact hgen
    exact hgen0 (by simpa using this))

section IntegralClosure

variable {R F L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F]
  [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

noncomputable def eisensteinIntegralClosurePowerBasis
    (B : PowerBasis F L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (IsLocalRing.maximalIdeal R)) :
    PowerBasis R (integralClosure R L) := by
  letI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).mpr fun a b hab => by
      apply FaithfulSMul.algebraMap_injective R F
      apply (algebraMap F L).injective
      simpa only [IsScalarTower.algebraMap_apply R F L] using hab
  let x : integralClosure R L := ⟨B.gen, hB⟩
  letI : Module.IsTorsionFree R (integralClosure R L) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab => by
      apply (FaithfulSMul.algebraMap_injective R L)
      exact congrArg Subtype.val hab
  apply PowerBasis.ofAdjoinEqTop' (integralClosure.isIntegral x) (top_unique ?_)
  intro z hz
  have hzmem := integral_mem_adjoin_of_eisenstein_uniformizer
      (π := Classical.choose (IsDiscreteValuationRing.exists_irreducible R))
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)))
      (fun d hd => by
        obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd
          (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R))
        exact ⟨n, u, by simpa [mul_comm] using hu⟩)
      B hB (by
        simpa [
          (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)).maximalIdeal_eq]
          using hE)
      (z.property : IsIntegral R (z : L))
  obtain ⟨f, hf⟩ := Algebra.adjoin_mem_exists_aeval R B.gen hzmem
  have hxmem : x ∈ Algebra.adjoin R ({x} : Set (integralClosure R L)) :=
    Algebra.subset_adjoin (Set.mem_singleton x)
  have hval : (aeval x) f ∈ Algebra.adjoin R ({x} : Set (integralClosure R L)) :=
    Polynomial.aeval_mem_adjoin_singleton R x
  have heq : (aeval x) f = z := by
    apply Subtype.ext
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rw [Polynomial.sum_def]
    change (integralClosure R L).val
      (∑ n ∈ f.support, (algebraMap R (integralClosure R L)) (f.coeff n) * x ^ n) = _
    rw [map_sum]
    simp only [map_mul, map_pow, Subalgebra.coe_val]
    change f.sum (fun e a => (algebraMap R L) a * B.gen ^ e) = (z : L)
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] using hf
  exact heq ▸ hval

@[simp] theorem eisensteinIntegralClosurePowerBasis_gen
    (B : PowerBasis F L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (IsLocalRing.maximalIdeal R)) :
    ((eisensteinIntegralClosurePowerBasis B hB hE).gen : L) = B.gen := by
  letI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).mpr fun a b hab => by
      apply FaithfulSMul.algebraMap_injective R F
      apply (algebraMap F L).injective
      simpa only [IsScalarTower.algebraMap_apply R F L] using hab
  letI : Module.IsTorsionFree R (integralClosure R L) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab => by
      apply (FaithfulSMul.algebraMap_injective R L)
      exact congrArg Subtype.val hab
  unfold eisensteinIntegralClosurePowerBasis
  rw [PowerBasis.ofAdjoinEqTop'_gen]

theorem eisenstein_integralClosure_isDVR
    (B : PowerBasis F L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (IsLocalRing.maximalIdeal R)) :
    IsDiscreteValuationRing (integralClosure R L) := by
  letI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).mpr fun a b hab => by
      apply FaithfulSMul.algebraMap_injective R F
      apply (algebraMap F L).injective
      simpa only [IsScalarTower.algebraMap_apply R F L] using hab
  letI : IsDedekindDomain (integralClosure R L) :=
    integralClosure.isDedekindDomain R F L
  letI : FaithfulSMul R (integralClosure R L) :=
    (faithfulSMul_iff_algebraMap_injective R (integralClosure R L)).mpr fun a b hab => by
      apply (FaithfulSMul.algebraMap_injective R L)
      exact congrArg Subtype.val hab
  let BI := eisensteinIntegralClosurePowerBasis B hB hE
  apply eisenstein_powerBasis_isDVR BI
  have hmin : minpoly R BI.gen = minpoly R B.gen := by
    calc
      minpoly R BI.gen = minpoly R ((BI.gen : integralClosure R L) : L) :=
        (minpoly.algHom_eq (integralClosure R L).val Subtype.val_injective BI.gen).symm
      _ = minpoly R B.gen := by
        rw [eisensteinIntegralClosurePowerBasis_gen]
  simpa [hmin] using hE

end IntegralClosure

end LeanNTBench.PAdicHodge


/- END NT0133EisensteinLocalScratch -/


/- BEGIN NT0133PrimePowerEisenstein: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

open Polynomial

/-- Prime-power cyclotomic polynomials remain Eisenstein after shifting by
one and mapping coefficients to a DVR where `p` is a uniformizer. -/
theorem cyclotomicPrimePower_eisenstein
    {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] (k : ℕ)
    (P : Ideal R) (hP : P ≠ ⊤)
    (hpmem : (p : R) ∈ P) (hpnotSq : (p : R) ∉ P ^ 2) :
    (((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom R)).IsEisensteinAt P := by
  let f : ℤ[X] := (cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)
  have hf := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k
  have hmonic : f.Monic := by
    dsimp [f]
    convert (cyclotomic.monic (p ^ (k + 1)) ℤ).comp (monic_X_add_C 1) (by
      intro h
      rw [natDegree_X_add_C] at h
      exact zero_ne_one h.symm)
  have hmapmonic : (f.map (Int.castRingHom R)).Monic := hmonic.map _
  apply hmapmonic.isEisensteinAt_of_mem_of_notMem hP
  · intro i hi
    rw [hmonic.natDegree_map] at hi
    have hmem := hf.mem hi
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    change f.coeff i = _ at hd
    rw [coeff_map, hd, map_mul]
    convert P.mul_mem_right ((Int.castRingHom R) d) hpmem using 1
    simp
  · have hconst : f.coeff 0 = (p : ℤ) := by
      simpa [f, coeff_zero_eq_eval_zero] using
        cyclotomic_prime_pow_eval_one (p := p) (k := k)
    rw [coeff_map, hconst]
    simpa using hpnotSq

theorem cyclotomicPrimePower_eisenstein_witt
    (p : ℕ) [Fact p.Prime] {kResidue : Type*}
    [Field kResidue] [CharP kResidue p] (n : ℕ) :
    (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom (WittVector p kResidue))).IsEisensteinAt
        (Ideal.span {(p : WittVector p kResidue)}) := by
  apply cyclotomicPrimePower_eisenstein p n _
  · intro h
    exact (WittVector.irreducible p).not_isUnit
      (Ideal.span_singleton_eq_top.mp h)
  · exact Ideal.mem_span_singleton_self _
  · have hIrr := WittVector.irreducible (k := kResidue) p
    intro h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    have hle : 2 ≤ 1 :=
      (pow_dvd_pow_iff hIrr.ne_zero hIrr.not_isUnit).mp
        (by simpa only [pow_one] using h)
    omega

theorem cyclotomicPrimePower_irreducible_fraction_witt
    (p : ℕ) [Fact p.Prime] {kResidue : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    (n : ℕ) :
    Irreducible ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom (WittVector p kResidue))).map
        (algebraMap (WittVector p kResidue)
          (ValuedFontaine.WittCoefficientField p kResidue))) := by
  let R := WittVector p kResidue
  let F := ValuedFontaine.WittCoefficientField p kResidue
  let q : R[X] := ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom R)
  have hP : (Ideal.span {(p : R)}).IsPrime :=
    (Ideal.span_singleton_prime (WittVector.irreducible p).ne_zero).2
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (WittVector.irreducible p))
  have hE : q.IsEisensteinAt (Ideal.span {(p : R)}) :=
    cyclotomicPrimePower_eisenstein_witt p n
  have hmonic : q.Monic := by
    dsimp [q]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp (monic_X_add_C 1) (by
      intro h
      rw [natDegree_X_add_C] at h
      exact zero_ne_one h.symm)
  have hpos : 0 < q.natDegree := by
    dsimp [q]
    rw [(by
      convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm) :
          ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).Monic).natDegree_map]
    rw [natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one,
      natDegree_cyclotomic, Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n)]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact Nat.mul_pos (pow_pos (Nat.zero_lt_of_lt hp) _)
      (Nat.sub_pos_of_lt hp)
  have hirr : Irreducible q := hE.irreducible hP hmonic.isPrimitive hpos
  exact (hmonic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr

/-- The shifted primitive root at a prime-power level has the transported
Eisenstein polynomial as its integral minimal polynomial over Witt vectors. -/
theorem minpoly_primitiveRoot_sub_one_witt
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    minpoly (WittVector p kResidue) (ζ - 1) =
      ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom (WittVector p kResidue)) := by
  let R := WittVector p kResidue
  let F := ValuedFontaine.WittCoefficientField p kResidue
  let qF : F[X] := (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom R)).map (algebraMap R F)
  have hirr : Irreducible qF :=
    cyclotomicPrimePower_irreducible_fraction_witt
      (kResidue := kResidue) p n
  have hmonic : qF.Monic := by
    dsimp [qF]
    apply Polynomial.Monic.map
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp (monic_X_add_C 1) (by
      intro h
      rw [natDegree_X_add_C] at h
      exact zero_ne_one h.symm)
  have hroot : Polynomial.aeval (ζ - (1 : L)) qF = 0 := by
    dsimp [qF]
    simp only [aeval_def, eval₂_eq_eval_map]
    rw [map_map]
    rw [show (algebraMap F L).comp (algebraMap R F) = algebraMap R L from
      RingHom.ext (fun x => (IsScalarTower.algebraMap_apply R F L x).symm)]
    rw [map_map]
    rw [map_comp, eval_comp]
    have hinner :
        (map ((algebraMap R L).comp (Int.castRingHom R)) (X + 1)).eval
          (ζ - 1) = ζ := by simp
    rw [hinner]
    simpa [map_cyclotomic_int, IsRoot.def, eval₂_eq_eval_map]
      using hζ.isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
  have hminF : minpoly F (ζ - (1 : L)) = qF :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hint : IsIntegral R (ζ - 1) := by
    apply IsIntegral.sub
    · exact (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top
    · exact isIntegral_one
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint] at hminF
  apply Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
  simpa [qF] using hminF

/-- The prime-power cyclotomic integer ring has the explicit power basis
generated by `ζ - 1`; this is the integral monogeneity input to the different
formula. -/
noncomputable def cyclotomicIntegralPowerBasis_witt
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) [IsCyclotomicExtension {p ^ (n + 1)}
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    PowerBasis (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L) := by
  let B : PowerBasis (ValuedFontaine.WittCoefficientField p kResidue) L :=
    hζ.subOnePowerBasis (ValuedFontaine.WittCoefficientField p kResidue)
  letI : FiniteDimensional (ValuedFontaine.WittCoefficientField p kResidue) L :=
    IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} _ _
  letI : Algebra.IsSeparable (ValuedFontaine.WittCoefficientField p kResidue) L :=
    IsCyclotomicExtension.isSeparable {p ^ (n + 1)} _ _
  have hB : B.gen = ζ - 1 := by simp [B]
  have hint : IsIntegral (WittVector p kResidue) B.gen := by
    rw [hB]
    exact (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
      isIntegral_one
  apply eisensteinIntegralClosurePowerBasis B hint
  rw [hB, minpoly_primitiveRoot_sub_one_witt p n ζ hζ]
  simpa [(WittVector.irreducible p).maximalIdeal_eq] using
    (cyclotomicPrimePower_eisenstein_witt
      (kResidue := kResidue) p n)

end LeanNTBench.PAdicHodge

/- END NT0133PrimePowerEisenstein -/


/- BEGIN NT0133CyclotomicDerivative: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

open Polynomial
set_option maxHeartbeats 5000000
/-- Evaluating the derivative of the prime-power cyclotomic identity at a
primitive root gives the exact factor responsible for the uniform different
bound.  This form avoids division by `ζ_p - 1`. -/
theorem cyclotomic_prime_pow_derivative_mul_sub_one
    {L : Type*} [CommRing L] (p k : ℕ) [Fact p.Prime]
    (ζ : L) (hcyclo : (cyclotomic (p ^ (k + 1)) L).eval ζ = 0) :
    (derivative (cyclotomic (p ^ (k + 1)) L)).eval ζ *
        (ζ ^ p ^ k - 1) =
      (p ^ (k + 1) : L) * ζ ^ (p ^ (k + 1) - 1) := by
  have hpoly := congrArg derivative
    (cyclotomic_prime_pow_mul_X_pow_sub_one L p k)
  have heval := congrArg (fun f : L[X] => f.eval ζ) hpoly
  rw [derivative_mul, derivative_sub, derivative_one, sub_zero,
    derivative_X_pow, derivative_sub, derivative_one, sub_zero,
    derivative_X_pow] at heval
  simp only [eval_add, eval_mul, eval_pow, eval_X,
    eval_sub, eval_one] at heval
  rw [hcyclo, zero_mul, add_zero] at heval
  simpa using heval

/-- Additive-valuation form of the prime-power cyclotomic derivative. -/
theorem cyclotomic_prime_pow_derivative_addVal
    {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (p k : ℕ) [Fact p.Prime] (ζ : B) (hunit : IsUnit ζ)
    (hcyclo : (cyclotomic (p ^ (k + 1)) B).eval ζ = 0) :
    IsDiscreteValuationRing.addVal B
        ((derivative (cyclotomic (p ^ (k + 1)) B)).eval ζ) +
      IsDiscreteValuationRing.addVal B (ζ ^ p ^ k - 1) =
        IsDiscreteValuationRing.addVal B (p ^ (k + 1) : B) := by
  have hidentity := cyclotomic_prime_pow_derivative_mul_sub_one p k ζ hcyclo
  have hv := congrArg (IsDiscreteValuationRing.addVal B) hidentity
  rw [IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_mul] at hv
  have hzero : IsDiscreteValuationRing.addVal B (ζ ^ (p ^ (k + 1) - 1)) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (hunit.pow _)
  simpa only [hzero, add_zero] using hv

/-- Shifting the cyclotomic polynomial by one does not change its derivative
value at the corresponding shifted root. -/
theorem cyclotomic_shifted_derivative_eval
    {R : Type*} [CommRing R] (n : ℕ) (ζ : R) :
    ((cyclotomic n R).comp (X + 1)).derivative.eval (ζ - 1) =
      (cyclotomic n R).derivative.eval ζ := by
  rw [derivative_comp]
  simp

end LeanNTBench.PAdicHodge

/- END NT0133CyclotomicDerivative -/


/- BEGIN NT0133Ramification: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Transfer of an integral trace bound to an operator norm bound.
The trace-ideal input for the cyclotomic layers is the arithmetic obligation. -/
namespace LeanNTBench.PAdicHodge
noncomputable section

variable {K L : Type*} [NontriviallyNormedField K]
  [NontriviallyNormedField L] [NormedAlgebra K L]

/-- A bound on the unit ball extends to the whole extension using a base-field
scalar whose norm approximates the norm of the element. -/
theorem linearMap_norm_le_of_unit_ball_bound
    (T : L →ₗ[K] K) (δ B : ℝ) (hδ : 0 ≤ δ)
    (hunit : ∀ z : L, ‖z‖ ≤ 1 → ‖T z‖ ≤ δ)
    (hscale : ∀ z : L, z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖)
    (z : L) : ‖T z‖ ≤ B * δ * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨k, hk, hzk, hkz⟩ := hscale z hz
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hscaled : ‖k⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖k‖⁻¹ * ‖z‖ ≤ ‖k‖⁻¹ * ‖k‖ :=
        mul_le_mul_of_nonneg_left hzk (inv_nonneg.mpr hkn.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hkn)
  have hT := hunit (k⁻¹ • z) hscaled
  rw [map_smul, norm_smul, norm_inv] at hT
  have hTr : ‖T z‖ ≤ ‖k‖ * δ := by
    calc
      ‖T z‖ = ‖k‖ * (‖k‖⁻¹ * ‖T z‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkn), one_mul]
      _ ≤ ‖k‖ * δ := mul_le_mul_of_nonneg_left hT hkn.le
  calc
    ‖T z‖ ≤ ‖k‖ * δ := hTr
    _ ≤ (B * ‖z‖) * δ := mul_le_mul_of_nonneg_right hkz hδ
    _ = B * δ * ‖z‖ := by ring

/-- The same transfer specialized to mathlib's actual normalized trace. -/
theorem normalizedTrace_norm_le_of_unit_ball_bound
    [Algebra.IsIntegral K L] [CharZero K]
    (δ B : ℝ) (hδ : 0 ≤ δ)
    (hunit : ∀ z : L, ‖z‖ ≤ 1 → ‖Algebra.normalizedTrace K L z‖ ≤ δ)
    (hscale : ∀ z : L, z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖)
    (z : L) :
    ‖Algebra.normalizedTrace K L z‖ ≤ B * δ * ‖z‖ :=
  linearMap_norm_le_of_unit_ball_bound (Algebra.normalizedTrace K L)
    δ B hδ hunit hscale z

/-- A trace-ideal norm bound on integral elements implies the norm bound
for normalized trace after allowing the scalar-rounding factor. -/
theorem normalizedTrace_norm_le_of_trace_unit_ball_bound
    [FiniteDimensional K L] [Algebra.IsIntegral K L] [CharZero K]
    (δ B : ℝ) (hδ : 0 ≤ δ)
    (htrace : ∀ z : L, ‖z‖ ≤ 1 →
      ‖Algebra.trace K L z‖ ≤ ‖(Module.finrank K L : K)‖ * δ)
    (hscale : ∀ z : L, z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖)
    (z : L) :
    ‖Algebra.normalizedTrace K L z‖ ≤ B * δ * ‖z‖ := by
  apply normalizedTrace_norm_le_of_unit_ball_bound δ B hδ _ hscale z
  intro w hw
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, norm_smul]
  have hn : (Module.finrank K L : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank K L).ne'
  have hnn : ‖(Module.finrank K L : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  calc
    ‖(Module.finrank K L : K)⁻¹‖ * ‖Algebra.trace K L w‖ ≤
        ‖(Module.finrank K L : K)‖⁻¹ *
          (‖(Module.finrank K L : K)‖ * δ) := by
            rw [norm_inv]
            exact mul_le_mul_of_nonneg_left (htrace w hw) (inv_nonneg.mpr (norm_nonneg _))
    _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hnn, one_mul]

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section

variable (A K B L : Type*) [CommRing A] [IsDomain A] [Field K]
  [CommRing B] [IsDomain B] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
  [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
  [IsIntegralClosure B A L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- In a monogenic extension, the different is generated by the derivative
of the integral minimal polynomial. This packages mathlib's conductor formula
in the exact form needed for a Kummer cyclotomic step. -/
theorem differentIdeal_eq_derivative_of_monogenic
    (x : B) (hmonogenic : Algebra.adjoin A {x} = ⊤)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤) :
    differentIdeal A B =
      Ideal.span {Polynomial.aeval x (Polynomial.derivative (minpoly A x))} := by
  have hc : conductor A x = ⊤ :=
    conductor_eq_top_of_adjoin_eq_top hmonogenic
  have h := conductor_mul_differentIdeal A K L x hfield
  simpa only [hc, Ideal.top_mul] using h

/-- If a Kummer root is an integral power-basis generator and a unit, its
relative different is the principal ideal generated by the degree. -/
theorem differentIdeal_eq_natCast_of_kummer_monogenic
    (n : ℕ) (x : B) (a : A)
    (hmonogenic : Algebra.adjoin A {x} = ⊤)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = Polynomial.X ^ n - Polynomial.C a)
    (hunit : IsUnit x) :
    differentIdeal A B = Ideal.span {(n : B)} := by
  rw [differentIdeal_eq_derivative_of_monogenic A K B L x hmonogenic hfield]
  rw [hpoly]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero]
  have hxp : IsUnit (x ^ (n - 1)) := hunit.pow _
  rw [Ideal.span_singleton_eq_span_singleton]
  simpa using associated_mul_unit_left (n : B) (x ^ (n - 1)) hxp

/-- The same Kummer computation without assuming integral monogenicity:
the conductor measures exactly the loss in the different. -/
theorem conductor_mul_differentIdeal_eq_natCast_of_kummer
    (n : ℕ) (x : B) (a : A)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = Polynomial.X ^ n - Polynomial.C a)
    (hunit : IsUnit x) :
    conductor A x * differentIdeal A B = Ideal.span {(n : B)} := by
  rw [conductor_mul_differentIdeal A K L x hfield, hpoly]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero]
  have hxp : IsUnit (x ^ (n - 1)) := hunit.pow _
  rw [Ideal.span_singleton_eq_span_singleton]
  simpa using associated_mul_unit_left (n : B) (x ^ (n - 1)) hxp

/-- A conductor element turns a different element into a multiple of the
Kummer degree. In a DVR this is the direct input to the valuation bound. -/
theorem conductor_mul_different_mem_degree
    (n : ℕ) (x : B) (a : A)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = Polynomial.X ^ n - Polynomial.C a)
    (hunit : IsUnit x) (t d : B)
    (ht : t ∈ conductor A x) (hd : d ∈ differentIdeal A B) :
    t * d ∈ Ideal.span {(n : B)} := by
  rw [← conductor_mul_differentIdeal_eq_natCast_of_kummer A K B L
    n x a hfield hpoly hunit]
  exact Ideal.mul_mem_mul ht hd

end
end LeanNTBench.PAdicHodge

/- END NT0133Ramification -/


/- BEGIN NT0133EisensteinDifferent: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

set_option synthInstance.maxHeartbeats 2000000
/-- The different of a monogenic Eisenstein step is generated by the
derivative of the integral minimal polynomial. -/
theorem differentIdeal_eisenstein_powerBasis_eq_derivative
    {R F L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R] [Field F] [Field L]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    [IsDedekindDomain R]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [IsDedekindDomain (integralClosure R L)]
    [Module.IsTorsionFree R (integralClosure R L)]
    (B : PowerBasis F L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt
      (IsLocalRing.maximalIdeal R)) :
    differentIdeal R (integralClosure R L) =
      Ideal.span {Polynomial.aeval
        (eisensteinIntegralClosurePowerBasis B hB hE).gen
        (Polynomial.derivative
          (minpoly R (eisensteinIntegralClosurePowerBasis B hB hE).gen))} := by
  letI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).mpr fun a b hab => by
      apply FaithfulSMul.algebraMap_injective R F
      apply (algebraMap F L).injective
      simpa only [IsScalarTower.algebraMap_apply R F L] using hab
  let BI := eisensteinIntegralClosurePowerBasis B hB hE
  letI : IsDiscreteValuationRing (integralClosure R L) :=
    eisenstein_integralClosure_isDVR B hB hE
  letI : IsFractionRing (integralClosure R L) L :=
    integralClosure.isFractionRing_of_finite_extension F L
  letI : Module.IsTorsionFree R (integralClosure R L) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab => by
      apply (FaithfulSMul.algebraMap_injective R L)
      exact congrArg Subtype.val hab
  letI : IsIntegralClosure (integralClosure R L) R L := inferInstance
  apply differentIdeal_eq_derivative_of_monogenic R F (integralClosure R L) L BI.gen
  · exact BI.adjoin_gen_eq_top
  · have hgen : algebraMap (integralClosure R L) L BI.gen = B.gen :=
      eisensteinIntegralClosurePowerBasis_gen B hB hE
    rw [hgen]
    exact B.adjoin_gen_eq_top

end LeanNTBench.PAdicHodge

/- END NT0133EisensteinDifferent -/


/- BEGIN NT0133CyclotomicDifferent: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

open Polynomial
set_option synthInstance.maxHeartbeats 2000000
/-- The different of the complete cyclotomic level over the Witt coefficient
ring is generated by the derivative of its shifted cyclotomic polynomial. -/
theorem differentIdeal_cyclotomic_witt_eq_shifted_derivative
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    [FiniteDimensional (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra.IsSeparable (ValuedFontaine.WittCoefficientField p kResidue) L]
    [IsDedekindDomain (integralClosure (WittVector p kResidue) L)]
    [Module.IsTorsionFree (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L)]
    (n : ℕ) [IsCyclotomicExtension {p ^ (n + 1)}
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    let BI := cyclotomicIntegralPowerBasis_witt
      (kResidue := kResidue) (L := L) p n ζ hζ
    differentIdeal (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L) =
        Ideal.span {aeval
          BI.gen
          (derivative (minpoly (WittVector p kResidue)
            BI.gen))} := by
  let B : PowerBasis (ValuedFontaine.WittCoefficientField p kResidue) L :=
    hζ.subOnePowerBasis (ValuedFontaine.WittCoefficientField p kResidue)
  have hB : B.gen = ζ - 1 := by simp [B]
  have hint : IsIntegral (WittVector p kResidue) B.gen := by
    rw [hB]
    exact (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
      isIntegral_one
  have hE : (minpoly (WittVector p kResidue) B.gen).IsEisensteinAt
      (IsLocalRing.maximalIdeal (WittVector p kResidue)) := by
    rw [hB, minpoly_primitiveRoot_sub_one_witt p n ζ hζ]
    simpa [(WittVector.irreducible p).maximalIdeal_eq] using
      (cyclotomicPrimePower_eisenstein_witt
        (kResidue := kResidue) p n)
  exact differentIdeal_eisenstein_powerBasis_eq_derivative B hint hE

end LeanNTBench.PAdicHodge

/- END NT0133CyclotomicDifferent -/


/- BEGIN NT0133ActualIntegralTowers: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance : IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))

instance actualCyclotomicField_coefficientAlgebra (n : ℕ) :
    Algebra (CoefficientField K p) (actualCyclotomicField K p n) :=
  ((algebraMap K (actualCyclotomicField K p n)).comp
    (cohenCoefficientToBase K p)).toAlgebra

instance actualCyclotomicField_coefficientTower (n : ℕ) :
    IsScalarTower (CoefficientField K p) K (actualCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance generalCyclotomicField_coefficientRingAlgebra (n : ℕ) :
    Algebra (CoefficientRing K p) (generalCyclotomicField K p n) :=
  ((algebraMap (CoefficientField K p) (generalCyclotomicField K p n)).comp
    (algebraMap (CoefficientRing K p) (CoefficientField K p))).toAlgebra

instance generalCyclotomicField_coefficientRingTower (n : ℕ) :
    IsScalarTower (CoefficientRing K p) (CoefficientField K p)
      (generalCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientRing K p)
    (S := CoefficientField K p) (A := generalCyclotomicField K p n)
    (fun _ => rfl)

instance actualCyclotomicField_coefficientRingAlgebra (n : ℕ) :
    Algebra (CoefficientRing K p) (actualCyclotomicField K p n) :=
  ((algebraMap (CoefficientField K p) (actualCyclotomicField K p n)).comp
    (algebraMap (CoefficientRing K p) (CoefficientField K p))).toAlgebra

instance actualCyclotomicField_coefficientRingTower (n : ℕ) :
    IsScalarTower (CoefficientRing K p) (CoefficientField K p)
      (actualCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientRing K p)
    (S := CoefficientField K p) (A := actualCyclotomicField K p n)
    (fun _ => rfl)

instance actualCyclotomicField_baseIntegerAlgebra (n : ℕ) :
    Algebra (baseIntegers K) (actualCyclotomicField K p n) :=
  ((algebraMap K (actualCyclotomicField K p n)).comp
    (algebraMap (baseIntegers K) K)).toAlgebra

instance actualCyclotomicField_baseIntegerTower (n : ℕ) :
    IsScalarTower (baseIntegers K) K (actualCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance actualCyclotomicField_coefficientBaseIntegerTower (n : ℕ) :
    IsScalarTower (CoefficientRing K p) (baseIntegers K)
      (actualCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientRing K p)
    (S := baseIntegers K) (A := actualCyclotomicField K p n) (fun x => by
      have hF := IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) K x
      have hS := IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (baseIntegers K) K x
      calc
        algebraMap (CoefficientRing K p) (actualCyclotomicField K p n) x =
            algebraMap (CoefficientField K p) _
              (algebraMap (CoefficientRing K p) (CoefficientField K p) x) := rfl
        _ = algebraMap K _ (algebraMap (CoefficientField K p) K
              (algebraMap (CoefficientRing K p) (CoefficientField K p) x)) := rfl
        _ = algebraMap K _ (algebraMap (CoefficientRing K p) K x) :=
          congrArg (algebraMap K (actualCyclotomicField K p n)) hF.symm
        _ = algebraMap K _
            (algebraMap (baseIntegers K) K (algebraMap _ _ x)) :=
          congrArg (algebraMap K (actualCyclotomicField K p n)) hS
        _ = algebraMap (baseIntegers K) _ (algebraMap _ _ x) := rfl)

abbrev pureCyclotomicIntegers (n : ℕ) :=
  integralClosure (CoefficientRing K p) (generalCyclotomicField K p n)

abbrev actualCyclotomicIntegers (n : ℕ) :=
  integralClosure (CoefficientRing K p) (actualCyclotomicField K p n)

abbrev relativeActualCyclotomicIntegers (n : ℕ) :=
  integralClosure (baseIntegers K) (actualCyclotomicField K p n)

instance actualCyclotomicField_coefficientFinite (n : ℕ)
    [NeZero (p ^ n)] :
    FiniteDimensional (CoefficientField K p) (actualCyclotomicField K p n) := by
  letI : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
  letI : FiniteDimensional K (actualCyclotomicField K p n) :=
    actualCyclotomicField_finiteDimensional K p n
  exact Module.Finite.trans K (actualCyclotomicField K p n)

instance relativeActualCyclotomicIntegers_isDedekindDomain (n : ℕ)
    [NeZero (p ^ n)] :
    IsDedekindDomain (relativeActualCyclotomicIntegers K p n) := by
  letI : FiniteDimensional K (actualCyclotomicField K p n) :=
    actualCyclotomicField_finiteDimensional K p n
  letI : Algebra.IsSeparable K (actualCyclotomicField K p n) :=
    IsCyclotomicExtension.isSeparable {p ^ n} _ _
  exact integralClosure.isDedekindDomain (baseIntegers K) K
    (actualCyclotomicField K p n)

instance relativeActualCyclotomicIntegers_coefficientAlgebra (n : ℕ) :
    Algebra (CoefficientRing K p) (relativeActualCyclotomicIntegers K p n) :=
  ((algebraMap (baseIntegers K) (relativeActualCyclotomicIntegers K p n)).comp
    (algebraMap (CoefficientRing K p) (baseIntegers K))).toAlgebra

instance relativeActualCyclotomicIntegers_coefficientTower (n : ℕ) :
    IsScalarTower (CoefficientRing K p) (baseIntegers K)
      (relativeActualCyclotomicIntegers K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance relativeActualCyclotomicIntegers_coefficientFieldTower (n : ℕ) :
    IsScalarTower (CoefficientRing K p)
      (relativeActualCyclotomicIntegers K p n)
      (actualCyclotomicField K p n) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientRing K p)
    (S := relativeActualCyclotomicIntegers K p n)
    (A := actualCyclotomicField K p n) (fun x => by
      calc
        algebraMap (CoefficientRing K p) (actualCyclotomicField K p n) x =
            algebraMap (baseIntegers K) (actualCyclotomicField K p n)
              (algebraMap (CoefficientRing K p) (baseIntegers K) x) :=
          IsScalarTower.algebraMap_apply (CoefficientRing K p)
            (baseIntegers K) (actualCyclotomicField K p n) x
        _ = algebraMap (relativeActualCyclotomicIntegers K p n)
              (actualCyclotomicField K p n)
              (algebraMap (CoefficientRing K p)
                (relativeActualCyclotomicIntegers K p n) x) := rfl)

/-- Integrality over the coefficient integers cuts out the same elements of
the top field as integrality over the actual base integers. -/
theorem isIntegral_coefficient_iff_base (n : ℕ)
    (x : actualCyclotomicField K p n) :
    IsIntegral (CoefficientRing K p) x ↔ IsIntegral (baseIntegers K) x := by
  constructor
  · exact fun hx => hx.tower_top
  · exact fun hx => isIntegral_trans x hx

instance relativeActualCyclotomicIntegers_isCoefficientIntegralClosure (n : ℕ) :
    IsIntegralClosure (relativeActualCyclotomicIntegers K p n)
      (CoefficientRing K p) (actualCyclotomicField K p n) := by
  constructor
  · exact IsIntegralClosure.algebraMap_injective
      (relativeActualCyclotomicIntegers K p n)
      (baseIntegers K) (actualCyclotomicField K p n)
  · intro x
    rw [isIntegral_coefficient_iff_base K p n x]
    exact IsIntegralClosure.isIntegral_iff

instance relativeActualCyclotomicIntegers_finiteOverBase (n : ℕ)
    [NeZero (p ^ n)] :
    Module.Finite (baseIntegers K) (relativeActualCyclotomicIntegers K p n) := by
  letI : FiniteDimensional K (actualCyclotomicField K p n) :=
    actualCyclotomicField_finiteDimensional K p n
  letI : Algebra.IsSeparable K (actualCyclotomicField K p n) :=
    IsCyclotomicExtension.isSeparable {p ^ n} _ _
  letI : IsNoetherian (baseIntegers K)
      (relativeActualCyclotomicIntegers K p n) :=
    IsIntegralClosure.isNoetherian (baseIntegers K) K
      (actualCyclotomicField K p n)
      (relativeActualCyclotomicIntegers K p n)
  infer_instance

instance relativeActualCyclotomicIntegers_finiteOverCoefficient (n : ℕ)
    [NeZero (p ^ n)] :
    Module.Finite (CoefficientRing K p)
      (relativeActualCyclotomicIntegers K p n) := by
  letI : Module.Finite (CoefficientRing K p) (baseIntegers K) :=
    cohenIntegersFinite K p
  letI : Module.Finite (baseIntegers K)
      (relativeActualCyclotomicIntegers K p n) :=
    relativeActualCyclotomicIntegers_finiteOverBase K p n
  exact Module.Finite.trans (baseIntegers K) _

instance pureCyclotomicIntegers_isDedekindDomain (n : ℕ) [NeZero (p ^ n)] :
    IsDedekindDomain (pureCyclotomicIntegers K p n) := by
  letI : FiniteDimensional (CoefficientField K p)
      (generalCyclotomicField K p n) :=
    generalCyclotomicField_finiteDimensional K p n
  letI : Algebra.IsSeparable (CoefficientField K p)
      (generalCyclotomicField K p n) :=
    IsCyclotomicExtension.isSeparable {p ^ n} _ _
  exact integralClosure.isDedekindDomain (CoefficientRing K p)
    (CoefficientField K p) (generalCyclotomicField K p n)

/-- Inclusion of the pure cyclotomic field into the actual compositum, with
the coefficient field structure used by the actual tower. -/
def pureToActualField (n : ℕ) :
    generalCyclotomicField K p n →ₐ[CoefficientField K p]
      actualCyclotomicField K p n where
  toRingHom := (IntermediateField.inclusion
    (generalCyclotomicField_le_actual_restrictScalars K p n)).toRingHom
  commutes' := fun x => by
    apply Subtype.ext
    change algebraMap (CoefficientField K p) (Completed K) x =
      algebraMap K (Completed K) (cohenCoefficientToBase K p x)
    exact congrArg (fun f : CoefficientField K p →+* Completed K => f x)
      (cohenCoefficientToCompleted_eq_base K p)

/-- The induced map between the two integral closures over the coefficient
integer ring. -/
def pureToActualCoefficientIntegers (n : ℕ) :
    pureCyclotomicIntegers K p n →ₐ[CoefficientRing K p]
      actualCyclotomicIntegers K p n :=
  AlgHom.mapIntegralClosure
    ((pureToActualField K p n).restrictScalars (CoefficientRing K p))

/-- The canonical identification of the literal coefficient integral closure
with the relative integral closure used for the actual base tower. -/
def actualCoefficientIntegersEquivRelative (n : ℕ) :
    actualCyclotomicIntegers K p n ≃ₐ[CoefficientRing K p]
      relativeActualCyclotomicIntegers K p n :=
  IsIntegralClosure.equiv (CoefficientRing K p)
    (actualCyclotomicIntegers K p n) (actualCyclotomicField K p n)
    (relativeActualCyclotomicIntegers K p n)

def pureToRelativeActualIntegers (n : ℕ) :
    pureCyclotomicIntegers K p n →ₐ[CoefficientRing K p]
      relativeActualCyclotomicIntegers K p n :=
  (actualCoefficientIntegersEquivRelative K p n).toAlgHom.comp
    (pureToActualCoefficientIntegers K p n)




end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualIntegralTowers -/


/- BEGIN NT0133ActualRootOrder: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open Polynomial
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- The root of the actual compositum is integral over the original integer
ring, with no disjointness assumption on the base field. -/
local instance (m : ℕ) :
    Algebra (baseIntegers K) (actualCyclotomicField K p m) :=
  ((algebraMap K (actualCyclotomicField K p m)).comp
    (algebraMap (baseIntegers K) K)).toAlgebra

local instance (m : ℕ) :
    IsScalarTower (baseIntegers K) K (actualCyclotomicField K p m) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def actualIntegralCyclotomicRoot (m : ℕ) :
    relativeActualCyclotomicIntegers K p m :=
  ⟨actualCyclotomicFieldRoot K p m,
    by
      apply IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos m)
      rw [(actualCyclotomicFieldRoot_primitive K p m).pow_eq_one]
      exact isIntegral_one⟩

/-- The actual cyclotomic field is generated over K by its displayed root. -/
theorem actualIntegralCyclotomicRoot_adjoin_eq_top (m : ℕ) :
    Algebra.adjoin K
      {(actualIntegralCyclotomicRoot K p m :
        actualCyclotomicField K p m)} = ⊤ := by
  change Algebra.adjoin K
    {(actualCyclotomicFieldRoot K p m : actualCyclotomicField K p m)} = ⊤
  apply Algebra.adjoin_eq_top_of_intermediateField
    (hS := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact ((actualIntegralCyclotomicRoot K p m).2.tower_top).isAlgebraic)
  apply le_antisymm le_top
  intro x hx
  have hx := x.2
  change (x : Completed K) ∈ IntermediateField.adjoin K
    {generalCyclotomicRoot K p m} at hx
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, hrs⟩ := hx
  apply (IntermediateField.mem_adjoin_simple_iff K _).mpr
  refine ⟨r, s, ?_⟩
  apply Subtype.ext
  have heval (q : K[X]) :
      ((Polynomial.aeval (actualCyclotomicFieldRoot K p m) q :
        actualCyclotomicField K p m) : Completed K) =
      Polynomial.aeval (generalCyclotomicRoot K p m) q := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simpa using congrArg₂ (· + ·) hq hr
    | monomial n a =>
      simp [Polynomial.aeval_monomial, actualCyclotomicFieldRoot]
  change (x : Completed K) =
    ((Polynomial.aeval (actualCyclotomicFieldRoot K p m) r /
      Polynomial.aeval (actualCyclotomicFieldRoot K p m) s :
      actualCyclotomicField K p m) : Completed K)
  simpa only [IntermediateField.coe_div, heval] using hrs

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualRootOrder -/


/- BEGIN NT0133PrimeRootDegree: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial

theorem prime_root_degree
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) (hp : p.Prime) (a : F) (x : E)
    (hx : x ^ p = algebraMap F E a)
    (hnot : ∀ b : F, b ^ p ≠ a)
    (htop : Algebra.adjoin F {x} = ⊤) :
    Module.finrank F E = p := by
  have hi : Irreducible (X ^ p - C a : F[X]) :=
    X_pow_sub_C_irreducible_of_prime hp hnot
  have hroot : aeval x (X ^ p - C a : F[X]) = 0 := by
    simpa only [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]
  have heq : (X ^ p - C a : F[X]) = minpoly F x :=
    minpoly.eq_of_irreducible_of_monic hi hroot
      (monic_X_pow_sub_C a hp.pos.ne')
  have hint : IsIntegral F x := by
    apply IsIntegral.of_pow hp.pos
    rw [hx]
    exact isIntegral_algebraMap
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  calc
    Module.finrank F E = pb.dim := pb.finrank
    _ = (minpoly F x).natDegree := PowerBasis.ofAdjoinEqTop'_dim hint htop
    _ = p := by rw [← heq, natDegree_X_pow_sub_C]

theorem mem_range_of_equal_prime_powers
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [NeZero p] (ω : F) (hω : IsPrimitiveRoot ω p)
    (x : E) (b : F) (hx : x ^ p = algebraMap F E (b ^ p)) :
    x ∈ Set.range (algebraMap F E) := by
  by_cases hb : b = 0
  · subst b
    have hx0 : x = 0 := by simpa [NeZero.ne p] using hx
    exact ⟨0, by simpa [hx0]⟩
  let y : E := x / algebraMap F E b
  have hbm : algebraMap F E b ≠ 0 := by
    simpa using (algebraMap F E).injective.ne hb
  have hy : y ^ p = 1 := by
    dsimp [y]
    rw [div_pow, hx, map_pow, div_self (pow_ne_zero _ hbm)]
  have hωE : IsPrimitiveRoot (algebraMap F E ω) p :=
    hω.map_of_injective (algebraMap F E).injective
  obtain ⟨i, -, hi⟩ := hωE.eq_pow_of_pow_eq_one hy
  refine ⟨ω ^ i * b, ?_⟩
  rw [map_mul, map_pow]
  change (algebraMap F E ω) ^ i * algebraMap F E b = x
  rw [hi]
  exact div_mul_cancel₀ x hbm

theorem prime_root_degree_one_or_prime
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) (hp : p.Prime) (ω : F) (hω : IsPrimitiveRoot ω p)
    (a : F) (x : E) (hx : x ^ p = algebraMap F E a)
    (htop : Algebra.adjoin F {x} = ⊤) :
    Module.finrank F E = 1 ∨ Module.finrank F E = p := by
  classical
  by_cases hb : ∃ b : F, b ^ p = a
  · obtain ⟨b, hb⟩ := hb
    left
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hmem : x ∈ Set.range (algebraMap F E) :=
      mem_range_of_equal_prime_powers p ω hω x b (by rw [hb]; exact hx)
    have hint : IsIntegral F x := by
      apply IsIntegral.of_pow hp.pos
      rw [hx]
      exact isIntegral_algebraMap
    have htop' : IntermediateField.adjoin F {x} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun y hy => by
          simp only [Set.mem_singleton_iff] at hy
          subst y
          exact hint.isAlgebraic)).2 htop
    have hbot' : IntermediateField.adjoin F {x} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr
        (IntermediateField.mem_bot.mpr hmem)
    exact IntermediateField.bot_eq_top_iff_finrank_eq_one.mp
      (hbot'.symm.trans htop')
  · right
    apply prime_root_degree p hp a x hx _ htop
    intro b h
    exact hb ⟨b, h⟩

end
end LeanNTBench.PAdicHodge



/- END NT0133PrimeRootDegree -/


/- BEGIN NT0133ActualStepDegree: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (n : ℕ) : Algebra (actualCyclotomicField K p n)
    (actualCyclotomicField K p (n + 1)) :=
  (actualCyclotomicFieldInclusion K p n).toAlgebra

local instance (n : ℕ) : IsScalarTower K (actualCyclotomicField K p n)
    (actualCyclotomicField K p (n + 1)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem actualStep_root_adjoin_eq_top (n : ℕ) :
    Algebra.adjoin (actualCyclotomicField K p n)
      {(actualCyclotomicFieldRoot K p (n + 1) :
        actualCyclotomicField K p (n + 1))} = ⊤ := by
  exact Algebra.adjoin_eq_top_of_intermediateField
    (hS := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact (IsIntegral.of_pow
        (pow_pos (Fact.out : p.Prime).pos (n + 1))
        (by rw [(actualCyclotomicFieldRoot_primitive K p (n + 1)).pow_eq_one]
            exact isIntegral_one)).isAlgebraic)
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K
      (by exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x hx => by
          simp only [Set.mem_singleton_iff] at hx
          subst x
          exact ((actualIntegralCyclotomicRoot K p (n + 1)).2.tower_top).isAlgebraic)).2
            (actualIntegralCyclotomicRoot_adjoin_eq_top K p (n + 1))))

end
end LeanNTBench.PAdicHodge.GeneralBase

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (n : ℕ) : Algebra (actualCyclotomicField K p n)
    (actualCyclotomicField K p (n + 1)) :=
  (actualCyclotomicFieldInclusion K p n).toAlgebra

local instance (n : ℕ) : IsScalarTower K (actualCyclotomicField K p n)
    (actualCyclotomicField K p (n + 1)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem actualStep_primitive_p_root (n : ℕ) :
    IsPrimitiveRoot ((actualCyclotomicFieldRoot K p (n + 1)) ^ (p ^ n)) p := by
  have h := (actualCyclotomicFieldRoot_primitive K p (n + 1)).pow
    (pow_pos (Fact.out : p.Prime).pos (n + 1))
    (show p ^ (n + 1) = p ^ n * p by simp [pow_succ, mul_comm])
  exact h

theorem actualStep_degree_one_or_p (n : ℕ) :
    Module.finrank (actualCyclotomicField K p (n + 1))
      (actualCyclotomicField K p (n + 2)) = 1 ∨
    Module.finrank (actualCyclotomicField K p (n + 1))
      (actualCyclotomicField K p (n + 2)) = p := by
  let F := actualCyclotomicField K p (n + 1)
  let E := actualCyclotomicField K p (n + 2)
  let a : F := actualCyclotomicFieldRoot K p (n + 1)
  let x : E := actualCyclotomicFieldRoot K p (n + 2)
  let ω : F := a ^ (p ^ n)
  have hω : IsPrimitiveRoot ω p := by
    exact (actualCyclotomicFieldRoot_primitive K p (n + 1)).pow
      (pow_pos (Fact.out : p.Prime).pos (n + 1))
      (by simp [pow_succ, mul_comm])
  exact LeanNTBench.PAdicHodge.prime_root_degree_one_or_prime p
    (Fact.out : p.Prime) ω hω a x
    (actualCyclotomicFieldRoot_pow K p (n + 1))
    (actualStep_root_adjoin_eq_top K p (n + 1))

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualStepDegree -/


/- BEGIN NT0133PrimeRootTracePowers: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial

theorem prime_root_trace_powers
    {R F E : Type*} [CommRing R] [Field F] [Field E]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [FiniteDimensional F E] [Normal F E]
    (p : ℕ) [Fact p.Prime] (x : E) (β : R)
    (hx : x ^ p = algebraMap R E β)
    (htop : Algebra.adjoin F {x} = ⊤)
    (hdeg : Module.finrank F E = p)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (j : ℕ) :
    ∃ c : R, Algebra.trace F E (x ^ j) =
      (p : F) * algebraMap R F c := by
  have hint : IsIntegral F x := IsIntegral.of_finite F x
  have hfieldtop : IntermediateField.adjoin F {x} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y hy => by
        simp only [Set.mem_singleton_iff] at hy
        subst y
        exact hint.isAlgebraic)).2 htop
  let a : F := algebraMap R F β
  have hxF : x ^ p = algebraMap F E a := by
    change x ^ p = algebraMap F E (algebraMap R F β)
    rw [← IsScalarTower.algebraMap_apply]
    exact hx
  have hi : Irreducible (X ^ p - C a : F[X]) := by
    have hi' := irreducible_X_pow_sub_C_of_root_adjoin_eq_top
      (K := F) (L := E) (a := a) (α := x)
      (by rw [hdeg]; exact hxF) hfieldtop
    simpa only [hdeg] using hi'
  have hmin : minpoly F x = (X ^ p - C a : F[X]) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hi
    · simp [hxF]
    · exact monic_X_pow_sub_C a (Fact.out : p.Prime).pos.ne'
  have hconj : aeval (algebraMap F E ω * x) (minpoly F x) = 0 := by
    rw [hmin]
    simp only [map_sub, map_pow, aeval_X, aeval_C, mul_pow, hxF]
    rw [← map_pow, hω.pow_eq_one, map_one, one_mul, sub_self]
  obtain ⟨γ, hγ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic hconj
  exact trace_powers_divisible_of_cyclic_root p hdeg x β hx ω hω γ
    (by simpa only [Algebra.smul_def] using hγ) j

end
end LeanNTBench.PAdicHodge


/- END NT0133PrimeRootTracePowers -/


/- BEGIN NT0133ActualStepTracePowers: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualStepTracePowers_F (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualStepTracePowers_E (n : ℕ) := actualCyclotomicField K p (n + 2)
private abbrev NT0133ActualStepTracePowers_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance (n : ℕ) : Algebra (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra

local instance (n : ℕ) : Algebra (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_E K p n) :=
  ((actualCyclotomicFieldInclusion K p (n + 1)).toRingHom.comp
    (algebraMap (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n))).toAlgebra

local instance (n : ℕ) : IsScalarTower (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n)
    (NT0133ActualStepTracePowers_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance (n : ℕ) : FiniteDimensional (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133ActualStepTracePowers_E K p n) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n)

local instance (n : ℕ) : IsGalois (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : IsGalois K (NT0133ActualStepTracePowers_E K p n) :=
    IsCyclotomicExtension.isGalois {p ^ (n + 2)} K _
  exact IsGalois.tower_top_of_isGalois K (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n)

theorem actualStep_trace_root_powers_divisible
    (n : ℕ)
    (hdeg : Module.finrank (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) = p)
    (j : ℕ) :
    ∃ c : NT0133ActualStepTracePowers_R K p n,
      Algebra.trace (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n)
        ((actualCyclotomicFieldRoot K p (n + 2)) ^ j) =
      (p : NT0133ActualStepTracePowers_F K p n) * algebraMap (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) c := by
  letI : IsScalarTower (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let x : NT0133ActualStepTracePowers_E K p n := actualCyclotomicFieldRoot K p (n + 2)
  let β : NT0133ActualStepTracePowers_R K p n := actualIntegralCyclotomicRoot K p (n + 1)
  let ω : NT0133ActualStepTracePowers_F K p n :=
    (actualCyclotomicFieldRoot K p (n + 1)) ^ (p ^ n)
  have hω : IsPrimitiveRoot ω p := by
    exact (actualCyclotomicFieldRoot_primitive K p (n + 1)).pow
      (pow_pos (Fact.out : p.Prime).pos (n + 1))
      (by simp [pow_succ, mul_comm])
  have hx : x ^ p = algebraMap (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_E K p n) β := by
    exact actualCyclotomicFieldRoot_pow K p (n + 1)
  have htw : IsScalarTower (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) :=
    inferInstance
  exact @LeanNTBench.PAdicHodge.prime_root_trace_powers
    (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    htw inferInstance inferInstance
    p inferInstance x β hx
    (actualStep_root_adjoin_eq_top K p (n + 1)) hdeg ω hω j

theorem actualStep_trace_root_order_divisible
    (n : ℕ)
    (hdeg : Module.finrank (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) = p)
    (z : NT0133ActualStepTracePowers_E K p n)
    (hz : z ∈ Algebra.adjoin (NT0133ActualStepTracePowers_R K p n)
      {(actualCyclotomicFieldRoot K p (n + 2) : NT0133ActualStepTracePowers_E K p n)}) :
    ∃ c : NT0133ActualStepTracePowers_R K p n,
      Algebra.trace (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) z =
        (p : NT0133ActualStepTracePowers_F K p n) * algebraMap (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) c := by
  letI : IsScalarTower (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htw : IsScalarTower (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n) :=
    inferInstance
  exact @LeanNTBench.PAdicHodge.trace_adjoin_divisible_of_trace_powers
    (NT0133ActualStepTracePowers_R K p n) (NT0133ActualStepTracePowers_F K p n) (NT0133ActualStepTracePowers_E K p n)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    htw inferInstance
    p (actualCyclotomicFieldRoot K p (n + 2))
    (actualStep_trace_root_powers_divisible K p n hdeg) z hz

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualStepTracePowers -/


/- BEGIN NT0133PrimeRootExactTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial

theorem prime_root_exact_normalizedTrace
    {R F E : Type*} [CommRing R] [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [FiniteDimensional F E] [Normal F E]
    (p : ℕ) [Fact p.Prime] (x : E) (β : R)
    (hx : x ^ p = algebraMap R E β)
    (htop : Algebra.adjoin F {x} = ⊤)
    (hdeg : Module.finrank F E = p)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (j : ℕ) :
    (p ∣ j → ∃ k, j = p * k ∧
      Algebra.normalizedTrace F E (x ^ j) = algebraMap R F (β ^ k)) ∧
    (¬ p ∣ j → Algebra.normalizedTrace F E (x ^ j) = 0) := by
  have hint : IsIntegral F x := IsIntegral.of_finite F x
  have hfieldtop : IntermediateField.adjoin F {x} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y hy => by
        simp only [Set.mem_singleton_iff] at hy
        subst y
        exact hint.isAlgebraic)).2 htop
  let a : F := algebraMap R F β
  have hxF : x ^ p = algebraMap F E a := by
    change x ^ p = algebraMap F E (algebraMap R F β)
    rw [← IsScalarTower.algebraMap_apply]
    exact hx
  have hi : Irreducible (X ^ p - C a : F[X]) := by
    have hi' := irreducible_X_pow_sub_C_of_root_adjoin_eq_top
      (K := F) (L := E) (a := a) (α := x)
      (by rw [hdeg]; exact hxF) hfieldtop
    simpa only [hdeg] using hi'
  have hmin : minpoly F x = (X ^ p - C a : F[X]) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hi
    · simp [hxF]
    · exact monic_X_pow_sub_C a (Fact.out : p.Prime).pos.ne'
  have hconj : aeval (algebraMap F E ω * x) (minpoly F x) = 0 := by
    rw [hmin]
    simp only [map_sub, map_pow, aeval_X, aeval_C, mul_pow, hxF]
    rw [← map_pow, hω.pow_eq_one, map_one, one_mul, sub_self]
  obtain ⟨γ, hγ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic hconj
  have hγ' : γ x = ω • x := by
    simpa only [Algebra.smul_def] using hγ
  constructor
  · intro hj
    obtain ⟨k, rfl⟩ := hj
    refine ⟨k, rfl, ?_⟩
    rw [mul_comm p k, pow_mul, show (x ^ k) ^ p = (x ^ p) ^ k by
      rw [← pow_mul, ← pow_mul, mul_comm], hx, ← map_pow,
      IsScalarTower.algebraMap_apply R F E]
    exact Algebra.normalizedTrace_algebraMap_apply_eq_self F E _
  · intro hj
    have hωj : ω ^ j ≠ 1 := by
      intro h
      exact hj ((hω.pow_eq_one_iff_dvd j).mp h)
    have htrace : Algebra.trace F E (x ^ j) = 0 :=
      trace_pow_eq_zero_of_cyclic_eigenvalue γ ω x hγ' j hωj
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, htrace]
    simp

end
end LeanNTBench.PAdicHodge


/- END NT0133PrimeRootExactTrace -/


/- BEGIN NT0133ActualStepExactTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualStepExactTrace_F (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualStepExactTrace_E (n : ℕ) := actualCyclotomicField K p (n + 2)
private abbrev NT0133ActualStepExactTrace_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance actualStepExactTrace_algebraFE (n : ℕ) :
    Algebra (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra
local instance actualStepExactTrace_algebraRE (n : ℕ) :
    Algebra (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_E K p n) :=
  ((actualCyclotomicFieldInclusion K p (n + 1)).toRingHom.comp
    (algebraMap (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n))).toAlgebra
local instance actualStepExactTrace_towerRFE (n : ℕ) :
    IsScalarTower (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance actualStepExactTrace_finiteDimensional (n : ℕ) :
    FiniteDimensional (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133ActualStepExactTrace_E K p n) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n)
local instance (n : ℕ) : Normal (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : IsGalois K (NT0133ActualStepExactTrace_E K p n) :=
    IsCyclotomicExtension.isGalois {p ^ (n + 2)} K _
  letI : IsGalois (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) :=
    IsGalois.tower_top_of_isGalois K (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n)
  exact IsGalois.to_normal

theorem actualStep_exact_normalizedTrace_root_power
    (n : ℕ) (hdeg : Module.finrank (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) = p)
    (j : ℕ) :
    (p ∣ j → ∃ k, j = p * k ∧
      Algebra.normalizedTrace (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n)
        ((actualCyclotomicFieldRoot K p (n + 2)) ^ j) =
      algebraMap (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n)
        ((actualIntegralCyclotomicRoot K p (n + 1)) ^ k)) ∧
    (¬ p ∣ j →
      Algebra.normalizedTrace (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n)
        ((actualCyclotomicFieldRoot K p (n + 2)) ^ j) = 0) := by
  let x : NT0133ActualStepExactTrace_E K p n := actualCyclotomicFieldRoot K p (n + 2)
  let β : NT0133ActualStepExactTrace_R K p n := actualIntegralCyclotomicRoot K p (n + 1)
  let ω : NT0133ActualStepExactTrace_F K p n :=
    (actualCyclotomicFieldRoot K p (n + 1)) ^ (p ^ n)
  have hω : IsPrimitiveRoot ω p := by
    exact (actualCyclotomicFieldRoot_primitive K p (n + 1)).pow
      (pow_pos (Fact.out : p.Prime).pos (n + 1))
      (by simp [pow_succ, mul_comm])
  have hx : x ^ p = algebraMap (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_E K p n) β := by
    exact actualCyclotomicFieldRoot_pow K p (n + 1)
  letI : IsScalarTower (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htw : IsScalarTower (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact @prime_root_exact_normalizedTrace
    (NT0133ActualStepExactTrace_R K p n) (NT0133ActualStepExactTrace_F K p n) (NT0133ActualStepExactTrace_E K p n)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance htw
    inferInstance inferInstance p inferInstance x β hx
    (actualStep_root_adjoin_eq_top K p (n + 1)) hdeg ω hω j

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualStepExactTrace -/


/- BEGIN NT0133PureCyclotomicDegree: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial
set_option maxHeartbeats 5000000
theorem wittCyclotomic_finrank
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) [IsCyclotomicExtension {p ^ (n + 1)}
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    Module.finrank (ValuedFontaine.WittCoefficientField p kResidue) L =
      (p ^ (n + 1)).totient := by
  let R := WittVector p kResidue
  let F := ValuedFontaine.WittCoefficientField p kResidue
  let B : PowerBasis F L := hζ.subOnePowerBasis F
  have hB : B.gen = ζ - 1 := by simp [B]
  have hint : IsIntegral R (ζ - 1) :=
    (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
      isIntegral_one
  have hmin : minpoly F (ζ - 1) =
      ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom R)).map (algebraMap R F)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    rw [minpoly_primitiveRoot_sub_one_witt p n ζ hζ]
  calc
    Module.finrank F L = B.dim := B.finrank
    _ = (minpoly F (ζ - 1)).natDegree := by rw [← hB, B.natDegree_minpoly]
    _ = (p ^ (n + 1)).totient := by
      rw [hmin]
      have hmonic : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).Monic := by
        exact (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
          (monic_X_add_C 1) (by
            rw [show (X + 1 : ℤ[X]) = X + C 1 by simp, natDegree_X_add_C]
            omega)
      rw [(hmonic.map _).natDegree_map]
      rw [hmonic.natDegree_map]
      rw [natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp,
        natDegree_X_add_C, mul_one, natDegree_cyclotomic]

end
end LeanNTBench.PAdicHodge

/- END NT0133PureCyclotomicDegree -/


/- BEGIN NT0133EventualStepDegreeArithmetic: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

/-- A bounded base-change degree cannot keep absorbing prime-degree steps. -/
theorem eventual_full_prime_steps
    (p : ℕ) (hp : 1 < p) (a d : ℕ → ℕ)
    (ha : ∀ n, 0 < a n)
    (hd : ∀ n, d n = 1 ∨ d n = p)
    (hrel : ∀ n, a (n + 1) * p = d n * a n) :
    ∃ N, ∀ n, N ≤ n → d n = p := by
  have hmono : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    rcases hd n with h | h
    · have heq : a (n + 1) * p = a n := by simpa [h] using hrel n
      calc
        a (n + 1) ≤ a (n + 1) * p := Nat.le_mul_of_pos_right (a (n + 1)) (by omega)
        _ = a n := heq
    · have heq : a (n + 1) * p = a n * p := by simpa only [h, mul_comm] using hrel n
      exact (Nat.mul_right_cancel (by omega) heq).le
  let N := Function.argmin a
  have hN : ∀ n, N ≤ n → a n = a N := by
    intro n hn
    exact le_antisymm (hmono hn) (Nat.le_of_not_gt (Function.not_lt_argmin a n))
  refine ⟨N, fun n hn => ?_⟩
  rcases hd n with h | h
  · have heq : a (n + 1) = a n := by
      rw [hN n hn, hN (n + 1) (by omega)]
    have hmul := hrel n
    rw [h, heq, one_mul] at hmul
    nlinarith [ha n]
  · exact h

end LeanNTBench.PAdicHodge

/- END NT0133EventualStepDegreeArithmetic -/


/- BEGIN NT0133PureActualDegreeBridge: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance pureActualDegree_cohenCompletedAlgebra :
    Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance pureActualDegree_cohenCompletedTower :
    IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))

theorem generalCyclotomicField_finrank (n : ℕ) :
    Module.finrank (CoefficientField K p)
      (generalCyclotomicField K p (n + 1)) =
      (p ^ (n + 1)).totient := by
  letI : NeZero (p ^ (n + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact LeanNTBench.PAdicHodge.wittCyclotomic_finrank
    (kResidue := IsLocalRing.ResidueField (baseIntegers K))
    p n (generalCyclotomicFieldRoot K p (n + 1))
    (generalCyclotomicFieldRoot_primitive K p (n + 1))

theorem generalCyclotomicField_finrank_succ_mul (n : ℕ) :
    Module.finrank (CoefficientField K p)
      (generalCyclotomicField K p (n + 2)) =
      p * Module.finrank (CoefficientField K p)
        (generalCyclotomicField K p (n + 1)) := by
  rw [generalCyclotomicField_finrank K p (n + 1),
    generalCyclotomicField_finrank K p n,
    Nat.totient_prime_pow_succ (Fact.out : p.Prime) (n + 1),
    Nat.totient_prime_pow_succ (Fact.out : p.Prime) n]
  simp only [pow_succ]
  ring

theorem generalCyclotomicField_relfinrank_succ (n : ℕ) :
    IntermediateField.relfinrank
      (generalCyclotomicField K p (n + 1))
      (generalCyclotomicField K p (n + 2)) = p := by
  let M := generalCyclotomicField K p (n + 1)
  let N := generalCyclotomicField K p (n + 2)
  have hMN : M ≤ N := generalCyclotomicField_le_succ K p (n + 1)
  have hprod := IntermediateField.rank_bot_mul_relrank hMN
  have hprod' := IntermediateField.finrank_bot_mul_relfinrank hMN
  rw [generalCyclotomicField_finrank_succ_mul K p n] at hprod'
  have hpos : 0 < Module.finrank (CoefficientField K p) M := by
    letI : NeZero (p ^ (n + 1)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (by simpa [M, N, mul_comm] using hprod')

theorem generalCyclotomicField_le_actual (n : ℕ) :
    generalCyclotomicField K p n ≤
      IntermediateField.restrictScalars (CoefficientField K p)
        (actualCyclotomicField K p n) :=
  generalCyclotomicField_le_actual_restrictScalars K p n

theorem actualCyclotomic_restrictScalars_le_succ (n : ℕ) :
    IntermediateField.restrictScalars (CoefficientField K p)
      (actualCyclotomicField K p n) ≤
    IntermediateField.restrictScalars (CoefficientField K p)
      (actualCyclotomicField K p (n + 1)) :=
  actualCyclotomicField_le_succ K p n

private abbrev NT0133PureActualDegreeBridge_pureM (n : ℕ) : IntermediateField (CoefficientField K p) (Completed K) :=
  generalCyclotomicField K p (n + 1)
private abbrev NT0133PureActualDegreeBridge_actualA (n : ℕ) : IntermediateField (CoefficientField K p) (Completed K) :=
  IntermediateField.restrictScalars (CoefficientField K p)
    (actualCyclotomicField K p (n + 1))

theorem pure_actual_relfinrank_recurrence (n : ℕ) :
    (NT0133PureActualDegreeBridge_pureM K p (n + 1)).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) * p =
      (NT0133PureActualDegreeBridge_pureM K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p n) *
        (NT0133PureActualDegreeBridge_actualA K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) := by
  have hM : NT0133PureActualDegreeBridge_pureM K p n ≤ NT0133PureActualDegreeBridge_pureM K p (n + 1) :=
    generalCyclotomicField_le_succ K p (n + 1)
  have hMA : NT0133PureActualDegreeBridge_pureM K p n ≤ NT0133PureActualDegreeBridge_actualA K p n :=
    generalCyclotomicField_le_actual K p (n + 1)
  have hMAs : NT0133PureActualDegreeBridge_pureM K p (n + 1) ≤ NT0133PureActualDegreeBridge_actualA K p (n + 1) :=
    generalCyclotomicField_le_actual K p (n + 2)
  have hA : NT0133PureActualDegreeBridge_actualA K p n ≤ NT0133PureActualDegreeBridge_actualA K p (n + 1) :=
    actualCyclotomic_restrictScalars_le_succ K p (n + 1)
  have hpure := IntermediateField.relfinrank_mul_relfinrank hM hMAs
  have hactual := IntermediateField.relfinrank_mul_relfinrank hMA hA
  rw [generalCyclotomicField_relfinrank_succ K p n] at hpure
  calc
    _ = p * (NT0133PureActualDegreeBridge_pureM K p (n + 1)).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) := by ring
    _ = (NT0133PureActualDegreeBridge_pureM K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) := hpure
    _ = _ := hactual.symm

theorem actualA_relfinrank_succ_one_or_p (n : ℕ) :
    (NT0133PureActualDegreeBridge_actualA K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) = 1 ∨
    (NT0133PureActualDegreeBridge_actualA K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) = p := by
  have hA : NT0133PureActualDegreeBridge_actualA K p n ≤ NT0133PureActualDegreeBridge_actualA K p (n + 1) :=
    actualCyclotomic_restrictScalars_le_succ K p (n + 1)
  letI : Algebra (actualCyclotomicField K p (n + 1))
      (actualCyclotomicField K p (n + 2)) :=
    (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra
  rw [IntermediateField.relfinrank_eq_finrank_of_le hA]
  change Module.finrank (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) = 1 ∨
    Module.finrank (actualCyclotomicField K p (n + 1))
      (actualCyclotomicField K p (n + 2)) = p
  exact actualStep_degree_one_or_p K p n

theorem actualA_relfinrank_eventually_p :
    ∃ N, ∀ n, N ≤ n →
      (NT0133PureActualDegreeBridge_actualA K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)) = p := by
  apply LeanNTBench.PAdicHodge.eventual_full_prime_steps p
    (Fact.out : p.Prime).one_lt
    (fun n => (NT0133PureActualDegreeBridge_pureM K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p n))
    (fun n => (NT0133PureActualDegreeBridge_actualA K p n).relfinrank (NT0133PureActualDegreeBridge_actualA K p (n + 1)))
  · intro n
    have hMA : NT0133PureActualDegreeBridge_pureM K p n ≤ NT0133PureActualDegreeBridge_actualA K p n :=
      generalCyclotomicField_le_actual K p (n + 1)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hMA]
    haveI : NeZero (p ^ (n + 1)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : IsScalarTower (CoefficientField K p) K
        (actualCyclotomicField K p (n + 1)) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Module.Finite (CoefficientField K p) K :=
      finite_coefficientExtension K p
    haveI : FiniteDimensional (CoefficientField K p) (NT0133PureActualDegreeBridge_actualA K p n) := by
      change FiniteDimensional (CoefficientField K p)
        (actualCyclotomicField K p (n + 1))
      haveI : FiniteDimensional K (actualCyclotomicField K p (n + 1)) :=
        actualCyclotomicField_finiteDimensional K p (n + 1)
      exact Module.Finite.trans K (actualCyclotomicField K p (n + 1))
    letI : Algebra (NT0133PureActualDegreeBridge_pureM K p n) (NT0133PureActualDegreeBridge_actualA K p n) :=
      (IntermediateField.inclusion hMA).toAlgebra
    letI : FiniteDimensional (NT0133PureActualDegreeBridge_pureM K p n)
        (IntermediateField.extendScalars hMA) :=
      Module.Finite.of_restrictScalars_finite (CoefficientField K p)
        (NT0133PureActualDegreeBridge_pureM K p n) (NT0133PureActualDegreeBridge_actualA K p n)
    exact Module.finrank_pos
  · exact actualA_relfinrank_succ_one_or_p K p
  · intro n
    simpa [mul_comm] using pure_actual_relfinrank_recurrence K p n

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133PureActualDegreeBridge -/


/- BEGIN NT0133ActualAllPairDegree: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance allPairDegree_cohenCompletedAlgebra :
    Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance allPairDegree_cohenCompletedTower :
    IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))

private abbrev NT0133ActualAllPairDegree_A (n : ℕ) : IntermediateField (CoefficientField K p) (Completed K) :=
  IntermediateField.restrictScalars (CoefficientField K p)
    (actualCyclotomicField K p (n + 1))

theorem actualA_relfinrank_all_pairs (N : ℕ)
    (hN : ∀ n, N ≤ n → (NT0133ActualAllPairDegree_A K p n).relfinrank (NT0133ActualAllPairDegree_A K p (n + 1)) = p)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) :
    (NT0133ActualAllPairDegree_A K p n).relfinrank (NT0133ActualAllPairDegree_A K p m) = p ^ (m - n) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
      -- The tower identity is used with the inclusion supplied by monotonicity.
      have hmono : Monotone (NT0133ActualAllPairDegree_A K p) := by
        apply monotone_nat_of_le_succ
        intro j
        exact actualCyclotomic_restrictScalars_le_succ K p (j + 1)
      have hmul := IntermediateField.relfinrank_mul_relfinrank
        (hmono hnm) (hmono (Nat.le_succ m))
      calc
        (NT0133ActualAllPairDegree_A K p n).relfinrank (NT0133ActualAllPairDegree_A K p (m + 1)) =
            (NT0133ActualAllPairDegree_A K p n).relfinrank (NT0133ActualAllPairDegree_A K p m) *
              (NT0133ActualAllPairDegree_A K p m).relfinrank (NT0133ActualAllPairDegree_A K p (m + 1)) := hmul.symm
        _ = p ^ (m - n) * p := by
          rw [ih, hN m (hn.trans hnm)]
        _ = p ^ (m + 1 - n) := by
          rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ]

theorem actualCyclotomicField_all_pair_relfinrank (N : ℕ)
    (hN : ∀ n, N ≤ n → (NT0133ActualAllPairDegree_A K p n).relfinrank (NT0133ActualAllPairDegree_A K p (n + 1)) = p)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) :
    (actualCyclotomicField K p (n + 1)).relfinrank
      (actualCyclotomicField K p (m + 1)) = p ^ (m - n) := by
  have hmono : Monotone (NT0133ActualAllPairDegree_A K p) := by
    apply monotone_nat_of_le_succ
    intro j
    exact actualCyclotomic_restrictScalars_le_succ K p (j + 1)
  have hactual : actualCyclotomicField K p (n + 1) ≤
      actualCyclotomicField K p (m + 1) := by
    have hstep : ∀ j, actualCyclotomicField K p j ≤
        actualCyclotomicField K p (j + 1) :=
      actualCyclotomicField_le_succ K p
    exact (monotone_nat_of_le_succ hstep) (Nat.succ_le_succ hnm)
  have hrank := actualA_relfinrank_all_pairs K p N hN n m hn hnm
  rw [IntermediateField.relfinrank_eq_finrank_of_le (hmono hnm)] at hrank
  letI : Algebra (actualCyclotomicField K p (n + 1))
      (actualCyclotomicField K p (m + 1)) :=
    (IntermediateField.inclusion hactual).toAlgebra
  rw [IntermediateField.relfinrank_eq_finrank_of_le hactual]
  exact hrank

theorem actualCyclotomicField_eventually_all_pair_relfinrank :
    ∃ N, ∀ n m, N ≤ n → n ≤ m →
      (actualCyclotomicField K p (n + 1)).relfinrank
        (actualCyclotomicField K p (m + 1)) = p ^ (m - n) := by
  obtain ⟨N, hN⟩ := actualA_relfinrank_eventually_p K p
  exact ⟨N, fun n m hn hnm =>
    actualCyclotomicField_all_pair_relfinrank K p N hN n m hn hnm⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairDegree -/


/- BEGIN NT0133ActualAllPairRoot: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem generalCyclotomicRoot_pow_all_pairs (n m : ℕ) (hnm : n ≤ m) :
    generalCyclotomicRoot K p (m + 1) ^ (p ^ (m - n)) =
      generalCyclotomicRoot K p (n + 1) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
      calc
        generalCyclotomicRoot K p (m + 1 + 1) ^ p ^ (m + 1 - n) =
            generalCyclotomicRoot K p (m + 1 + 1) ^ (p ^ (m - n) * p) := by
              rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ]
        _ =
            (generalCyclotomicRoot K p (m + 1 + 1) ^ p) ^ p ^ (m - n) := by
              rw [← pow_mul, mul_comm (p ^ (m - n)) p]
        _ = _ := by
          rw [generalCyclotomicRoot_compatible K p (m + 1)]
          exact ih

theorem actualCyclotomicFieldRoot_pow_all_pairs (n m : ℕ) (hnm : n ≤ m) :
    (actualCyclotomicFieldRoot K p (m + 1)) ^ (p ^ (m - n)) =
      (⟨generalCyclotomicRoot K p (n + 1), by
        have hroot : generalCyclotomicRoot K p (n + 1) =
            generalCyclotomicRoot K p (m + 1) ^ (p ^ (m - n)) :=
          (generalCyclotomicRoot_pow_all_pairs K p n m hnm).symm
        rw [hroot]
        change (actualCyclotomicFieldRoot K p (m + 1) : Completed K) ^
          (p ^ (m - n)) ∈ actualCyclotomicField K p (m + 1)
        exact IntermediateField.pow_mem _
          (actualCyclotomicFieldRoot K p (m + 1)).2 (p ^ (m - n))⟩ :
          actualCyclotomicField K p (m + 1)) := by
  apply Subtype.ext
  exact generalCyclotomicRoot_pow_all_pairs K p n m hnm

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairRoot -/


/- BEGIN NT0133ActualAllPairTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualAllPairTrace_L (n : ℕ) := actualCyclotomicField K p (n + 1)

theorem actualLevel_mono {n m : ℕ} (h : n ≤ m) : NT0133ActualAllPairTrace_L K p n ≤ NT0133ActualAllPairTrace_L K p m := by
  apply (monotone_nat_of_le_succ ?_) h
  intro i
  exact actualCyclotomicField_le_succ K p (i + 1)

noncomputable def actualLevelInclusion {n m : ℕ} (h : n ≤ m) :
    NT0133ActualAllPairTrace_L K p n →ₐ[K] NT0133ActualAllPairTrace_L K p m :=
  IntermediateField.inclusion (actualLevel_mono K p h)

noncomputable def actualPairTrace {n m : ℕ} (h : n ≤ m) :
    NT0133ActualAllPairTrace_L K p m → NT0133ActualAllPairTrace_L K p n := by
  letI : Algebra (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    (actualLevelInclusion K p h).toAlgebra
  letI : IsScalarTower K (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    Algebra.IsIntegral.tower_top K
  exact fun x => Algebra.normalizedTrace (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) x

theorem actualPairTrace_self (n : ℕ) (x : NT0133ActualAllPairTrace_L K p n) :
    actualPairTrace K p (Nat.le_refl n) x = x := by
  unfold actualPairTrace
  exact Algebra.normalizedTrace_algebraMap_apply_eq_self (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p n) x

theorem actualPairTrace_map_zero {n m : ℕ} (h : n ≤ m) :
    actualPairTrace K p h (0 : NT0133ActualAllPairTrace_L K p m) = 0 := by
  letI : Algebra (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    (actualLevelInclusion K p h).toAlgebra
  letI : IsScalarTower K (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    Algebra.IsIntegral.tower_top K
  change Algebra.normalizedTrace (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) 0 = 0
  exact map_zero (Algebra.normalizedTrace (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m))

theorem actualPairTrace_trans {n m k : ℕ}
    (hnm : n ≤ m) (hmk : m ≤ k) (x : NT0133ActualAllPairTrace_L K p k) :
    actualPairTrace K p hnm (actualPairTrace K p hmk x) =
      actualPairTrace K p (hnm.trans hmk) x := by
  letI : Algebra (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    (actualLevelInclusion K p hnm).toAlgebra
  letI : Algebra (NT0133ActualAllPairTrace_L K p m) (NT0133ActualAllPairTrace_L K p k) :=
    (actualLevelInclusion K p hmk).toAlgebra
  letI : Algebra (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p k) :=
    (actualLevelInclusion K p (hnm.trans hmk)).toAlgebra
  letI : IsScalarTower (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) (NT0133ActualAllPairTrace_L K p k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) :=
    Algebra.IsIntegral.tower_top K
  letI : IsScalarTower K (NT0133ActualAllPairTrace_L K p m) (NT0133ActualAllPairTrace_L K p k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairTrace_L K p m) (NT0133ActualAllPairTrace_L K p k) :=
    Algebra.IsIntegral.tower_top K
  letI : IsScalarTower K (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p k) :=
    Algebra.IsIntegral.tower_top K
  exact Algebra.normalizedTrace_trans_apply (NT0133ActualAllPairTrace_L K p n) (NT0133ActualAllPairTrace_L K p m) (NT0133ActualAllPairTrace_L K p k) x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairTrace -/


/- BEGIN NT0133ActualPairStepTraceBridge: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance actualPairStepBridge_algebra (m : ℕ) :
    Algebra (actualCyclotomicField K p (m + 1))
    (actualCyclotomicField K p (m + 2)) :=
  (actualCyclotomicFieldInclusion K p (m + 1)).toAlgebra
local instance nt0133PairStepBridge_tower (m : ℕ) :
    IsScalarTower K (actualCyclotomicField K p (m + 1))
    (actualCyclotomicField K p (m + 2)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance (m : ℕ) : Algebra.IsIntegral
    (actualCyclotomicField K p (m + 1))
    (actualCyclotomicField K p (m + 2)) :=
  Algebra.IsIntegral.tower_top K

theorem actualPairTrace_step_root_power
    (m : ℕ)
    (hdeg : Module.finrank (actualCyclotomicField K p (m + 1))
      (actualCyclotomicField K p (m + 2)) = p)
    (j : ℕ) :
    (p ∣ j → ∃ k, j = p * k ∧
      actualPairTrace K p (Nat.le_succ m)
        ((actualCyclotomicFieldRoot K p (m + 2)) ^ j) =
          (actualCyclotomicFieldRoot K p (m + 1)) ^ k) ∧
    (¬ p ∣ j →
      actualPairTrace K p (Nat.le_succ m)
        ((actualCyclotomicFieldRoot K p (m + 2)) ^ j) = 0) := by
  have h := actualStep_exact_normalizedTrace_root_power K p m hdeg j
  constructor
  · intro hj
    obtain ⟨k, hk, heq⟩ := h.1 hj
    refine ⟨k, hk, ?_⟩
    change Algebra.normalizedTrace (actualCyclotomicField K p (m + 1))
      (actualCyclotomicField K p (m + 2))
      ((actualCyclotomicFieldRoot K p (m + 2)) ^ j) = _
    rw [heq]
    rfl
  · intro hj
    change Algebra.normalizedTrace (actualCyclotomicField K p (m + 1))
      (actualCyclotomicField K p (m + 2))
      ((actualCyclotomicFieldRoot K p (m + 2)) ^ j) = 0
    exact h.2 hj

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualPairStepTraceBridge -/


/- BEGIN NT0133ActualAllPairExactTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance allPairExactTrace_algebra (m : ℕ) :
    Algebra (actualCyclotomicField K p (m + 1))
    (actualCyclotomicField K p (m + 2)) :=
  (actualCyclotomicFieldInclusion K p (m + 1)).toAlgebra

theorem actualPairTrace_root_power_exact (N : ℕ)
    (hstep : ∀ m, N ≤ m →
      (actualCyclotomicField K p (m + 1)).relfinrank
        (actualCyclotomicField K p (m + 2)) = p)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) (j : ℕ) :
    (p ^ (m - n) ∣ j → ∃ k, j = p ^ (m - n) * k ∧
      actualPairTrace K p hnm
        ((actualCyclotomicFieldRoot K p (m + 1)) ^ j) =
          (actualCyclotomicFieldRoot K p (n + 1)) ^ k) ∧
    (¬ p ^ (m - n) ∣ j →
      actualPairTrace K p hnm
        ((actualCyclotomicFieldRoot K p (m + 1)) ^ j) = 0) := by
  induction m, hnm using Nat.le_induction generalizing j with
  | base =>
      constructor
      · intro _
        refine ⟨j, by simp, ?_⟩
        simpa using actualPairTrace_self K p n
          ((actualCyclotomicFieldRoot K p (n + 1)) ^ j)
      · intro h
        exact False.elim (h (by simp))
  | succ m hnm ih =>
      have hdeg : Module.finrank (actualCyclotomicField K p (m + 1))
          (actualCyclotomicField K p (m + 2)) = p := by
        letI : Algebra (actualCyclotomicField K p (m + 1))
            (actualCyclotomicField K p (m + 2)) :=
          (actualCyclotomicFieldInclusion K p (m + 1)).toAlgebra
        have hle := actualCyclotomicField_le_succ K p (m + 1)
        simpa [IntermediateField.relfinrank_eq_finrank_of_le hle] using
          hstep m (hn.trans hnm)
      have hs := actualPairTrace_step_root_power K p m hdeg j
      have htrans (x : actualCyclotomicField K p (m + 2)) :
          actualPairTrace K p (Nat.le_succ_of_le hnm) x =
            actualPairTrace K p hnm
              (actualPairTrace K p (Nat.le_succ m) x) := by
        exact (actualPairTrace_trans K p hnm (Nat.le_succ m) x).symm
      constructor
      · intro hj
        have hpdiv : p ∣ j := by
          exact dvd_trans
            (dvd_pow_self p (by omega : m + 1 - n ≠ 0)) hj
        obtain ⟨k, hk, heq⟩ := hs.1 hpdiv
        have hqdiv : p ^ (m - n) ∣ k := by
          rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ,
            mul_comm (p ^ (m - n)) p, hk] at hj
          exact (mul_dvd_mul_iff_left (Fact.out : p.Prime).ne_zero).mp hj
        obtain ⟨l, hl, htrace⟩ := (ih k).1 hqdiv
        refine ⟨l, ?_, ?_⟩
        · rw [hk, hl, show m + 1 - n = (m - n) + 1 by omega, pow_succ]
          ring
        · rw [htrans, heq]
          exact htrace
      · intro hj
        by_cases hpdiv : p ∣ j
        · obtain ⟨k, hk, heq⟩ := hs.1 hpdiv
          have hqnot : ¬ p ^ (m - n) ∣ k := by
            intro hq
            obtain ⟨l, hl⟩ := hq
            apply hj
            refine ⟨l, ?_⟩
            rw [hk, hl, show m + 1 - n = (m - n) + 1 by omega, pow_succ]
            ring
          rw [htrans, heq]
          exact (ih k).2 hqnot
        · rw [htrans, hs.2 hpdiv]
          exact actualPairTrace_map_zero K p hnm

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairExactTrace -/


/- BEGIN NT0133TraceRootOrderDirect: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial

theorem normalizedTrace_root_order_of_power_values
    {R F E : Type*} [CommRing R] [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [Algebra.IsIntegral F E]
    (x : E)
    (hpow : ∀ j : ℕ, ∃ c : R,
      Algebra.normalizedTrace F E (x ^ j) = algebraMap R F c)
    {z : E} (hz : z ∈ Algebra.adjoin R ({x} : Set E)) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P, rfl⟩ := hz
  classical
  choose c hc using hpow
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * c j, ?_⟩
  change Algebra.normalizedTrace F E (aeval x P) = _
  rw [aeval_eq_sum_range, map_sum, map_sum]
  simp_rw [LinearMap.map_smul_of_tower, hc]
  simp_rw [map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def]

end
end LeanNTBench.PAdicHodge


/- END NT0133TraceRootOrderDirect -/


/- BEGIN NT0133ActualAllPairRootOrderTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance allPairRootOrder_cohenCompletedAlgebra :
    Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

private abbrev NT0133ActualAllPairRootOrderTrace_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualAllPairRootOrderTrace_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance (n : ℕ) : Algebra (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n) :=
  (algebraMap (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n)).toAlgebra


theorem actualPairTrace_root_powers_integral (N : ℕ)
    (hstep : ∀ m, N ≤ m →
      (NT0133ActualAllPairRootOrderTrace_L K p m).relfinrank (NT0133ActualAllPairRootOrderTrace_L K p (m + 1)) = p)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) (j : ℕ) :
    ∃ c : NT0133ActualAllPairRootOrderTrace_R K p n,
      actualPairTrace K p hnm
        ((actualCyclotomicFieldRoot K p (m + 1)) ^ j) =
          algebraMap (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n) c := by
  have h := actualPairTrace_root_power_exact K p N hstep n m hn hnm j
  by_cases hj : p ^ (m - n) ∣ j
  · obtain ⟨k, _, hk⟩ := h.1 hj
    refine ⟨(actualIntegralCyclotomicRoot K p (n + 1)) ^ k, ?_⟩
    rw [hk]
    rfl
  · refine ⟨0, ?_⟩
    rw [h.2 hj, map_zero]

theorem actualPairTrace_root_order_integral (N : ℕ)
    (hstep : ∀ m, N ≤ m →
      (NT0133ActualAllPairRootOrderTrace_L K p m).relfinrank (NT0133ActualAllPairRootOrderTrace_L K p (m + 1)) = p)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m)
    (z : NT0133ActualAllPairRootOrderTrace_L K p m)
    (hz :
      letI : Algebra (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
        ((actualLevelInclusion K p hnm).toRingHom.comp
          (algebraMap (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n))).toAlgebra
      z ∈ Algebra.adjoin (NT0133ActualAllPairRootOrderTrace_R K p n)
        ({actualCyclotomicFieldRoot K p (m + 1)} : Set (NT0133ActualAllPairRootOrderTrace_L K p m))) :
    ∃ c : NT0133ActualAllPairRootOrderTrace_R K p n,
      actualPairTrace K p hnm z =
        algebraMap (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n) c := by
  letI : Algebra (NT0133ActualAllPairRootOrderTrace_L K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
    (actualLevelInclusion K p hnm).toAlgebra
  letI : Algebra (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
    ((actualLevelInclusion K p hnm).toRingHom.comp
      (algebraMap (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n))).toAlgebra
  letI : IsScalarTower (NT0133ActualAllPairRootOrderTrace_R K p n) (NT0133ActualAllPairRootOrderTrace_L K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K (NT0133ActualAllPairRootOrderTrace_L K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairRootOrderTrace_L K p n) (NT0133ActualAllPairRootOrderTrace_L K p m) :=
    Algebra.IsIntegral.tower_top K
  exact LeanNTBench.PAdicHodge.normalizedTrace_root_order_of_power_values
    (actualCyclotomicFieldRoot K p (m + 1))
    (actualPairTrace_root_powers_integral K p N hstep n m hn hnm) hz

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairRootOrderTrace -/


/- BEGIN NT0133ConductorBaseChange: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! A conductor calculation for a cyclotomic Kummer step over an arbitrary
finite base field. The quantitative bound on the different of the compositum
is a separate ramification calculation. -/

namespace LeanNTBench.PAdicHodge

open Polynomial

variable (A K B L : Type*) [CommRing A] [IsDomain A] [Field K]
  [CommRing B] [IsDomain B] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
  [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
  [IsIntegralClosure B A L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- In a Kummer step generated by an integral root of a unit, the conductor
times the different is generated by the step degree. -/
theorem conductor_mul_different_of_kummer
    (n : ℕ) (x : B) (a : A)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = X ^ n - C a)
    (hunit : IsUnit x) :
    conductor A x * differentIdeal A B = Ideal.span {(n : B)} := by
  rw [conductor_mul_differentIdeal A K L x hfield, hpoly]
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  rw [Ideal.span_singleton_eq_span_singleton]
  simpa using associated_mul_unit_left (n : B) (x ^ (n - 1)) (hunit.pow _)

/-- If `d` generates the different and `n = t*d`, then `t` generates the
conductor. This identifies an actual conductor element in the compositum;
bounding its valuation amounts to bounding the different generator. -/
theorem conductor_eq_span_quotient_different_of_kummer
    (n : ℕ) (x : B) (a : A) (d t : B) (hd : d ≠ 0)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = X ^ n - C a)
    (hunit : IsUnit x)
    (hD : differentIdeal A B = Ideal.span {d})
    (hfactor : (n : B) = t * d) :
    conductor A x = Ideal.span {t} := by
  have hmul := conductor_mul_different_of_kummer A K B L n x a hfield hpoly hunit
  rw [hD, hfactor, ← Ideal.span_singleton_mul_span_singleton] at hmul
  rw [mul_comm (conductor A x), mul_comm (Ideal.span {t})] at hmul
  exact (Ideal.span_singleton_mul_right_inj hd).mp hmul

/-- The quotient of the degree by any generator of the different belongs to
the genuine conductor of the integral order generated by the Kummer root. -/
theorem quotient_different_mem_conductor_of_kummer
    (n : ℕ) (x : B) (a : A) (d t : B) (hd : d ≠ 0)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = X ^ n - C a)
    (hunit : IsUnit x)
    (hD : differentIdeal A B = Ideal.span {d})
    (hfactor : (n : B) = t * d) :
    t ∈ conductor A x := by
  rw [conductor_eq_span_quotient_different_of_kummer A K B L n x a d t hd
    hfield hpoly hunit hD hfactor]
  exact Ideal.mem_span_singleton_self t

/-- Over a principal integer ring, the quotient conductor element exists
without choosing or assuming a denominator. -/
theorem exists_quotient_different_conductor_of_kummer
    [IsPrincipalIdealRing B] [Module.Finite A B] [CharZero B]
    (n : ℕ) (hn : 0 < n) (x : B) (a : A)
    (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hpoly : minpoly A x = X ^ n - C a)
    (hunit : IsUnit x) :
    ∃ d t : B, d ≠ 0 ∧ (n : B) = t * d ∧
      differentIdeal A B = Ideal.span {d} ∧
      conductor A x = Ideal.span {t} ∧ t ≠ 0 := by
  let D := differentIdeal A B
  letI : D.IsPrincipal := IsPrincipalIdealRing.principal D
  let d := Submodule.IsPrincipal.generator D
  have hD : differentIdeal A B = Ideal.span {d} := by
    exact (Ideal.span_singleton_generator D).symm
  have hDne : D ≠ ⊥ := by
    intro hzero
    have hmul := conductor_mul_different_of_kummer A K B L n x a hfield hpoly hunit
    change conductor A x * D = Ideal.span {(n : B)} at hmul
    rw [hzero, Ideal.mul_bot] at hmul
    have hn0 : (n : B) = 0 := by
      have hnmem : (n : B) ∈ (⊥ : Ideal B) := by
        rw [hmul]
        exact Ideal.mem_span_singleton_self _
      simpa using hnmem
    exact Nat.cast_ne_zero.mpr hn.ne' hn0
  have hd : d ≠ 0 := by
    intro hd0
    apply hDne
    simpa [D, hD, hd0] using hD
  have hmem : (n : B) ∈ D := by
    have hmul := conductor_mul_different_of_kummer A K B L n x a hfield hpoly hunit
    have hnmem : (n : B) ∈ conductor A x * D := by
      rw [hmul]
      exact Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_left hnmem
  change (n : B) ∈ differentIdeal A B at hmem
  rw [hD] at hmem
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
  have hfactor : (n : B) = t * d := by simpa [mul_comm] using ht
  have ht0 : t ≠ 0 := by
    intro ht0
    have hn0 : (n : B) = 0 := by simp [hfactor, ht0]
    exact Nat.cast_ne_zero.mpr hn.ne' hn0
  exact ⟨d, t, hd, hfactor, hD,
    conductor_eq_span_quotient_different_of_kummer A K B L n x a d t hd
      hfield hpoly hunit hD hfactor, ht0⟩

/-- A lower bound for the different exponent gives an upper bound for the
valuation of the actual conductor generator in the Kummer factorization. -/
theorem quotient_different_conductor_val_le
    [IsDiscreteValuationRing B] (n : ℕ) (d t : B)
    (ht : t ≠ 0)
    (hfactor : (n : B) = t * d)
    (e f b : ℕ)
    (hnval : IsDiscreteValuationRing.addVal B (n : B) = e)
    (hdval : IsDiscreteValuationRing.addVal B d = f)
    (hlower : e ≤ f + b) :
    IsDiscreteValuationRing.addVal B t ≤ (b : WithTop ℕ) := by
  have htval : IsDiscreteValuationRing.addVal B t ≠ ⊤ := by
    intro htop
    exact ht (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp htval
  have hsum : (v : WithTop ℕ) + f = (e : WithTop ℕ) := by
    calc
      (v : WithTop ℕ) + f =
          IsDiscreteValuationRing.addVal B t +
            IsDiscreteValuationRing.addVal B d := by rw [← hv, hdval]; rfl
      _ = IsDiscreteValuationRing.addVal B (t * d) :=
        (IsDiscreteValuationRing.addVal_mul (R := B)).symm
      _ = e := by rw [← hfactor, hnval]
  have hnat : v + f = e := by exact WithTop.coe_injective hsum
  rw [← hv]
  have hvle : v ≤ b := by omega
  exact WithTop.coe_le_coe.mpr hvle

/-- A relative different contribution can only improve the conductor bound.
This is the arithmetic endpoint of the different tower formula: if the total
different exponent is `fTop + e * fBase`, a bound using only the mapped base
different already controls the quotient conductor element. -/
theorem quotient_different_conductor_val_le_of_tower
    [IsDiscreteValuationRing B] (n : ℕ) (d t : B)
    (ht : t ≠ 0) (hfactor : (n : B) = t * d)
    (degreeExp topExp e baseExp b : ℕ)
    (hnval : IsDiscreteValuationRing.addVal B (n : B) = degreeExp)
    (hdval : IsDiscreteValuationRing.addVal B d =
      ((topExp + e * baseExp : ℕ) : WithTop ℕ))
    (hbound : degreeExp ≤ e * baseExp + b) :
    IsDiscreteValuationRing.addVal B t ≤ (b : WithTop ℕ) := by
  apply quotient_different_conductor_val_le (B := B) n d t ht hfactor
    degreeExp (topExp + e * baseExp) b hnval hdval
  omega

/-- The two-tower cancellation used for a cyclotomic compositum.  Suppose the
different of the common top field is computed through the fixed field and
through the cyclotomic field.  If the cyclotomic different exponent plus the
root-of-unity correction is the exponent of the Kummer degree, then the
quotient conductor has exponent at most the correction plus the contribution
from the fixed base field.  The nonnegative relative different over the
cyclotomic field is what makes the estimate uniform. -/
theorem quotient_different_conductor_val_le_of_two_towers
    [IsDiscreteValuationRing B] (n : ℕ) (d t : B)
    (ht : t ≠ 0) (hfactor : (n : B) = t * d)
    (degreeExp topExp fixedExp cyclotomicTopExp cyclotomicExp correction : ℕ)
    (hnval : IsDiscreteValuationRing.addVal B (n : B) = degreeExp)
    (hdval : IsDiscreteValuationRing.addVal B d = (topExp : WithTop ℕ))
    (htower : topExp + fixedExp = cyclotomicTopExp + cyclotomicExp)
    (hcyclotomic : cyclotomicExp + correction = degreeExp) :
    IsDiscreteValuationRing.addVal B t ≤
      ((correction + fixedExp : ℕ) : WithTop ℕ) := by
  apply quotient_different_conductor_val_le (B := B) n d t ht hfactor
    degreeExp topExp (correction + fixedExp) hnval hdval
  omega

/-- Strong two-tower conductor estimate for an arbitrary cyclotomic factor.
The integral minimal-polynomial derivative divides the full cyclotomic
derivative, so the conductor is bounded solely by the fixed base different.
No Kummer shape for the minimal polynomial is required. -/
theorem conductor_generator_val_le_fixed_base_different
    [IsDiscreteValuationRing B] (u d t : B) (ht : t ≠ 0)
    (hfactor : u = t * d)
    (derivativeExp differentExp fixedExp cyclotomicTopExp cyclotomicExp : ℕ)
    (huval : IsDiscreteValuationRing.addVal B u =
      (derivativeExp : WithTop ℕ))
    (hdval : IsDiscreteValuationRing.addVal B d =
      (differentExp : WithTop ℕ))
    (hderivative : derivativeExp ≤ cyclotomicExp)
    (htower : differentExp + fixedExp =
      cyclotomicTopExp + cyclotomicExp) :
    IsDiscreteValuationRing.addVal B t ≤ (fixedExp : WithTop ℕ) := by
  have hbound : derivativeExp ≤ differentExp + fixedExp := by omega
  have htval : IsDiscreteValuationRing.addVal B t ≠ ⊤ := by
    intro htop
    exact ht (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp htval
  have hsum : (v : WithTop ℕ) + differentExp =
      (derivativeExp : WithTop ℕ) := by
    calc
      (v : WithTop ℕ) + differentExp =
          IsDiscreteValuationRing.addVal B t +
            IsDiscreteValuationRing.addVal B d := by rw [← hv, hdval]; rfl
      _ = IsDiscreteValuationRing.addVal B (t * d) :=
        (IsDiscreteValuationRing.addVal_mul (R := B)).symm
      _ = derivativeExp := by rw [← hfactor, huval]; rfl
  have hnat : v + differentExp = derivativeExp :=
    WithTop.coe_injective hsum
  rw [← hv]
  exact WithTop.coe_le_coe.mpr (show v ≤ fixedExp by omega)

/-- The actual conductor is principal for any monogenic finite separable DVR
extension, and its generator is the quotient of the integral minimal-
polynomial derivative by a generator of the different. -/
theorem exists_derivative_quotient_conductor
    [IsPrincipalIdealRing B]
    (x : B) (hfield : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hu : Polynomial.aeval x (Polynomial.derivative (minpoly A x)) ≠ 0) :
    ∃ d t : B, d ≠ 0 ∧ t ≠ 0 ∧
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) = t * d ∧
      differentIdeal A B = Ideal.span {d} ∧
      conductor A x = Ideal.span {t} := by
  let u := Polynomial.aeval x (Polynomial.derivative (minpoly A x))
  let D := differentIdeal A B
  letI : D.IsPrincipal := IsPrincipalIdealRing.principal D
  let d := Submodule.IsPrincipal.generator D
  have hD : D = Ideal.span {d} :=
    (Ideal.span_singleton_generator D).symm
  have hmul : conductor A x * D = Ideal.span {u} := by
    exact conductor_mul_differentIdeal A K L x hfield
  have hDne : D ≠ ⊥ := by
    intro hzero
    rw [hzero, Ideal.mul_bot] at hmul
    have hu0 : u = 0 := by
      have huMem : u ∈ (⊥ : Ideal B) := by
        rw [hmul]
        exact Ideal.mem_span_singleton_self _
      simpa using huMem
    exact hu hu0
  have hd : d ≠ 0 := by
    intro hd0
    apply hDne
    simpa [hD, hd0] using hD
  have huMem : u ∈ D := by
    have h : u ∈ conductor A x * D := by
      rw [hmul]
      exact Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_left h
  rw [hD] at huMem
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp huMem
  have hfactor : u = t * d := by simpa [mul_comm] using ht
  have ht0 : t ≠ 0 := by
    intro ht0
    exact hu (by simp [hfactor, ht0, u])
  have hconductor : conductor A x = Ideal.span {t} := by
    rw [hD, hfactor, ← Ideal.span_singleton_mul_span_singleton] at hmul
    rw [mul_comm (conductor A x), mul_comm (Ideal.span {t})] at hmul
    exact (Ideal.span_singleton_mul_right_inj hd).mp hmul
  exact ⟨d, t, hd, ht0, hfactor, hD, hconductor⟩

end LeanNTBench.PAdicHodge

/- END NT0133ConductorBaseChange -/


/- BEGIN NT0133ActualLocalizationBridge: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (baseIntegers K)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (baseIntegers K) (relativeActualCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (baseIntegers K) (actualCyclotomicField K p n) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (baseIntegers K)
        (relativeActualCyclotomicIntegers K p n) (actualCyclotomicField K p n)]
      simpa using congrArg (algebraMap (relativeActualCyclotomicIntegers K p n)
        (actualCyclotomicField K p n)) hr
    apply Subtype.ext
    apply (algebraMap K (Completed K)).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p n =>
      (z : Completed K)) hr'
    change algebraMap K (Completed K) (r : K) =
      algebraMap K (Completed K) (0 : K)
    simpa only [map_zero] using hcomp
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (relativeActualCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) (actualCyclotomicField K p n) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (relativeActualCyclotomicIntegers K p n) (actualCyclotomicField K p n)]
      simpa using congrArg (algebraMap (relativeActualCyclotomicIntegers K p n)
        (actualCyclotomicField K p n)) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p n =>
      (z : Completed K)) hr'
    apply (algebraMap K (Completed K)).injective
    simpa only [map_zero] using hcomp
  · exact Or.inr hx


local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra.IsSeparable (CoefficientField K p) (actualCyclotomicField K p n) := by
  letI : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
  letI : FiniteDimensional K (actualCyclotomicField K p n) :=
    actualCyclotomicField_finiteDimensional K p n
  letI : Module.Finite (CoefficientField K p)
      (actualCyclotomicField K p n) := Module.Finite.trans K _
  letI : CharZero (CoefficientField K p) :=
    (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
  infer_instance

local instance (n : ℕ) [NeZero (p ^ n)] :
    IsFractionRing (relativeActualCyclotomicIntegers K p n)
      (actualCyclotomicField K p n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    (baseIntegers K) K (actualCyclotomicField K p n)
      (relativeActualCyclotomicIntegers K p n)

local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra (FractionRing (CoefficientRing K p))
      (FractionRing (relativeActualCyclotomicIntegers K p n)) :=
  FractionRing.liftAlgebra (CoefficientRing K p)
    (FractionRing (relativeActualCyclotomicIntegers K p n))

local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra.IsSeparable (FractionRing (CoefficientRing K p))
      (FractionRing (relativeActualCyclotomicIntegers K p n)) := by
  let e₁ := (FractionRing.algEquiv (CoefficientRing K p)
    (CoefficientField K p)).symm
  let e₂ := (FractionRing.algEquiv (relativeActualCyclotomicIntegers K p n)
    (actualCyclotomicField K p n)).symm
  refine Algebra.IsSeparable.of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes e₁ e₂ x


/-- Actual transitivity of the different for the Cohen coefficient integers,
the base integers, and the full cyclotomic compositum.  Every ring and map in
this identity is the constructed actual one. -/
theorem actual_coefficient_base_different_transitivity
    (n : ℕ) [NeZero (p ^ n)] :
    differentIdeal (CoefficientRing K p)
        (relativeActualCyclotomicIntegers K p n) =
      differentIdeal (baseIntegers K)
          (relativeActualCyclotomicIntegers K p n) *
        (differentIdeal (CoefficientRing K p) (baseIntegers K)).map
          (algebraMap (baseIntegers K)
            (relativeActualCyclotomicIntegers K p n)) := by
  exact differentIdeal_eq_differentIdeal_mul_differentIdeal
    (CoefficientRing K p) (baseIntegers K)
      (relativeActualCyclotomicIntegers K p n)

local instance (n:ℕ) : Algebra (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) := (pureToRelativeActualIntegers K p n).toAlgebra
local instance (n:ℕ) : IsScalarTower (CoefficientRing K p) (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) := IsScalarTower.of_algebraMap_eq (fun x =>
  ((pureToRelativeActualIntegers K p n).commutes x).symm)
local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (baseIntegers K)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (baseIntegers K) (relativeActualCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (baseIntegers K) (actualCyclotomicField K p n) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (baseIntegers K)
        (relativeActualCyclotomicIntegers K p n) (actualCyclotomicField K p n)]
      simpa using congrArg (algebraMap (relativeActualCyclotomicIntegers K p n)
        (actualCyclotomicField K p n)) hr
    apply Subtype.ext
    apply (algebraMap K (Completed K)).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p n =>
      (z : Completed K)) hr'
    change algebraMap K (Completed K) (r : K) =
      algebraMap K (Completed K) (0 : K)
    simpa only [map_zero] using hcomp
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (relativeActualCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) (actualCyclotomicField K p n) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (relativeActualCyclotomicIntegers K p n) (actualCyclotomicField K p n)]
      simpa using congrArg (algebraMap (relativeActualCyclotomicIntegers K p n)
        (actualCyclotomicField K p n)) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p n =>
      (z : Completed K)) hr'
    apply (algebraMap K (Completed K)).injective
    simpa only [map_zero] using hcomp
  · exact Or.inr hx


local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p) (generalCyclotomicField K p n)).injective
    simpa only [map_zero] using hr'
  · exact Or.inr hx

theorem pureToRelativeActualIntegers_injective (n : ℕ) :
    Function.Injective (pureToRelativeActualIntegers K p n) := by
  intro x y h
  have hmap : pureToActualCoefficientIntegers K p n x =
      pureToActualCoefficientIntegers K p n y := by
    apply (actualCoefficientIntegersEquivRelative K p n).injective
    exact h
  apply Subtype.ext
  apply (pureToActualField K p n).injective
  apply Subtype.ext
  have hc := congrArg (fun z : actualCyclotomicIntegers K p n =>
    (z : actualCyclotomicField K p n)) hmap
  simpa [pureToActualCoefficientIntegers, AlgHom.coe_mapIntegralClosure] using hc


local instance (n : ℕ) : Module.IsTorsionFree (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change pureToRelativeActualIntegers K p n r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · exact Or.inl (pureToRelativeActualIntegers_injective K p n (by simpa using hr))
  · exact Or.inr hx


local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra.IsSeparable (CoefficientField K p)
      (generalCyclotomicField K p n) := by
  letI : Module.Finite (CoefficientField K p)
      (generalCyclotomicField K p n) :=
    generalCyclotomicField_finiteDimensional K p n
  letI : CharZero (CoefficientField K p) :=
    (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
  infer_instance

local instance (n : ℕ) [NeZero (p ^ n)] :
    Module.Finite (CoefficientRing K p) (pureCyclotomicIntegers K p n) := by
  letI : FiniteDimensional (CoefficientField K p)
      (generalCyclotomicField K p n) :=
    generalCyclotomicField_finiteDimensional K p n
  letI : IsNoetherian (CoefficientRing K p)
      (pureCyclotomicIntegers K p n) :=
    IsIntegralClosure.isNoetherian (CoefficientRing K p) (CoefficientField K p)
      (generalCyclotomicField K p n) (pureCyclotomicIntegers K p n)
  infer_instance

local instance (n:ℕ) [NeZero (p^n)] : Module.Finite (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  Module.Finite.of_restrictScalars_finite (CoefficientRing K p) _ _
local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra.IsSeparable (CoefficientField K p)
      (actualCyclotomicField K p n) := by
  letI : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
  letI : FiniteDimensional K (actualCyclotomicField K p n) :=
    actualCyclotomicField_finiteDimensional K p n
  letI : Module.Finite (CoefficientField K p)
      (actualCyclotomicField K p n) := Module.Finite.trans K _
  letI : CharZero (CoefficientField K p) :=
    (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
  infer_instance

local instance (n : ℕ) [NeZero (p ^ n)] :
    IsFractionRing (relativeActualCyclotomicIntegers K p n)
      (actualCyclotomicField K p n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    (baseIntegers K) K (actualCyclotomicField K p n)
      (relativeActualCyclotomicIntegers K p n)

local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra (FractionRing (CoefficientRing K p))
      (FractionRing (relativeActualCyclotomicIntegers K p n)) :=
  FractionRing.liftAlgebra (CoefficientRing K p)
    (FractionRing (relativeActualCyclotomicIntegers K p n))

local instance (n : ℕ) [NeZero (p ^ n)] :
    Algebra.IsSeparable (FractionRing (CoefficientRing K p))
      (FractionRing (relativeActualCyclotomicIntegers K p n)) := by
  let e₁ := (FractionRing.algEquiv (CoefficientRing K p)
    (CoefficientField K p)).symm
  let e₂ := (FractionRing.algEquiv (relativeActualCyclotomicIntegers K p n)
    (actualCyclotomicField K p n)).symm
  refine Algebra.IsSeparable.of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes e₁ e₂ x



/-- Actual transitivity of the different through the pure Cohen-base
cyclotomic integers and their embedding in the full compositum. -/
theorem actual_coefficient_cyclotomic_different_transitivity
    (n : ℕ) [NeZero (p ^ n)] :
    differentIdeal (CoefficientRing K p)
        (relativeActualCyclotomicIntegers K p n) =
      differentIdeal (pureCyclotomicIntegers K p n)
          (relativeActualCyclotomicIntegers K p n) *
        (differentIdeal (CoefficientRing K p)
          (pureCyclotomicIntegers K p n)).map
            (algebraMap (pureCyclotomicIntegers K p n)
              (relativeActualCyclotomicIntegers K p n)) := by
  exact differentIdeal_eq_differentIdeal_mul_differentIdeal
    (CoefficientRing K p) (pureCyclotomicIntegers K p n)
      (relativeActualCyclotomicIntegers K p n)

/-- A chosen place of the actual cyclotomic integral closure.  The choice is
harmless: every localization of a Dedekind domain at a maximal ideal is a DVR,
and the conductor estimate below is placewise. -/
def actualCyclotomicMaximalIdeal (n : ℕ) [NeZero (p ^ n)] :
    Ideal (relativeActualCyclotomicIntegers K p n) :=
  Classical.choose (Ideal.exists_maximal (relativeActualCyclotomicIntegers K p n))

instance actualCyclotomicMaximalIdeal_isMaximal (n : ℕ) [NeZero (p ^ n)] :
    (actualCyclotomicMaximalIdeal K p n).IsMaximal :=
  Classical.choose_spec (Ideal.exists_maximal
    (relativeActualCyclotomicIntegers K p n))

/-- The local integer ring at the chosen actual cyclotomic place. -/
abbrev localizedActualCyclotomicIntegers (n : ℕ) [NeZero (p ^ n)] :=
  Localization.AtPrime (actualCyclotomicMaximalIdeal K p n)

instance localizedActualCyclotomicIntegers_isDVR (n : ℕ)
    [NeZero (p ^ n)] :
    IsDiscreteValuationRing (localizedActualCyclotomicIntegers K p n) := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (relativeActualCyclotomicIntegers K p n)
    (Aₘ := localizedActualCyclotomicIntegers K p n)
    (P := actualCyclotomicMaximalIdeal K p n)
  intro hbot
  have hfield : IsField (relativeActualCyclotomicIntegers K p n) :=
    Ring.isField_iff_maximal_bot.mpr (hbot ▸
      (actualCyclotomicMaximalIdeal_isMaximal K p n))
  have hbase : IsField (baseIntegers K) := by
    apply isField_of_isIntegral_of_isField
      (R := baseIntegers K) (S := relativeActualCyclotomicIntegers K p n)
    · intro x y hxy
      have h := congrArg (fun z : relativeActualCyclotomicIntegers K p n =>
        (z : actualCyclotomicField K p n)) hxy
      apply Subtype.ext
      exact (algebraMap K (actualCyclotomicField K p n)).injective h
    · exact hfield
  exact IsDiscreteValuationRing.not_isField (baseIntegers K) hbase

/-- Localization map from the global actual integral closure to its chosen
local DVR. -/
abbrev toLocalizedActualCyclotomicIntegers (n : ℕ) [NeZero (p ^ n)] :
    relativeActualCyclotomicIntegers K p n →+*
      localizedActualCyclotomicIntegers K p n :=
  algebraMap _ _

/-- The generic two-tower conductor inequality, instantiated in the actual
localized cyclotomic integer ring.  Thus the arithmetic input can be supplied
as exponents of the localized actual different ideals, with no global PID or
finite-residue-field assumption. -/
theorem localized_actual_conductor_val_le_of_two_towers
    (n : ℕ) [NeZero (p ^ n)]
    (degree : ℕ) (d t : localizedActualCyclotomicIntegers K p n)
    (ht : t ≠ 0) (hfactor : (degree : localizedActualCyclotomicIntegers K p n) = t * d)
    (degreeExp topExp fixedExp cyclotomicTopExp cyclotomicExp correction : ℕ)
    (hnval : IsDiscreteValuationRing.addVal
      (localizedActualCyclotomicIntegers K p n) degree = degreeExp)
    (hdval : IsDiscreteValuationRing.addVal
      (localizedActualCyclotomicIntegers K p n) d = (topExp : WithTop ℕ))
    (htower : topExp + fixedExp = cyclotomicTopExp + cyclotomicExp)
    (hcyclotomic : cyclotomicExp + correction = degreeExp) :
    IsDiscreteValuationRing.addVal
      (localizedActualCyclotomicIntegers K p n) t ≤
        ((correction + fixedExp : ℕ) : WithTop ℕ) := by
  exact quotient_different_conductor_val_le_of_two_towers
    (B := localizedActualCyclotomicIntegers K p n)
    degree d t ht hfactor degreeExp topExp fixedExp cyclotomicTopExp
      cyclotomicExp correction hnval hdval htower hcyclotomic

/-- The actual coefficient/base different identity after passage to the selected
local DVR.  This is the first of the two tower identities used by the conductor
estimate, now expressed at one concrete place. -/
theorem localized_actual_coefficient_base_different_transitivity
    (n : ℕ) [NeZero (p ^ n)] :
    Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
        (differentIdeal (CoefficientRing K p)
          (relativeActualCyclotomicIntegers K p n)) =
      Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
          (differentIdeal (baseIntegers K)
            (relativeActualCyclotomicIntegers K p n)) *
        Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
          ((differentIdeal (CoefficientRing K p) (baseIntegers K)).map
            (algebraMap (baseIntegers K)
              (relativeActualCyclotomicIntegers K p n))) := by
  rw [actual_coefficient_base_different_transitivity K p n, Ideal.map_mul]

/-- The second actual different identity after passage to the selected local
DVR, through the pure cyclotomic field. -/
theorem localized_actual_coefficient_cyclotomic_different_transitivity
    (n : ℕ) [NeZero (p ^ n)] :
    Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
        (differentIdeal (CoefficientRing K p)
          (relativeActualCyclotomicIntegers K p n)) =
      Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
          (differentIdeal (pureCyclotomicIntegers K p n)
            (relativeActualCyclotomicIntegers K p n)) *
        Ideal.map (toLocalizedActualCyclotomicIntegers K p n)
          ((differentIdeal (CoefficientRing K p)
            (pureCyclotomicIntegers K p n)).map
              (algebraMap (pureCyclotomicIntegers K p n)
                (relativeActualCyclotomicIntegers K p n))) := by
  rw [actual_coefficient_cyclotomic_different_transitivity K p n,
    Ideal.map_mul]

/-- Mapping a global actual two-tower different identity into the selected
DVR preserves its product form.  This connects mathlib's global different
transitivity theorem to the localized valuation calculation above. -/
theorem map_actual_different_product
    (n : ℕ) [NeZero (p ^ n)]
    (Dwhole Dtop Dbase : Ideal (relativeActualCyclotomicIntegers K p n))
    (h : Dwhole = Dtop * Dbase) :
    Ideal.map (toLocalizedActualCyclotomicIntegers K p n) Dwhole =
      Ideal.map (toLocalizedActualCyclotomicIntegers K p n) Dtop *
        Ideal.map (toLocalizedActualCyclotomicIntegers K p n) Dbase := by
  rw [h, Ideal.map_mul]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualLocalizationBridge -/


/- BEGIN NT0133OrbitPolynomial: reused proof by the earlier NT0133/NT0110 contributors. -/

/- Adapted from Naganori Yamaguchi (assisted by OpenAI Codex),
`ValuedFieldTheory/Ramification/HilbertRamification/OrbitPolynomialIdeal.lean`,
Apache License 2.0. This proof-only specialization uses a ring action instead
of the reference's general discrete-valuation-field structures. -/

namespace LeanNTBench.PAdicHodge.Ramification

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]

/-- A polynomial vanishing on a finite set is divisible by the product of
the corresponding distinct linear factors. -/
theorem prod_X_sub_C_dvd_of_eval_eq_zero
    [IsDomain B]
    (s : Finset B) (p : Polynomial B)
    (hp : ∀ a ∈ s, p.eval a = 0) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr
        (show p.IsRoot a from hp a (Finset.mem_insert_self a s))
      have hq : ∀ z ∈ s, q.eval z = 0 := by
        intro z hz
        have hz0 := hp z (Finset.mem_insert_of_mem hz)
        rw [Polynomial.eval_mul] at hz0
        exact (mul_eq_zero.mp hz0).resolve_left (by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          intro hza
          exact ha ((sub_eq_zero.mp hza) ▸ hz))
      obtain ⟨r, hr⟩ := ih q hq
      refine ⟨r, ?_⟩
      rw [hr, Finset.prod_insert ha]
      ring

theorem fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective
    [IsDomain B]
    {ι : Type*} [Fintype ι] (r : ι → B) (hr : Function.Injective r)
    (p : Polynomial B) (hp : ∀ i, p.eval (r i) = 0) :
    (∏ i, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
  classical
  have h := prod_X_sub_C_dvd_of_eval_eq_zero (Finset.univ.image r) p (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hp i)
  rw [Finset.prod_image (fun _ _ _ _ hij => hr hij)] at h
  exact h

noncomputable def subgroupOrbitPolynomial (H : Subgroup G) [Fintype H]
    (z : B) : Polynomial B := by
  classical
  exact ∏ τ : H, (Polynomial.X - Polynomial.C ((τ : G) • z))

/-- The orbit polynomial is fixed by the subgroup action on coefficients. -/
theorem subgroupOrbitPolynomial_map (H : Subgroup G) [Fintype H]
    (z : B) (ρ : H) :
    (subgroupOrbitPolynomial H z).map
        (MulSemiringAction.toAlgHom ℤ B (ρ : G)).toRingHom =
      subgroupOrbitPolynomial H z := by
  classical
  change (∏ τ : H, (Polynomial.X - Polynomial.C ((τ : G) • z))).map
      (MulSemiringAction.toAlgHom ℤ B (ρ : G)).toRingHom = _
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ)
    (fun τ : H => Polynomial.X - Polynomial.C ((ρ : G) • ((τ : G) • z)))
    (fun τ : H => Polynomial.X - Polynomial.C ((τ : G) • z))
    (fun τ => by simp [mul_smul])

/-- Each orbit-polynomial coefficient belongs to the fixed ring of `H`. -/
theorem subgroupOrbitPolynomial_coeff_fixed (H : Subgroup G) [Fintype H]
    (z : B) (n : ℕ) (ρ : H) :
    (ρ : G) • (subgroupOrbitPolynomial H z).coeff n =
      (subgroupOrbitPolynomial H z).coeff n := by
  have h := congrArg (fun p : Polynomial B => p.coeff n)
    (subgroupOrbitPolynomial_map H z ρ)
  simpa using h

/-- A conjugate evaluation is the product of the coset displacements, up to
the predictable sign. -/
theorem subgroupOrbitPolynomial_map_eval (H : Subgroup G) [Fintype H]
    (z : B) (σ : G) :
    ((subgroupOrbitPolynomial H z).map
      (MulSemiringAction.toAlgHom ℤ B σ).toRingHom).eval z =
      (-1) ^ Nat.card H *
        ∏ τ : H, ((σ * (τ : G)) • z - z) := by
  classical
  simp only [subgroupOrbitPolynomial, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  calc
    (∏ τ : H, (z - σ • ((τ : G) • z))) =
        ∏ τ : H, -((σ * (τ : G)) • z - z) := by
      apply Finset.prod_congr rfl
      intro τ _
      rw [mul_smul]
      ring
    _ = (-1) ^ Nat.card H *
          ∏ τ : H, ((σ * (τ : G)) • z - z) := by
      simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using
        (Finset.prod_neg (s := Finset.univ)
          (fun τ : H => (σ * (τ : G)) • z - z))

/-- The valuation of the coset displacement product is the sum of the
individual displacement depths. -/
theorem addVal_cosetDisplacementProduct
    [IsDomain B] [IsDiscreteValuationRing B]
    (H : Subgroup G) [Fintype H] (z : B) (σ : G) :
    IsDiscreteValuationRing.addVal B
        (∏ τ : H, ((σ * (τ : G)) • z - z)) =
      ∑ τ : H,
        IsDiscreteValuationRing.addVal B ((σ * (τ : G)) • z - z) := by
  classical
  induction (Finset.univ : Finset H) using Finset.induction_on with
  | empty => simp
  | @insert τ s hτ ih =>
      simp only [Finset.prod_insert hτ, Finset.sum_insert hτ,
        IsDiscreteValuationRing.addVal_mul, ih]

/-- A generator of a faithful algebra action has an injective group orbit. -/
theorem monogenic_orbit_injective
    {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass G A B] [FaithfulSMul G B]
    (z : B) (hz : Algebra.adjoin A ({z} : Set B) = ⊤) :
    Function.Injective (fun σ : G => σ • z) := by
  intro σ τ hστ
  have hhom : MulSemiringAction.toAlgHom A B σ =
      MulSemiringAction.toAlgHom A B τ := by
    apply AlgHom.ext_of_adjoin_eq_top hz
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact hστ
  exact MulSemiringAction.toAlgHom_injective A B hhom

/-- The orbit product divides the displacement of every subgroup-fixed element
in a monogenic algebra. -/
theorem cosetDisplacementProduct_dvd_fixed_displacement
    {A : Type*} [CommRing A] [Algebra A B] [IsDomain B]
    [SMulCommClass G A B] (H : Subgroup G) [Fintype H]
    (σ : G) (z a : B)
    (hz : Algebra.adjoin A ({z} : Set B) = ⊤)
    (horbit : Function.Injective (fun τ : H => (τ : G) • z))
    (ha : ∀ τ : H, (τ : G) • a = a) :
    (∏ τ : H, ((σ * (τ : G)) • z - z)) ∣ σ • a - a := by
  classical
  have ha_adjoin : a ∈ Algebra.adjoin A ({z} : Set B) := by rw [hz]; simp
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha_adjoin
  obtain ⟨g, hg⟩ := ha_adjoin
  have hg' : Polynomial.aeval z g = a := by simpa using hg
  let p : Polynomial B := g.map (algebraMap A B) - Polynomial.C a
  have hp : ∀ τ : H, p.eval ((τ : G) • z) = 0 := by
    intro τ
    have hmap := Polynomial.aeval_algHom_apply
      (MulSemiringAction.toAlgHom A B (τ : G)) z g
    simp only [p, Polynomial.eval_sub, Polynomial.eval_map_algebraMap,
      Polynomial.eval_C]
    change Polynomial.aeval ((MulSemiringAction.toAlgHom A B (τ : G)) z) g - a = 0
    rw [hmap, hg']
    change (τ : G) • a - a = 0
    rw [ha τ, sub_self]
  have horbit_dvd : subgroupOrbitPolynomial H z ∣ p :=
    fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective
      (fun τ : H => (τ : G) • z) horbit p hp
  let es := (MulSemiringAction.toAlgHom A B σ).toRingHom
  have hmap_dvd := Polynomial.map_dvd es horbit_dvd
  have heval_dvd := map_dvd (Polynomial.evalRingHom z) hmap_dvd
  have hproduct_dvd_eval :
      (∏ τ : H, ((σ * (τ : G)) • z - z)) ∣ (p.map es).eval z := by
    apply dvd_trans
      (b := (-1) ^ Nat.card H * ∏ τ : H, ((σ * (τ : G)) • z - z))
    · exact dvd_mul_left _ _
    · rw [← subgroupOrbitPolynomial_map_eval H z σ]
      exact heval_dvd
  have hcoeffmap :
      (g.map (algebraMap A B)).map es = g.map (algebraMap A B) := by
    ext n
    simp [es]
  have heval_p : (p.map es).eval z = -(σ • a - a) := by
    simp only [p, Polynomial.map_sub, hcoeffmap, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_map_algebraMap, Polynomial.eval_C]
    rw [hg']
    change a - es a = -(es a - a)
    ring
  rw [heval_p] at hproduct_dvd_eval
  exact dvd_neg.mp hproduct_dvd_eval

private theorem NT0133OrbitPolynomial_polynomial_eval_mem_ideal_of_coeff_mem
    (I : Ideal B) (p : Polynomial B) (z : B)
    (hp : ∀ n, p.coeff n ∈ I) : p.eval z ∈ I := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact sum_mem fun n _ => I.mul_mem_right (z ^ n) (hp n)

/-- The coset product is generated by displacements of elements fixed by the
subgroup, using coefficients of the orbit polynomial. -/
theorem cosetDisplacementProduct_mem_fixedDisplacementIdeal
    (H : Subgroup G) [Fintype H] (σ : G) (z : B) :
    (∏ τ : H, ((σ * (τ : G)) • z - z)) ∈
      Ideal.span {d : B | ∃ a : B,
        (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a} := by
  classical
  let f := subgroupOrbitPolynomial H z
  let es := (MulSemiringAction.toAlgHom ℤ B σ).toRingHom
  let q : Polynomial B := f.map es - f
  let I : Ideal B := Ideal.span {d : B | ∃ a : B,
    (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a}
  have hcoeff : ∀ n, q.coeff n ∈ I := by
    intro n
    apply Ideal.subset_span
    refine ⟨f.coeff n, ?_, ?_⟩
    · exact subgroupOrbitPolynomial_coeff_fixed H z n
    · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_map]
      rfl
  have hqeval : q.eval z ∈ I :=
    NT0133OrbitPolynomial_polynomial_eval_mem_ideal_of_coeff_mem I q z hcoeff
  have hqeval_eq : q.eval z = (-1) ^ Nat.card H *
      ∏ τ : H, ((σ * (τ : G)) • z - z) := by
    simp only [q, Polynomial.eval_sub]
    rw [subgroupOrbitPolynomial_map_eval H z σ]
    have hf : f.eval z = 0 := by
      simp only [f, subgroupOrbitPolynomial, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp)
    rw [hf, sub_zero]
  rw [hqeval_eq] at hqeval
  exact (I.unit_mul_mem_iff_mem (by simp :
    IsUnit ((-1 : B) ^ Nat.card H))).mp hqeval

/-- The ideal generated by fixed-element displacements is principal when the
top ring has a generator over the base. -/
theorem span_cosetDisplacementProduct_eq_fixedDisplacementIdeal
    {A : Type*} [CommRing A] [Algebra A B] [IsDomain B]
    [SMulCommClass G A B] (H : Subgroup G) [Fintype H]
    (σ : G) (z : B)
    (hz : Algebra.adjoin A ({z} : Set B) = ⊤)
    (horbit : Function.Injective (fun τ : H => (τ : G) • z)) :
    Ideal.span (Set.singleton (∏ τ : H, ((σ * (τ : G)) • z - z))) =
      Ideal.span {d : B | ∃ a : B,
        (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro d rfl
    exact cosetDisplacementProduct_mem_fixedDisplacementIdeal H σ z
  · rw [Ideal.span_le]
    rintro d ⟨a, ha, rfl⟩
    exact Ideal.mem_span_singleton.mpr
      (cosetDisplacementProduct_dvd_fixed_displacement H σ z a hz horbit ha)

/-- Division-free quotient-depth formula in the top discrete valuation ring:
the valuation of a generator of the fixed-element displacement ideal is the
sum of the depths of all lifts in the coset. -/
theorem addVal_fixedDisplacementGenerator_eq_coset_sum
    [IsDomain B] [IsDiscreteValuationRing B]
    {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (H : Subgroup G) [Fintype H] (σ : G) (z : B)
    (hz : Algebra.adjoin A ({z} : Set B) = ⊤)
    (horbit : Function.Injective (fun τ : H => (τ : G) • z)) :
    IsDiscreteValuationRing.addVal B
        (Submodule.IsPrincipal.generator
          (Ideal.span {d : B | ∃ a : B,
            (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a})) =
      ∑ τ : H, IsDiscreteValuationRing.addVal B
        ((σ * (τ : G)) • z - z) := by
  classical
  let I : Ideal B := Ideal.span {d : B | ∃ a : B,
    (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a}
  letI : I.IsPrincipal := IsPrincipalIdealRing.principal I
  let g := Submodule.IsPrincipal.generator I
  let c := ∏ τ : H, ((σ * (τ : G)) • z - z)
  have hspan : Ideal.span ({g} : Set B) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  have hideal : Ideal.span ({c} : Set B) = Ideal.span ({g} : Set B) := by
    change Ideal.span (Set.singleton (∏ τ : H,
      ((σ * (τ : G)) • z - z))) = Ideal.span ({g} : Set B)
    rw [span_cosetDisplacementProduct_eq_fixedDisplacementIdeal H σ z hz horbit]
    exact hspan.symm
  have hadd : IsDiscreteValuationRing.addVal B g =
      IsDiscreteValuationRing.addVal B c := by
    apply le_antisymm
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal ▸ Ideal.mem_span_singleton_self c
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal.symm ▸ Ideal.mem_span_singleton_self g
  change IsDiscreteValuationRing.addVal B g = _
  rw [hadd]
  exact addVal_cosetDisplacementProduct H z σ

theorem addVal_fixedDisplacementGenerator_eq_coset_sum_of_faithful
    [IsDomain B] [IsDiscreteValuationRing B] [FaithfulSMul G B]
    {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (H : Subgroup G) [Fintype H] (σ : G) (z : B)
    (hz : Algebra.adjoin A ({z} : Set B) = ⊤) :
    IsDiscreteValuationRing.addVal B
        (Submodule.IsPrincipal.generator
          (Ideal.span {d : B | ∃ a : B,
            (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a})) =
      ∑ τ : H, IsDiscreteValuationRing.addVal B
        ((σ * (τ : G)) • z - z) := by
  apply addVal_fixedDisplacementGenerator_eq_coset_sum H σ z hz
  intro τ υ h
  apply Subtype.ext
  exact monogenic_orbit_injective z hz h

end LeanNTBench.PAdicHodge.Ramification

/- END NT0133OrbitPolynomial -/


/- BEGIN NT0133ValuationScaling: reused proof by the earlier NT0133/NT0110 contributors. -/

/- Adapted from Naganori Yamaguchi (assisted by OpenAI Codex),
`ValuedFieldTheory/Ramification/HilbertRamification/FixedFieldRamificationIndex.lean`,
Apache License 2.0. This is the abstract DVR inclusion calculation needed by
the NT-0133 quotient-depth formula. -/

namespace LeanNTBench.PAdicHodge.Ramification

/-- A DVR map that sends the maximal ideal to the `e`th power of the target
maximal ideal multiplies finite additive valuations by `e`. -/
theorem addVal_map_eq_ramificationIndex_nsmul
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (j : A →+* B) (e : ℕ) (he : e ≠ 0)
    (hmax : Ideal.map j (IsLocalRing.maximalIdeal A) =
      (IsLocalRing.maximalIdeal B) ^ e) (a : A) :
    IsDiscreteValuationRing.addVal B (j a) =
      e • IsDiscreteValuationRing.addVal A a := by
  classical
  by_cases ha : a = 0
  · subst a
    have hecoe : (e : WithTop ℕ) ≠ 0 := by exact_mod_cast he
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero, nsmul_eq_mul]
    exact (ENat.mul_top hecoe).symm
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨varpi, hvarpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, ha_decomp⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hpi
  have hspan : Ideal.span ({j pi} : Set B) =
      Ideal.span ({varpi ^ e} : Set B) := by
    calc
      Ideal.span ({j pi} : Set B) =
          Ideal.map j (Ideal.span ({pi} : Set A)) := by
            rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map j (IsLocalRing.maximalIdeal A) := by rw [hpi.maximalIdeal_eq]
      _ = (IsLocalRing.maximalIdeal B) ^ e := hmax
      _ = Ideal.span ({varpi ^ e} : Set B) := by
        rw [hvarpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmap_uniformizer : IsDiscreteValuationRing.addVal B (j pi) =
      (e : WithTop ℕ) := by
    have hval : IsDiscreteValuationRing.addVal B (j pi) =
        IsDiscreteValuationRing.addVal B (varpi ^ e) := by
      apply le_antisymm
      · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
        apply Ideal.mem_span_singleton.mp
        exact hspan.symm ▸ Ideal.mem_span_singleton_self _
      · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
        apply Ideal.mem_span_singleton.mp
        exact hspan ▸ Ideal.mem_span_singleton_self _
    rw [hval]
    exact hvarpi.addVal_pow e
  rw [ha_decomp, map_mul, map_pow,
    IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, hmap_uniformizer,
    IsDiscreteValuationRing.addVal_def
      ((u : A) * pi ^ n) u hpi n rfl]
  have hmap_unit : IsDiscreteValuationRing.addVal B (j (u : A)) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
      ((u.isUnit : IsUnit (u : A)).map j)
  rw [hmap_unit, zero_add]
  simpa only [nsmul_eq_mul, WithTop.coe_mul] using congrArg
    (fun k : ℕ => (k : WithTop ℕ)) (Nat.mul_comm n e)

/-- Principal-ideal form of transitivity of the different's exponent in a
DVR tower. `htrans` is supplied by mathlib's different-ideal tower theorem. -/
theorem addVal_tower_different_generator
    {M B : Type*} [CommRing M] [IsDomain M]
    [IsDiscreteValuationRing M] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B]
    (j : M →+* B) (e : ℕ) (he : e ≠ 0)
    (hmax : Ideal.map j (IsLocalRing.maximalIdeal M) =
      (IsLocalRing.maximalIdeal B) ^ e)
    (Dmiddle : Ideal M) (Dtop Dwhole : Ideal B)
    (a : M) (b c : B)
    (ha : Dmiddle = Ideal.span {a})
    (hb : Dtop = Ideal.span {b})
    (hc : Dwhole = Ideal.span {c})
    (htrans : Dwhole = Dtop * Ideal.map j Dmiddle) :
    IsDiscreteValuationRing.addVal B c =
      IsDiscreteValuationRing.addVal B b +
        e • IsDiscreteValuationRing.addVal M a := by
  have hideal : Ideal.span ({c} : Set B) =
      Ideal.span ({b * j a} : Set B) := by
    rw [← hc, htrans, hb, ha, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton]
  have hval : IsDiscreteValuationRing.addVal B c =
      IsDiscreteValuationRing.addVal B (b * j a) := by
    apply le_antisymm
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal.symm ▸ Ideal.mem_span_singleton_self _
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal ▸ Ideal.mem_span_singleton_self _
  rw [hval, IsDiscreteValuationRing.addVal_mul,
    addVal_map_eq_ramificationIndex_nsmul j e he hmax a]

/-- Comparing transitivity of the same different through two intermediate
DVRs gives the exponent identity used in the cyclotomic compositum estimate. -/
theorem addVal_two_tower_different_generators
    {M N B : Type*}
    [CommRing M] [IsDomain M] [IsDiscreteValuationRing M]
    [CommRing N] [IsDomain N] [IsDiscreteValuationRing N]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (jM : M →+* B) (jN : N →+* B)
    (eM eN : ℕ) (heM : eM ≠ 0) (heN : eN ≠ 0)
    (hmaxM : Ideal.map jM (IsLocalRing.maximalIdeal M) =
      (IsLocalRing.maximalIdeal B) ^ eM)
    (hmaxN : Ideal.map jN (IsLocalRing.maximalIdeal N) =
      (IsLocalRing.maximalIdeal B) ^ eN)
    (Dfixed : Ideal M) (Dcyclotomic : Ideal N)
    (DtopFixed DtopCyclotomic Dwhole : Ideal B)
    (a : M) (a' : N) (b b' c : B)
    (ha : Dfixed = Ideal.span {a})
    (ha' : Dcyclotomic = Ideal.span {a'})
    (hb : DtopFixed = Ideal.span {b})
    (hb' : DtopCyclotomic = Ideal.span {b'})
    (hc : Dwhole = Ideal.span {c})
    (htransM : Dwhole = DtopFixed * Ideal.map jM Dfixed)
    (htransN : Dwhole = DtopCyclotomic * Ideal.map jN Dcyclotomic) :
    IsDiscreteValuationRing.addVal B b +
        eM • IsDiscreteValuationRing.addVal M a =
      IsDiscreteValuationRing.addVal B b' +
        eN • IsDiscreteValuationRing.addVal N a' := by
  rw [← addVal_tower_different_generator jM eM heM hmaxM
      Dfixed DtopFixed Dwhole a b c ha hb hc htransM,
    ← addVal_tower_different_generator jN eN heN hmaxN
      Dcyclotomic DtopCyclotomic Dwhole a' b' c ha' hb' hc htransN]

end LeanNTBench.PAdicHodge.Ramification

/- END NT0133ValuationScaling -/


/- BEGIN NT0133FixedRingDisplacement: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.Ramification

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]

/-- The literal ring of elements fixed by a subgroup of automorphisms. -/
def subgroupFixedSubring (H : Subgroup G) : Subring B where
  carrier := {a | ∀ τ : H, (τ : G) • a = a}
  zero_mem' := by intro τ; simp
  one_mem' := by intro τ; simp
  add_mem' := by intros a b ha hb τ; simp [smul_add, ha τ, hb τ]
  mul_mem' := by intros a b ha hb τ; simp [smul_mul', ha τ, hb τ]
  neg_mem' := by intros a ha τ; simp [smul_neg, ha τ]

@[simp] theorem mem_subgroupFixedSubring (H : Subgroup G) (a : B) :
    a ∈ subgroupFixedSubring H ↔ ∀ τ : H, (τ : G) • a = a := Iff.rfl

/-- Divisibility of fixed elements in a valuation ring has a fixed quotient. -/
theorem subgroupFixedSubring_valuationRing
    [IsDomain B] [ValuationRing B] (H : Subgroup G) :
    ValuationRing (subgroupFixedSubring (B := B) H) := by
  let M := subgroupFixedSubring (B := B) H
  letI : PreValuationRing M := ⟨fun a b => by
    by_cases ha : a = 0
    · exact ⟨0, Or.inr (by simp [ha])⟩
    by_cases hb : b = 0
    · exact ⟨0, Or.inl (by simp [hb])⟩
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (a : B) (b : B)
    · have hfixed : ∀ τ : H, (τ : G) • c = c := by
        intro τ
        have hsmul := congrArg (fun x : B => (τ : G) • x) hc
        change (τ : G) • ((a : B) * c) = (τ : G) • (b : B) at hsmul
        rw [smul_mul', a.property τ, b.property τ] at hsmul
        have hane : (a : B) ≠ 0 := fun h => ha (Subtype.ext h)
        exact (mul_left_cancel₀ hane)
          (show (a : B) * ((τ : G) • c) = (a : B) * c from
            hsmul.trans hc.symm)
      exact ⟨⟨c, hfixed⟩, Or.inl (by apply Subtype.ext; exact hc)⟩
    · have hfixed : ∀ τ : H, (τ : G) • c = c := by
        intro τ
        have hsmul := congrArg (fun x : B => (τ : G) • x) hc
        change (τ : G) • ((b : B) * c) = (τ : G) • (a : B) at hsmul
        rw [smul_mul', b.property τ, a.property τ] at hsmul
        have hbne : (b : B) ≠ 0 := fun h => hb (Subtype.ext h)
        exact (mul_left_cancel₀ hbne)
          (show (b : B) * ((τ : G) • c) = (b : B) * c from
            hsmul.trans hc.symm)
      exact ⟨⟨c, hfixed⟩, Or.inr (by apply Subtype.ext; exact hc)⟩⟩
  exact ValuationRing.mk

/-- Every ideal in the fixed subring of a DVR is principal. The minimum
top-ring valuation of a nonzero ideal element gives a generator. -/
theorem subgroupFixedSubring_isPrincipalIdealRing
    [IsDomain B] [IsDiscreteValuationRing B] (H : Subgroup G) :
    IsPrincipalIdealRing (subgroupFixedSubring (B := B) H) := by
  classical
  let M := subgroupFixedSubring (B := B) H
  letI : ValuationRing M := subgroupFixedSubring_valuationRing H
  apply IsPrincipalIdealRing.mk
  intro J
  by_cases hJ : J = ⊥
  · subst J
    exact ⟨0, by simp⟩
  have hnonzero : ∃ a : M, a ∈ J ∧ a ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    apply le_antisymm _ bot_le
    intro a ha
    simp [h a ha]
  have hfinite (a : M) (ha : a ≠ 0) :
      ∃ n : ℕ, IsDiscreteValuationRing.addVal B (a : B) = n := by
    have hane : (a : B) ≠ 0 := fun h => ha (Subtype.ext h)
    have hv : IsDiscreteValuationRing.addVal B (a : B) ≠ ⊤ := by
      intro htop
      exact hane (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hv
    exact ⟨n, hn.symm⟩
  have hExists : ∃ n : ℕ, ∃ a : M, a ∈ J ∧ a ≠ 0 ∧
      IsDiscreteValuationRing.addVal B (a : B) = n := by
    obtain ⟨a, ha, hane⟩ := hnonzero
    obtain ⟨n, hn⟩ := hfinite a hane
    exact ⟨n, a, ha, hane, hn⟩
  let n := Nat.find hExists
  obtain ⟨a, ha, hane, haval⟩ := Nat.find_spec hExists
  refine ⟨a, le_antisymm ?_ ?_⟩
  · intro b hb
    apply Ideal.mem_span_singleton.mpr
    by_cases hb0 : b = 0
    · simp [hb0]
    obtain ⟨m, hm⟩ := hfinite b hb0
    have hnm : n ≤ m := Nat.find_min' hExists ⟨b, hb, hb0, hm⟩
    have hdivB : (a : B) ∣ (b : B) := by
      apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      rw [haval, hm]
      exact WithTop.coe_le_coe.mpr hnm
    obtain ⟨c, hc⟩ := hdivB
    have hfixed : ∀ τ : H, (τ : G) • c = c := by
      intro τ
      have hsmul := congrArg (fun x : B => (τ : G) • x) hc
      change (τ : G) • (b : B) = (τ : G) • ((a : B) * c) at hsmul
      rw [smul_mul', a.property τ, b.property τ] at hsmul
      have haneB : (a : B) ≠ 0 := fun h => hane (Subtype.ext h)
      exact mul_left_cancel₀ haneB (hsmul.symm.trans hc)
    exact ⟨⟨c, hfixed⟩, by apply Subtype.ext; exact hc⟩
  · exact Ideal.span_le.mpr (by simpa using ha)

/-- The subgroup norm of an element, viewed in the fixed subring. -/
noncomputable def subgroupNorm (H : Subgroup G) [Fintype H] (x : B) :
    subgroupFixedSubring (B := B) H := by
  classical
  refine ⟨∏ τ : H, (τ : G) • x, ?_⟩
  intro ρ
  change (MulSemiringAction.toRingEquiv G B (ρ : G))
    (∏ τ : H, (τ : G) • x) = _
  rw [map_prod (MulSemiringAction.toRingEquiv G B (ρ : G))]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ)
    (fun τ : H => (ρ : G) • ((τ : G) • x))
    (fun τ : H => (τ : G) • x)
    (fun τ => by simp [mul_smul])

/-- The fixed subring of a DVR under a finite group action is again a DVR. -/
theorem subgroupFixedSubring_isDiscreteValuationRing
    [IsDomain B] [IsDiscreteValuationRing B]
    (H : Subgroup G) [Fintype H] :
    IsDiscreteValuationRing (subgroupFixedSubring (B := B) H) := by
  classical
  let M := subgroupFixedSubring (B := B) H
  letI : ValuationRing M := subgroupFixedSubring_valuationRing H
  letI : IsPrincipalIdealRing M := subgroupFixedSubring_isPrincipalIdealRing H
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  let a : M := subgroupNorm H pi
  have haneB : (a : B) ≠ 0 := by
    apply (Finset.prod_ne_zero_iff).mpr
    intro τ _
    have := (MulSemiringAction.toRingEquiv G B (τ : G)).injective.ne hpi.ne_zero
    simpa using this
  have hane : a ≠ 0 := fun h => haneB (congrArg Subtype.val h)
  have hnonunitB : ¬ IsUnit (a : B) := by
    intro ha
    have hpidvd : pi ∣ (a : B) := by
      change pi ∣ ∏ τ : H, (τ : G) • pi
      have hmem : (1 : H) ∈ (Finset.univ : Finset H) := Finset.mem_univ _
      exact dvd_trans (by simp) (Finset.dvd_prod_of_mem (fun τ : H => (τ : G) • pi) hmem)
    exact hpi.not_isUnit (isUnit_iff_dvd_one.mpr
      (hpidvd.trans (isUnit_iff_dvd_one.mp ha)))
  have hnonunit : ¬ IsUnit a := fun ha => hnonunitB (ha.map M.subtype)
  apply IsDiscreteValuationRing.mk
  intro hbot
  have hamem : a ∈ IsLocalRing.maximalIdeal M :=
    (IsLocalRing.mem_maximalIdeal a).mpr hnonunit
  rw [hbot] at hamem
  exact hane (by simpa using hamem)

/-- A normal subgroup's fixed ring is stable under the whole group. -/
def subgroupFixedSubringAut (H : Subgroup G) [H.Normal] (σ : G) :
    subgroupFixedSubring (B := B) H ≃+* subgroupFixedSubring (B := B) H where
  toFun a := ⟨σ • (a : B), by
    intro τ
    have hconj : σ⁻¹ * (τ : G) * σ ∈ H :=
      (inferInstance : H.Normal).conj_mem' (τ : G) τ.property σ
    have hfix := a.property ⟨σ⁻¹ * (τ : G) * σ, hconj⟩
    change (σ⁻¹ * (τ : G) * σ) • (a : B) = (a : B) at hfix
    calc
      (τ : G) • (σ • (a : B)) = ((τ : G) * σ) • (a : B) := (mul_smul _ _ _).symm
      _ = (σ * (σ⁻¹ * (τ : G) * σ)) • (a : B) := by congr 1; group
      _ = σ • (a : B) := by rw [mul_smul, hfix]⟩
  invFun a := ⟨σ⁻¹ • (a : B), by
    intro τ
    have hconj : σ * (τ : G) * σ⁻¹ ∈ H :=
      by simpa only [inv_inv] using
        (inferInstance : H.Normal).conj_mem' (τ : G) τ.property σ⁻¹
    have hfix := a.property ⟨σ * (τ : G) * σ⁻¹, by simpa only [inv_inv] using hconj⟩
    change (σ * (τ : G) * σ⁻¹) • (a : B) = (a : B) at hfix
    calc
      (τ : G) • (σ⁻¹ • (a : B)) = ((τ : G) * σ⁻¹) • (a : B) := (mul_smul _ _ _).symm
      _ = (σ⁻¹ * (σ * (τ : G) * σ⁻¹)) • (a : B) := by congr 1; group
      _ = σ⁻¹ • (a : B) := by rw [mul_smul, hfix]⟩
  left_inv a := by apply Subtype.ext; simp [smul_smul]
  right_inv a := by apply Subtype.ext; simp [smul_smul]
  map_mul' a b := by apply Subtype.ext; simp [smul_mul']
  map_add' a b := by apply Subtype.ext; simp [smul_add]

/-- Displacements inside the fixed ring, for the quotient automorphism. -/
def fixedRingDisplacementIdeal (H : Subgroup G) [H.Normal] (σ : G) :
    Ideal (subgroupFixedSubring (B := B) H) :=
  Ideal.span {d | ∃ a : subgroupFixedSubring (B := B) H,
    d = subgroupFixedSubringAut H σ a - a}

/-- Mapping the actual fixed-ring ideal into the top ring gives exactly the
ideal generated there by displacements of subgroup-fixed elements. -/
theorem map_fixedRingDisplacementIdeal (H : Subgroup G) [H.Normal] (σ : G) :
    Ideal.map (subgroupFixedSubring (B := B) H).subtype
      (fixedRingDisplacementIdeal H σ) =
      Ideal.span {d : B | ∃ a : B,
        (∀ τ : H, (τ : G) • a = a) ∧ d = σ • a - a} := by
  unfold fixedRingDisplacementIdeal
  rw [Ideal.map_span]
  congr 1
  ext d
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    let a' : subgroupFixedSubring (B := B) H := ⟨a, ha⟩
    exact ⟨subgroupFixedSubringAut H σ a' - a', ⟨a', rfl⟩, rfl⟩

/-- The quotient-depth formula for the actual subgroup-fixed integer ring.
Only the DVR and ramification-index facts about that fixed ring remain as
explicit hypotheses; the displacement-ideal identification is proved above. -/
theorem ramificationIndex_nsmul_fixedRingDepth_eq_coset_sum
    [IsDomain B] [IsDiscreteValuationRing B] [FaithfulSMul G B]
    {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (H : Subgroup G) [H.Normal] [Fintype H]
    [IsDiscreteValuationRing (subgroupFixedSubring (B := B) H)]
    (σ : G) (z : B) (hz : Algebra.adjoin A ({z} : Set B) = ⊤)
    (e : ℕ) (he : e ≠ 0)
    (hmax : Ideal.map (subgroupFixedSubring (B := B) H).subtype
      (IsLocalRing.maximalIdeal (subgroupFixedSubring (B := B) H)) =
      (IsLocalRing.maximalIdeal B) ^ e) :
    e • IsDiscreteValuationRing.addVal (subgroupFixedSubring (B := B) H)
        (Submodule.IsPrincipal.generator (fixedRingDisplacementIdeal H σ)) =
      ∑ τ : H, IsDiscreteValuationRing.addVal B
        ((σ * (τ : G)) • z - z) := by
  classical
  let M := subgroupFixedSubring (B := B) H
  let J := fixedRingDisplacementIdeal (B := B) H σ
  let j : M →+* B := M.subtype
  letI : J.IsPrincipal := IsPrincipalIdealRing.principal J
  let d := Submodule.IsPrincipal.generator J
  have hspan : Ideal.span ({d} : Set M) = J :=
    Submodule.IsPrincipal.span_singleton_generator J
  have hmap : Ideal.span ({j d} : Set B) =
      Ideal.span {x : B | ∃ a : B,
        (∀ τ : H, (τ : G) • a = a) ∧ x = σ • a - a} := by
    calc
      Ideal.span ({j d} : Set B) = Ideal.map j J := by
        rw [← hspan, Ideal.map_span, Set.image_singleton]
      _ = _ := map_fixedRingDisplacementIdeal H σ
  have hideal : Ideal.span ({j d} : Set B) =
      Ideal.span (Set.singleton (∏ τ : H,
        ((σ * (τ : G)) • z - z))) := by
    rw [hmap]
    exact (span_cosetDisplacementProduct_eq_fixedDisplacementIdeal H σ z hz
      (by
        intro τ υ h
        apply Subtype.ext
        exact monogenic_orbit_injective z hz h)).symm
  have hval : IsDiscreteValuationRing.addVal B (j d) =
      IsDiscreteValuationRing.addVal B
        (∏ τ : H, ((σ * (τ : G)) • z - z)) := by
    apply le_antisymm
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal.symm ▸ Ideal.mem_span_singleton_self _
    · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      apply Ideal.mem_span_singleton.mp
      exact hideal ▸ Ideal.mem_span_singleton_self _
  rw [← addVal_map_eq_ramificationIndex_nsmul j e he hmax d, hval]
  exact addVal_cosetDisplacementProduct H z σ

end LeanNTBench.PAdicHodge.Ramification

/- END NT0133FixedRingDisplacement -/


/- BEGIN NT0133FixedRingDVR: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.Ramification
noncomputable section

/-- A local injective map of DVRs has a positive integer ramification index,
realized by the image of a uniformizer. -/
theorem exists_maximalIdeal_map_eq_pow
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (j : A →+* B) (hinj : Function.Injective j)
    (hloc : ∀ a : A, ¬ IsUnit a → ¬ IsUnit (j a)) :
    ∃ e : ℕ, e ≠ 0 ∧
      Ideal.map j (IsLocalRing.maximalIdeal A) =
        (IsLocalRing.maximalIdeal B) ^ e := by
  classical
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨varpi, hvarpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hpi0 : j pi ≠ 0 := by
    simpa only [map_zero] using hinj.ne hpi.ne_zero
  have hpinu : ¬ IsUnit (j pi) := hloc pi hpi.not_isUnit
  obtain ⟨e, u, heq⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpi0 hvarpi
  have he : e ≠ 0 := by
    intro hz
    subst e
    simp only [pow_zero, mul_one] at heq
    exact hpinu (heq ▸ u.isUnit)
  refine ⟨e, he, ?_⟩
  calc
    Ideal.map j (IsLocalRing.maximalIdeal A) =
        Ideal.span ({j pi} : Set B) := by
          rw [hpi.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    _ = Ideal.span ({varpi ^ e} : Set B) := by
          rw [heq]
          exact Ideal.span_singleton_mul_left_unit u.isUnit (varpi ^ e)
    _ = (IsLocalRing.maximalIdeal B) ^ e := by
          rw [hvarpi.maximalIdeal_eq, Ideal.span_singleton_pow]

noncomputable instance subgroupFixedSubring.instIsDiscreteValuationRing
    {G B : Type*} [Group G] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [MulSemiringAction G B]
    (H : Subgroup G) [Fintype H] :
    IsDiscreteValuationRing (subgroupFixedSubring (B := B) H) :=
  subgroupFixedSubring_isDiscreteValuationRing H

/-- The maximal ideal of a finite fixed DVR maps to a positive power of the
maximal ideal upstairs. -/
theorem subgroupFixedSubring_exists_ramificationIndex
    {G B : Type*} [Group G] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [MulSemiringAction G B]
    (H : Subgroup G) [Fintype H] :
    ∃ e : ℕ, e ≠ 0 ∧
      Ideal.map (subgroupFixedSubring (B := B) H).subtype
        (IsLocalRing.maximalIdeal (subgroupFixedSubring (B := B) H)) =
          (IsLocalRing.maximalIdeal B) ^ e := by
  classical
  let M := subgroupFixedSubring (B := B) H
  apply exists_maximalIdeal_map_eq_pow M.subtype Subtype.coe_injective
  intro a ha hu
  obtain ⟨b, hb⟩ := isUnit_iff_dvd_one.mp hu
  change 1 = (a : B) * b at hb
  have hfixed : ∀ τ : H, (τ : G) • b = b := by
    intro τ
    have hsmul := congrArg (fun x : B => (τ : G) • x) hb
    change (τ : G) • (1 : B) = (τ : G) • ((a : B) * b) at hsmul
    rw [smul_mul', a.property τ, smul_one] at hsmul
    have ha0 : (a : B) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hb
      exact one_ne_zero hb
    exact mul_left_cancel₀ ha0 (hsmul.symm.trans hb)
  apply ha
  apply isUnit_iff_dvd_one.mpr
  exact ⟨⟨b, hfixed⟩, Subtype.ext hb⟩

end
end LeanNTBench.PAdicHodge.Ramification


/- END NT0133FixedRingDVR -/


/- BEGIN NT0133CompatiblePlaceExponent: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Algebra (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  (pureToRelativeActualIntegers K p n).toAlgebra

local instance (n : ℕ) : IsScalarTower (CoefficientRing K p)
    (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  IsScalarTower.of_algebraMap_eq (fun x =>
    ((pureToRelativeActualIntegers K p n).commutes x).symm)

private theorem NT0133CompatiblePlaceExponent_pureToRelative_injective (n : ℕ) :
    Function.Injective (pureToRelativeActualIntegers K p n) :=
  pureToRelativeActualIntegers_injective K p n

local instance (n : ℕ) : Module.IsTorsionFree
    (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change pureToRelativeActualIntegers K p n r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · exact Or.inl (NT0133CompatiblePlaceExponent_pureToRelative_injective K p n (by simpa using hr))
  · exact Or.inr hx

local instance (n : ℕ) : Algebra.IsIntegral
    (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  Algebra.IsIntegral.tower_top (CoefficientRing K p)


local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    have hr'' : algebraMap (CoefficientRing K p)
        (generalCyclotomicField K p n) r = 0 := by
      simpa only [map_zero, IsScalarTower.algebraMap_apply
        (CoefficientRing K p) (pureCyclotomicIntegers K p n)
          (generalCyclotomicField K p n)] using hr'
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p)
        (generalCyclotomicField K p n)] using hr''
  · exact Or.inr hx

private theorem NT0133CompatiblePlaceExponent_coefficient_maximalIdeal_ne_bot :
    IsLocalRing.maximalIdeal (CoefficientRing K p) ≠ ⊥ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (CoefficientRing K p)
  rw [hπ.maximalIdeal_eq]
  exact fun h => hπ.ne_zero (Ideal.span_singleton_eq_bot.mp h)

private theorem NT0133CompatiblePlaceExponent_exists_pure_maximal_over_coefficient (n : ℕ) [NeZero (p ^ n)] :
    ∃ Q : Ideal (pureCyclotomicIntegers K p n),
      Q.IsMaximal ∧ Q.LiesOver (IsLocalRing.maximalIdeal (CoefficientRing K p)) := by
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := pureCyclotomicIntegers K p n)
    (IsLocalRing.maximalIdeal (CoefficientRing K p))

/-- The p-adic place on the pure cyclotomic integral closure. -/
def pureCyclotomicMaximalIdeal (n : ℕ) [NeZero (p ^ n)] :
    Ideal (pureCyclotomicIntegers K p n) :=
  Classical.choose (NT0133CompatiblePlaceExponent_exists_pure_maximal_over_coefficient K p n)

instance pureCyclotomicMaximalIdeal_isMaximal (n : ℕ) [NeZero (p ^ n)] :
    (pureCyclotomicMaximalIdeal K p n).IsMaximal :=
  (Classical.choose_spec (NT0133CompatiblePlaceExponent_exists_pure_maximal_over_coefficient K p n)).1

instance pureCyclotomicMaximalIdeal_liesOver (n : ℕ) [NeZero (p ^ n)] :
    (pureCyclotomicMaximalIdeal K p n).LiesOver
      (IsLocalRing.maximalIdeal (CoefficientRing K p)) :=
  (Classical.choose_spec (NT0133CompatiblePlaceExponent_exists_pure_maximal_over_coefficient K p n)).2

private theorem NT0133CompatiblePlaceExponent_exists_relative_maximal_over_pure (n : ℕ) [NeZero (p ^ n)] :
    ∃ Q : Ideal (relativeActualCyclotomicIntegers K p n),
      Q.IsMaximal ∧ Q.LiesOver (pureCyclotomicMaximalIdeal K p n) := by
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := relativeActualCyclotomicIntegers K p n)
    (pureCyclotomicMaximalIdeal K p n)

/-- A place of the actual compositum compatible with the chosen pure
cyclotomic place. -/
def compatibleActualCyclotomicMaximalIdeal (n : ℕ) [NeZero (p ^ n)] :
    Ideal (relativeActualCyclotomicIntegers K p n) :=
  Classical.choose (NT0133CompatiblePlaceExponent_exists_relative_maximal_over_pure K p n)

instance compatibleActualCyclotomicMaximalIdeal_isMaximal
    (n : ℕ) [NeZero (p ^ n)] :
    (compatibleActualCyclotomicMaximalIdeal K p n).IsMaximal :=
  (Classical.choose_spec (NT0133CompatiblePlaceExponent_exists_relative_maximal_over_pure K p n)).1

instance compatibleActualCyclotomicMaximalIdeal_liesOver
    (n : ℕ) [NeZero (p ^ n)] :
    (compatibleActualCyclotomicMaximalIdeal K p n).LiesOver
      (pureCyclotomicMaximalIdeal K p n) :=
  (Classical.choose_spec (NT0133CompatiblePlaceExponent_exists_relative_maximal_over_pure K p n)).2

abbrev localizedPureCyclotomicIntegers (n : ℕ) [NeZero (p ^ n)] :=
  Localization.AtPrime (pureCyclotomicMaximalIdeal K p n)

abbrev localizedCompatibleActualCyclotomicIntegers
    (n : ℕ) [NeZero (p ^ n)] :=
  Localization.AtPrime (compatibleActualCyclotomicMaximalIdeal K p n)

instance localizedPureCyclotomicIntegers_isDVR
    (n : ℕ) [NeZero (p ^ n)] :
    IsDiscreteValuationRing (localizedPureCyclotomicIntegers K p n) := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (pureCyclotomicIntegers K p n)
    (Aₘ := localizedPureCyclotomicIntegers K p n)
    (P := pureCyclotomicMaximalIdeal K p n)
  intro hbot
  have hover := Ideal.LiesOver.over
    (P := pureCyclotomicMaximalIdeal K p n)
    (p := IsLocalRing.maximalIdeal (CoefficientRing K p))
  rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap _ _)
      (FaithfulSMul.algebraMap_injective (CoefficientRing K p)
        (pureCyclotomicIntegers K p n))] at hover
  exact NT0133CompatiblePlaceExponent_coefficient_maximalIdeal_ne_bot K p hover

instance localizedCompatibleActualCyclotomicIntegers_isDVR
    (n : ℕ) [NeZero (p ^ n)] :
    IsDiscreteValuationRing
      (localizedCompatibleActualCyclotomicIntegers K p n) := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (relativeActualCyclotomicIntegers K p n)
    (Aₘ := localizedCompatibleActualCyclotomicIntegers K p n)
    (P := compatibleActualCyclotomicMaximalIdeal K p n)
  intro hbot
  have hover := Ideal.LiesOver.over
    (P := compatibleActualCyclotomicMaximalIdeal K p n)
    (p := pureCyclotomicMaximalIdeal K p n)
  rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap _ _)
      (NT0133CompatiblePlaceExponent_pureToRelative_injective K p n)] at hover
  have hpure_ne : pureCyclotomicMaximalIdeal K p n ≠ ⊥ := by
    intro hpure
    have hbase := Ideal.LiesOver.over
      (P := pureCyclotomicMaximalIdeal K p n)
      (p := IsLocalRing.maximalIdeal (CoefficientRing K p))
    rw [hpure, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap _ _)
        (FaithfulSMul.algebraMap_injective (CoefficientRing K p)
          (pureCyclotomicIntegers K p n))] at hbase
    exact NT0133CompatiblePlaceExponent_coefficient_maximalIdeal_ne_bot K p hbase
  exact hpure_ne hover

/-- The canonical valuation-compatible embedding of the localized pure
cyclotomic integers into the localized actual compositum. -/
noncomputable def compatibleCyclotomicLocalMap
    (n : ℕ) [NeZero (p ^ n)] :
    localizedPureCyclotomicIntegers K p n →+*
      localizedCompatibleActualCyclotomicIntegers K p n :=
  Localization.localRingHom
    (pureCyclotomicMaximalIdeal K p n)
    (compatibleActualCyclotomicMaximalIdeal K p n)
    (algebraMap (pureCyclotomicIntegers K p n)
      (relativeActualCyclotomicIntegers K p n))
    Ideal.LiesOver.over

/-- Ramification exponent of the compatible actual place over the pure
cyclotomic place. -/
def compatibleCyclotomicRamificationIdx
    (n : ℕ) [NeZero (p ^ n)] : ℕ :=
  (pureCyclotomicMaximalIdeal K p n).ramificationIdx
    (compatibleActualCyclotomicMaximalIdeal K p n)

private theorem NT0133CompatiblePlaceExponent_compatible_ramificationIdx_ne_zero
    (n : ℕ) [NeZero (p ^ n)] :
    compatibleCyclotomicRamificationIdx K p n ≠ 0 := by
  apply Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver
    (R := pureCyclotomicIntegers K p n)
    (S := relativeActualCyclotomicIntegers K p n)
    (compatibleActualCyclotomicMaximalIdeal K p n)
  intro hbot
  have hover := Ideal.LiesOver.over
    (P := pureCyclotomicMaximalIdeal K p n)
    (p := IsLocalRing.maximalIdeal (CoefficientRing K p))
  rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap _ _)
      (FaithfulSMul.algebraMap_injective (CoefficientRing K p)
        (pureCyclotomicIntegers K p n))] at hover
  exact NT0133CompatiblePlaceExponent_coefficient_maximalIdeal_ne_bot K p hover

/-- At compatible local places, the pure maximal ideal extends to a
positive power of the actual maximal ideal.  This concrete exponent is enough
for every subsequent valuation comparison. -/
theorem compatible_local_maximalIdeal_map_eq_pow
    (n : ℕ) [NeZero (p ^ n)] :
    ∃ e : ℕ, e ≠ 0 ∧
      Ideal.map (compatibleCyclotomicLocalMap K p n)
          (IsLocalRing.maximalIdeal
            (localizedPureCyclotomicIntegers K p n)) =
        (IsLocalRing.maximalIdeal
          (localizedCompatibleActualCyclotomicIntegers K p n)) ^ e := by
  apply Ramification.exists_maximalIdeal_map_eq_pow
    (A := localizedPureCyclotomicIntegers K p n)
    (B := localizedCompatibleActualCyclotomicIntegers K p n)
    (compatibleCyclotomicLocalMap K p n)
  · intro x y h
    rcases IsLocalization.exists_mk'_eq
      (pureCyclotomicMaximalIdeal K p n).primeCompl x with ⟨a, sx, rfl⟩
    rcases IsLocalization.exists_mk'_eq
      (pureCyclotomicMaximalIdeal K p n).primeCompl y with ⟨b, sy, rfl⟩
    simp only [compatibleCyclotomicLocalMap,
      Localization.localRingHom_mk'] at h
    rw [IsLocalization.mk'_eq_iff_eq] at h ⊢
    apply congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (localizedPureCyclotomicIntegers K p n))
    apply NT0133CompatiblePlaceExponent_pureToRelative_injective K p n
    apply IsLocalization.injective
      (localizedCompatibleActualCyclotomicIntegers K p n)
      (compatibleActualCyclotomicMaximalIdeal K p n).primeCompl_le_nonZeroDivisors
    simpa only [map_mul] using h
  · intro a ha hu
    letI : IsLocalHom (compatibleCyclotomicLocalMap K p n) :=
      Localization.isLocalHom_localRingHom _ _ _ _
    exact ha (IsLocalHom.map_nonunit a hu)

/-- The compatible local embedding multiplies every finite additive
valuation by one positive integer exponent, simultaneously for all elements. -/
theorem exists_compatible_local_addVal_exponent
    (n : ℕ) [NeZero (p ^ n)] :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ a : localizedPureCyclotomicIntegers K p n,
      IsDiscreteValuationRing.addVal
          (localizedCompatibleActualCyclotomicIntegers K p n)
          (compatibleCyclotomicLocalMap K p n a) =
        e • IsDiscreteValuationRing.addVal
          (localizedPureCyclotomicIntegers K p n) a := by
  obtain ⟨e, he, hmax⟩ := compatible_local_maximalIdeal_map_eq_pow K p n
  refine ⟨e, he, fun a => ?_⟩
  exact Ramification.addVal_map_eq_ramificationIndex_nsmul
    (A := localizedPureCyclotomicIntegers K p n)
    (B := localizedCompatibleActualCyclotomicIntegers K p n)
    (compatibleCyclotomicLocalMap K p n) e he hmax a

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CompatiblePlaceExponent -/


/- BEGIN NT0133ActualDifferentNumericConductor: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- At the compatible place of the actual compositum, the cyclotomic
minimal-polynomial derivative has the exact numerical valuation prescribed by
`p^(n+1)/(ζ^(p^n)-1)`.  The same positive ramification exponent transports all
three valuations, so no normalization choice is hidden in the formula. -/
theorem exists_actual_cyclotomic_derivative_addVal_formula
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    ∃ e : ℕ, e ≠ 0 ∧
      ∀ ζ : localizedPureCyclotomicIntegers K p (n + 1), IsUnit ζ →
        (cyclotomic (p ^ (n + 1))
          (localizedPureCyclotomicIntegers K p (n + 1))).eval ζ = 0 →
      IsDiscreteValuationRing.addVal
          (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
          (compatibleCyclotomicLocalMap K p (n + 1)
            ((derivative (cyclotomic (p ^ (n + 1))
              (localizedPureCyclotomicIntegers K p (n + 1)))).eval ζ)) +
        IsDiscreteValuationRing.addVal
          (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
          (compatibleCyclotomicLocalMap K p (n + 1) (ζ ^ p ^ n - 1)) =
        IsDiscreteValuationRing.addVal
          (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
          (compatibleCyclotomicLocalMap K p (n + 1)
            (p ^ (n + 1) : localizedPureCyclotomicIntegers K p (n + 1))) := by
  obtain ⟨e, he, hscale⟩ :=
    exists_compatible_local_addVal_exponent K p (n + 1)
  refine ⟨e, he, ?_⟩
  intro ζ hζ hroot
  rw [hscale, hscale, hscale]
  rw [← nsmul_add]
  exact congrArg (e • ·)
    (cyclotomic_prime_pow_derivative_addVal p n ζ hζ hroot)

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualDifferentNumericConductor -/


/- BEGIN NT0133CyclotomicDifferentExplicit: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

/-- The shifted primitive root as an element of the cyclotomic integral closure. -/
noncomputable def cyclotomicIntegralShiftedRoot
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    integralClosure (WittVector p kResidue) L :=
  ⟨ζ - 1, (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
    isIntegral_one⟩

/-- The explicit shifted-root derivative generator. -/
noncomputable def cyclotomicDifferentGenerator
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    integralClosure (WittVector p kResidue) L :=
  aeval (cyclotomicIntegralShiftedRoot (kResidue := kResidue) (L := L) p n ζ hζ)
    (derivative (minpoly (WittVector p kResidue)
      (cyclotomicIntegralShiftedRoot (kResidue := kResidue) (L := L) p n ζ hζ)))

/-- Opaque explicit-root interface to the cyclotomic different theorem.
This keeps concrete specializations from reducing the dependent power-basis
construction merely to discover its generator. -/
theorem differentIdeal_cyclotomic_witt_eq_explicit_derivative
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    [FiniteDimensional (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra.IsSeparable (ValuedFontaine.WittCoefficientField p kResidue) L]
    [IsDedekindDomain (integralClosure (WittVector p kResidue) L)]
    [Module.IsTorsionFree (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L)]
    (n : ℕ) [IsCyclotomicExtension {p ^ (n + 1)}
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    differentIdeal (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L) =
        Ideal.span {cyclotomicDifferentGenerator
          (kResidue := kResidue) (L := L) p n ζ hζ} := by
  unfold cyclotomicDifferentGenerator
  let u : integralClosure (WittVector p kResidue) L :=
    cyclotomicIntegralShiftedRoot (kResidue := kResidue) (L := L) p n ζ hζ
  change differentIdeal (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L) =
    Ideal.span {aeval u (derivative (minpoly (WittVector p kResidue) u))}
  let BI := cyclotomicIntegralPowerBasis_witt
    (kResidue := kResidue) (L := L) p n ζ hζ
  have hgen : BI.gen = u := by
    apply Subtype.ext
    exact eisensteinIntegralClosurePowerBasis_gen
      (hζ.subOnePowerBasis (ValuedFontaine.WittCoefficientField p kResidue))
      ((hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
        isIntegral_one)
      (by
        rw [show (hζ.subOnePowerBasis
            (ValuedFontaine.WittCoefficientField p kResidue)).gen = ζ - 1 by simp,
          minpoly_primitiveRoot_sub_one_witt p n ζ hζ]
        simpa [(WittVector.irreducible p).maximalIdeal_eq] using
          (cyclotomicPrimePower_eisenstein_witt (kResidue := kResidue) p n))
  change differentIdeal (WittVector p kResidue)
      (integralClosure (WittVector p kResidue) L) =
    Ideal.span {aeval u (derivative (minpoly (WittVector p kResidue) u))}
  rw [← hgen]
  exact differentIdeal_cyclotomic_witt_eq_shifted_derivative
    (kResidue := kResidue) (L := L) p n ζ hζ

end
end LeanNTBench.PAdicHodge

/- END NT0133CyclotomicDifferentExplicit -/


/- BEGIN NT0133ConcreteBasisSpecialization6: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

/-- The global different at the constructed pure cyclotomic level is
principal, with the explicit shifted-root derivative as generator. -/
theorem pureCyclotomic_different_eq_span_generator
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    differentIdeal (CoefficientRing K p)
        (pureCyclotomicIntegers K p (n + 1)) =
      Ideal.span {cyclotomicDifferentGenerator
        (kResidue := IsLocalRing.ResidueField (baseIntegers K))
        (L := generalCyclotomicField K p (n + 1)) p n
        (generalCyclotomicFieldRoot K p (n + 1))
        (generalCyclotomicFieldRoot_primitive K p (n + 1))} := by
  let hcyc : IsCyclotomicExtension {p ^ (n + 1)} (CoefficientField K p)
      (generalCyclotomicField K p (n + 1)) :=
    generalCyclotomicField_isCyclotomicExtension K p (n + 1)
  letI : IsCyclotomicExtension {p ^ (n + 1)} (CoefficientField K p)
      (generalCyclotomicField K p (n + 1)) := hcyc
  let hfin : FiniteDimensional (CoefficientField K p)
      (generalCyclotomicField K p (n + 1)) :=
    IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} _ _
  let hsep : Algebra.IsSeparable (CoefficientField K p)
      (generalCyclotomicField K p (n + 1)) :=
    IsCyclotomicExtension.isSeparable {p ^ (n + 1)} _ _
  exact @differentIdeal_cyclotomic_witt_eq_explicit_derivative p inferInstance
    (IsLocalRing.ResidueField (baseIntegers K))
    (generalCyclotomicField K p (n + 1))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance hfin hsep inferInstance inferInstance n hcyc
    (generalCyclotomicFieldRoot K p (n + 1))
    (generalCyclotomicFieldRoot_primitive K p (n + 1))

/-- After localizing at the compatible place, the mapped pure different stays
principal with the mapped explicit derivative generator. -/
theorem localized_pureCyclotomic_different_eq_span_generator
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    Ideal.map (compatibleCyclotomicLocalMap K p (n + 1))
        (Ideal.map
          (algebraMap (pureCyclotomicIntegers K p (n + 1))
            (localizedPureCyclotomicIntegers K p (n + 1)))
          (differentIdeal (CoefficientRing K p)
            (pureCyclotomicIntegers K p (n + 1)))) =
      Ideal.span {compatibleCyclotomicLocalMap K p (n + 1)
        (algebraMap (pureCyclotomicIntegers K p (n + 1))
          (localizedPureCyclotomicIntegers K p (n + 1))
          (cyclotomicDifferentGenerator
            (kResidue := IsLocalRing.ResidueField (baseIntegers K))
            (L := generalCyclotomicField K p (n + 1)) p n
            (generalCyclotomicFieldRoot K p (n + 1))
            (generalCyclotomicFieldRoot_primitive K p (n + 1))))} := by
  rw [pureCyclotomic_different_eq_span_generator K p n]
  simp only [Ideal.map_span, Set.image_singleton]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ConcreteBasisSpecialization6 -/


/- BEGIN NT0133ShiftedDerivativeMap: reused proof by the earlier NT0133/NT0110 contributors. -/
namespace LeanNTBench.PAdicHodge
open Polynomial

theorem shifted_cyclotomic_derivative_eval_after_map
    {R : Type*} [CommRing R] (p n : ℕ) (ζ : R) :
    (derivative (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom R))).eval (ζ - 1) =
      (derivative (cyclotomic (p ^ (n + 1)) R)).eval ζ := by
  have hmap : (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom R)) = (cyclotomic (p ^ (n + 1)) R).comp (X + 1) := by
    rw [map_comp, map_cyclotomic]
    simp
  rw [hmap]
  exact cyclotomic_shifted_derivative_eval (p ^ (n + 1)) ζ
end LeanNTBench.PAdicHodge

/- END NT0133ShiftedDerivativeMap -/


/- BEGIN NT0133GeneratorUniversalIdentity: reused proof by the earlier NT0133/NT0110 contributors. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 5000000
open Polynomial

theorem cyclotomicDifferentGenerator_coe_eq_eval_cyclotomic_derivative
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ((cyclotomicDifferentGenerator (kResidue := kResidue) (L := L)
      p n ζ hζ : integralClosure (WittVector p kResidue) L) : L) =
      (derivative (cyclotomic (p ^ (n + 1)) L)).eval ζ := by
  unfold cyclotomicDifferentGenerator cyclotomicIntegralShiftedRoot
  have hmin : minpoly (WittVector p kResidue)
      (⟨ζ - 1, (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
        isIntegral_one⟩ : integralClosure (WittVector p kResidue) L) =
      ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom (WittVector p kResidue)) := by
    have hinj : Function.Injective
        (algebraMap (integralClosure (WittVector p kResidue) L) L) := by
      exact Subtype.val_injective
    exact (minpoly.algebraMap_eq hinj _).symm.trans
      (minpoly_primitiveRoot_sub_one_witt p n ζ hζ)
  rw [hmin]
  have hcomm : (algebraMap (WittVector p kResidue) L).comp
      (Int.castRingHom (WittVector p kResidue)) = Int.castRingHom L := by
    ext x
    simp
  have hval := Polynomial.map_aeval_eq_aeval_map
    (R := WittVector p kResidue)
    (S := integralClosure (WittVector p kResidue) L)
    (T := WittVector p kResidue) (U := L)
    (φ := RingHom.id _) (ψ := algebraMap _ L)
    (by ext x; rfl) (derivative (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom (WittVector p kResidue))))
    (⟨ζ - 1, (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
        isIntegral_one⟩ : integralClosure (WittVector p kResidue) L)
  change (algebraMap (integralClosure (WittVector p kResidue) L) L)
    (aeval (⟨ζ - 1, (hζ.isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top.sub
        isIntegral_one⟩ : integralClosure (WittVector p kResidue) L)
      (derivative (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom (WittVector p kResidue))))) = _
  rw [hval]
  simp only [Polynomial.map_id]
  change Polynomial.aeval (ζ - 1)
      (derivative (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom (WittVector p kResidue)))) = _
  rw [aeval_def, eval₂_eq_eval_map, derivative_map, map_map, hcomm,
    ← derivative_map]
  exact shifted_cyclotomic_derivative_eval_after_map p n ζ

end
end LeanNTBench.PAdicHodge

/- END NT0133GeneratorUniversalIdentity -/


/- BEGIN NT0133ActualLocalDifferentConductorNumericFinish: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

/-- The actual primitive root in the pure cyclotomic integral closure. -/
def pureCyclotomicIntegralRoot (n : ℕ) [NeZero (p ^ n)] :
    pureCyclotomicIntegers K p n :=
  ⟨generalCyclotomicFieldRoot K p n,
    (generalCyclotomicFieldRoot_primitive K p n).isIntegral
      (NeZero.pos (p ^ n)) |>.tower_top⟩

theorem pureCyclotomicIntegralRoot_primitive (n : ℕ) [NeZero (p ^ n)] :
    IsPrimitiveRoot (pureCyclotomicIntegralRoot K p n) (p ^ n) := by
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact generalCyclotomicFieldRoot_primitive K p n

/-- The actual primitive root, viewed in the compatible pure local DVR. -/
def localizedPureCyclotomicRoot (n : ℕ) [NeZero (p ^ n)] :
    localizedPureCyclotomicIntegers K p n :=
  algebraMap (pureCyclotomicIntegers K p n)
    (localizedPureCyclotomicIntegers K p n)
    (pureCyclotomicIntegralRoot K p n)

theorem localizedPureCyclotomicRoot_isUnit (n : ℕ) [NeZero (p ^ n)] :
    IsUnit (localizedPureCyclotomicRoot K p n) := by
  exact ((pureCyclotomicIntegralRoot_primitive K p n).isUnit
    (NeZero.ne (p ^ n))).map _

theorem localizedPureCyclotomicRoot_isRoot (n : ℕ) [NeZero (p ^ n)] :
    (cyclotomic (p ^ n) (localizedPureCyclotomicIntegers K p n)).eval
      (localizedPureCyclotomicRoot K p n) = 0 := by
  exact ((pureCyclotomicIntegralRoot_primitive K p n).map_of_injective
    (IsLocalization.injective _
      (pureCyclotomicMaximalIdeal K p n).primeCompl_le_nonZeroDivisors)).isRoot_cyclotomic
        (NeZero.pos (p ^ n))

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

/-- The ordinary cyclotomic polynomial is evaluated at the actual constructed
primitive root, at its canonical compatible local place. -/
theorem actual_compatible_local_cyclotomic_derivative_numeric
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          ((derivative (cyclotomic (p ^ (n + 1))
            (localizedPureCyclotomicIntegers K p (n + 1)))).eval
              (localizedPureCyclotomicRoot K p (n + 1)))) +
      IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          ((localizedPureCyclotomicRoot K p (n + 1)) ^ p ^ n - 1)) =
      IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          (p ^ (n + 1) : localizedPureCyclotomicIntegers K p (n + 1))) := by
  obtain ⟨e, he, hformula⟩ :=
    exists_actual_cyclotomic_derivative_addVal_formula K p n
  exact hformula (localizedPureCyclotomicRoot K p (n + 1))
    (localizedPureCyclotomicRoot_isUnit K p (n + 1))
    (localizedPureCyclotomicRoot_isRoot K p (n + 1))

end
end LeanNTBench.PAdicHodge.GeneralBase



/- END NT0133ActualLocalDifferentConductorNumericFinish -/


/- BEGIN NT0133ConcreteLocalGeneratorIdentityFinal: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
theorem nt0133GenericGeneratorEval
    (p : ℕ) [Fact p.Prime] {kResidue L : Type*}
    [Field kResidue] [CharP kResidue p] [PerfectRing kResidue p]
    [Field L]
    [Algebra (ValuedFontaine.WittCoefficientField p kResidue) L]
    [Algebra (WittVector p kResidue) L]
    [IsScalarTower (WittVector p kResidue)
      (ValuedFontaine.WittCoefficientField p kResidue) L]
    (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (ξ : integralClosure (WittVector p kResidue) L) (hξ : (ξ : L) = ζ) :
    cyclotomicDifferentGenerator (kResidue := kResidue) (L := L) p n ζ hζ =
      (derivative (cyclotomic (p ^ (n + 1))
        (integralClosure (WittVector p kResidue) L))).eval ξ := by
  apply Subtype.ext
  rw [cyclotomicDifferentGenerator_coe_eq_eval_cyclotomic_derivative]
  have he := Polynomial.eval_map_apply
    (f := (integralClosure (WittVector p kResidue) L).val.toRingHom)
    (p := derivative (cyclotomic (p ^ (n + 1))
      (integralClosure (WittVector p kResidue) L))) ξ
  rw [← Polynomial.derivative_map, map_cyclotomic] at he
  change (derivative (cyclotomic (p ^ (n + 1)) L)).eval (ξ : L) = _ at he
  rw [hξ] at he
  exact he
end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 10000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

set_option maxHeartbeats 1000000 in
def pure_cyclotomic_generator_eq_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))] :=
  nt0133GenericGeneratorEval p n
    (generalCyclotomicFieldRoot K p (n + 1))
    (generalCyclotomicFieldRoot_primitive K p (n + 1))
    (pureCyclotomicIntegralRoot K p (n + 1)) rfl

theorem localized_pure_cyclotomic_generator_eq_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    algebraMap (pureCyclotomicIntegers K p (n + 1))
      (localizedPureCyclotomicIntegers K p (n + 1))
      (cyclotomicDifferentGenerator
        (kResidue := IsLocalRing.ResidueField (baseIntegers K))
        (L := generalCyclotomicField K p (n + 1)) p n
        (generalCyclotomicFieldRoot K p (n + 1))
        (generalCyclotomicFieldRoot_primitive K p (n + 1))) =
      (derivative (cyclotomic (p ^ (n + 1))
        (localizedPureCyclotomicIntegers K p (n + 1)))).eval
        (localizedPureCyclotomicRoot K p (n + 1)) := by
  rw [pure_cyclotomic_generator_eq_derivative K p n]
  rw [← Polynomial.eval_map_apply,
    ← Polynomial.derivative_map, map_cyclotomic]
  rfl

theorem localized_pureCyclotomic_different_eq_span_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    Ideal.map (compatibleCyclotomicLocalMap K p (n + 1))
        (Ideal.map
          (algebraMap (pureCyclotomicIntegers K p (n + 1))
            (localizedPureCyclotomicIntegers K p (n + 1)))
          (differentIdeal (CoefficientRing K p)
            (pureCyclotomicIntegers K p (n + 1)))) =
      Ideal.span {compatibleCyclotomicLocalMap K p (n + 1)
        ((derivative (cyclotomic (p ^ (n + 1))
          (localizedPureCyclotomicIntegers K p (n + 1)))).eval
            (localizedPureCyclotomicRoot K p (n + 1)))} := by
  rw [localized_pureCyclotomic_different_eq_span_generator K p n,
    localized_pure_cyclotomic_generator_eq_derivative K p n]

theorem actual_compatible_local_generator_numeric
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          (algebraMap (pureCyclotomicIntegers K p (n + 1))
            (localizedPureCyclotomicIntegers K p (n + 1))
            (cyclotomicDifferentGenerator
              (kResidue := IsLocalRing.ResidueField (baseIntegers K))
              (L := generalCyclotomicField K p (n + 1)) p n
              (generalCyclotomicFieldRoot K p (n + 1))
              (generalCyclotomicFieldRoot_primitive K p (n + 1))))) +
      IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          ((localizedPureCyclotomicRoot K p (n + 1)) ^ p ^ n - 1)) =
      IsDiscreteValuationRing.addVal
        (localizedCompatibleActualCyclotomicIntegers K p (n + 1))
        (compatibleCyclotomicLocalMap K p (n + 1)
          (p ^ (n + 1) : localizedPureCyclotomicIntegers K p (n + 1))) := by
  rw [localized_pure_cyclotomic_generator_eq_derivative K p n]
  exact actual_compatible_local_cyclotomic_derivative_numeric K p n

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ConcreteLocalGeneratorIdentityFinal -/


/- BEGIN NT0133PureDifferentGlobalDerivative: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

/-- The global pure cyclotomic different, before localizing or changing the
base, is generated by the derivative of the cyclotomic polynomial. -/
theorem pure_cyclotomic_different_eq_span_cyclotomic_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    differentIdeal (CoefficientRing K p)
      (pureCyclotomicIntegers K p (n + 1)) =
    Ideal.span {(derivative (cyclotomic (p ^ (n + 1))
      (pureCyclotomicIntegers K p (n + 1)))).eval
        (pureCyclotomicIntegralRoot K p (n + 1))} := by
  rw [pureCyclotomic_different_eq_span_generator K p n,
    pure_cyclotomic_generator_eq_derivative K p n]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133PureDifferentGlobalDerivative -/


/- BEGIN NT0133ActualPureDifferentMapped: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (n : ℕ) : Algebra (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  (pureToRelativeActualIntegers K p n).toAlgebra

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

/-- Map the global pure different generator into the actual compositum. -/
theorem actual_mapped_pure_different_eq_span_cyclotomic_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    (differentIdeal (CoefficientRing K p)
      (pureCyclotomicIntegers K p (n + 1))).map
        (algebraMap (pureCyclotomicIntegers K p (n + 1))
          (relativeActualCyclotomicIntegers K p (n + 1))) =
    Ideal.span {pureToRelativeActualIntegers K p (n + 1)
      (cyclotomicDifferentGenerator
        (kResidue := IsLocalRing.ResidueField (baseIntegers K))
        (L := generalCyclotomicField K p (n + 1)) p n
        (generalCyclotomicFieldRoot K p (n + 1))
        (generalCyclotomicFieldRoot_primitive K p (n + 1)))} := by
  rw [pureCyclotomic_different_eq_span_generator K p n]
  rw [Ideal.map_span, Set.image_singleton]
  rfl

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualPureDifferentMapped -/


/- BEGIN NT0133DerivativeDivisor: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

open Polynomial

/-- At a root of a polynomial factor, the derivative of that factor divides
the derivative of the whole polynomial.  Applied to the minimal polynomial of
a cyclotomic root inside the cyclotomic polynomial, this avoids any eventual
linear-disjointness or Kummer-minimal-polynomial assumption. -/
theorem derivative_eval_dvd_of_dvd_of_isRoot
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {f F : R[X]} {x : S} (hdiv : f ∣ F)
    (hroot : Polynomial.aeval x f = 0) :
    Polynomial.aeval x (derivative f) ∣
      Polynomial.aeval x (derivative F) := by
  obtain ⟨g, rfl⟩ := hdiv
  rw [derivative_mul, map_add, map_mul, map_mul, hroot, zero_mul, add_zero]
  exact dvd_mul_right _ _

/-- DVR valuation form of `derivative_eval_dvd_of_dvd_of_isRoot`. -/
theorem derivative_eval_addVal_le_of_dvd_of_isRoot
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S]
    {f F : R[X]} {x : S} (hdiv : f ∣ F)
    (hroot : Polynomial.aeval x f = 0) :
    IsDiscreteValuationRing.addVal S (Polynomial.aeval x (derivative f)) ≤
      IsDiscreteValuationRing.addVal S (Polynomial.aeval x (derivative F)) :=
  IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    (derivative_eval_dvd_of_dvd_of_isRoot hdiv hroot)

/-- The integral minimal-polynomial derivative of a cyclotomic root is
bounded by the derivative of any integral cyclotomic polynomial vanishing at
that root. -/
theorem minpoly_derivative_addVal_le_polynomial_derivative
    {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [Module.IsTorsionFree R S]
    (x : S) (hx : IsIntegral R x) (F : R[X])
    (hF : Polynomial.aeval x F = 0) :
    IsDiscreteValuationRing.addVal S
        (Polynomial.aeval x (derivative (minpoly R x))) ≤
      IsDiscreteValuationRing.addVal S
        (Polynomial.aeval x (derivative F)) := by
  exact derivative_eval_addVal_le_of_dvd_of_isRoot
    (minpoly.isIntegrallyClosed_dvd hx hF) (minpoly.aeval R x)

end LeanNTBench.PAdicHodge

/- END NT0133DerivativeDivisor -/


/- BEGIN NT0133TwoTowerConductorInclusion: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open nonZeroDivisors Polynomial

variable {B L : Type*} [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [Field L] [Algebra B L] [IsFractionRing B L]
include L

omit L [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L] in
/-- A polynomial vanishing at an integral root gives a derivative ideal
contained in that of the root's integral minimal polynomial. -/
theorem span_derivative_le_span_minpoly_derivative
    {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A B] [Module.IsTorsionFree A B]
    (x : B) (hx : IsIntegral A x) (F : A[X])
    (hroot : Polynomial.aeval x F = 0) :
    Ideal.span {Polynomial.aeval x (Polynomial.derivative F)} ≤
      Ideal.span {Polynomial.aeval x
        (Polynomial.derivative (minpoly A x))} := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact (Ideal.mem_span_singleton).mpr
    (LeanNTBench.PAdicHodge.derivative_eval_dvd_of_dvd_of_isRoot
      (minpoly.isIntegrallyClosed_dvd hx hroot) (minpoly.aeval A x))

/-- Cancellation of a nonzero ideal in the Dedekind ideal lattice. -/
private theorem NT0133TwoTowerConductorInclusion_ideal_mul_left_le_cancel
    (D I J : Ideal B) (hD : D ≠ ⊥) (h : D * I ≤ D * J) : I ≤ J := by
  have hf : (D : FractionalIdeal B⁰ L) * (I : FractionalIdeal B⁰ L) ≤
      (D : FractionalIdeal B⁰ L) * (J : FractionalIdeal B⁰ L) := by
    simpa only [FractionalIdeal.coeIdeal_mul] using
      (FractionalIdeal.coeIdeal_le_coeIdeal (K := L)).mpr h
  have hD0 : (D : FractionalIdeal B⁰ L) ≠ 0 := by simpa using hD
  have hg' : (I : FractionalIdeal B⁰ L) ≤ (J : FractionalIdeal B⁰ L) := by
    calc
      (I : FractionalIdeal B⁰ L) =
          (D : FractionalIdeal B⁰ L)⁻¹ *
            ((D : FractionalIdeal B⁰ L) * (I : FractionalIdeal B⁰ L)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hD0, one_mul]
      _ ≤ (D : FractionalIdeal B⁰ L)⁻¹ *
          ((D : FractionalIdeal B⁰ L) * (J : FractionalIdeal B⁰ L)) :=
        mul_le_mul_right hf _
      _ = (J : FractionalIdeal B⁰ L) := by
        rw [← mul_assoc, inv_mul_cancel₀ hD0, one_mul]
  exact (FractionalIdeal.coeIdeal_le_coeIdeal (K := L)).mp hg'

/-- The two different towers force the fixed base different into the
conductor of the actual root order. The pure cyclotomic derivative need only
be a multiple of the actual minimal-polynomial derivative. -/
theorem fixed_different_le_conductor_of_two_towers'
    (Dwhole Dactual Dfixed DpureTop Dpure C : Ideal B)
    (u : B)
    (hwholeFixed : Dwhole = Dactual * Dfixed)
    (hwholePure : Dwhole = DpureTop * Dpure)
    (hpure : Dpure ≤ Ideal.span {u})
    (hconductor : C * Dactual = Ideal.span {u})
    (hDactual : Dactual ≠ ⊥) :
    Dfixed ≤ C := by
  have hle : Dactual * Dfixed ≤ Dactual * C := by
    calc
      Dactual * Dfixed = DpureTop * Dpure := hwholeFixed.symm.trans hwholePure
      _ ≤ Dpure := Ideal.mul_le_left
      _ ≤ Ideal.span {u} := hpure
      _ = Dactual * C := by rw [mul_comm]; exact hconductor.symm
  exact NT0133TwoTowerConductorInclusion_ideal_mul_left_le_cancel (L := L) Dactual Dfixed C hDactual hle

theorem fixed_different_le_conductor_of_two_towers
    (Dwhole Dactual Dfixed DpureTop Dpure C : Ideal B)
    (u v : B)
    (hwholeFixed : Dwhole = Dactual * Dfixed)
    (hwholePure : Dwhole = DpureTop * Dpure)
    (hpure : Dpure = Ideal.span {u * v})
    (hconductor : C * Dactual = Ideal.span {u})
    (hDactual : Dactual ≠ ⊥) :
    Dfixed ≤ C := by
  apply fixed_different_le_conductor_of_two_towers' (L := L)
    Dwhole Dactual Dfixed DpureTop Dpure C u hwholeFixed hwholePure
  · rw [hpure, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · exact hconductor
  · exact hDactual

end
end LeanNTBench.PAdicHodge


/- END NT0133TwoTowerConductorInclusion -/


/- BEGIN NT0133ActualTwoTowerConductor: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Algebra (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  (pureToRelativeActualIntegers K p n).toAlgebra

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (baseIntegers K)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (baseIntegers K) (relativeActualCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (baseIntegers K) (actualCyclotomicField K p n) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (baseIntegers K)
        (relativeActualCyclotomicIntegers K p n) (actualCyclotomicField K p n)]
      simpa using congrArg (algebraMap (relativeActualCyclotomicIntegers K p n)
        (actualCyclotomicField K p n)) hr
    apply Subtype.ext
    apply (algebraMap K (Completed K)).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p n =>
      (z : Completed K)) hr'
    change algebraMap K (Completed K) (r : K) =
      algebraMap K (Completed K) (0 : K)
    simpa only [map_zero] using hcomp
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (relativeActualCyclotomicIntegers K p n) :=
  Module.IsTorsionFree.trans (baseIntegers K)

local instance (n : ℕ) : Module (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  Algebra.toModule

local instance (n : ℕ) : Module.IsTorsionFree (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
    (R := pureCyclotomicIntegers K p n)
    (M := relativeActualCyclotomicIntegers K p n)
  intro r x h
  change pureToRelativeActualIntegers K p n r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · exact Or.inl (pureToRelativeActualIntegers_injective K p n (by simpa using hr))
  · exact Or.inr hx

local instance (n : ℕ) [NeZero (p ^ n)] :
    IsFractionRing (relativeActualCyclotomicIntegers K p n)
      (actualCyclotomicField K p n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    (baseIntegers K) K (actualCyclotomicField K p n)
      (relativeActualCyclotomicIntegers K p n)

private def NT0133ActualTwoTowerConductor_actualWholeDifferent (m : ℕ) :
    Ideal (relativeActualCyclotomicIntegers K p m) :=
  differentIdeal (CoefficientRing K p)
    (relativeActualCyclotomicIntegers K p m)

private def NT0133ActualTwoTowerConductor_actualRelativeDifferent (m : ℕ) :
    Ideal (relativeActualCyclotomicIntegers K p m) :=
  differentIdeal (baseIntegers K)
    (relativeActualCyclotomicIntegers K p m)

private def NT0133ActualTwoTowerConductor_actualFixedDifferent (m : ℕ) :
    Ideal (relativeActualCyclotomicIntegers K p m) :=
  (differentIdeal (CoefficientRing K p) (baseIntegers K)).map
    (algebraMap (baseIntegers K) (relativeActualCyclotomicIntegers K p m))

private def NT0133ActualTwoTowerConductor_actualPureTopDifferent (m : ℕ) :
    Ideal (relativeActualCyclotomicIntegers K p m) :=
  differentIdeal (pureCyclotomicIntegers K p m)
    (relativeActualCyclotomicIntegers K p m)

private def NT0133ActualTwoTowerConductor_actualPureMappedDifferent (m : ℕ) :
    Ideal (relativeActualCyclotomicIntegers K p m) :=
  (differentIdeal (CoefficientRing K p) (pureCyclotomicIntegers K p m)).map
    (algebraMap (pureCyclotomicIntegers K p m)
      (relativeActualCyclotomicIntegers K p m))

/-- The concrete two-tower different identities reduce the actual conductor
bound to divisibility of the mapped pure derivative by the actual
minimal-polynomial derivative. -/
theorem actual_fixed_different_le_conductor_of_derivative
    (n : ℕ) [NeZero (p ^ (n + 1))]
    (C : Ideal (relativeActualCyclotomicIntegers K p (n + 1)))
    (u : relativeActualCyclotomicIntegers K p (n + 1))
    (hpure : NT0133ActualTwoTowerConductor_actualPureMappedDifferent K p (n + 1) ≤ Ideal.span {u})
    (hconductor : C * NT0133ActualTwoTowerConductor_actualRelativeDifferent K p (n + 1) = Ideal.span {u})
    (hDne : NT0133ActualTwoTowerConductor_actualRelativeDifferent K p (n + 1) ≠ ⊥) :
    NT0133ActualTwoTowerConductor_actualFixedDifferent K p (n + 1) ≤ C := by
  exact fixed_different_le_conductor_of_two_towers'
    (L := actualCyclotomicField K p (n + 1))
    (NT0133ActualTwoTowerConductor_actualWholeDifferent K p (n + 1))
    (NT0133ActualTwoTowerConductor_actualRelativeDifferent K p (n + 1))
    (NT0133ActualTwoTowerConductor_actualFixedDifferent K p (n + 1))
    (NT0133ActualTwoTowerConductor_actualPureTopDifferent K p (n + 1))
    (NT0133ActualTwoTowerConductor_actualPureMappedDifferent K p (n + 1))
    C u
    (by simpa only [NT0133ActualTwoTowerConductor_actualWholeDifferent, NT0133ActualTwoTowerConductor_actualRelativeDifferent,
      NT0133ActualTwoTowerConductor_actualFixedDifferent] using
      actual_coefficient_base_different_transitivity K p (n + 1))
    (by simpa only [NT0133ActualTwoTowerConductor_actualWholeDifferent, NT0133ActualTwoTowerConductor_actualPureTopDifferent,
      NT0133ActualTwoTowerConductor_actualPureMappedDifferent] using
      actual_coefficient_cyclotomic_different_transitivity K p (n + 1))
    hpure hconductor hDne

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualTwoTowerConductor -/


/- BEGIN NT0133ActualConductorIdentity: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (m : ℕ) [NeZero (p ^ m)] :
    FiniteDimensional K (actualCyclotomicField K p m) :=
  actualCyclotomicField_finiteDimensional K p m

local instance (m : ℕ) [NeZero (p ^ m)] :
    Algebra.IsSeparable K (actualCyclotomicField K p m) :=
  IsCyclotomicExtension.isSeparable {p ^ m} _ _

local instance (m : ℕ) [NeZero (p ^ m)] :
    IsFractionRing (relativeActualCyclotomicIntegers K p m)
      (actualCyclotomicField K p m) :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    (baseIntegers K) K (actualCyclotomicField K p m)
      (relativeActualCyclotomicIntegers K p m)

local instance (m : ℕ) : Module.IsTorsionFree (baseIntegers K)
    (relativeActualCyclotomicIntegers K p m) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (baseIntegers K)
    (relativeActualCyclotomicIntegers K p m) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (baseIntegers K)
        (actualCyclotomicField K p m) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (baseIntegers K)
        (relativeActualCyclotomicIntegers K p m)
        (actualCyclotomicField K p m)]
      simpa using congrArg
        (algebraMap (relativeActualCyclotomicIntegers K p m)
          (actualCyclotomicField K p m)) hr
    apply Subtype.ext
    apply (algebraMap K (Completed K)).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p m =>
      (z : Completed K)) hr'
    change algebraMap K (Completed K) (r : K) =
      algebraMap K (Completed K) (0 : K)
    simpa only [map_zero] using hcomp
  · exact Or.inr hx

/-- The genuine conductor-different identity for the root order inside the
actual compositum. -/
theorem actual_root_conductor_mul_different (m : ℕ)
    [NeZero (p ^ m)] :
    conductor (baseIntegers K) (actualIntegralCyclotomicRoot K p m) *
      differentIdeal (baseIntegers K)
        (relativeActualCyclotomicIntegers K p m) =
    Ideal.span {aeval (actualIntegralCyclotomicRoot K p m)
      (derivative (minpoly (baseIntegers K)
        (actualIntegralCyclotomicRoot K p m)))} := by
  exact conductor_mul_differentIdeal
    (baseIntegers K) K
    (actualCyclotomicField K p m)
    (actualIntegralCyclotomicRoot K p m)
    (actualIntegralCyclotomicRoot_adjoin_eq_top K p m)

theorem actual_relative_different_ne_bot (m : ℕ)
    [NeZero (p ^ m)] :
    differentIdeal (baseIntegers K)
      (relativeActualCyclotomicIntegers K p m) ≠ ⊥ := by
  letI : Module.Finite (baseIntegers K)
      (relativeActualCyclotomicIntegers K p m) :=
    relativeActualCyclotomicIntegers_finiteOverBase K p m
  letI : Algebra (FractionRing (baseIntegers K))
      (FractionRing (relativeActualCyclotomicIntegers K p m)) :=
    FractionRing.liftAlgebra (baseIntegers K)
      (FractionRing (relativeActualCyclotomicIntegers K p m))
  haveI : Algebra.IsSeparable
      (FractionRing (baseIntegers K))
      (FractionRing (relativeActualCyclotomicIntegers K p m)) := by
    let e₁ := (FractionRing.algEquiv (baseIntegers K) K).symm
    let e₂ := (FractionRing.algEquiv
      (relativeActualCyclotomicIntegers K p m)
      (actualCyclotomicField K p m)).symm
    refine Algebra.IsSeparable.of_equiv_equiv
      e₁.toRingEquiv e₂.toRingEquiv ?_
    ext x
    exact IsFractionRing.algEquiv_commutes e₁ e₂ x
  exact differentIdeal_ne_bot

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualConductorIdentity -/


/- BEGIN NT0133ActualDerivativeDivisibility: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (m : ℕ) : Module.IsTorsionFree (baseIntegers K)
    (relativeActualCyclotomicIntegers K p m) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (baseIntegers K)
    (relativeActualCyclotomicIntegers K p m) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (baseIntegers K)
        (actualCyclotomicField K p m) r = 0 := by
      rw [IsScalarTower.algebraMap_apply (baseIntegers K)
        (relativeActualCyclotomicIntegers K p m)
        (actualCyclotomicField K p m)]
      simpa using congrArg
        (algebraMap (relativeActualCyclotomicIntegers K p m)
          (actualCyclotomicField K p m)) hr
    apply Subtype.ext
    apply (algebraMap K (Completed K)).injective
    have hcomp := congrArg (fun z : actualCyclotomicField K p m =>
      (z : Completed K)) hr'
    change algebraMap K (Completed K) (r : K) =
      algebraMap K (Completed K) (0 : K)
    simpa only [map_zero] using hcomp
  · exact Or.inr hx

/-- The full cyclotomic polynomial over the base integer ring vanishes at the
actual root. -/
theorem actualRoot_aeval_cyclotomic_zero (m : ℕ) :
    aeval (actualIntegralCyclotomicRoot K p m)
      (cyclotomic (p ^ m) (baseIntegers K)) = 0 := by
  have hroot := (actualCyclotomicFieldRoot_primitive K p m).isRoot_cyclotomic
    (pow_pos (Fact.out : p.Prime).pos m)
  apply Subtype.ext
  change (Subalgebra.val (relativeActualCyclotomicIntegers K p m))
    (aeval (actualIntegralCyclotomicRoot K p m)
      (cyclotomic (p ^ m) (baseIntegers K))) = 0
  rw [← aeval_algHom_apply
    (Subalgebra.val (relativeActualCyclotomicIntegers K p m))
    (actualIntegralCyclotomicRoot K p m)]
  change (aeval (actualCyclotomicFieldRoot K p m)
    (cyclotomic (p ^ m) (baseIntegers K)) :
    actualCyclotomicField K p m) = 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    map_cyclotomic]
  exact hroot

theorem actualRoot_cyclotomicDerivative_le_minpolyDerivative (m : ℕ) :
    Ideal.span {aeval (actualIntegralCyclotomicRoot K p m)
      (derivative (cyclotomic (p ^ m) (baseIntegers K)))} ≤
    Ideal.span {aeval (actualIntegralCyclotomicRoot K p m)
      (derivative (minpoly (baseIntegers K)
        (actualIntegralCyclotomicRoot K p m)))} := by
  exact LeanNTBench.PAdicHodge.span_derivative_le_span_minpoly_derivative
    (actualIntegralCyclotomicRoot K p m)
    (integralClosure.isIntegral (actualIntegralCyclotomicRoot K p m))
    (cyclotomic (p ^ m) (baseIntegers K))
    (actualRoot_aeval_cyclotomic_zero K p m)

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualDerivativeDivisibility -/


/- BEGIN NT0133ActualMappedDerivative: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance (m : ℕ) : Algebra (baseIntegers K)
    (actualCyclotomicField K p m) :=
  ((algebraMap K (actualCyclotomicField K p m)).comp
    (algebraMap (baseIntegers K) K)).toAlgebra

local instance (m : ℕ) : IsScalarTower (baseIntegers K) K
    (actualCyclotomicField K p m) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem NT0133ActualMappedDerivative_pureRoot_map_eq_actualRoot (m : ℕ) [NeZero (p ^ m)] :
    pureToRelativeActualIntegers K p m
      (pureCyclotomicIntegralRoot K p m) =
    actualIntegralCyclotomicRoot K p m := by
  apply Subtype.ext
  apply Subtype.ext
  change (((actualCoefficientIntegersEquivRelative K p m)
      ((pureToActualCoefficientIntegers K p m)
        (pureCyclotomicIntegralRoot K p m)) :
      actualCyclotomicField K p m) : Completed K) =
    (generalCyclotomicRoot K p m : Completed K)
  change (((IsIntegralClosure.lift (CoefficientRing K p)
      (relativeActualCyclotomicIntegers K p m)
      (actualCyclotomicField K p m))
        ((pureToActualCoefficientIntegers K p m)
          (pureCyclotomicIntegralRoot K p m)) :
      actualCyclotomicField K p m) : Completed K) = _
  calc
    _ = (((pureToActualCoefficientIntegers K p m)
        (pureCyclotomicIntegralRoot K p m) :
        actualCyclotomicIntegers K p m) : Completed K) := by
      exact congrArg (fun x : actualCyclotomicField K p m =>
        (x : Completed K))
        (IsIntegralClosure.algebraMap_lift
          (CoefficientRing K p)
          (relativeActualCyclotomicIntegers K p m)
          (actualCyclotomicField K p m)
          ((pureToActualCoefficientIntegers K p m)
            (pureCyclotomicIntegralRoot K p m)))
    _ = _ := rfl

theorem mappedPureDerivative_eq_actualDerivative (m : ℕ)
    [NeZero (p ^ m)] :
    pureToRelativeActualIntegers K p m
      ((derivative (cyclotomic (p ^ m)
        (pureCyclotomicIntegers K p m))).eval
          (pureCyclotomicIntegralRoot K p m)) =
    (derivative (cyclotomic (p ^ m)
      (relativeActualCyclotomicIntegers K p m))).eval
        (actualIntegralCyclotomicRoot K p m) := by
  calc
    _ = (derivative (cyclotomic (p ^ m)
        (relativeActualCyclotomicIntegers K p m))).eval
        (pureToRelativeActualIntegers K p m
          (pureCyclotomicIntegralRoot K p m)) := by
      change ((pureToRelativeActualIntegers K p m).toRingHom)
          ((derivative (cyclotomic (p ^ m)
            (pureCyclotomicIntegers K p m))).eval
            (pureCyclotomicIntegralRoot K p m)) = _
      rw [← Polynomial.eval_map_apply]
      rw [← Polynomial.derivative_map, map_cyclotomic]
      rfl
    _ = _ := by rw [NT0133ActualMappedDerivative_pureRoot_map_eq_actualRoot K p m]

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133ActualMappedDerivative -/


/- BEGIN NT0133ActualUnconditionalConductor: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance (n : ℕ) : Algebra (pureCyclotomicIntegers K p n)
    (relativeActualCyclotomicIntegers K p n) :=
  (pureToRelativeActualIntegers K p n).toAlgebra

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Module.IsTorsionFree (CoefficientRing K p)
    (pureCyclotomicIntegers K p n) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (pureCyclotomicIntegers K p n) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    have hr' := congrArg (algebraMap (pureCyclotomicIntegers K p n)
      (generalCyclotomicField K p n)) hr
    apply (algebraMap (CoefficientField K p)
      (generalCyclotomicField K p n)).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (pureCyclotomicIntegers K p n)
        (generalCyclotomicField K p n),
      IsScalarTower.algebraMap_apply (CoefficientRing K p)
        (CoefficientField K p) (generalCyclotomicField K p n)] using hr'
  · exact Or.inr hx

theorem actual_fixed_different_le_root_conductor
    (n : ℕ) [NeZero (p ^ (n + 1))] :
    (differentIdeal (CoefficientRing K p) (baseIntegers K)).map
      (algebraMap (baseIntegers K)
        (relativeActualCyclotomicIntegers K p (n + 1))) ≤
    conductor (baseIntegers K)
      (actualIntegralCyclotomicRoot K p (n + 1)) := by
  let R := relativeActualCyclotomicIntegers K p (n + 1)
  let x := actualIntegralCyclotomicRoot K p (n + 1)
  let u : R := aeval x (derivative (minpoly (baseIntegers K) x))
  have hpure :
      (differentIdeal (CoefficientRing K p)
        (pureCyclotomicIntegers K p (n + 1))).map
          (algebraMap (pureCyclotomicIntegers K p (n + 1)) R) ≤
        Ideal.span {u} := by
    rw [actual_mapped_pure_different_eq_span_cyclotomic_derivative K p n]
    rw [pure_cyclotomic_generator_eq_derivative K p n]
    rw [mappedPureDerivative_eq_actualDerivative K p (n + 1)]
    have h : (derivative (cyclotomic (p ^ (n + 1)) R)).eval x =
        aeval x (derivative (cyclotomic (p ^ (n + 1))
          (baseIntegers K))) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [← Polynomial.derivative_map, map_cyclotomic]
    rw [h]
    exact actualRoot_cyclotomicDerivative_le_minpolyDerivative K p (n + 1)
  exact actual_fixed_different_le_conductor_of_derivative K p n
    (conductor (baseIntegers K) x) u hpure
    (actual_root_conductor_mul_different K p (n + 1))
    (actual_relative_different_ne_bot K p (n + 1))

theorem actual_fixed_different_mul_mem_root_order
    (n : ℕ) [NeZero (p ^ (n + 1))]
    (d : baseIntegers K)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K))
    (y : relativeActualCyclotomicIntegers K p (n + 1)) :
    algebraMap (baseIntegers K)
      (relativeActualCyclotomicIntegers K p (n + 1)) d * y ∈
    Algebra.adjoin (baseIntegers K)
      {actualIntegralCyclotomicRoot K p (n + 1)} := by
  have hmem := Ideal.mem_map_of_mem
    (algebraMap (baseIntegers K)
      (relativeActualCyclotomicIntegers K p (n + 1))) hd
  have hcond := actual_fixed_different_le_root_conductor K p n hmem
  exact mem_conductor_iff.mp hcond y

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualUnconditionalConductor -/


/- BEGIN NT0133FixedBaseDifferentNonzero: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

theorem fixed_base_different_ne_bot :
    differentIdeal (CoefficientRing K p) (baseIntegers K) ≠ ⊥ := by
  letI : Module.Finite (CoefficientRing K p) (baseIntegers K) :=
    cohenIntegersFinite K p
  letI : Algebra (FractionRing (CoefficientRing K p))
      (FractionRing (baseIntegers K)) :=
    FractionRing.liftAlgebra (CoefficientRing K p)
      (FractionRing (baseIntegers K))
  letI : Module.Finite (CoefficientField K p) K :=
    finite_coefficientExtension K p
  letI : Algebra.IsIntegral (CoefficientField K p) K :=
    Algebra.IsIntegral.of_finite (CoefficientField K p) K
  letI : CharZero (CoefficientField K p) :=
    (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
  letI : Algebra.IsSeparable (CoefficientField K p) K :=
    Algebra.IsSeparable.of_integral (CoefficientField K p) K
  haveI : Algebra.IsSeparable
      (FractionRing (CoefficientRing K p))
      (FractionRing (baseIntegers K)) := by
    let e₁ := (FractionRing.algEquiv
      (CoefficientRing K p) (CoefficientField K p)).symm
    let e₂ := (FractionRing.algEquiv (baseIntegers K) K).symm
    refine Algebra.IsSeparable.of_equiv_equiv
      e₁.toRingEquiv e₂.toRingEquiv ?_
    ext x
    exact IsFractionRing.algEquiv_commutes e₁ e₂ x
  exact differentIdeal_ne_bot

theorem exists_nonzero_fixed_base_different :
    ∃ d : baseIntegers K,
      d ≠ 0 ∧ d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K) := by
  by_contra h
  apply fixed_base_different_ne_bot K p
  ext d
  constructor
  · intro hd
    have hdz : d = 0 := by
      by_contra hdz
      exact h ⟨d, hdz, hd⟩
    simpa [hdz]
  · intro hd
    have : d = 0 := by simpa using hd
    subst d
    exact zero_mem _

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133FixedBaseDifferentNonzero -/


/- BEGIN NT0133RootOrderBaseChange: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Polynomial

theorem root_order_mem_after_base_change
    {B R C E : Type*}
    [CommRing B] [CommRing R] [CommRing C] [CommRing E]
    [Algebra B R] [Algebra B C] [Algebra R E]
    [Algebra C E] [Algebra B E]
    [IsScalarTower B R E] [IsScalarTower B C E]
    (x y : C) (hy : y ∈ Algebra.adjoin B ({x} : Set C)) :
    algebraMap C E y ∈
      Algebra.adjoin R ({algebraMap C E x} : Set E) := by
  obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval B x hy
  rw [← hP]
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨P.map (algebraMap B R), ?_⟩
  symm
  apply Polynomial.map_aeval_eq_aeval_map
  ext b
  simp only [RingHom.comp_apply]
  exact (IsScalarTower.algebraMap_apply B R E b).symm.trans
    (IsScalarTower.algebraMap_apply B C E b)

end
end LeanNTBench.PAdicHodge


/- END NT0133RootOrderBaseChange -/


/- BEGIN NT0133ActualAllPairUniformDenominator: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance allPairUniformDenominator_torsionFree :
    Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

private abbrev NT0133ActualAllPairUniformDenominator_B := baseIntegers K
private abbrev NT0133ActualAllPairUniformDenominator_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualAllPairUniformDenominator_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance (n : ℕ) : Algebra (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p n) :=
  (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p n)).toAlgebra
local instance (n : ℕ) : Algebra (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n) :=
  (algebraMap (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n)).toAlgebra

theorem actualPairTrace_uniform_denominator (N : ℕ)
    (hstep : ∀ m, N ≤ m →
      (NT0133ActualAllPairUniformDenominator_L K p m).relfinrank (NT0133ActualAllPairUniformDenominator_L K p (m + 1)) = p)
    (d : NT0133ActualAllPairUniformDenominator_B K) (hd : d ∈ differentIdeal (CoefficientRing K p) (NT0133ActualAllPairUniformDenominator_B K))
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m)
    (y : NT0133ActualAllPairUniformDenominator_R K p m) :
    ∃ c : NT0133ActualAllPairUniformDenominator_R K p n,
      algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p n) d *
        actualPairTrace K p hnm (y : NT0133ActualAllPairUniformDenominator_L K p m) =
          algebraMap (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n) c := by
  letI : Algebra (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    (actualLevelInclusion K p hnm).toAlgebra
  letI : Algebra (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    ((actualLevelInclusion K p hnm).toRingHom.comp
      (algebraMap (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n))).toAlgebra
  letI : Algebra (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    ((algebraMap K (NT0133ActualAllPairUniformDenominator_L K p m)).comp (algebraMap (NT0133ActualAllPairUniformDenominator_B K) K)).toAlgebra
  letI : IsScalarTower (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p m) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m) :=
    Algebra.IsIntegral.tower_top K
  let x : NT0133ActualAllPairUniformDenominator_R K p m := actualIntegralCyclotomicRoot K p (m + 1)
  have horder : algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p m) d * y ∈
      Algebra.adjoin (NT0133ActualAllPairUniformDenominator_B K) ({x} : Set (NT0133ActualAllPairUniformDenominator_R K p m)) :=
    actual_fixed_different_mul_mem_root_order K p m d hd y
  have hz : algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p m) d * (y : NT0133ActualAllPairUniformDenominator_L K p m) ∈
      Algebra.adjoin (NT0133ActualAllPairUniformDenominator_R K p n)
        ({actualCyclotomicFieldRoot K p (m + 1)} : Set (NT0133ActualAllPairUniformDenominator_L K p m)) := by
    have hm := @LeanNTBench.PAdicHodge.root_order_mem_after_base_change
      (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_R K p m) (NT0133ActualAllPairUniformDenominator_L K p m)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance x (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_R K p m) d * y) horder
    convert hm using 1 <;> rfl
  obtain ⟨c, hc⟩ := actualPairTrace_root_order_integral K p N hstep n m hn hnm
    (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p m) d * (y : NT0133ActualAllPairUniformDenominator_L K p m)) hz
  refine ⟨c, ?_⟩
  change Algebra.normalizedTrace (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m)
    (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p m) d * (y : NT0133ActualAllPairUniformDenominator_L K p m)) = _ at hc
  rw [show algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p m) d =
      algebraMap (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m)
        (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p n) d) by rfl] at hc
  have hlinear := (Algebra.normalizedTrace (NT0133ActualAllPairUniformDenominator_L K p n) (NT0133ActualAllPairUniformDenominator_L K p m)).map_smul
    (algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p n) d) (y : NT0133ActualAllPairUniformDenominator_L K p m)
  rw [Algebra.smul_def, Algebra.smul_def] at hlinear
  rw [hlinear] at hc
  exact hc

theorem exists_actualPairTrace_uniform_denominator :
    ∃ N : ℕ, ∃ d : NT0133ActualAllPairUniformDenominator_B K, d ≠ 0 ∧
      ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ y : NT0133ActualAllPairUniformDenominator_R K p m,
        ∃ c : NT0133ActualAllPairUniformDenominator_R K p n,
          algebraMap (NT0133ActualAllPairUniformDenominator_B K) (NT0133ActualAllPairUniformDenominator_L K p n) d *
            actualPairTrace K p hnm (y : NT0133ActualAllPairUniformDenominator_L K p m) =
              algebraMap (NT0133ActualAllPairUniformDenominator_R K p n) (NT0133ActualAllPairUniformDenominator_L K p n) c := by
  obtain ⟨N, hN⟩ := actualA_relfinrank_eventually_p K p
  obtain ⟨d, hd0, hd⟩ := exists_nonzero_fixed_base_different K p
  refine ⟨N, d, hd0, ?_⟩
  intro n m hn hnm y
  have hstep (i : ℕ) (hi : N ≤ i) :
      (NT0133ActualAllPairUniformDenominator_L K p i).relfinrank (NT0133ActualAllPairUniformDenominator_L K p (i + 1)) = p := by
    have h := actualCyclotomicField_all_pair_relfinrank K p N hN i (i + 1)
      hi (Nat.le_succ i)
    simpa using h
  exact actualPairTrace_uniform_denominator K p N hstep d hd n m hn hnm y

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairUniformDenominator -/


/- BEGIN NT0133ConductorTraceTransfer: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section

/-- A fixed denominator that sends an element into a root order also clears
the normalized trace, provided traces of root powers have the degree factor. -/
theorem normalizedTrace_denominator_of_root_order
    {R F E : Type*} [CommRing R] [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [FiniteDimensional F E]
    (q : ℕ) (hq : Module.finrank F E = q)
    (x z : E) (d : F)
    (hpow : ∀ j : ℕ, ∃ c : R,
      Algebra.trace F E (x ^ j) = (q : F) * algebraMap R F c)
    (hz : algebraMap F E d * z ∈ Algebra.adjoin R ({x} : Set E)) :
    ∃ c : R, d * Algebra.normalizedTrace F E z = algebraMap R F c := by
  obtain ⟨c, hc⟩ := trace_adjoin_divisible_of_trace_powers q x hpow hz
  refine ⟨c, ?_⟩
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, hq]
  have hq0 : (q : F) ≠ 0 := by
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast hq ▸ Nat.ne_of_gt hpos
  have htrace : Algebra.trace F E (algebraMap F E d * z) =
      d * Algebra.trace F E z := by
    simpa only [Algebra.smul_def] using
      (Algebra.trace F E).map_smul d z
  rw [htrace] at hc
  dsimp only [smul_eq_mul]
  calc
    d * ((↑q)⁻¹ * Algebra.trace F E z) =
        (↑q)⁻¹ * (d * Algebra.trace F E z) := by ring
    _ = (↑q)⁻¹ * ((q : F) * algebraMap R F c) := by rw [hc]
    _ = algebraMap R F c := by field_simp

end
end LeanNTBench.PAdicHodge


/- END NT0133ConductorTraceTransfer -/


/- BEGIN NT0133ActualStepNormalizedTraceBound: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualStepNormalizedTraceBound_B := baseIntegers K
private abbrev NT0133ActualStepNormalizedTraceBound_F (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualStepNormalizedTraceBound_E (n : ℕ) := actualCyclotomicField K p (n + 2)
private abbrev NT0133ActualStepNormalizedTraceBound_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)
private abbrev NT0133ActualStepNormalizedTraceBound_C (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 2)

local instance : Module.IsTorsionFree (CoefficientRing K p) (NT0133ActualStepNormalizedTraceBound_B K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (NT0133ActualStepNormalizedTraceBound_B K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (NT0133ActualStepNormalizedTraceBound_B K) K]
      simpa using congrArg (algebraMap (NT0133ActualStepNormalizedTraceBound_B K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance (n : ℕ) : Algebra (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra

local instance (n : ℕ) : FiniteDimensional (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133ActualStepNormalizedTraceBound_E K p n) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)


local instance (n : ℕ) : Algebra (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  ((actualCyclotomicFieldInclusion K p (n + 1)).toRingHom.comp
    (algebraMap (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n))).toAlgebra

local instance (n : ℕ) : Algebra (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  ((algebraMap K (NT0133ActualStepNormalizedTraceBound_E K p n)).comp (algebraMap (NT0133ActualStepNormalizedTraceBound_B K) K)).toAlgebra

local instance (n : ℕ) : IsScalarTower (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n)
    (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance (n : ℕ) : IsScalarTower (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n)
    (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance (n : ℕ) : IsScalarTower (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_R K p n)
    (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance (n : ℕ) : IsScalarTower (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_C K p n)
    (NT0133ActualStepNormalizedTraceBound_E K p n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem actualStep_normalizedTrace_fixed_denominator_of_degree_p
    (n : ℕ)
    (hdeg : Module.finrank (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) = p)
    (d : NT0133ActualStepNormalizedTraceBound_B K)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (NT0133ActualStepNormalizedTraceBound_B K))
    (y : NT0133ActualStepNormalizedTraceBound_C K p n) :
    ∃ c : NT0133ActualStepNormalizedTraceBound_R K p n,
      algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n) d *
        Algebra.normalizedTrace (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) (y : NT0133ActualStepNormalizedTraceBound_E K p n) =
      algebraMap (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) c := by
  letI : IsScalarTower (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let x : NT0133ActualStepNormalizedTraceBound_C K p n := actualIntegralCyclotomicRoot K p (n + 2)
  have horder : algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_C K p n) d * y ∈
      Algebra.adjoin (NT0133ActualStepNormalizedTraceBound_B K) ({x} : Set (NT0133ActualStepNormalizedTraceBound_C K p n)) :=
    actual_fixed_different_mul_mem_root_order K p (n + 1) d hd y
  have hz : algebraMap (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)
        (algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n) d) * (y : NT0133ActualStepNormalizedTraceBound_E K p n) ∈
      Algebra.adjoin (NT0133ActualStepNormalizedTraceBound_R K p n)
        ({actualCyclotomicFieldRoot K p (n + 2)} : Set (NT0133ActualStepNormalizedTraceBound_E K p n)) := by
    have hBR : IsScalarTower (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) := inferInstance
    have hBC : IsScalarTower (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_C K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) := inferInstance
    have hm := @LeanNTBench.PAdicHodge.root_order_mem_after_base_change
      (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_C K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      hBR hBC x (algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_C K p n) d * y) horder
    convert hm using 1 <;> rfl
  have htw : IsScalarTower (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) :=
    inferInstance
  exact @LeanNTBench.PAdicHodge.normalizedTrace_denominator_of_root_order
    (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance htw inferInstance
    p hdeg (actualCyclotomicFieldRoot K p (n + 2)) (y : NT0133ActualStepNormalizedTraceBound_E K p n)
    (algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n) d)
    (actualStep_trace_root_powers_divisible K p n hdeg) hz

theorem actualStep_normalizedTrace_integral_of_degree_one
    (n : ℕ)
    (hdeg : Module.finrank (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) = 1)
    (y : NT0133ActualStepNormalizedTraceBound_C K p n) :
    ∃ c : NT0133ActualStepNormalizedTraceBound_R K p n,
      Algebra.normalizedTrace (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) (y : NT0133ActualStepNormalizedTraceBound_E K p n) =
        algebraMap (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) c := by
  have htop : (⊥ : IntermediateField (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)) = ⊤ :=
    IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hdeg
  have hmem : (y : NT0133ActualStepNormalizedTraceBound_E K p n) ∈
      (⊥ : IntermediateField (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)) := by
    rw [htop]
    exact IntermediateField.mem_top
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hmem
  have hzint : IsIntegral (NT0133ActualStepNormalizedTraceBound_B K) z := by
    apply (isIntegral_algebraMap_iff
      (algebraMap (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n)).injective).mp
    rw [hz]
    exact y.2
  let c : NT0133ActualStepNormalizedTraceBound_R K p n := ⟨z, hzint⟩
  refine ⟨c, ?_⟩
  rw [← hz]
  exact Algebra.normalizedTrace_algebraMap_apply_eq_self (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) z

theorem actualStep_normalizedTrace_fixed_denominator
    (n : ℕ)
    (d : NT0133ActualStepNormalizedTraceBound_B K)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (NT0133ActualStepNormalizedTraceBound_B K))
    (y : NT0133ActualStepNormalizedTraceBound_C K p n) :
    ∃ c : NT0133ActualStepNormalizedTraceBound_R K p n,
      algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n) d *
        Algebra.normalizedTrace (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) (y : NT0133ActualStepNormalizedTraceBound_E K p n) =
      algebraMap (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) c := by
  rcases actualStep_degree_one_or_p K p n with hdeg | hdeg
  · obtain ⟨c, hc⟩ := actualStep_normalizedTrace_integral_of_degree_one K p n hdeg y
    refine ⟨algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_R K p n) d * c, ?_⟩
    rw [hc, map_mul]
    rfl
  · exact actualStep_normalizedTrace_fixed_denominator_of_degree_p K p n hdeg d hd y

theorem exists_uniform_actualStep_normalizedTrace_denominator :
    ∃ d : NT0133ActualStepNormalizedTraceBound_B K,
      d ≠ 0 ∧
      ∀ (n : ℕ) (y : NT0133ActualStepNormalizedTraceBound_C K p n),
        ∃ c : NT0133ActualStepNormalizedTraceBound_R K p n,
          algebraMap (NT0133ActualStepNormalizedTraceBound_B K) (NT0133ActualStepNormalizedTraceBound_F K p n) d *
            Algebra.normalizedTrace (NT0133ActualStepNormalizedTraceBound_F K p n) (NT0133ActualStepNormalizedTraceBound_E K p n) (y : NT0133ActualStepNormalizedTraceBound_E K p n) =
          algebraMap (NT0133ActualStepNormalizedTraceBound_R K p n) (NT0133ActualStepNormalizedTraceBound_F K p n) c := by
  obtain ⟨d, hd0, hd⟩ := exists_nonzero_fixed_base_different K p
  exact ⟨d, hd0, fun n y =>
    actualStep_normalizedTrace_fixed_denominator K p n d hd y⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualStepNormalizedTraceBound -/


/- BEGIN NT0133IntegralNormBridge: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
open scoped NNReal
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Valued K ℝ≥0 := NormedField.toValued

theorem base_isIntegral_norm_le_one {x : K}
    (hx : IsIntegral (baseIntegers K) x) : ‖x‖ ≤ 1 := by
  have h := (Valuation.valuationSubring.integers
    (NormedField.valuation (K := K))).isIntegral_iff_v_le_one.mp hx
  change ‖x‖₊ ≤ 1 at h
  exact_mod_cast h

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Valued (Completed K) ℝ≥0 := NormedField.toValued

theorem actual_isIntegral_completed_norm_le_one (n : ℕ)
    (x : actualCyclotomicField K p n)
    (hx : IsIntegral (baseIntegers K) x) :
    ‖(x : Completed K)‖ ≤ 1 := by
  have hcomp :
      ((algebraMap (ValuedFontaine.Integers (Completed K)) (Completed K)).comp
        (integersToCompleted K)) =
      ((actualCyclotomicField K p n).val.toRingHom.comp
        (algebraMap (baseIntegers K) (actualCyclotomicField K p n))) := by
    ext z
    exact integersToCompleted_coe K z
  have hint : IsIntegral (ValuedFontaine.Integers (Completed K))
      (x : Completed K) :=
    IsIntegral.map_of_comp_eq (integersToCompleted K)
      (actualCyclotomicField K p n).val.toRingHom
      hcomp hx
  have hv := (Valuation.valuationSubring.integers
    (NormedField.valuation (K := Completed K))).isIntegral_iff_v_le_one.mp hint
  change ‖(x : Completed K)‖₊ ≤ 1 at hv
  exact_mod_cast hv

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance nt0133IntegralBridge_algebra₁ (n : ℕ) : Algebra (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra

local instance nt0133IntegralBridge_finite₁ (n : ℕ) : FiniteDimensional
    (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (actualCyclotomicField K p (n + 2)) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K _ _

theorem actualStep_normalizedTrace_norm_bound_of_denominator
    (n : ℕ) (d : baseIntegers K) (hd0 : d ≠ 0)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K))
    (y : relativeActualCyclotomicIntegers K p (n + 2)) :
    ‖((Algebra.normalizedTrace
        (actualCyclotomicField K p (n + 1))
        (actualCyclotomicField K p (n + 2))
        (y : actualCyclotomicField K p (n + 2))) : Completed K)‖ ≤
      ‖(d : K)‖⁻¹ := by
  obtain ⟨c, hc⟩ := actualStep_normalizedTrace_fixed_denominator K p n d hd y
  have hcnorm := actual_isIntegral_completed_norm_le_one K p (n + 1)
    (c : actualCyclotomicField K p (n + 1)) c.2
  have hdK : (d : K) ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.mpr hdK
  have hmul : ‖(d : K)‖ *
      ‖((Algebra.normalizedTrace
        (actualCyclotomicField K p (n + 1))
        (actualCyclotomicField K p (n + 2))
        (y : actualCyclotomicField K p (n + 2))) : Completed K)‖ ≤ 1 := by
    have hh := congrArg (fun z : actualCyclotomicField K p (n + 1) =>
      (z : Completed K)) hc
    have hn : ‖((algebraMap (baseIntegers K)
        (actualCyclotomicField K p (n + 1)) d :
        actualCyclotomicField K p (n + 1)) : Completed K)‖ =
        ‖(d : K)‖ := by
      change ‖algebraMap K (Completed K) (d : K)‖ = _
      exact norm_algebraMap' (Completed K) (d : K)
    rw [← hn, ← norm_mul]
    have hh' : ((algebraMap (baseIntegers K)
        (actualCyclotomicField K p (n + 1)) d :
        actualCyclotomicField K p (n + 1)) : Completed K) *
        (((Algebra.normalizedTrace
          (actualCyclotomicField K p (n + 1))
          (actualCyclotomicField K p (n + 2))
          (y : actualCyclotomicField K p (n + 2))) :
          actualCyclotomicField K p (n + 1)) : Completed K) =
        (c : Completed K) := by simpa only [map_mul] using hh
    rw [hh']
    exact hcnorm
  rw [show ‖(d : K)‖⁻¹ = 1 / ‖(d : K)‖ by ring]
  apply (le_div_iff₀ hdn).mpr
  simpa only [mul_comm] using hmul

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance nt0133IntegralBridge_algebra₂ (n : ℕ) : Algebra (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra

local instance nt0133IntegralBridge_finite₂ (n : ℕ) : FiniteDimensional
    (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (actualCyclotomicField K p (n + 2)) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K _ _

theorem exists_uniform_actualStep_normalizedTrace_norm_bound :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ)
        (y : relativeActualCyclotomicIntegers K p (n + 2)),
      ‖((Algebra.normalizedTrace
          (actualCyclotomicField K p (n + 1))
          (actualCyclotomicField K p (n + 2))
          (y : actualCyclotomicField K p (n + 2))) : Completed K)‖ ≤ δ := by
  obtain ⟨d, hd0, hd⟩ := exists_nonzero_fixed_base_different K p
  have hdK : (d : K) ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  refine ⟨‖(d : K)‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hdK), ?_⟩
  intro n y
  exact actualStep_normalizedTrace_norm_bound_of_denominator K p n d hd0 hd y

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133IntegralNormBridge -/


/- BEGIN NT0133ActualAllPairNormBound: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualAllPairNormBound_B := baseIntegers K
private abbrev NT0133ActualAllPairNormBound_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualAllPairNormBound_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance : Module.IsTorsionFree (CoefficientRing K p) (NT0133ActualAllPairNormBound_B K) :=
  allPairUniformDenominator_torsionFree K p

theorem actualPairTrace_norm_bound_of_denominator
    (N : ℕ)
    (hstep : ∀ m, N ≤ m → (NT0133ActualAllPairNormBound_L K p m).relfinrank (NT0133ActualAllPairNormBound_L K p (m + 1)) = p)
    (d : NT0133ActualAllPairNormBound_B K) (hd0 : d ≠ 0)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (NT0133ActualAllPairNormBound_B K))
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) (y : NT0133ActualAllPairNormBound_R K p m) :
    ‖((actualPairTrace K p hnm (y : NT0133ActualAllPairNormBound_L K p m)) : Completed K)‖ ≤
      ‖(d : K)‖⁻¹ := by
  obtain ⟨c, hc⟩ := actualPairTrace_uniform_denominator K p N hstep
    d hd n m hn hnm y
  have hcnorm := actual_isIntegral_completed_norm_le_one K p (n + 1)
    (c : NT0133ActualAllPairNormBound_L K p n) c.2
  have hdK : (d : K) ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.mpr hdK
  have hmul : ‖(d : K)‖ *
      ‖((actualPairTrace K p hnm (y : NT0133ActualAllPairNormBound_L K p m)) : Completed K)‖ ≤ 1 := by
    have hh := congrArg (fun z : NT0133ActualAllPairNormBound_L K p n => (z : Completed K)) hc
    have hn' : ‖((algebraMap (NT0133ActualAllPairNormBound_B K) (NT0133ActualAllPairNormBound_L K p n) d : NT0133ActualAllPairNormBound_L K p n) : Completed K)‖ =
        ‖(d : K)‖ := by
      change ‖algebraMap K (Completed K) (d : K)‖ = _
      exact norm_algebraMap' (Completed K) (d : K)
    rw [← hn', ← norm_mul]
    have hh' : ((algebraMap (NT0133ActualAllPairNormBound_B K) (NT0133ActualAllPairNormBound_L K p n) d : NT0133ActualAllPairNormBound_L K p n) : Completed K) *
        ((actualPairTrace K p hnm (y : NT0133ActualAllPairNormBound_L K p m) : NT0133ActualAllPairNormBound_L K p n) : Completed K) =
          (c : Completed K) := by
      simpa only [map_mul] using hh
    rw [hh']
    exact hcnorm
  rw [show ‖(d : K)‖⁻¹ = 1 / ‖(d : K)‖ by ring]
  apply (le_div_iff₀ hdn).mpr
  simpa only [mul_comm] using hmul

theorem exists_uniform_actualPairTrace_norm_bound :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ y : NT0133ActualAllPairNormBound_R K p m,
        ‖((actualPairTrace K p hnm (y : NT0133ActualAllPairNormBound_L K p m)) : Completed K)‖ ≤ δ := by
  obtain ⟨N, hN⟩ := actualA_relfinrank_eventually_p K p
  obtain ⟨d, hd0, hd⟩ := exists_nonzero_fixed_base_different K p
  have hdK : (d : K) ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  refine ⟨N, ‖(d : K)‖⁻¹,
    inv_pos.mpr (norm_pos_iff.mpr hdK), ?_⟩
  intro n m hn hnm y
  have hstep (i : ℕ) (hi : N ≤ i) :
      (NT0133ActualAllPairNormBound_L K p i).relfinrank (NT0133ActualAllPairNormBound_L K p (i + 1)) = p := by
    have h := actualCyclotomicField_all_pair_relfinrank K p N hN i (i + 1)
      hi (Nat.le_succ i)
    simpa using h
  exact actualPairTrace_norm_bound_of_denominator K p N hstep
    d hd0 hd n m hn hnm y

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairNormBound -/


/- BEGIN NT0133UnitBallIntegral: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
open Polynomial

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

theorem isIntegral_baseIntegers_of_norm_le_one
    {E : Type*} [NormedField E] [NormedAlgebra K E]
    [Algebra.IsAlgebraic K E] (x : E) (hx : ‖x‖ ≤ 1) :
    IsIntegral (baseIntegers K) x := by
  let f : K[X] := minpoly K x
  have hfmonic : f.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hspec : spectralNorm K E x ≤ 1 := by
    rw [← NormedAlgebra.norm_eq_spectralNorm K x]
    exact hx
  have hcoeff : ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hfmonic).mp hspec
  have hrange : ∀ n : ℕ, f.coeff n ∈ (algebraMap (baseIntegers K) K).range := by
    intro n
    exact ⟨⟨f.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (baseIntegers K)[X],
      g.map (algebraMap (baseIntegers K) K) = f := by
    exact (Polynomial.mem_map_range
      (algebraMap (baseIntegers K) K)).mpr hrange
  have hgmonic : g.Monic := by
    rw [← hg] at hfmonic
    exact Polynomial.monic_of_injective
      (by
        intro a b h
        exact Subtype.ext h) hfmonic
  refine ⟨g, hgmonic, ?_⟩
  have hmin : f.aeval x = 0 := minpoly.aeval K x
  rw [← hg] at hmin
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_at_apply,
    Polynomial.eval₂_map] using hmin

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem actualCyclotomicField_isIntegral_of_norm_le_one (n : ℕ)
    (x : actualCyclotomicField K p (n + 2))
    (hx : ‖(x : Completed K)‖ ≤ 1) :
    IsIntegral (baseIntegers K) x := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (actualCyclotomicField K p (n + 2)) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  haveI : Algebra.IsAlgebraic K (actualCyclotomicField K p (n + 2)) :=
    Algebra.IsAlgebraic.of_finite K _
  apply isIntegral_baseIntegers_of_norm_le_one K x
  simpa using hx

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  change algebraMap (CoefficientRing K p) (baseIntegers K) r * x = 0 at h
  rcases mul_eq_zero.mp h with hr | hx
  · left
    have hr' : algebraMap (CoefficientRing K p) K r = 0 := by
      rw [IsScalarTower.algebraMap_apply (CoefficientRing K p) (baseIntegers K) K]
      simpa using congrArg (algebraMap (baseIntegers K) K) hr
    apply IsFractionRing.injective (CoefficientRing K p) (CoefficientField K p)
    apply (cohenCoefficientToBase K p).injective
    simpa only [map_zero, IsScalarTower.algebraMap_apply
      (CoefficientRing K p) (CoefficientField K p) K] using hr'
  · exact Or.inr hx

local instance nt0133UnitBall_algebra (n : ℕ) : Algebra (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) :=
  (actualCyclotomicFieldInclusion K p (n + 1)).toAlgebra

local instance nt0133UnitBall_finite (n : ℕ) : FiniteDimensional
    (actualCyclotomicField K p (n + 1))
    (actualCyclotomicField K p (n + 2)) := by
  haveI : NeZero (p ^ (n + 2)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (actualCyclotomicField K p (n + 2)) :=
    actualCyclotomicField_finiteDimensional K p (n + 2)
  exact Module.Finite.of_restrictScalars_finite K _ _

theorem actualStep_normalizedTrace_unit_ball_bound
    (n : ℕ) (d : baseIntegers K) (hd0 : d ≠ 0)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K))
    (x : actualCyclotomicField K p (n + 2))
    (hx : ‖(x : Completed K)‖ ≤ 1) :
    ‖((Algebra.normalizedTrace
        (actualCyclotomicField K p (n + 1))
        (actualCyclotomicField K p (n + 2)) x) : Completed K)‖ ≤
      ‖(d : K)‖⁻¹ := by
  let y : relativeActualCyclotomicIntegers K p (n + 2) :=
    ⟨x, actualCyclotomicField_isIntegral_of_norm_le_one K p n x hx⟩
  exact actualStep_normalizedTrace_norm_bound_of_denominator K p n d hd0 hd y

end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K]

theorem exists_uniform_base_norm_scaling :
    ∃ B : ℝ, 0 < B ∧ ∀ {E : Type*} [NormedField E] [NormedAlgebra K E]
      (z : E), z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖ := by
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt_one K
  have ht : t ≠ 0 := norm_pos_iff.mp ht0
  let B : ℝ := ‖t‖⁻¹
  have hB : 1 < B := one_lt_inv₀ ht0 |>.mpr ht1
  refine ⟨B, zero_lt_one.trans hB, ?_⟩
  intro E _ _ z hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨n, hnlo, hnhi⟩ := exists_mem_Ioc_zpow hzpos hB
  refine ⟨t ^ (-(n + 1)), zpow_ne_zero _ ht, ?_, ?_⟩
  · calc
      ‖z‖ ≤ B ^ (n + 1) := hnhi
      _ = ‖t ^ (-(n + 1))‖ := by
        rw [norm_zpow]
        simp only [B, zpow_neg, inv_zpow]
  · have hnorm : ‖t ^ (-(n + 1))‖ = B ^ (n + 1) := by
      rw [norm_zpow]
      simp only [B, zpow_neg, inv_zpow]
    rw [hnorm, zpow_add_one₀ (ne_of_gt (zero_lt_one.trans hB))]
    exact mul_le_mul_of_nonneg_right hnlo.le (zero_lt_one.trans hB).le |>.trans_eq
      (mul_comm _ _)

end
end LeanNTBench.PAdicHodge.GeneralBase



/- END NT0133UnitBallIntegral -/


/- BEGIN NT0133ActualLevelUnitBallIntegral: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem actualLevel_unitBall_integral (m : ℕ)
    (x : actualCyclotomicField K p (m + 1))
    (hx : ‖(x : Completed K)‖ ≤ 1) :
    IsIntegral (baseIntegers K) x :=
  by
    haveI : NeZero (p ^ (m + 1)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : FiniteDimensional K (actualCyclotomicField K p (m + 1)) :=
      actualCyclotomicField_finiteDimensional K p (m + 1)
    haveI : Algebra.IsAlgebraic K (actualCyclotomicField K p (m + 1)) :=
      Algebra.IsAlgebraic.of_finite K _
    apply isIntegral_baseIntegers_of_norm_le_one K x
    simpa using hx

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualLevelUnitBallIntegral -/


/- BEGIN NT0133ActualAllPairOperatorBound: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualAllPairOperatorBound_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualAllPairOperatorBound_R (n : ℕ) := relativeActualCyclotomicIntegers K p (n + 1)

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) :=
  allPairUniformDenominator_torsionFree K p

theorem actualPairTrace_unit_ball_bound (N : ℕ)
    (hstep : ∀ i, N ≤ i → (NT0133ActualAllPairOperatorBound_L K p i).relfinrank (NT0133ActualAllPairOperatorBound_L K p (i + 1)) = p)
    (d : baseIntegers K) (hd0 : d ≠ 0)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K))
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m)
    (x : NT0133ActualAllPairOperatorBound_L K p m) (hx : ‖(x : Completed K)‖ ≤ 1) :
    ‖((actualPairTrace K p hnm x : NT0133ActualAllPairOperatorBound_L K p n) : Completed K)‖ ≤
      ‖(d : K)‖⁻¹ := by
  have hint : IsIntegral (baseIntegers K) x :=
    actualLevel_unitBall_integral K p m x hx
  let y : NT0133ActualAllPairOperatorBound_R K p m := ⟨x, hint⟩
  exact actualPairTrace_norm_bound_of_denominator K p N hstep
    d hd0 hd n m hn hnm y

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairOperatorBound -/


/- BEGIN NT0133ActualAllPairOperator: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualAllPairOperator_L (n : ℕ) := actualCyclotomicField K p (n + 1)

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) :=
  allPairUniformDenominator_torsionFree K p

theorem actualPairTrace_operator_bound (N : ℕ)
    (hstep : ∀ i, N ≤ i → (NT0133ActualAllPairOperator_L K p i).relfinrank (NT0133ActualAllPairOperator_L K p (i + 1)) = p)
    (d : baseIntegers K) (hd0 : d ≠ 0)
    (hd : d ∈ differentIdeal (CoefficientRing K p) (baseIntegers K))
    (B : ℝ) (hB : 0 < B)
    (hscale : ∀ (m : ℕ) (z : NT0133ActualAllPairOperator_L K p m), z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖)
    (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) (x : NT0133ActualAllPairOperator_L K p m) :
    ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n)‖ ≤
      B * ‖(d : K)‖⁻¹ * ‖x‖ := by
  letI : Algebra (NT0133ActualAllPairOperator_L K p n) (NT0133ActualAllPairOperator_L K p m) :=
    (actualLevelInclusion K p hnm).toAlgebra
  letI : IsScalarTower K (NT0133ActualAllPairOperator_L K p n) (NT0133ActualAllPairOperator_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualAllPairOperator_L K p n) (NT0133ActualAllPairOperator_L K p m) :=
    Algebra.IsIntegral.tower_top K
  by_cases hx : x = 0
  · simp [hx, actualPairTrace_map_zero]
  obtain ⟨k, hk, hzk, hkz⟩ := hscale m x hx
  let kF : NT0133ActualAllPairOperator_L K p n := algebraMap K (NT0133ActualAllPairOperator_L K p n) k
  have hknorm : ‖kF‖ = ‖k‖ := by
    change ‖(kF : Completed K)‖ = ‖k‖
    change ‖algebraMap K (Completed K) k‖ = ‖k‖
    exact norm_algebraMap' (Completed K) k
  have hkF : kF ≠ 0 := by
    intro heq
    apply hk
    apply norm_eq_zero.mp
    rw [← hknorm, heq, norm_zero]
  have hkn : 0 < ‖kF‖ := norm_pos_iff.mpr hkF
  have hscaled : ‖(kF⁻¹ • x : NT0133ActualAllPairOperator_L K p m)‖ ≤ 1 := by
    have hsmul : ‖(kF⁻¹ • x : NT0133ActualAllPairOperator_L K p m)‖ = ‖kF‖⁻¹ * ‖x‖ := by
      change ‖((kF⁻¹ : NT0133ActualAllPairOperator_L K p n) : Completed K) * (x : Completed K)‖ = _
      rw [norm_mul]
      change ‖kF⁻¹‖ * ‖x‖ = _
      rw [norm_inv]
    rw [hsmul, hknorm]
    calc
      ‖k‖⁻¹ * ‖x‖ ≤ ‖k‖⁻¹ * ‖k‖ :=
        mul_le_mul_of_nonneg_left hzk (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)
  have hunit := actualPairTrace_unit_ball_bound K p N hstep d hd0 hd
    n m hn hnm (kF⁻¹ • x) (by simpa using hscaled)
  have hmap : actualPairTrace K p hnm (kF⁻¹ • x) =
      kF⁻¹ • actualPairTrace K p hnm x := by
    change Algebra.normalizedTrace (NT0133ActualAllPairOperator_L K p n) (NT0133ActualAllPairOperator_L K p m) (kF⁻¹ • x) = _
    exact map_smul (Algebra.normalizedTrace (NT0133ActualAllPairOperator_L K p n) (NT0133ActualAllPairOperator_L K p m)) _ _
  rw [hmap] at hunit
  have hTnorm : ‖((kF⁻¹ • actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n) : Completed K)‖ =
      ‖kF‖⁻¹ * ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n)‖ := by
    change ‖((kF⁻¹ : NT0133ActualAllPairOperator_L K p n) : Completed K) *
      ((actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n) : Completed K)‖ = _
    rw [norm_mul]
    change ‖kF⁻¹‖ * ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n)‖ = _
    rw [norm_inv]
  rw [hTnorm] at hunit
  have hTr : ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n)‖ ≤
      ‖kF‖ * ‖(d : K)‖⁻¹ := by
    calc
      _ = ‖kF‖ * (‖kF‖⁻¹ * ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperator_L K p n)‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkn), one_mul]
      _ ≤ ‖kF‖ * ‖(d : K)‖⁻¹ :=
        mul_le_mul_of_nonneg_left hunit hkn.le
  calc
    _ ≤ ‖kF‖ * ‖(d : K)‖⁻¹ := hTr
    _ = ‖k‖ * ‖(d : K)‖⁻¹ := by rw [hknorm]
    _ ≤ (B * ‖x‖) * ‖(d : K)‖⁻¹ :=
      mul_le_mul_of_nonneg_right hkz (inv_nonneg.mpr (norm_nonneg _))
    _ = B * ‖(d : K)‖⁻¹ * ‖x‖ := by ring

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairOperator -/


/- BEGIN NT0133ActualAllPairOperatorExistence: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualAllPairOperatorExistence_L (n : ℕ) := actualCyclotomicField K p (n + 1)

local instance : Module.IsTorsionFree (CoefficientRing K p) (baseIntegers K) :=
  allPairUniformDenominator_torsionFree K p

theorem exists_uniform_actualPairTrace_operator_bound :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133ActualAllPairOperatorExistence_L K p m,
        ‖(actualPairTrace K p hnm x : NT0133ActualAllPairOperatorExistence_L K p n)‖ ≤ C * ‖x‖ := by
  obtain ⟨N, hN⟩ := actualA_relfinrank_eventually_p K p
  obtain ⟨d, hd0, hd⟩ := exists_nonzero_fixed_base_different K p
  obtain ⟨B, hB, hscale⟩ := exists_uniform_base_norm_scaling K
  have hdK : (d : K) ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  have hstep (i : ℕ) (hi : N ≤ i) :
      (NT0133ActualAllPairOperatorExistence_L K p i).relfinrank (NT0133ActualAllPairOperatorExistence_L K p (i + 1)) = p := by
    have h := actualCyclotomicField_all_pair_relfinrank K p N hN i (i + 1)
      hi (Nat.le_succ i)
    simpa using h
  have hscale' : ∀ (m : ℕ) (z : NT0133ActualAllPairOperatorExistence_L K p m), z ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ ‖z‖ ≤ ‖k‖ ∧ ‖k‖ ≤ B * ‖z‖ := by
    intro m z hz
    exact hscale z hz
  refine ⟨N, B * ‖(d : K)‖⁻¹,
    mul_pos hB (inv_pos.mpr (norm_pos_iff.mpr hdK)), ?_⟩
  intro n m hn hnm x
  exact actualPairTrace_operator_bound K p N hstep d hd0 hd B hB hscale'
    n m hn hnm x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualAllPairOperatorExistence -/


/- BEGIN NT0133ActualCyclotomicUnion: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualCyclotomicUnion_L (n : ℕ) := actualCyclotomicField K p (n + 1)

def actualCyclotomicUnion : IntermediateField K (Completed K) :=
  ⨆ n : ℕ, NT0133ActualCyclotomicUnion_L K p n

theorem actualCyclotomicUnion_level_le (n : ℕ) :
    NT0133ActualCyclotomicUnion_L K p n ≤ actualCyclotomicUnion K p := by
  exact le_iSup (NT0133ActualCyclotomicUnion_L K p) n

theorem actualCyclotomicUnion_exists_level (x : actualCyclotomicUnion K p) :
    ∃ m : ℕ, (x : Completed K) ∈ NT0133ActualCyclotomicUnion_L K p m := by
  have hdir : Directed (· ≤ ·) (NT0133ActualCyclotomicUnion_L K p) := by
    intro i j
    exact ⟨max i j, actualLevel_mono K p (le_max_left i j),
      actualLevel_mono K p (le_max_right i j)⟩
  have hx : (x : Completed K) ∈ (⋃ n, (NT0133ActualCyclotomicUnion_L K p n : Set (Completed K))) := by
    rw [← IntermediateField.coe_iSup_of_directed hdir]
    exact x.property
  exact Set.mem_iUnion.mp hx

theorem actualCyclotomicUnion_exists_level_ge (n : ℕ)
    (x : actualCyclotomicUnion K p) :
    ∃ m : ℕ, n ≤ m ∧ (x : Completed K) ∈ NT0133ActualCyclotomicUnion_L K p m := by
  obtain ⟨j, hj⟩ := actualCyclotomicUnion_exists_level K p x
  exact ⟨max n j, le_max_left n j,
    actualLevel_mono K p (le_max_right n j) hj⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualCyclotomicUnion -/


/- BEGIN NT0133AmbientCompletedUnion: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

def actualCyclotomicUnionSubmodule : Submodule K (Completed K) :=
  (actualCyclotomicUnion K p).toSubalgebra.toSubmodule

def actualCyclotomicCompletedUnion : Submodule K (Completed K) :=
  (actualCyclotomicUnionSubmodule K p).topologicalClosure

theorem actualCyclotomicCompletedUnion_closed :
    IsClosed (actualCyclotomicCompletedUnion K p : Set (Completed K)) :=
  (actualCyclotomicUnionSubmodule K p).isClosed_topologicalClosure

def actualUnionEmbedding : actualCyclotomicUnion K p →ₗ[K]
    actualCyclotomicCompletedUnion K p := by
  let f : actualCyclotomicUnion K p →ₗ[K] Completed K :=
    ((actualCyclotomicUnion K p).toSubalgebra.toSubmodule).subtype
  exact f.codRestrict (actualCyclotomicCompletedUnion K p) (fun x => by
    apply subset_closure
    exact x.property)

theorem actualUnionEmbedding_coe (x : actualCyclotomicUnion K p) :
    ((actualUnionEmbedding K p x : actualCyclotomicCompletedUnion K p) :
      Completed K) = (x : Completed K) := rfl

theorem actualUnionEmbedding_dense :
    DenseRange (actualUnionEmbedding K p) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rw [closure_subtype]
  have hcoe : ((Subtype.val : actualCyclotomicCompletedUnion K p →
      Completed K) '' Set.range (actualUnionEmbedding K p)) =
      (actualCyclotomicUnionSubmodule K p : Set (Completed K)) := by
    ext z
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact a.property
    · intro hz
      let a : actualCyclotomicUnion K p := ⟨z, hz⟩
      exact ⟨actualUnionEmbedding K p a, ⟨a, rfl⟩, rfl⟩
  rw [hcoe]
  exact x.property

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133AmbientCompletedUnion -/


/- BEGIN NT0133ActualUnionTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualUnionTrace_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualUnionTrace_U := actualCyclotomicUnion K p

private instance NT0133ActualUnionTrace_actualUnionTrace_algebraic : Algebra.IsAlgebraic K (NT0133ActualUnionTrace_U K p) := by
  unfold NT0133ActualUnionTrace_U actualCyclotomicUnion
  apply IntermediateField.isAlgebraic_iSup
  intro i
  haveI : NeZero (p ^ (i + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133ActualUnionTrace_L K p i) :=
    actualCyclotomicField_finiteDimensional K p (i + 1)
  exact Algebra.IsAlgebraic.of_finite K _

def actualUnionTrace (n : ℕ) : NT0133ActualUnionTrace_U K p → NT0133ActualUnionTrace_L K p n := by
  letI : Algebra (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    (IntermediateField.inclusion (actualCyclotomicUnion_level_le K p n)).toAlgebra
  letI : IsScalarTower K (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    Algebra.IsIntegral.tower_top K
  exact fun x => Algebra.normalizedTrace (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) x

theorem actualUnionTrace_level (n m : ℕ) (hnm : n ≤ m) (x : NT0133ActualUnionTrace_L K p m) :
    actualUnionTrace K p n
      ((IntermediateField.inclusion (actualCyclotomicUnion_level_le K p m)) x) =
    actualPairTrace K p hnm x := by
  letI : Algebra (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) :=
    (actualLevelInclusion K p hnm).toAlgebra
  letI : IsScalarTower K (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) :=
    Algebra.IsIntegral.tower_top K
  letI : Algebra (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) :=
    (IntermediateField.inclusion (actualCyclotomicUnion_level_le K p m)).toAlgebra
  letI : IsScalarTower K (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) :=
    Algebra.IsIntegral.tower_top K
  letI : Algebra (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    (IntermediateField.inclusion (actualCyclotomicUnion_level_le K p n)).toAlgebra
  letI : IsScalarTower K (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p) :=
    Algebra.IsIntegral.tower_top K
  change Algebra.normalizedTrace (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_U K p)
    (algebraMap (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) x) =
    Algebra.normalizedTrace (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) x
  exact Algebra.normalizedTrace_algebraMap_apply (NT0133ActualUnionTrace_L K p n) (NT0133ActualUnionTrace_L K p m) (NT0133ActualUnionTrace_U K p) x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualUnionTrace -/


/- BEGIN NT0133ActualUnionTraceBound: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualUnionTraceBound_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualUnionTraceBound_U := actualCyclotomicUnion K p

theorem actualUnionTrace_norm_bound
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133ActualUnionTraceBound_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133ActualUnionTraceBound_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) (x : NT0133ActualUnionTraceBound_U K p) :
    ‖(actualUnionTrace K p n x : NT0133ActualUnionTraceBound_L K p n)‖ ≤ C * ‖x‖ := by
  obtain ⟨m, hnm, hm⟩ := actualCyclotomicUnion_exists_level_ge K p n x
  let y : NT0133ActualUnionTraceBound_L K p m := ⟨(x : Completed K), hm⟩
  have hxy : (IntermediateField.inclusion
      (actualCyclotomicUnion_level_le K p m)) y = x := Subtype.ext rfl
  rw [← hxy, actualUnionTrace_level K p n m hnm y]
  simpa using hpair n m hn hnm y

theorem exists_uniform_actualUnionTrace_norm_bound :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n, N ≤ n → ∀ x : NT0133ActualUnionTraceBound_U K p,
        ‖(actualUnionTrace K p n x : NT0133ActualUnionTraceBound_L K p n)‖ ≤ C * ‖x‖ := by
  obtain ⟨N, C, hC, hpair⟩ := exists_uniform_actualPairTrace_operator_bound K p
  exact ⟨N, C, hC, fun n hn x =>
    actualUnionTrace_norm_bound K p N C hpair n hn x⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualUnionTraceBound -/


/- BEGIN NT0133ActualUnionTraceContinuous: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualUnionTraceContinuous_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualUnionTraceContinuous_U := actualCyclotomicUnion K p

def actualUnionTraceLinear (n : ℕ) : NT0133ActualUnionTraceContinuous_U K p →ₗ[K] NT0133ActualUnionTraceContinuous_L K p n := by
  letI : Algebra (NT0133ActualUnionTraceContinuous_L K p n) (NT0133ActualUnionTraceContinuous_U K p) :=
    (IntermediateField.inclusion (actualCyclotomicUnion_level_le K p n)).toAlgebra
  letI : IsScalarTower K (NT0133ActualUnionTraceContinuous_L K p n) (NT0133ActualUnionTraceContinuous_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualUnionTraceContinuous_L K p n) (NT0133ActualUnionTraceContinuous_U K p) :=
    Algebra.IsIntegral.tower_top K
  exact (Algebra.normalizedTrace (NT0133ActualUnionTraceContinuous_L K p n) (NT0133ActualUnionTraceContinuous_U K p)).restrictScalars K

theorem actualUnionTraceLinear_apply (n : ℕ) (x : NT0133ActualUnionTraceContinuous_U K p) :
    actualUnionTraceLinear K p n x = actualUnionTrace K p n x := rfl

def actualUnionTraceContinuous
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133ActualUnionTraceContinuous_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133ActualUnionTraceContinuous_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) : NT0133ActualUnionTraceContinuous_U K p →L[K] NT0133ActualUnionTraceContinuous_L K p n :=
  (actualUnionTraceLinear K p n).mkContinuous C (by
    intro x
    rw [actualUnionTraceLinear_apply]
    exact actualUnionTrace_norm_bound K p N C hpair n hn x)

theorem actualUnionTraceContinuous_apply
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133ActualUnionTraceContinuous_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133ActualUnionTraceContinuous_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) (x : NT0133ActualUnionTraceContinuous_U K p) :
    actualUnionTraceContinuous K p N C hpair n hn x =
      actualUnionTrace K p n x := by
  change actualUnionTraceLinear K p n x = actualUnionTrace K p n x
  exact actualUnionTraceLinear_apply K p n x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualUnionTraceContinuous -/


/- BEGIN NT0133AmbientTraceProjector: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133AmbientTraceProjector_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133AmbientTraceProjector_U := actualCyclotomicUnion K p
private abbrev NT0133AmbientTraceProjector_W := actualCyclotomicCompletedUnion K p

local instance (n : ℕ) : IsUniformAddGroup (NT0133AmbientTraceProjector_L K p n) :=
  IsUniformInducing.isUniformAddGroup
    ((NT0133AmbientTraceProjector_L K p n).toSubalgebra.val.toRingHom.toAddMonoidHom)
    isUniformEmbedding_subtype_val.isUniformInducing
local instance : IsUniformAddGroup (NT0133AmbientTraceProjector_U K p) :=
  IsUniformInducing.isUniformAddGroup
    ((NT0133AmbientTraceProjector_U K p).toSubalgebra.val.toRingHom.toAddMonoidHom)
    isUniformEmbedding_subtype_val.isUniformInducing
local instance : IsUniformAddGroup (NT0133AmbientTraceProjector_W K p) :=
  IsUniformInducing.isUniformAddGroup
    ((NT0133AmbientTraceProjector_W K p).subtype.toAddMonoidHom)
    isUniformEmbedding_subtype_val.isUniformInducing

def actualAmbientTraceProjector
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133AmbientTraceProjector_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133AmbientTraceProjector_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) : NT0133AmbientTraceProjector_W K p →L[K] NT0133AmbientTraceProjector_L K p n := by
  haveI : NeZero (p ^ (n + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133AmbientTraceProjector_L K p n) :=
    actualCyclotomicField_finiteDimensional K p (n + 1)
  letI : CompleteSpace (NT0133AmbientTraceProjector_L K p n) := FiniteDimensional.complete K _
  exact @LinearMap.extendOfNorm K K (NT0133AmbientTraceProjector_U K p) (NT0133AmbientTraceProjector_W K p) (NT0133AmbientTraceProjector_L K p n)
    _ _ (RingHom.id K) _ _ _ _ _ _ _ _
    (FiniteDimensional.complete K (NT0133AmbientTraceProjector_L K p n))
    (actualUnionTraceLinear K p n) (actualUnionEmbedding K p)

theorem actualAmbientTraceProjector_coe
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133AmbientTraceProjector_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133AmbientTraceProjector_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) (x : NT0133AmbientTraceProjector_U K p) :
    actualAmbientTraceProjector K p N C hpair n hn
      (actualUnionEmbedding K p x) = actualUnionTrace K p n x := by
  haveI : NeZero (p ^ (n + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional K (NT0133AmbientTraceProjector_L K p n) :=
    actualCyclotomicField_finiteDimensional K p (n + 1)
  letI : CompleteSpace (NT0133AmbientTraceProjector_L K p n) := FiniteDimensional.complete K _
  change (@LinearMap.extendOfNorm K K (NT0133AmbientTraceProjector_U K p) (NT0133AmbientTraceProjector_W K p) (NT0133AmbientTraceProjector_L K p n)
    _ _ (RingHom.id K) _ _ _ _ _ _ _ _
    (FiniteDimensional.complete K (NT0133AmbientTraceProjector_L K p n))
    (actualUnionTraceLinear K p n) (actualUnionEmbedding K p))
      (actualUnionEmbedding K p x) = _
  rw [@LinearMap.extendOfNorm_eq K K (NT0133AmbientTraceProjector_U K p) (NT0133AmbientTraceProjector_W K p) (NT0133AmbientTraceProjector_L K p n)
    _ _ (RingHom.id K) _ _ _ _ _ _ _ _
    (FiniteDimensional.complete K (NT0133AmbientTraceProjector_L K p n))
    (actualUnionTraceLinear K p n) (actualUnionEmbedding K p)
    (actualUnionEmbedding_dense K p)
    ⟨C, by intro y; simpa only [actualUnionEmbedding_coe] using
      actualUnionTrace_norm_bound K p N C hpair n hn y⟩ x]
  exact actualUnionTraceLinear_apply K p n x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133AmbientTraceProjector -/


/- BEGIN NT0133SemilinearNormalizedTrace: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

/-- Normalized trace is equivariant under a field automorphism preserving the
base field. -/
theorem normalizedTrace_semilinear
    {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] [CharZero F]
    (σ : E ≃ₐ[K] E) (τ : F ≃ₐ[K] F)
    (hcompat : ∀ x : F, σ (algebraMap F E x) = algebraMap F E (τ x))
    (x : E) :
    Algebra.normalizedTrace F E (σ x) = τ (Algebra.normalizedTrace F E x) := by
  let m := minpoly F x
  have hm : m.map τ.toRingEquiv = minpoly F (σ x) := by
    have hc : (algebraMap F E).comp τ.toRingEquiv =
        (σ.toRingEquiv : E →+* E).comp (algebraMap F E) := by
      ext y
      exact (hcompat y).symm
    exact minpoly.map_eq_of_equiv_equiv hc x
  rw [Algebra.normalizedTrace_minpoly,
      Algebra.normalizedTrace_minpoly, ← hm]
  simp only [Polynomial.natDegree_map, Polynomial.nextCoeff_map_eq,
    smul_eq_mul, map_neg, map_mul]
  change ((m.natDegree : F)⁻¹) * -(τ m.nextCoeff) =
    τ ((m.natDegree : F)⁻¹) * -(τ m.nextCoeff)
  congr 1
  rw [map_inv₀, map_natCast]

end LeanNTBench.PAdicHodge


/- END NT0133SemilinearNormalizedTrace -/


/- BEGIN NT0133ActualPairTraceEquivariant: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualPairTraceEquivariant_L (n : ℕ) := actualCyclotomicField K p (n + 1)

local instance nt0133PairEquiv_normal (n : ℕ) : Normal K (NT0133ActualPairTraceEquivariant_L K p n) := by
  haveI : NeZero (p ^ (n + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : IsGalois K (NT0133ActualPairTraceEquivariant_L K p n) :=
    IsCyclotomicExtension.isGalois {p ^ (n + 1)} K _
  exact IsGalois.to_normal

theorem actualPairTrace_equivariant
    {n m : ℕ} (h : n ≤ m)
    (σ : NT0133ActualPairTraceEquivariant_L K p m ≃ₐ[K] NT0133ActualPairTraceEquivariant_L K p m) (x : NT0133ActualPairTraceEquivariant_L K p m) :
    letI : Algebra (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) := (actualLevelInclusion K p h).toAlgebra
    actualPairTrace K p h (σ x) =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := NT0133ActualPairTraceEquivariant_L K p m) (NT0133ActualPairTraceEquivariant_L K p n) σ)
        (actualPairTrace K p h x) := by
  letI : Algebra (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) := (actualLevelInclusion K p h).toAlgebra
  letI : IsScalarTower K (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) :=
    Algebra.IsIntegral.tower_top K
  let τ := AlgEquiv.restrictNormalHom (F := K) (K₁ := NT0133ActualPairTraceEquivariant_L K p m) (NT0133ActualPairTraceEquivariant_L K p n) σ
  have hc (y : NT0133ActualPairTraceEquivariant_L K p n) :
      σ (algebraMap (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) y) =
        algebraMap (NT0133ActualPairTraceEquivariant_L K p n) (NT0133ActualPairTraceEquivariant_L K p m) (τ y) := by
    exact (AlgEquiv.restrictNormal_commutes σ (NT0133ActualPairTraceEquivariant_L K p n) y).symm
  exact LeanNTBench.PAdicHodge.normalizedTrace_semilinear σ τ hc x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualPairTraceEquivariant -/


/- BEGIN NT0133AxLemma2Scratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge
noncomputable section

/-! The coefficient estimate below is inlined from the earlier
`NT0133AxRootCoefficient` proof by the NT-0133 contributors. -/

private theorem NT0133AxLemma2Scratch_norm_finset_sum_le {C α : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C] [DecidableEq α]
    (s : Finset α) (f : α → C) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem norm_esymm_roots_le {C ι : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fintype ι] [DecidableEq ι]
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (n : ℕ) :
    ‖∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, z i‖ ≤ r ^ n := by
  apply NT0133AxLemma2Scratch_norm_finset_sum_le (Finset.univ.powersetCard n)
    (fun s => ∏ i ∈ s, z i) (pow_nonneg hr n)
  intro s hs
  have hcard : s.card = n := (Finset.mem_powersetCard.mp hs).2
  calc
    ‖∏ i ∈ s, z i‖ = ∏ i ∈ s, ‖z i‖ := norm_prod _ _
    _ ≤ ∏ _i ∈ s, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hz i)
    _ = r ^ n := by rw [Finset.prod_const, hcard]

theorem norm_split_polynomial_coeff_le {C ι : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fintype ι] [DecidableEq ι]
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ‖((Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod).coeff k‖ ≤
      r ^ (Fintype.card ι - k) := by
  let s : Multiset C := Finset.univ.val.map z
  have hs : s.card = Fintype.card ι := by simp [s]
  have hcoeff := Multiset.prod_X_sub_C_coeff s (hs ▸ hk)
  have hmap : (s.map fun t => Polynomial.X - Polynomial.C t).prod =
      (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod := by
    simp only [s, Multiset.map_map]
    rfl
  rw [← hmap, hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hs, Finset.esymm_map_val]
  exact norm_esymm_roots_le z r hr hz (Fintype.card ι - k)

variable {C ι : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [IsAlgClosed C] [Fintype ι] [DecidableEq ι]

private theorem NT0133AxLemma2Scratch_norm_multiset_product (s : Multiset C) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih, norm_mul]

private theorem NT0133AxLemma2Scratch_exists_small_factor_of_norm_prod_le
    (s : Multiset C) (hs : s ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (hprod : ‖s.prod‖ ≤ r ^ s.card) :
    ∃ x ∈ s, ‖x‖ ≤ r := by
  by_contra h
  have hlarge : ∀ x ∈ s, r < ‖x‖ := by
    intro x hx
    exact lt_of_not_ge (by intro hle; exact h ⟨x, hx, hle⟩)
  have hnorm := NT0133AxLemma2Scratch_norm_multiset_product s
  by_cases hr0 : r = 0
  · have hpos : 0 < (s.map norm).prod := by
      apply Multiset.prod_pos
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hr0 ▸ hlarge x hx
    rw [hnorm, hr0, zero_pow (Nat.ne_of_gt (Multiset.card_pos.mpr hs))] at hprod
    exact (not_le_of_gt hpos) hprod
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hstrict : (s.map fun _ => r).prod < (s.map norm).prod :=
      Multiset.prod_map_lt_prod_map hs (fun _ => r) norm
        (fun _ _ => hrpos) hlarge
    have hpow : (s.map fun _ => r).prod = r ^ s.card := by simp
    exact (not_le_of_gt (hpow ▸ (hnorm ▸ hstrict))) hprod

theorem exists_root_norm_le_of_top_coeff_unit
    (g : Polynomial C) (n : ℕ) (hn : 0 < n)
    (hdeg : g.natDegree = n) (htop : ‖g.leadingCoeff‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hconst : ‖g.coeff 0‖ ≤ r ^ n) :
    ∃ x : C, g.IsRoot x ∧ ‖x‖ ≤ r := by
  have hcard : g.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hroots : g.roots ≠ 0 := by
    intro hz
    have : g.roots.card = 0 := by rw [hz]; rfl
    omega
  have hprod : ‖g.roots.prod‖ ≤ r ^ g.roots.card := by
    have heq := (IsAlgClosed.splits g).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, htop, one_mul] at hconst
    simpa only [hcard] using hconst
  obtain ⟨x, hx, hsmall⟩ :=
    NT0133AxLemma2Scratch_exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
  exact ⟨x, (Polynomial.mem_roots (by
    intro hg
    have : g.natDegree = 0 := by simp [hg]
    omega)).mp hx, hsmall⟩

theorem exists_root_norm_le_of_coeff_bound
    (g : Polynomial C) (n : ℕ) (hn : 0 < n)
    (hdeg : g.natDegree = n) (htop : 0 < ‖g.leadingCoeff‖)
    (r : ℝ) (hr : 0 ≤ r)
    (hconst : ‖g.coeff 0‖ ≤ ‖g.leadingCoeff‖ * r ^ n) :
    ∃ x : C, g.IsRoot x ∧ ‖x‖ ≤ r := by
  have hcard : g.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hroots : g.roots ≠ 0 := by
    intro hz
    have : g.roots.card = 0 := by rw [hz]; rfl
    omega
  have hprod : ‖g.roots.prod‖ ≤ r ^ g.roots.card := by
    have heq := (IsAlgClosed.splits g).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] at hconst
    have h := (mul_le_mul_iff_of_pos_left htop).mp hconst
    simpa only [hcard] using h
  obtain ⟨x, hx, hsmall⟩ :=
    NT0133AxLemma2Scratch_exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
  exact ⟨x, (Polynomial.mem_roots (by
    intro hg
    have : g.natDegree = 0 := by simp [hg]
    omega)).mp hx, hsmall⟩

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge

/-- Hasse differentiation commutes with translation. -/
theorem hasseDeriv_taylor {C : Type*} [CommRing C]
    (a : C) (f : Polynomial C) (q : ℕ) :
    Polynomial.hasseDeriv q (Polynomial.taylor a f) =
      Polynomial.taylor a (Polynomial.hasseDeriv q f) := by
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff,
    Polynomial.taylor_coeff]
  have hcomp := Polynomial.hasseDeriv_comp (R := C) n q
  have happly := congrArg (fun T : Polynomial C →ₗ[C] Polynomial C =>
    (T f).eval a) hcomp
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    Polynomial.eval_smul] at happly
  rw [happly, Nat.add_comm]
  simp only [nsmul_eq_mul]
  rw [Nat.choose_symm_add]

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge

/-- The binomial coefficient used in Ax's Lemma 2 has p-adic unit norm:
the integer below is prime to p by Lucas's congruence. -/
theorem prime_not_dvd_choose_power_factor {p e d₁ : ℕ} (hp : p.Prime)
    (hd₁ : ¬ p ∣ d₁) :
    ¬ p ∣ (p ^ e * d₁).choose (p ^ e) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmod : (p ^ e * d₁).choose (p ^ e) ≡ d₁ [MOD p] := by
    simpa only [mul_one, Nat.choose_one_right] using
      (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e)
        (a := d₁) (b := 1))
  intro hd
  exact hd₁ (Nat.modEq_zero_iff_dvd.mp
    (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem norm_natCast_eq_one_of_prime_not_dvd
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p m : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hnot : ¬ p ∣ m) : ‖(m : C)‖ = 1 := by
  have hle : ‖(m : C)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one C m
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnot
  have hbezInt : (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m = 1 := by
    rw [← Nat.gcd_eq_gcd_ab p m, hcop.gcd_eq_one]
    rfl
  have hbez : ((p.gcdA m : ℤ) : C) * (p : C) +
      ((p.gcdB m : ℤ) : C) * (m : C) = 1 := by
    have hcast := congrArg (fun z : ℤ => (z : C)) hbezInt
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      mul_comm] using hcast
  by_contra hne
  have hlt : ‖(m : C)‖ < 1 := lt_of_le_of_ne hle hne
  have ha : ‖((p.gcdA m : ℤ) : C) * (p : C)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one C _)) hpnorm
  have hb : ‖((p.gcdB m : ℤ) : C) * (m : C)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one C _)) hlt
  have hone : ‖((p.gcdA m : ℤ) : C) * (p : C) +
      ((p.gcdB m : ℤ) : C) * (m : C)‖ < 1 :=
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  rw [hbez, norm_one] at hone
  exact (lt_irrefl 1) hone

theorem norm_choose_power_factor_eq_one
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p e d₁ : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd₁ : ¬ p ∣ d₁) :
    ‖(((p ^ e * d₁).choose (p ^ e) : ℕ) : C)‖ = 1 :=
  norm_natCast_eq_one_of_prime_not_dvd hp hpnorm
    (prime_not_dvd_choose_power_factor hp hd₁)

private theorem NT0133AxLemma2Scratch_pow_succ_sub_one_eq (p k : ℕ) (hp : 0 < p) :
    p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
  have hq : 0 < p ^ k := pow_pos hp _
  have hpq : p ≤ p * p ^ k := by
    calc
      p = p * 1 := by simp
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p hq
  rw [pow_succ, Nat.mul_comm, Nat.mul_sub_left_distrib]
  omega

theorem choose_pow_sub_one_modEq_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1) - 1).choose (p ^ k - 1) ≡ 1 [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simpa using (Nat.ModEq.refl (n := p) 1)
  | succ k ih =>
      have hlarge := NT0133AxLemma2Scratch_pow_succ_sub_one_eq p (k + 1) hp.pos
      have hsmall := NT0133AxLemma2Scratch_pow_succ_sub_one_eq p k hp.pos
      rw [show k + 1 + 1 = (k + 1) + 1 by rfl, hsmall, hlarge]
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := p * (p ^ (k + 1) - 1) + (p - 1))
        (k := p * (p ^ k - 1) + (p - 1))
      have hpl : p - 1 < p := Nat.sub_lt hp.pos (by omega)
      have hred :
          (p * (p ^ (k + 1) - 1) + (p - 1)).choose
            (p * (p ^ k - 1) + (p - 1)) ≡
          (p ^ (k + 1) - 1).choose (p ^ k - 1) [MOD p] := by
        simpa [Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div hp.pos,
          Nat.mod_eq_of_lt hpl, Nat.div_eq_of_lt hpl,
          Nat.choose_self] using hmod
      exact hred.trans ih

theorem choose_pow_succ_pow_eq_prime_mul {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).choose (p ^ k) =
      p * (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
  have hq : 0 < p ^ k := pow_pos hp.pos _
  have hD : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have h := Nat.add_one_mul_choose_eq (p ^ (k + 1) - 1) (p ^ k - 1)
  rw [Nat.sub_add_cancel hD, Nat.sub_add_cancel hq] at h
  apply Nat.mul_left_cancel hq
  calc
    p ^ k * (p ^ (k + 1)).choose (p ^ k) =
        (p ^ (k + 1)).choose (p ^ k) * p ^ k := by ring
    _ = (p ^ k * p) * (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
      simpa only [pow_succ] using h.symm
    _ = p ^ k * (p * (p ^ (k + 1) - 1).choose (p ^ k - 1)) := by ring

theorem norm_choose_pow_succ_pow_eq_norm_prime
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1) (k : ℕ) :
    ‖(((p ^ (k + 1)).choose (p ^ k) : ℕ) : C)‖ = ‖(p : C)‖ := by
  have hnot : ¬ p ∣ (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
    intro hd
    have hmod := choose_pow_sub_one_modEq_one hp k
    have hzero := Nat.modEq_zero_iff_dvd.mpr hd
    have hone : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
    exact hp.not_dvd_one hone
  rw [choose_pow_succ_pow_eq_prime_mul hp k, Nat.cast_mul, norm_mul,
    norm_natCast_eq_one_of_prime_not_dvd hp hpnorm hnot, mul_one]

theorem exists_radius_for_scaled_power
    (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) :
    ∃ R : ℝ, 0 ≤ R ∧ u * R ^ n = r ^ n := by
  let t : ℝ := u ^ ((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htn : t ^ n = u := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    rw [inv_mul_cancel₀ hnreal, Real.rpow_one]
  refine ⟨r / t, div_nonneg hr ht.le, ?_⟩
  rw [div_pow, ← htn]
  field_simp

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section

variable {C ι : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [IsAlgClosed C] [CharZero C] [Fintype ι] [DecidableEq ι]

private theorem NT0133AxLemma2Scratch_hasseDeriv_split_top_coeff (z : ι → C) (q : ℕ)
    (hq : q ≤ Fintype.card ι) :
    (Polynomial.hasseDeriv q
      (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))).coeff
        (Fintype.card ι - q) = ((Fintype.card ι).choose q : C) := by
  rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hq]
  have hm := Polynomial.monic_prod_X_sub_C z Finset.univ
  have hd := Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hd' : (∏ i : ι, (Polynomial.X - Polynomial.C (z i))).natDegree =
      Fintype.card ι := by simpa using hd
  rw [← hd', Polynomial.coeff_natDegree, hm.leadingCoeff, mul_one]

private theorem NT0133AxLemma2Scratch_norm_hasseDeriv_split_constant_le
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ‖(Polynomial.hasseDeriv q
      (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))).coeff 0‖ ≤
      r ^ (Fintype.card ι - q) := by
  simpa only [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul] using norm_split_polynomial_coeff_le z r hr hz q hq

/-- Ax's derivative-root disk lemma, centered at zero. The arithmetic
condition on the binomial coefficient is isolated from the norm argument. -/
theorem exists_hasseDeriv_root_norm_le
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ)
    (hq : q < Fintype.card ι)
    (hchoose : ‖((Fintype.card ι).choose q : C)‖ = 1) :
    ∃ x : C,
      (Polynomial.hasseDeriv q
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ r := by
  let g : Polynomial C := Polynomial.hasseDeriv q
    (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))
  have hdeg0 : (∏ i : ι, ((Polynomial.X : Polynomial C) -
      Polynomial.C (z i))).natDegree = Fintype.card ι := by
    exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hdeg : g.natDegree = Fintype.card ι - q := by
    exact (Polynomial.natDegree_hasseDeriv _ _).trans (congrArg (· - q) hdeg0)
  have htop : ‖g.leadingCoeff‖ = 1 := by
    rw [← Polynomial.coeff_natDegree, hdeg]
    exact (congrArg norm (NT0133AxLemma2Scratch_hasseDeriv_split_top_coeff z q hq.le)).trans hchoose
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    NT0133AxLemma2Scratch_norm_hasseDeriv_split_constant_le z r hr hz q hq.le
  exact exists_root_norm_le_of_top_coeff_unit g _ (Nat.sub_pos_of_lt hq)
    hdeg htop r hr hconst

/-- The quantitative form used for Ax's p-power case. -/
theorem exists_hasseDeriv_root_norm_le_scaled
    (z : ι → C) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ) (hq : q < Fintype.card ι)
    (hchoose : 0 < ‖((Fintype.card ι).choose q : C)‖)
    (hscale : r ^ (Fintype.card ι - q) ≤
      ‖((Fintype.card ι).choose q : C)‖ * R ^ (Fintype.card ι - q)) :
    ∃ x : C,
      (Polynomial.hasseDeriv q
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ R := by
  let g : Polynomial C := Polynomial.hasseDeriv q
    (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))
  have hdeg0 : (∏ i : ι, ((Polynomial.X : Polynomial C) -
      Polynomial.C (z i))).natDegree = Fintype.card ι :=
    Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hdeg : g.natDegree = Fintype.card ι - q :=
    (Polynomial.natDegree_hasseDeriv _ _).trans (congrArg (· - q) hdeg0)
  have htop : ‖g.leadingCoeff‖ = ‖((Fintype.card ι).choose q : C)‖ := by
    rw [← Polynomial.coeff_natDegree, hdeg,
      NT0133AxLemma2Scratch_hasseDeriv_split_top_coeff z q hq.le]
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    NT0133AxLemma2Scratch_norm_hasseDeriv_split_constant_le z r hr hz q hq.le
  exact exists_root_norm_le_of_coeff_bound g _ (Nat.sub_pos_of_lt hq)
    hdeg (htop ▸ hchoose) R hR (hconst.trans (htop.symm ▸ hscale))

theorem exists_hasseDeriv_root_norm_le_prime_power
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (p e d₁ : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ e * d₁) (hd₁ : 1 < d₁)
    (hcop : ¬ p ∣ d₁) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ e)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ r := by
  have hq : p ^ e < Fintype.card ι := by
    rw [hd]
    calc
      p ^ e = p ^ e * 1 := by simp
      _ < p ^ e * d₁ := Nat.mul_lt_mul_of_pos_left hd₁ (pow_pos hp.pos _)
  exact exists_hasseDeriv_root_norm_le z r hr hz (p ^ e) hq
    (hd ▸ norm_choose_power_factor_eq_one hp hpnorm hcop)

theorem exists_hasseDeriv_root_in_disk_prime_power
    (z : ι → C) (a : C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i - a‖ ≤ r) (p e d₁ : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ e * d₁) (hd₁ : 1 < d₁)
    (hcop : ¬ p ∣ d₁) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ e)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x - a‖ ≤ r := by
  obtain ⟨y, hyroot, hybound⟩ :=
    exists_hasseDeriv_root_norm_le_prime_power (fun i => z i - a)
      r hr hz p e d₁ hp hpnorm hd hd₁ hcop
  let f : Polynomial C := ∏ i : ι, (Polynomial.X - Polynomial.C (z i))
  have hcenter : Polynomial.taylor a f =
      ∏ i : ι, (Polynomial.X - Polynomial.C (z i - a)) := by
    change (Polynomial.taylorAlgHom a) f = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Polynomial.taylor a (Polynomial.X - Polynomial.C (z i)) =
      Polynomial.X - Polynomial.C (z i - a)
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    ring
  refine ⟨y + a, ?_, by simpa only [add_sub_cancel_right] using hybound⟩
  have hcomm := hasseDeriv_taylor a f (p ^ e)
  rw [hcenter] at hcomm
  have hzero : (Polynomial.taylor a
      (Polynomial.hasseDeriv (p ^ e) f)).eval y = 0 := by
    rw [← hcomm]
    exact hyroot
  rw [Polynomial.taylor_eval] at hzero
  exact hzero

theorem exists_hasseDeriv_root_norm_le_p_power_scaled
    (z : ι → C) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1))
    (hscale : r ^ (p ^ (k + 1) - p ^ k) ≤
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k)) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ k)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ R := by
  have hq : p ^ k < Fintype.card ι := by
    rw [hd, pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hchoose : 0 < ‖((Fintype.card ι).choose (p ^ k) : C)‖ := by
    rw [hd, norm_choose_pow_succ_pow_eq_norm_prime hp hpnorm k]
    exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact exists_hasseDeriv_root_norm_le_scaled z r R hr hR hz (p ^ k)
    hq hchoose (by simpa only [hd,
      norm_choose_pow_succ_pow_eq_norm_prime hp hpnorm k] using hscale)

/-- Ax's p-power derivative-root reduction, with the enlarged radius
characterized exactly by a power identity. -/
theorem exists_hasseDeriv_root_p_power
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ x : C,
        (Polynomial.hasseDeriv (p ^ k)
          (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
        ‖x‖ ≤ R := by
  have hq : p ^ k < p ^ (k + 1) := by
    rw [pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hu : 0 < ‖(p : C)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨R, hR, hscale⟩ :=
    exists_radius_for_scaled_power ‖(p : C)‖ r hu hr
      (p ^ (k + 1) - p ^ k) (Nat.sub_pos_of_lt hq)
  exact ⟨R, hR, hscale,
    exists_hasseDeriv_root_norm_le_p_power_scaled z r R hr hR hz p k hp hpnorm
      hd hscale.ge⟩

theorem exists_hasseDeriv_root_in_disk_p_power
    (z : ι → C) (a : C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i - a‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ x : C,
        (Polynomial.hasseDeriv (p ^ k)
          (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
        ‖x - a‖ ≤ R := by
  obtain ⟨R, hR, hscale, y, hyroot, hybound⟩ :=
    exists_hasseDeriv_root_p_power (fun i => z i - a) r hr hz p k hp hpnorm hd
  let f : Polynomial C := ∏ i : ι, (Polynomial.X - Polynomial.C (z i))
  have hcenter : Polynomial.taylor a f =
      ∏ i : ι, (Polynomial.X - Polynomial.C (z i - a)) := by
    change (Polynomial.taylorAlgHom a) f = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Polynomial.taylor a (Polynomial.X - Polynomial.C (z i)) =
      Polynomial.X - Polynomial.C (z i - a)
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    ring
  refine ⟨R, hR, hscale, y + a, ?_, by simpa only [add_sub_cancel_right] using hybound⟩
  have hcomm := hasseDeriv_taylor a f (p ^ k)
  rw [hcenter] at hcomm
  have hzero : (Polynomial.taylor a
      (Polynomial.hasseDeriv (p ^ k) f)).eval y = 0 := by
    rw [← hcomm]
    exact hyroot
  rw [Polynomial.taylor_eval] at hzero
  exact hzero

end
end LeanNTBench.PAdicHodge


namespace LeanNTBench.PAdicHodge

/-- The source derivative remains defined over the base field. -/
theorem map_hasseDeriv {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : Polynomial R) (q : ℕ) :
    (Polynomial.hasseDeriv q f).map φ = Polynomial.hasseDeriv q (f.map φ) := by
  ext n
  simp only [Polynomial.coeff_map, Polynomial.hasseDeriv_coeff, map_mul,
    map_natCast]

/-- A root of a nonzero Hasse derivative has smaller minimal-polynomial degree. -/
theorem minpoly_natDegree_le_of_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hq : q < f.natDegree)
    (hroot : Polynomial.aeval β (Polynomial.hasseDeriv q f) = 0) :
    (minpoly K β).natDegree ≤ f.natDegree - q := by
  have hdeg : (Polynomial.hasseDeriv q f).natDegree = f.natDegree - q :=
    Polynomial.natDegree_hasseDeriv f q
  have hnz : Polynomial.hasseDeriv q f ≠ 0 := by
    intro hz
    have : (Polynomial.hasseDeriv q f).natDegree = 0 := by simp [hz]
    omega
  have hle : (minpoly K β).natDegree ≤ (Polynomial.hasseDeriv q f).natDegree :=
    Polynomial.natDegree_le_of_degree_le
      ((minpoly.degree_le_of_ne_zero K β hnz hroot).trans
        (Polynomial.degree_le_natDegree (p := Polynomial.hasseDeriv q f)))
  simpa only [hdeg] using hle

theorem minpoly_natDegree_le_of_mapped_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hq : q < f.natDegree)
    (hroot : (Polynomial.hasseDeriv q (f.map (algebraMap K L))).IsRoot β) :
    (minpoly K β).natDegree ≤ f.natDegree - q := by
  apply minpoly_natDegree_le_of_hasseDeriv_root f q β hq
  rw [← Polynomial.eval_map_algebraMap, map_hasseDeriv]
  exact hroot

theorem minpoly_natDegree_lt_of_mapped_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hqpos : 0 < q) (hq : q < f.natDegree)
    (hroot : (Polynomial.hasseDeriv q (f.map (algebraMap K L))).IsRoot β) :
    (minpoly K β).natDegree < f.natDegree := by
  exact lt_of_le_of_lt
    (minpoly_natDegree_le_of_mapped_hasseDeriv_root f q β hq hroot)
    (Nat.sub_lt (lt_trans hqpos hq) hqpos)

theorem mapped_polynomial_root_galois_stable
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : Polynomial K) (β : L) (σ : L ≃ₐ[K] L)
    (hroot : (f.map (algebraMap K L)).IsRoot β) :
    (f.map (algebraMap K L)).IsRoot (σ β) := by
  have hzero : Polynomial.aeval β f = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact hroot
  have hcomp : (algebraMap K L).comp (RingHom.id K) =
      σ.toRingHom.comp (algebraMap K L) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    exact (σ.commutes x).symm
  have hmap := Polynomial.map_aeval_eq_aeval_map
    (φ := RingHom.id K) (ψ := σ.toRingHom) hcomp f β
  simp only [Polynomial.map_id] at hmap
  rw [hzero, map_zero] at hmap
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  exact hmap.symm

/-- A closed ultrametric disk containing the orbit of its center also
contains the orbit of every point in that disk. -/
theorem orbit_radius_le_of_center_radius
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (σ : C ≃+ C) (hσ : Isometry σ) (α β : C) (r : ℝ)
    (hα : dist α (σ α) ≤ r) (hβ : dist α β ≤ r) :
    dist β (σ β) ≤ r := by
  calc
    dist β (σ β) ≤ max (dist β α) (dist α (σ β)) :=
      dist_triangle_max β α (σ β)
    _ ≤ max (dist β α) (max (dist α (σ α)) (dist (σ α) (σ β))) := by
      exact max_le_max le_rfl (dist_triangle_max α (σ α) (σ β))
    _ ≤ r := by
      rw [hσ.dist_eq]
      exact max_le (dist_comm α β ▸ hβ) (max_le hα hβ)

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge.GeneralBase

theorem algebraic_orbit_radius_le_of_center_radius
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (α β : Algebraic K) (r : ℝ)
    (hα : dist α (σ α) ≤ r) (hβ : dist α β ≤ r) :
    dist β (σ β) ≤ r :=
  orbit_radius_le_of_center_radius σ.toAddEquiv
    (galois_isometry K σ) α β r hα hβ

theorem minpoly_conjugate_product_and_disk
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ (_ : Fintype (ConjRootClass.mk K a).carrier),
      (minpoly K a).map (algebraMap K (Algebraic K)) =
        ∏ i : (ConjRootClass.mk K a).carrier,
          (Polynomial.X - Polynomial.C (i : Algebraic K)) ∧
      (∀ i : (ConjRootClass.mk K a).carrier, dist a (i : Algebraic K) ≤ r) := by
  letI : Normal K (Algebraic K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let c : ConjRootClass K (Algebraic K) := ConjRootClass.mk K a
  have hcfinite : c.carrier.Finite := by
    rw [← c.rootSet_minpoly_eq_carrier]
    exact Polynomial.rootSet_finite _ _
  letI : Fintype c.carrier := hcfinite.fintype
  classical
  refine ⟨inferInstance, ?_, ?_⟩
  · have hprod :
        (∏ i : c.carrier,
          (Polynomial.X - Polynomial.C (i : Algebraic K))) =
        ∏ i ∈ c.carrier.toFinset,
          (Polynomial.X - Polynomial.C (i : Algebraic K)) :=
      Finset.prod_set_coe c.carrier
        (f := fun i : Algebraic K => Polynomial.X - Polynomial.C i)
    rw [hprod]
    simpa only [c, ConjRootClass.minpoly_mk] using
      ConjRootClass.minpoly.map_eq_prod c
  · intro ⟨b, hb⟩
    have hconj : IsConjRoot K a b := by
      change ConjRootClass.mk K b = c at hb
      exact (ConjRootClass.mk_eq_mk).mp hb.symm
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
    have hs : σ.symm a = b := by
      apply σ.injective
      simpa only [AlgEquiv.apply_symm_apply] using hσ.symm
    simpa only [hs] using ha σ.symm

theorem minpoly_conjugate_card
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) [Fintype (ConjRootClass.mk K a).carrier] :
    Fintype.card (ConjRootClass.mk K a).carrier = (minpoly K a).natDegree := by
  letI : Normal K (Algebraic K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let c : ConjRootClass K (Algebraic K) := ConjRootClass.mk K a
  change Fintype.card c.carrier = (minpoly K a).natDegree
  have hcard := Polynomial.card_rootSet_eq_natDegree
    c.separable_minpoly c.splits_minpoly
  simpa only [← c.rootSet_minpoly_eq_carrier] using hcard

theorem exists_lower_degree_in_disk_nonpower
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r)
    (p e d₁ : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (hd : (minpoly K a).natDegree = p ^ e * d₁)
    (hd₁ : 1 < d₁) (hcop : ¬ p ∣ d₁) :
    ∃ b : Algebraic K, dist a b ≤ r ∧
      (minpoly K b).natDegree < (minpoly K a).natDegree ∧
      ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist b (σ b) ≤ r := by
  classical
  obtain ⟨hfin, hprod, hz⟩ := minpoly_conjugate_product_and_disk K a r ha
  letI : Fintype (ConjRootClass.mk K a).carrier := hfin
  let z : (ConjRootClass.mk K a).carrier → Algebraic K := Subtype.val
  have hcard : Fintype.card (ConjRootClass.mk K a).carrier = p ^ e * d₁ := by
    rw [minpoly_conjugate_card K a, hd]
  have hz' : ∀ i, ‖z i - a‖ ≤ r := by
    intro i
    simpa only [dist_eq_norm, norm_sub_rev] using hz i
  obtain ⟨b, hbroot, hbnear⟩ :=
    exists_hasseDeriv_root_in_disk_prime_power z a r hr hz'
      p e d₁ hp hpnorm hcard hd₁ hcop
  have hq : p ^ e < (minpoly K a).natDegree := by
    rw [hd]
    calc
      p ^ e = p ^ e * 1 := by simp
      _ < p ^ e * d₁ := Nat.mul_lt_mul_of_pos_left hd₁ (pow_pos hp.pos _)
  have hbroot' :
      (Polynomial.hasseDeriv (p ^ e)
        ((minpoly K a).map (algebraMap K (Algebraic K)))).IsRoot b := by
    rw [hprod]
    exact hbroot
  refine ⟨b, ?_,
    minpoly_natDegree_lt_of_mapped_hasseDeriv_root
      (minpoly K a) (p ^ e) b (pow_pos hp.pos _) hq hbroot', ?_⟩
  · simpa only [dist_eq_norm, norm_sub_rev] using hbnear
  · intro σ
    exact algebraic_orbit_radius_le_of_center_radius K σ a b r
      (ha σ) (by simpa only [dist_eq_norm, norm_sub_rev] using hbnear)

theorem exists_lower_degree_in_disk_power
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r)
    (p k : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (hd : (minpoly K a).natDegree = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ b : Algebraic K, dist a b ≤ R ∧
        (minpoly K b).natDegree < (minpoly K a).natDegree ∧
        ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist b (σ b) ≤ R := by
  classical
  obtain ⟨hfin, hprod, hz⟩ := minpoly_conjugate_product_and_disk K a r ha
  letI : Fintype (ConjRootClass.mk K a).carrier := hfin
  let z : (ConjRootClass.mk K a).carrier → Algebraic K := Subtype.val
  have hcard : Fintype.card (ConjRootClass.mk K a).carrier = p ^ (k + 1) := by
    rw [minpoly_conjugate_card K a, hd]
  have hz' : ∀ i, ‖z i - a‖ ≤ r := by
    intro i
    simpa only [dist_eq_norm, norm_sub_rev] using hz i
  obtain ⟨R, hR, hscale, b, hbroot, hbnear⟩ :=
    exists_hasseDeriv_root_in_disk_p_power z a r hr hz' p k hp hpnorm hcard
  have hq : p ^ k < (minpoly K a).natDegree := by
    rw [hd, pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hbroot' :
      (Polynomial.hasseDeriv (p ^ k)
        ((minpoly K a).map (algebraMap K (Algebraic K)))).IsRoot b := by
    rw [hprod]
    exact hbroot
  have hrR : r ≤ R := by
    apply le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt (by simpa only [hd] using hq)) hR
    rw [← hscale]
    exact mul_le_of_le_one_left (pow_nonneg hR _ ) hpnorm.le
  refine ⟨R, hR, hscale, b,
    ?_, minpoly_natDegree_lt_of_mapped_hasseDeriv_root
      (minpoly K a) (p ^ k) b (pow_pos hp.pos _) hq hbroot', ?_⟩
  · simpa only [dist_eq_norm, norm_sub_rev] using hbnear
  · intro σ
    exact algebraic_orbit_radius_le_of_center_radius K σ a b R
      ((ha σ).trans hrR)
      (by simpa only [dist_eq_norm, norm_sub_rev] using hbnear)

/-- The degree induction in Ax's approximation estimate, with the numerical
loss encoded by a monotone weight. -/
theorem ax_approximation_of_weight
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 1 ≤ w 0)
    (hscale : ∀ (k : ℕ) (r R : ℝ), 0 ≤ r → 0 ≤ R →
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) → R * w k ≤ r * w (k + 1))
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤
      r * w (Nat.log p (minpoly K a).natDegree) := by
  have hw1 (j : ℕ) : 1 ≤ w j := hw0.trans (hw (Nat.zero_le j))
  have hwpos (j : ℕ) : 0 ≤ w j := (by norm_num : (0 : ℝ) ≤ 1).trans (hw1 j)
  have main : ∀ n : ℕ, ∀ a : Algebraic K,
      (minpoly K a).natDegree = n → ∀ r : ℝ, 0 ≤ r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ r * w (Nat.log p n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn r hr ha
      have hnpos : 0 < n := hn ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a)
      by_cases hn1 : n = 1
      · obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).mp (hn.trans hn1)
        exact ⟨c, by rw [hc, dist_self]; exact mul_nonneg hr (hwpos _)⟩
      obtain ⟨e, d, hcop, hnd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hnpos.ne' p hp.ne_one
      have hdpos : 0 < d := by
        by_contra hh
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos hh
        simp [hd0] at hnd
        omega
      by_cases hd1 : d = 1
      · have hepos : 0 < e := by
          by_contra hh
          have he0 : e = 0 := Nat.eq_zero_of_not_pos hh
          simp [he0, hd1] at hnd
          exact hn1 hnd
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
        have hdeg : (minpoly K a).natDegree = p ^ (k + 1) := by
          simpa [hd1] using hn.trans hnd
        obtain ⟨R, hR, hRs, b, hab, hbn, hb⟩ :=
          exists_lower_degree_in_disk_power K a r hr ha p k hp hpnorm hdeg
        have hbn' : (minpoly K b).natDegree < n := by simpa [hn] using hbn
        obtain ⟨c, hc⟩ := ih _ hbn' b rfl R hR hb
        have hlog : Nat.log p (minpoly K b).natDegree ≤ k := by
          have hmpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) b)
          have hh : (minpoly K b).natDegree < p ^ (k + 1) := by simpa [hdeg] using hbn
          have := Nat.log_lt_of_lt_pow hmpos.ne' hh
          omega
        have hbound : dist b (algebraMap K (Algebraic K) c) ≤ R * w k :=
          hc.trans (mul_le_mul_of_nonneg_left (hw hlog) hR)
        refine ⟨c, ?_⟩
        calc
          dist a (algebraMap K (Algebraic K) c) ≤ max (dist a b)
              (dist b (algebraMap K (Algebraic K) c)) := dist_triangle_max _ _ _
          _ ≤ R * w k := max_le (hab.trans (le_mul_of_one_le_right hR (hw1 k))) hbound
          _ ≤ r * w (k + 1) := hscale k r R hr hR hRs
          _ = r * w (Nat.log p n) := by rw [← hn, hdeg, Nat.log_pow hp.one_lt]
      · have hdgt : 1 < d := by omega
        obtain ⟨b, hab, hbn, hb⟩ := exists_lower_degree_in_disk_nonpower
          K a r hr ha p e d hp hpnorm (hn.trans hnd) hdgt hcop
        have hbn' : (minpoly K b).natDegree < n := by simpa [hn] using hbn
        obtain ⟨c, hc⟩ := ih _ hbn' b rfl r hr hb
        have hlog : Nat.log p (minpoly K b).natDegree ≤ Nat.log p n :=
          Nat.log_mono_right hbn'.le
        refine ⟨c, ?_⟩
        exact (dist_triangle_max _ _ _).trans (max_le
          (hab.trans (le_mul_of_one_le_right hr (hw1 _)))
          (hc.trans (mul_le_mul_of_nonneg_left (hw hlog) hr)))
  exact main _ a rfl r hr ha

theorem ax_uniform_approximation_of_bounded_weight
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 1 ≤ w 0)
    (hscale : ∀ (k : ℕ) (r R : ℝ), 0 ≤ r → 0 ≤ R →
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) → R * w k ≤ r * w (k + 1))
    (C : ℝ) (hbound : ∀ k, w k ≤ C)
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ C * r := by
  obtain ⟨c, hc⟩ := ax_approximation_of_weight K p hp hpnorm w hw hw0 hscale a r hr ha
  refine ⟨c, hc.trans ?_⟩
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hbound _) hr

private theorem NT0133AxLemma2Scratch_real_radius_scale
    (t r R : ℝ) (ht : 0 < t) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (d : ℕ) (hd : 0 < d) (h : t * R ^ d = r ^ d) :
    R = r * t⁻¹ ^ ((d : ℝ)⁻¹) := by
  have htd : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have htid : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  apply (pow_left_inj₀ hR
    (mul_nonneg hr (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)) hd.ne').mp
  rw [mul_pow, Real.rpow_inv_natCast_pow (inv_nonneg.mpr ht.le) hd.ne']
  calc
    R ^ d = t⁻¹ * (t * R ^ d) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ = r ^ d * t⁻¹ := by rw [h, mul_comm]

private noncomputable def NT0133AxLemma2Scratch_axExponent (k : ℕ) : ℝ := 2 - 2 / (2 : ℝ) ^ k

private theorem NT0133AxLemma2Scratch_axExponent_zero : NT0133AxLemma2Scratch_axExponent 0 = 0 := by
  norm_num [NT0133AxLemma2Scratch_axExponent]

private theorem NT0133AxLemma2Scratch_axExponent_succ (k : ℕ) :
    NT0133AxLemma2Scratch_axExponent (k + 1) = NT0133AxLemma2Scratch_axExponent k + ((2 : ℝ) ^ k)⁻¹ := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold NT0133AxLemma2Scratch_axExponent
  rw [pow_succ]
  field_simp
  ring

private theorem NT0133AxLemma2Scratch_axExponent_nonneg (k : ℕ) : 0 ≤ NT0133AxLemma2Scratch_axExponent k := by
  induction k with
  | zero => simp [NT0133AxLemma2Scratch_axExponent_zero]
  | succ k ih =>
      rw [show k + 1 = Nat.succ k from rfl, NT0133AxLemma2Scratch_axExponent_succ]
      positivity

private theorem NT0133AxLemma2Scratch_axExponent_le_two (k : ℕ) : NT0133AxLemma2Scratch_axExponent k ≤ 2 := by
  unfold NT0133AxLemma2Scratch_axExponent
  exact sub_le_self _ (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))

private theorem NT0133AxLemma2Scratch_axExponent_mono : Monotone NT0133AxLemma2Scratch_axExponent := by
  apply monotone_nat_of_le_succ
  intro k
  rw [NT0133AxLemma2Scratch_axExponent_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by norm_num) _))

private noncomputable def NT0133AxLemma2Scratch_axWeight (t : ℝ) (k : ℕ) : ℝ :=
  t⁻¹ ^ NT0133AxLemma2Scratch_axExponent k

private theorem NT0133AxLemma2Scratch_axWeight_mono (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    Monotone (NT0133AxLemma2Scratch_axWeight t) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1)
    (NT0133AxLemma2Scratch_axExponent_mono hij)

private theorem NT0133AxLemma2Scratch_axWeight_zero (t : ℝ) : NT0133AxLemma2Scratch_axWeight t 0 = 1 := by
  simp [NT0133AxLemma2Scratch_axWeight, NT0133AxLemma2Scratch_axExponent_zero]

private theorem NT0133AxLemma2Scratch_axWeight_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    NT0133AxLemma2Scratch_axWeight t k ≤ t⁻¹ ^ (2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) (NT0133AxLemma2Scratch_axExponent_le_two k)

private theorem NT0133AxLemma2Scratch_ax_step_degree (p k : ℕ) (hp : p.Prime) :
    2 ^ k ≤ p ^ (k + 1) - p ^ k := by
  have htwo : 2 ^ k ≤ p ^ k := by gcongr; exact hp.two_le
  have htwop : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp.two_le
  have hpower : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
  omega

private theorem NT0133AxLemma2Scratch_axWeight_scale (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (p k : ℕ) (hp : p.Prime) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : t * R ^ (p ^ (k + 1) - p ^ k) =
      r ^ (p ^ (k + 1) - p ^ k)) :
    R * NT0133AxLemma2Scratch_axWeight t k ≤ r * NT0133AxLemma2Scratch_axWeight t (k + 1) := by
  let d := p ^ (k + 1) - p ^ k
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (by omega : 0 < (2:ℕ)) _) (NT0133AxLemma2Scratch_ax_step_degree p k hp)
  have hq : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdreal : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast NT0133AxLemma2Scratch_ax_step_degree p k hp
  have hinv : (d : ℝ)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ hq hdreal
  have hb : t⁻¹ ^ ((d : ℝ)⁻¹) ≤ t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) hinv
  have hformula : R = r * t⁻¹ ^ ((d : ℝ)⁻¹) :=
    NT0133AxLemma2Scratch_real_radius_scale t r R ht hr hR d hd h
  have hwpos : 0 ≤ NT0133AxLemma2Scratch_axWeight t k :=
    Real.rpow_nonneg (inv_nonneg.mpr ht.le) _
  have hwstep : NT0133AxLemma2Scratch_axWeight t (k + 1) =
      NT0133AxLemma2Scratch_axWeight t k * t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) := by
    unfold NT0133AxLemma2Scratch_axWeight
    rw [NT0133AxLemma2Scratch_axExponent_succ, Real.rpow_add (inv_pos.mpr ht)]
  rw [hformula, hwstep]
  nlinarith [mul_nonneg hr (mul_nonneg hwpos (sub_nonneg.mpr hb))]

/-- Ax's uniform approximation estimate for the actual algebraic closure. -/
theorem ax_uniform_approximation
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤
      (‖(p : Algebraic K)‖⁻¹ ^ (2 : ℝ)) * r := by
  let t := ‖(p : Algebraic K)‖
  have ht : 0 < t := by
    change 0 < ‖(p : Algebraic K)‖
    exact norm_pos_iff.mpr (by exact_mod_cast hp.ne_zero)
  have ht1 : t ≤ 1 := hpnorm.le
  exact ax_uniform_approximation_of_bounded_weight K p hp hpnorm
    (NT0133AxLemma2Scratch_axWeight t) (NT0133AxLemma2Scratch_axWeight_mono t ht ht1)
    (by rw [NT0133AxLemma2Scratch_axWeight_zero])
    (fun k r R hr hR h => NT0133AxLemma2Scratch_axWeight_scale t ht ht1 p k hp r R hr hR h)
    (t⁻¹ ^ (2 : ℝ)) (NT0133AxLemma2Scratch_axWeight_bound t ht ht1) a r hr ha

private theorem NT0133AxLemma2Scratch_completed_fixed_of_uniform_approximation_local
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]
    (C : ℝ) (hC : 0 ≤ C)
    (hAx : ∀ (a : Algebraic K) (r : ℝ), 0 < r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ C*r)
    (x : Completed K)
    (hx : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) :
    ∃ c : K, algebraMap K (Completed K) c=x := by
  have hc : IsClosed (Set.range (algebraMap K (Completed K))) :=
    (algebraMap_isometry K (Completed K)).isClosedEmbedding.isClosed_range
  apply hc.closure_eq ▸ (show x ∈ closure (Set.range (algebraMap K (Completed K))) from ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε/(2*C+1)
  have hden : 0 < 2*C+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have heq : δ*(2*C+1)=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ 2*δ := by
    intro σ
    have he : dist (x : Completed K) ((σ a : Algebraic K) : Completed K) =
        dist x (a : Completed K) := by
      have hh := (completedGaloisAut_isometry K σ).dist_eq x (a : Completed K)
      simpa only [hx σ, completedGaloisAut_coe] using hh
    have ht := dist_triangle (a : Completed K) x ((σ a : Algebraic K) : Completed K)
    rw [UniformSpace.Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completed K) x] at ht
    linarith
  obtain ⟨c,hc⟩ := hAx a (2*δ) (by positivity) hdisp
  refine ⟨algebraMap K (Completed K) c, ⟨c,rfl⟩, ?_⟩
  have hc' : dist (a : Completed K) (algebraMap K (Completed K) c) ≤ C*(2*δ) := by
    rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
    change dist (a : Completed K) (((algebraMap K (Algebraic K)) c : Algebraic K) : Completed K) ≤ _
    simpa only [UniformSpace.Completion.dist_eq] using hc
  have ht := dist_triangle x (a : Completed K) (algebraMap K (Completed K) c)
  nlinarith

/-- The base field is precisely the fixed locus in the completed algebraic closure. -/
theorem completed_fixed_iff_base_via_ax
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (x : Completed K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) ↔
      ∃ c : K, algebraMap K (Completed K) c=x := by
  let C : ℝ := ‖(p : Algebraic K)‖⁻¹ ^ (2 : ℝ)
  constructor
  · intro hx
    apply NT0133AxLemma2Scratch_completed_fixed_of_uniform_approximation_local K C
    · dsimp [C]
      exact Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
    · intro a r hr ha
      exact ax_uniform_approximation K p hp hpnorm a r hr.le ha
    · exact hx
  · rintro ⟨c,rfl⟩ σ
    exact completedGaloisAut_algebraMap K σ c

/-- The completed fixed-field result with the hypotheses of NT-0133. -/
theorem completed_fixed_iff_base_via_ax_fact
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    (x : Completed K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) ↔
      ∃ c : K, algebraMap K (Completed K) c=x := by
  apply completed_fixed_iff_base_via_ax K p (Fact.out : p.Prime)
  have hnorm : ‖(p : Algebraic K)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K (Algebraic K)) p,
      norm_algebraMap']
  rw [hnorm]
  exact (Fact.out : ‖(p : K)‖ < 1)

end LeanNTBench.PAdicHodge.GeneralBase



/- END NT0133AxLemma2Scratch -/


/- BEGIN NT0133AxTransportGeneral: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
variable (F Ω : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
  [CompleteSpace F] [CharZero F]
  [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω]
  [IsAlgClosed Ω]

noncomputable def relativeAx_algebraicEquiv : Algebraic F ≃ₐ[F] Ω :=
  letI : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  letI : IsAlgClosure F (Algebraic F) := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equiv F (Algebraic F) Ω

theorem relativeAx_algebraicEquiv_isometry :
    Isometry (relativeAx_algebraicEquiv F Ω) := by
  apply AddMonoidHomClass.isometry_of_norm (relativeAx_algebraicEquiv F Ω)
  intro x
  rw [NormedAlgebra.norm_eq_spectralNorm F (relativeAx_algebraicEquiv F Ω x),
    NormedAlgebra.norm_eq_spectralNorm F x]
  simp only [spectralNorm, minpoly.algEquiv_eq]

theorem relativeAx_uniform_approximation
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Ω)‖ < 1)
    (a : Ω) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Ω ≃ₐ[F] Ω, dist a (σ a) ≤ r) :
    ∃ c : F, dist a (algebraMap F Ω c) ≤
      (‖(p : Ω)‖⁻¹ ^ (2 : ℝ)) * r := by
  let e := relativeAx_algebraicEquiv F Ω
  have he : Isometry e := relativeAx_algebraicEquiv_isometry F Ω
  have hpnorm' : ‖(p : Algebraic F)‖ < 1 := by
    simpa only [← map_natCast e p, he.norm_map_of_map_zero (map_zero e)] using hpnorm
  have ha' : ∀ σ : Algebraic F ≃ₐ[F] Algebraic F,
      dist (e.symm a) (σ (e.symm a)) ≤ r := by
    intro σ
    have h := ha (e.symm.trans (σ.trans e))
    have h' : dist (e (e.symm a)) (e (σ (e.symm a))) ≤ r := by
      simpa only [AlgEquiv.trans_apply, e.apply_symm_apply] using h
    simpa only [he.dist_eq] using h'
  obtain ⟨c, hc⟩ :=
    LeanNTBench.PAdicHodge.GeneralBase.ax_uniform_approximation
      F p hp hpnorm' (e.symm a) r hr ha'
  refine ⟨c, ?_⟩
  have hnorm : ‖(p : Algebraic F)‖ = ‖(p : Ω)‖ := by
    simpa only [map_natCast e p] using
      (he.norm_map_of_map_zero (map_zero e) (p : Algebraic F)).symm
  have hc' : dist (e (e.symm a)) (e ((algebraMap F (Algebraic F)) c)) ≤
      (‖(p : Algebraic F)‖⁻¹ ^ (2 : ℝ)) * r := by
    simpa only [he.dist_eq] using hc
  simpa only [e.apply_symm_apply, e.commutes, hnorm] using hc'

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133AxTransportGeneral -/


/- BEGIN NT0133RelativeAxOpen: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

private abbrev NT0133RelativeAxOpen_Ω := Algebraic K
local instance : IsAlgClosure K (NT0133RelativeAxOpen_Ω K) :=
  inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))
local instance : IsGalois K (NT0133RelativeAxOpen_Ω K) := inferInstance

theorem relativeAx_open_fixedField_finite
    (H : Subgroup (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K))
    (hclosed : IsClosed (H : Set (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)))
    (hopen : IsOpen (H : Set (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K))) :
    Module.Finite K (IntermediateField.fixedField H) := by
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  have hopen' : IsOpen ((IntermediateField.fixedField H).fixingSubgroup :
      Set (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)) := by simpa only [hfix] using hopen
  exact (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp hopen'

theorem relativeAx_open_subgroup_approximation
    (H : Subgroup (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K))
    (hclosed : IsClosed (H : Set (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)))
    (hopen : IsOpen (H : Set (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)))
    (a : NT0133RelativeAxOpen_Ω K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ ∈ H, dist a (σ a) ≤ r) :
    ∃ b : NT0133RelativeAxOpen_Ω K, (∀ σ ∈ H, σ b = b) ∧
      dist a b ≤ (‖(p : NT0133RelativeAxOpen_Ω K)‖⁻¹ ^ (2 : ℝ)) * r := by
  let F := IntermediateField.fixedField H
  have hfix : F.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  letI : Module.Finite K F := relativeAx_open_fixedField_finite K H hclosed hopen
  letI : IsScalarTower K F (NT0133RelativeAxOpen_Ω K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : NormedAlgebra K F :=
    { (inferInstance : Algebra K F) with
      norm_smul_le := by
        intro x y
        rw [Algebra.smul_def, norm_mul]
        have hnorm : ‖(algebraMap K F x)‖ = ‖x‖ := by
          change ‖(algebraMap K (NT0133RelativeAxOpen_Ω K) x : NT0133RelativeAxOpen_Ω K)‖ = ‖x‖
          exact norm_algebraMap' (NT0133RelativeAxOpen_Ω K) x
        rw [hnorm] }
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        refine ⟨algebraMap K F x, ?_⟩
        simpa using hx }
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra K
  letI : ContinuousMul F := continuousMul_induced (SubsemiringClass.subtype F)
  letI : IsUniformAddGroup F := IsUniformAddGroup.comap F.val
  letI : ContinuousSMul K F := continuousSMul_of_algebraMap K F (by
    change Continuous (fun x : K =>
      (⟨algebraMap K (NT0133RelativeAxOpen_Ω K) x, F.algebraMap_mem x⟩ : F))
    exact (continuous_algebraMap K (NT0133RelativeAxOpen_Ω K)).subtype_mk _)
  letI : CompleteSpace F := FiniteDimensional.complete K F
  letI : NormedAlgebra F (NT0133RelativeAxOpen_Ω K) :=
    { (inferInstance : Algebra F (NT0133RelativeAxOpen_Ω K)) with
      norm_smul_le := by
        intro x y
        change ‖(x : NT0133RelativeAxOpen_Ω K) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  letI : Algebra.IsAlgebraic F (NT0133RelativeAxOpen_Ω K) :=
    IntermediateField.isAlgebraic_tower_top
  have hpnorm : ‖(p : NT0133RelativeAxOpen_Ω K)‖ < 1 := by
    rw [← map_natCast (algebraMap K (NT0133RelativeAxOpen_Ω K)) p, norm_algebraMap']
    exact (Fact.out : ‖(p : K)‖ < 1)
  obtain ⟨c, hc⟩ := relativeAx_uniform_approximation F (NT0133RelativeAxOpen_Ω K) p
    (Fact.out : p.Prime) hpnorm a r hr (by
      intro σ
      let τ : NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K := σ.restrictScalars K
      have hτ : τ ∈ H := by
        rw [← hfix]
        apply (mem_fixingSubgroup_iff (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)).mpr
        intro x hx
        simpa only [τ, AlgEquiv.smul_def] using σ.commutes ⟨x, hx⟩
      exact ha τ hτ)
  refine ⟨algebraMap F (NT0133RelativeAxOpen_Ω K) c, ?_, hc⟩
  intro σ hσ
  exact ((mem_fixingSubgroup_iff (NT0133RelativeAxOpen_Ω K ≃ₐ[K] NT0133RelativeAxOpen_Ω K)).mp
    (show σ ∈ F.fixingSubgroup by simpa only [hfix] using hσ))
      (algebraMap F (NT0133RelativeAxOpen_Ω K) c) c.2

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133RelativeAxOpen -/


/- BEGIN NT0133RelativeAxArbitrary: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

private abbrev NT0133RelativeAxArbitrary_Ω := Algebraic K
local instance : IsAlgClosure K (NT0133RelativeAxArbitrary_Ω K) :=
  inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))
local instance : IsGalois K (NT0133RelativeAxArbitrary_Ω K) := inferInstance

theorem relativeAx_exists_open_supergroup_same_orbit
    (H : Subgroup (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K)) (a : NT0133RelativeAxArbitrary_Ω K) :
    ∃ U : Subgroup (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K),
      H ≤ U ∧ IsOpen (U : Set (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K)) ∧
      ∀ u ∈ U, ∃ h ∈ H, u a = h a := by
  let A : IntermediateField K (NT0133RelativeAxArbitrary_Ω K) := IntermediateField.adjoin K ({a} : Set (NT0133RelativeAxArbitrary_Ω K))
  let E : IntermediateField K (NT0133RelativeAxArbitrary_Ω K) := IntermediateField.normalClosure K A (NT0133RelativeAxArbitrary_Ω K)
  let N : Subgroup (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K) := E.fixingSubgroup
  let U : Subgroup (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K) := H ⊔ N
  have hAfin : FiniteDimensional K A :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  letI : FiniteDimensional K A := hAfin
  have hEfin : FiniteDimensional K E :=
    normalClosure.is_finiteDimensional K A (NT0133RelativeAxArbitrary_Ω K)
  letI : FiniteDimensional K E := hEfin
  haveI : Normal K E := normalClosure.normal K A (NT0133RelativeAxArbitrary_Ω K)
  haveI : N.Normal := by
    dsimp only [N]
    infer_instance
  refine ⟨U, le_sup_left, ?_, ?_⟩
  · exact Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen
  · intro u hu
    obtain ⟨h, hh, n, hn, hnu⟩ :=
      (Subgroup.mem_sup_of_normal_right (s := H) (t := N)).mp hu
    refine ⟨h, hh, ?_⟩
    rw [← hnu]
    change h (n a) = h a
    congr 1
    apply (mem_fixingSubgroup_iff (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K)).mp hn
    exact IntermediateField.le_normalClosure A
      (IntermediateField.subset_adjoin K ({a} : Set (NT0133RelativeAxArbitrary_Ω K)) (Set.mem_singleton a))

theorem relativeAx_arbitrary_subgroup_approximation
    (H : Subgroup (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K))
    (a : NT0133RelativeAxArbitrary_Ω K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ ∈ H, dist a (σ a) ≤ r) :
    ∃ b : NT0133RelativeAxArbitrary_Ω K, (∀ σ ∈ H, σ b = b) ∧
      dist a b ≤ (‖(p : NT0133RelativeAxArbitrary_Ω K)‖⁻¹ ^ (2 : ℝ)) * r := by
  obtain ⟨U, hHU, hUopen, horbit⟩ :=
    relativeAx_exists_open_supergroup_same_orbit K H a
  have hUclosed : IsClosed (U : Set (NT0133RelativeAxArbitrary_Ω K ≃ₐ[K] NT0133RelativeAxArbitrary_Ω K)) :=
    OpenSubgroup.isClosed ⟨U, hUopen⟩
  obtain ⟨b, hbU, hdist⟩ :=
    relativeAx_open_subgroup_approximation K p U hUclosed hUopen a r hr (by
      intro u hu
      obtain ⟨h, hh, heq⟩ := horbit u hu
      rw [heq]
      exact ha h hh)
  exact ⟨b, fun h hh => hbU h (hHU hh), hdist⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133RelativeAxArbitrary -/


/- BEGIN NT0133RelativeAxCompleted: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

theorem relativeAx_completed_fixed_subset_closure
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    (H : Subgroup (Algebraic K ≃ₐ[K] Algebraic K))
    (x : Completed K)
    (hx : ∀ σ ∈ H, completedGaloisAut K σ x = x) :
    x ∈ closure ((fun a : Algebraic K => (a : Completed K)) ''
      {a : Algebraic K | ∀ σ ∈ H, σ a = a}) := by
  let C : ℝ := ‖(p : Algebraic K)‖⁻¹ ^ (2 : ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (2 * C + 1)
  have hden : 0 < 2 * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ σ ∈ H, dist a (σ a) ≤ 2 * δ := by
    intro σ hσ
    have he : dist x ((σ a : Algebraic K) : Completed K) =
        dist x (a : Completed K) := by
      have hh := (completedGaloisAut_isometry K σ).dist_eq x (a : Completed K)
      simpa only [hx σ hσ, completedGaloisAut_coe] using hh
    have ht := dist_triangle (a : Completed K) x ((σ a : Algebraic K) : Completed K)
    rw [UniformSpace.Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completed K) x] at ht
    linarith
  obtain ⟨b, hb, hnear⟩ :=
    relativeAx_arbitrary_subgroup_approximation K p H a (2 * δ)
      (by positivity) hdisp
  refine ⟨(b : Completed K), ⟨b, hb, rfl⟩, ?_⟩
  have hnear' : dist (a : Completed K) (b : Completed K) ≤ C * (2 * δ) := by
    simpa only [UniformSpace.Completion.dist_eq] using hnear
  have ht := dist_triangle x (a : Completed K) (b : Completed K)
  dsimp [δ] at *
  nlinarith [div_mul_cancel₀ ε (ne_of_gt hden)]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133RelativeAxCompleted -/


/- BEGIN NT0133CharacterFiniteIndex20261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace NT0133CharacterFiniteIndex

/-- A character that is torsion on a finite-index subgroup has finite-index kernel. -/
theorem kernel_finiteIndex_of_torsion_on_subgroup
    {G E : Type*} [Group G] [CommRing E] [IsDomain E]
    (χ : G →* Eˣ) (H : Subgroup G) [H.FiniteIndex]
    (n : ℤ) (hn : n ≠ 0)
    (ht : ∀ g ∈ H, χ g ^ n = 1) : χ.ker.FiniteIndex := by
  classical
  let f : H →* Eˣ := χ.comp H.subtype
  haveI : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let j : f.range → rootsOfUnity n.natAbs E := fun u =>
    ⟨u.val, (pow_natAbs_eq_one).mpr (by
      obtain ⟨g, hg⟩ := u.property
      rw [← hg]
      exact ht g.val g.property)⟩
  haveI : Finite f.range := Finite.of_injective j (by
    intro x y h
    exact Subtype.ext (congrArg (fun z : rootsOfUnity n.natAbs E => z.val) h))
  haveI : f.ker.FiniteIndex := inferInstance
  have hrel : χ.ker.relIndex H ≠ 0 := by
    change (χ.ker.subgroupOf H).index ≠ 0
    exact (inferInstance : f.ker.FiniteIndex).index_ne_zero
  have hi : (χ.ker ⊓ H).index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index inf_le_right,
      Subgroup.inf_relIndex_right]
    exact mul_ne_zero hrel (inferInstance : H.FiniteIndex).index_ne_zero
  letI : (χ.ker ⊓ H).FiniteIndex := ⟨hi⟩
  exact Subgroup.finiteIndex_of_le (H := χ.ker ⊓ H) (K := χ.ker) inf_le_left

end NT0133CharacterFiniteIndex

/- END NT0133CharacterFiniteIndex20261021 -/


/- BEGIN NT0133DevImports20261021: reused proof by the earlier NT0133/NT0110 contributors. -/


/- END NT0133DevImports20261021 -/


/- BEGIN NT0133KernelClosure20261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
local instance : IsAlgClosure K (Algebraic K) :=
  inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))
local instance : IsGalois K (Algebraic K) := inferInstance

variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

/-- The canonical algebraic closure inside its completion. -/
def nt0133CanonicalHom : Algebraic K →ₐ[K] algebraicClosure K (Completed K) :=
  (IsScalarTower.toAlgHom K (Algebraic K) (Completed K)).codRestrict
    (algebraicClosure K (Completed K)).toSubalgebra (fun x => by
      rw [algebraicClosure_toSubalgebra]
      exact mem_algebraicClosure_iff.mpr
        ((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom
          (IsScalarTower.toAlgHom K (Algebraic K) (Completed K))))

def nt0133CanonicalEquiv : Algebraic K ≃ₐ[K] algebraicClosure K (Completed K) := by
  letI : Algebra (Algebraic K) (algebraicClosure K (Completed K)) :=
    (nt0133CanonicalHom K).toAlgebra
  letI : IsScalarTower K (Algebraic K) (algebraicClosure K (Completed K)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic (Algebraic K) (algebraicClosure K (Completed K)) :=
    (inferInstance : Algebra.IsAlgebraic K
      (algebraicClosure K (Completed K))).extendScalars
        (algebraMap K (Algebraic K)).injective
  exact AlgEquiv.ofBijective (nt0133CanonicalHom K)
    ⟨(nt0133CanonicalHom K).injective,
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Algebraic K)).2⟩

def nt0133CanonicalRoot (n : ℕ) : Algebraic K :=
  (nt0133CanonicalEquiv K).symm ⟨generalCyclotomicRoot K p n, by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos n)
    simpa [(generalCyclotomicRoot_primitive K p n).pow_eq_one] using
      (isAlgebraic_algebraMap (A := Completed K) (1 : K))⟩

@[simp] theorem nt0133CanonicalRoot_coe (n : ℕ) :
    (nt0133CanonicalRoot K p n : Completed K) = generalCyclotomicRoot K p n := by
  change ((nt0133CanonicalEquiv K) (nt0133CanonicalRoot K p n) : Completed K) = _
  unfold nt0133CanonicalRoot
  rw [AlgEquiv.apply_symm_apply]

theorem nt0133_character_one_iff_fixed_roots
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    generalCyclotomicCharacter K p σ = 1 ↔
      ∀ n, σ (nt0133CanonicalRoot K p n) = nt0133CanonicalRoot K p n := by
  constructor
  · intro h n
    apply UniformSpace.Completion.coe_injective
    rw [← completedGaloisAut_coe, nt0133CanonicalRoot_coe]
    have hs := galois_generalCyclotomicRoot K p σ n
    rw [h] at hs
    cases n with
    | zero => simp only [generalCyclotomicRoot_zero, map_one]
    | succ n =>
      have hgt : 1 < p ^ (n + 1) :=
        one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
      have hv : ((1 : ℤ_[p]).toZModPow (n + 1)).val = 1 := by
        rw [map_one]
        exact ZMod.val_one'' hgt.ne'
      simpa only [Units.val_one, hv, pow_one] using hs
  · intro h
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
    | succ n =>
      have hgt : 1 < p ^ (n + 1) :=
        one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
      have hs := congrArg (fun a : Algebraic K => (a : Completed K)) (h (n + 1))
      have hs' : completedGaloisAut K σ (generalCyclotomicRoot K p (n + 1)) =
          generalCyclotomicRoot K p (n + 1) := by
        simpa only [← completedGaloisAut_coe, nt0133CanonicalRoot_coe] using hs
      rw [galois_generalCyclotomicRoot] at hs'
      have hv := (generalCyclotomicRoot_primitive K p (n + 1)).pow_inj
        (ZMod.val_lt _) hgt (by simpa only [pow_one] using hs')
      apply ZMod.val_injective
      rw [hv, Units.val_one, map_one]
      exact (ZMod.val_one'' hgt.ne').symm

def nt0133AlgebraicUnion : IntermediateField K (Algebraic K) :=
  IntermediateField.adjoin K (Set.range (nt0133CanonicalRoot K p))

theorem nt0133AlgebraicUnion_fixing :
    (nt0133AlgebraicUnion K p).fixingSubgroup =
      (generalCyclotomicCharacter K p).ker := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff,
    MonoidHom.mem_ker, nt0133_character_one_iff_fixed_roots]
  constructor
  · intro h n
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩)
  · intro h x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => simpa only [map_add, hx, hy]
    | mul x y _ _ hx hy => simpa only [map_mul, hx, hy]
    | inv x _ hx => simpa only [map_inv₀, hx]

variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem nt0133AlgebraicUnion_map :
    (nt0133AlgebraicUnion K p).map
      (IsScalarTower.toAlgHom K (Algebraic K) (Completed K)) =
        actualCyclotomicUnion K p := by
  rw [nt0133AlgebraicUnion, IntermediateField.adjoin_map]
  have himage : (IsScalarTower.toAlgHom K (Algebraic K) (Completed K)) ''
      Set.range (nt0133CanonicalRoot K p) = Set.range (generalCyclotomicRoot K p) := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨a, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (nt0133CanonicalRoot_coe K p n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨nt0133CanonicalRoot K p n, ⟨n, rfl⟩, nt0133CanonicalRoot_coe K p n⟩
  rw [himage]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨n, rfl⟩
    exact actualCyclotomicUnion_level_le K p n
      (actualCyclotomicField_le_succ K p n
        (IntermediateField.subset_adjoin K {generalCyclotomicRoot K p n}
          (Set.mem_singleton _)))
  · apply iSup_le
    intro n
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact IntermediateField.subset_adjoin K _ ⟨n + 1, rfl⟩

theorem nt0133_twisted_mem_completed_union
    (n : ℤ) (x : Completed K)
    (hx : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ x = x *
        (algebraMap K (Completed K)
          (padicToBase K p ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) :
    x ∈ actualCyclotomicCompletedUnion K p := by
  let H := (generalCyclotomicCharacter K p).ker
  have hfixed : ∀ σ ∈ H, completedGaloisAut K σ x = x := by
    intro σ hσ
    rw [hx σ, show generalCyclotomicCharacter K p σ = 1 from hσ]
    simp
  have ha := relativeAx_completed_fixed_subset_closure K p H x hfixed
  apply closure_mono (s := (fun a : Algebraic K => (a : Completed K)) ''
      {a : Algebraic K | ∀ σ ∈ H, σ a = a}) ?_ ha
  rintro z ⟨a, ha, rfl⟩
  haveI : IsGalois K (Algebraic K) := inferInstance
  have hfield : IntermediateField.fixedField H = nt0133AlgebraicUnion K p := by
    dsimp only [H]
    rw [← nt0133AlgebraicUnion_fixing K p]
    exact InfiniteGalois.fixedField_fixingSubgroup _
  have hamem : a ∈ IntermediateField.fixedField H := by
    intro σ
    exact ha σ.val σ.property
  rw [hfield] at hamem
  change (a : Completed K) ∈ actualCyclotomicUnion K p
  rw [← nt0133AlgebraicUnion_map K p]
  exact ⟨a, hamem, rfl⟩

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133KernelClosure20261021 -/


/- BEGIN NT0133CharacterNonTorsion20261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133CharacterNonTorsion20261021_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133CharacterNonTorsion20261021_U := actualCyclotomicUnion K p

/-- The cyclotomic union over a discretely valued base is infinite. -/
theorem nt0133_union_not_finite : ¬ FiniteDimensional K (NT0133CharacterNonTorsion20261021_U K p) := by
  intro hfin
  letI : FiniteDimensional K (NT0133CharacterNonTorsion20261021_U K p) := hfin
  let f : ℕ →o Submodule K (NT0133CharacterNonTorsion20261021_U K p) :=
    ⟨fun n => (NT0133CharacterNonTorsion20261021_L K p n).toSubmodule.comap (NT0133CharacterNonTorsion20261021_U K p).val.toLinearMap,
      fun i j hij => Submodule.comap_mono (actualLevel_mono K p hij)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian K (NT0133CharacterNonTorsion20261021_U K p)) f
  obtain ⟨N, hN⟩ := actualCyclotomicField_eventually_all_pair_relfinrank K p
  let b := max n N
  have hfb : f b = f (b + 1) :=
    (hn b (le_max_left _ _)).symm.trans (hn (b + 1) (by omega))
  have hfields : NT0133CharacterNonTorsion20261021_L K p b = NT0133CharacterNonTorsion20261021_L K p (b + 1) := by
    apply le_antisymm (actualLevel_mono K p (Nat.le_succ b))
    intro x hx
    let y : NT0133CharacterNonTorsion20261021_U K p := ⟨x, actualCyclotomicUnion_level_le K p (b + 1) hx⟩
    have hy : y ∈ f (b + 1) := hx
    rw [← hfb] at hy
    exact hy
  have hp := hN b (b + 1) (le_max_right _ _) (Nat.le_succ b)
  change (NT0133CharacterNonTorsion20261021_L K p b).relfinrank (NT0133CharacterNonTorsion20261021_L K p (b + 1)) = p ^ (b + 1 - b) at hp
  rw [← hfields] at hp
  simp only [IntermediateField.relfinrank_self, Nat.add_sub_cancel_left, pow_one] at hp
  exact (Fact.out : p.Prime).ne_one hp.symm

theorem nt0133_character_kernel_not_finiteIndex :
    ¬ (generalCyclotomicCharacter K p).ker.FiniteIndex := by
  intro hfin
  letI : (generalCyclotomicCharacter K p).ker.FiniteIndex := hfin
  letI : IsAlgClosure K (Algebraic K) :=
    inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))
  letI : IsGalois K (Algebraic K) := inferInstance
  have hpos : 0 < Module.finrank K (nt0133AlgebraicUnion K p) := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      nt0133AlgebraicUnion_fixing K p]
    exact Nat.pos_of_ne_zero hfin.index_ne_zero
  letI : FiniteDimensional K (nt0133AlgebraicUnion K p) :=
    FiniteDimensional.of_finrank_pos hpos
  haveI : FiniteDimensional K ((nt0133AlgebraicUnion K p).map
      (IsScalarTower.toAlgHom K (Algebraic K) (Completed K))) :=
    (IntermediateField.equivMap (nt0133AlgebraicUnion K p)
      (IsScalarTower.toAlgHom K (Algebraic K) (Completed K))).toLinearEquiv.finiteDimensional
  exact nt0133_union_not_finite K p (by
    change FiniteDimensional K (actualCyclotomicUnion K p)
    rw [← nt0133AlgebraicUnion_map K p]
    infer_instance)

/-- Every finite-index subgroup sees a nontrivial power of the cyclotomic character. -/
theorem nt0133_character_power_nontrivial_on_finiteIndex
    (H : Subgroup (Algebraic K ≃ₐ[K] Algebraic K)) [H.FiniteIndex]
    (n : ℤ) (hn : n ≠ 0) :
    ∃ σ ∈ H, generalCyclotomicCharacter K p σ ^ n ≠ 1 := by
  by_contra! h
  exact nt0133_character_kernel_not_finiteIndex K p
    (NT0133CharacterFiniteIndex.kernel_finiteIndex_of_torsion_on_subgroup
      (generalCyclotomicCharacter K p) H n hn h)

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133CharacterNonTorsion20261021 -/


/- BEGIN NT0133ActualUnionGaloisAction: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualUnionGaloisAction_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ActualUnionGaloisAction_U := actualCyclotomicUnion K p

theorem actualCyclotomicUnion_normal : Normal K (NT0133ActualUnionGaloisAction_U K p) := by
  letI (n : ℕ) : Normal K (NT0133ActualUnionGaloisAction_L K p n) := by
    haveI : NeZero (p ^ (n + 1)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : IsGalois K (NT0133ActualUnionGaloisAction_L K p n) :=
      IsCyclotomicExtension.isGalois {p ^ (n + 1)} K _
    exact IsGalois.to_normal
  change Normal K (⨆ n, NT0133ActualUnionGaloisAction_L K p n : IntermediateField K (Completed K))
  infer_instance

def completedGaloisAlgEquiv (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Completed K ≃ₐ[K] Completed K :=
  { completedGaloisAut K σ with
    commutes' := completedGaloisAut_algebraMap K σ }

def actualCyclotomicUnionAut
    (σ : Algebraic K ≃ₐ[K] Algebraic K) : NT0133ActualUnionGaloisAction_U K p ≃ₐ[K] NT0133ActualUnionGaloisAction_U K p := by
  let levelAlg : Algebra (NT0133ActualUnionGaloisAction_U K p) (Completed K) :=
    (NT0133ActualUnionGaloisAction_U K p).toSubalgebra.val.toAlgebra
  letI : SMul (NT0133ActualUnionGaloisAction_U K p) (Completed K) := levelAlg.toSMul
  letI : Algebra (NT0133ActualUnionGaloisAction_U K p) (Completed K) := levelAlg
  letI : IsScalarTower K (NT0133ActualUnionGaloisAction_U K p) (Completed K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Normal K (NT0133ActualUnionGaloisAction_U K p) := actualCyclotomicUnion_normal K p
  exact (completedGaloisAlgEquiv K σ).restrictNormal (NT0133ActualUnionGaloisAction_U K p)

theorem actualCyclotomicUnionAut_coe
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : NT0133ActualUnionGaloisAction_U K p) :
    ((actualCyclotomicUnionAut K p σ x : NT0133ActualUnionGaloisAction_U K p) : Completed K) =
      completedGaloisAut K σ (x : Completed K) := by
  let levelAlg : Algebra (NT0133ActualUnionGaloisAction_U K p) (Completed K) :=
    (NT0133ActualUnionGaloisAction_U K p).toSubalgebra.val.toAlgebra
  letI : SMul (NT0133ActualUnionGaloisAction_U K p) (Completed K) := levelAlg.toSMul
  letI : Algebra (NT0133ActualUnionGaloisAction_U K p) (Completed K) := levelAlg
  letI : IsScalarTower K (NT0133ActualUnionGaloisAction_U K p) (Completed K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Normal K (NT0133ActualUnionGaloisAction_U K p) := actualCyclotomicUnion_normal K p
  exact AlgEquiv.restrictNormal_commutes
    (completedGaloisAlgEquiv K σ) (NT0133ActualUnionGaloisAction_U K p) x

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualUnionGaloisAction -/


/- BEGIN NT0133ProjectorInvariant20261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ProjectorInvariant20261021_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133ProjectorInvariant20261021_U := actualCyclotomicUnion K p
private abbrev NT0133ProjectorInvariant20261021_W := actualCyclotomicCompletedUnion K p

def nt0133CompletedLinear (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Completed K →L[K] Completed K :=
  { (completedGaloisAlgEquiv K σ).toLinearMap with
    cont := (completedGaloisAut_isometry K σ).continuous }

def nt0133CompletedUnionAction (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    NT0133ProjectorInvariant20261021_W K p →L[K] NT0133ProjectorInvariant20261021_W K p := by
  let f := (nt0133CompletedLinear K σ).comp (NT0133ProjectorInvariant20261021_W K p).subtypeL
  exact f.codRestrict (NT0133ProjectorInvariant20261021_W K p) (fun x => by
    have hU : Set.MapsTo (completedGaloisAut K σ)
        (NT0133ProjectorInvariant20261021_U K p : Set (Completed K)) (NT0133ProjectorInvariant20261021_U K p : Set (Completed K)) := by
      intro z hz
      have h := (actualCyclotomicUnionAut K p σ ⟨z, hz⟩).property
      rwa [actualCyclotomicUnionAut_coe] at h
    exact hU.closure_of_continuousOn
      (completedGaloisAut_isometry K σ).continuous.continuousOn x.property)

@[simp] theorem nt0133CompletedUnionAction_coe
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : NT0133ProjectorInvariant20261021_W K p) :
    (nt0133CompletedUnionAction K p σ x : Completed K) = completedGaloisAut K σ x := rfl

theorem nt0133CompletedUnionAction_embedding
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : NT0133ProjectorInvariant20261021_U K p) :
    nt0133CompletedUnionAction K p σ (actualUnionEmbedding K p x) =
      actualUnionEmbedding K p (actualCyclotomicUnionAut K p σ x) := by
  apply Subtype.ext
  exact (actualCyclotomicUnionAut_coe K p σ x).symm

theorem nt0133UnionTrace_invariant (n : ℕ)
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hσ : ∀ z : NT0133ProjectorInvariant20261021_L K p n, completedGaloisAut K σ (z : Completed K) = z)
    (x : NT0133ProjectorInvariant20261021_U K p) :
    actualUnionTrace K p n (actualCyclotomicUnionAut K p σ x) =
      actualUnionTrace K p n x := by
  letI : Algebra (NT0133ProjectorInvariant20261021_L K p n) (NT0133ProjectorInvariant20261021_U K p) :=
    (IntermediateField.inclusion (actualCyclotomicUnion_level_le K p n)).toAlgebra
  letI : IsScalarTower K (NT0133ProjectorInvariant20261021_L K p n) (NT0133ProjectorInvariant20261021_U K p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsIntegral (NT0133ProjectorInvariant20261021_L K p n) (NT0133ProjectorInvariant20261021_U K p) := Algebra.IsIntegral.tower_top K
  let γ : NT0133ProjectorInvariant20261021_U K p ≃ₐ[NT0133ProjectorInvariant20261021_L K p n] NT0133ProjectorInvariant20261021_U K p :=
    { (actualCyclotomicUnionAut K p σ).toRingEquiv with
      commutes' := fun z => by
        apply Subtype.ext
        change ((actualCyclotomicUnionAut K p σ)
          (algebraMap (NT0133ProjectorInvariant20261021_L K p n) (NT0133ProjectorInvariant20261021_U K p) z) : Completed K) = (z : Completed K)
        rw [actualCyclotomicUnionAut_coe]
        exact hσ z }
  exact Algebra.normalizedTrace_map (F := NT0133ProjectorInvariant20261021_L K p n) (K := NT0133ProjectorInvariant20261021_U K p) γ.toAlgHom x

theorem nt0133AmbientProjector_invariant
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133ProjectorInvariant20261021_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133ProjectorInvariant20261021_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n)
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hσ : ∀ z : NT0133ProjectorInvariant20261021_L K p n, completedGaloisAut K σ (z : Completed K) = z)
    (x : NT0133ProjectorInvariant20261021_W K p) :
    actualAmbientTraceProjector K p N C hpair n hn
      (nt0133CompletedUnionAction K p σ x) =
        actualAmbientTraceProjector K p N C hpair n hn x := by
  let P := actualAmbientTraceProjector K p N C hpair n hn
  have hclosed : IsClosed {x : NT0133ProjectorInvariant20261021_W K p | P (nt0133CompletedUnionAction K p σ x) = P x} :=
    isClosed_eq (P.continuous.comp (nt0133CompletedUnionAction K p σ).continuous)
      P.continuous
  apply isClosed_property (actualUnionEmbedding_dense K p) hclosed
  intro y
  dsimp only [P]
  rw [nt0133CompletedUnionAction_embedding, actualAmbientTraceProjector_coe,
    actualAmbientTraceProjector_coe]
  exact nt0133UnionTrace_invariant K p n σ hσ y

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133ProjectorInvariant20261021 -/


/- BEGIN NT0133LevelCharacter20261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- A finite cyclotomic layer has a stabilizer with nontrivial Tate weight. -/
theorem nt0133_exists_level_fixer (m : ℕ) (n : ℤ) (hn : n ≠ 0) :
    ∃ σ : Algebraic K ≃ₐ[K] Algebraic K,
      (∀ z : actualCyclotomicField K p (m + 1),
        completedGaloisAut K σ (z : Completed K) = z) ∧
      (padicToBase K p ((generalCyclotomicCharacter K p σ).val : ℚ_[p])) ^ n ≠ 1 := by
  let F := IntermediateField.adjoin K ({nt0133CanonicalRoot K p (m + 1)} : Set (Algebraic K))
  let H := F.fixingSubgroup
  letI : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  letI : IsAlgClosure K (Algebraic K) :=
    inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))
  letI : IsGalois K (Algebraic K) := inferInstance
  haveI : H.FiniteIndex := ⟨by
    change F.fixingSubgroup.index ≠ 0
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact ne_of_gt Module.finrank_pos⟩
  obtain ⟨σ, hσ, hχ⟩ := nt0133_character_power_nontrivial_on_finiteIndex K p H n hn
  refine ⟨σ, ?_, ?_⟩
  · intro z
    have hr : completedGaloisAut K σ (generalCyclotomicRoot K p (m + 1)) =
        generalCyclotomicRoot K p (m + 1) := by
      have h := (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ
        (nt0133CanonicalRoot K p (m + 1))
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
      have hh := congrArg (fun a : Algebraic K => (a : Completed K)) h
      simpa only [← completedGaloisAut_coe, nt0133CanonicalRoot_coe] using hh
    have hprop : ∀ a ∈ IntermediateField.adjoin K
        ({generalCyclotomicRoot K p (m + 1)} : Set (Completed K)),
        completedGaloisAut K σ a = a := by
      intro a ha
      induction ha using IntermediateField.adjoin_induction with
      | mem a ha => simpa only [Set.mem_singleton_iff.mp ha] using hr
      | algebraMap a => exact completedGaloisAut_algebraMap K σ a
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
      | inv a _ ha => simp only [map_inv₀, ha]
    exact hprop z z.property
  · let f : ℤ_[p] →+* K := (padicToBase K p).comp PadicInt.Coe.ringHom
    have hf : Function.Injective f :=
      (padicToBase K p).injective.comp Subtype.val_injective
    have huf : Function.Injective (Units.map f.toMonoidHom) := Units.map_injective hf
    intro h
    apply hχ
    apply huf
    rw [map_zpow, map_one]
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    exact h

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133LevelCharacter20261021 -/


/- BEGIN NT0133TateH020261021: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133TateH020261021_L (n : ℕ) := actualCyclotomicField K p (n + 1)
private abbrev NT0133TateH020261021_U := actualCyclotomicUnion K p
private abbrev NT0133TateH020261021_W := actualCyclotomicCompletedUnion K p

theorem nt0133AmbientProjector_bound
    (N : ℕ) (C : ℝ)
    (hpair : ∀ n m, N ≤ n → ∀ hnm : n ≤ m, ∀ x : NT0133TateH020261021_L K p m,
      ‖(actualPairTrace K p hnm x : NT0133TateH020261021_L K p n)‖ ≤ C * ‖x‖)
    (n : ℕ) (hn : N ≤ n) (x : NT0133TateH020261021_W K p) :
    ‖actualAmbientTraceProjector K p N C hpair n hn x‖ ≤ C * ‖x‖ := by
  let P := actualAmbientTraceProjector K p N C hpair n hn
  have hclosed : IsClosed {x : NT0133TateH020261021_W K p | ‖P x‖ ≤ C * ‖x‖} :=
    isClosed_le P.continuous.norm (continuous_const.mul continuous_norm)
  apply isClosed_property (actualUnionEmbedding_dense K p) hclosed
  intro y
  dsimp only [P]
  rw [actualAmbientTraceProjector_coe]
  exact actualUnionTrace_norm_bound K p N C hpair n hn y

/-- Nonzero Tate twists have no fixed vectors, over the full general base. -/
theorem nt0133_cyclotomic_H0 (n : ℤ) (hn : n ≠ 0) (x : Completed K)
    (hx : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ x = x *
        (algebraMap K (Completed K)
          (padicToBase K p ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) :
    x = 0 := by
  classical
  let w : NT0133TateH020261021_W K p := ⟨x, nt0133_twisted_mem_completed_union K p n x hx⟩
  obtain ⟨N, C, hC, hpair⟩ := exists_uniform_actualPairTrace_operator_bound K p
  have hzero : ∀ m, ∀ hm : N ≤ m,
      actualAmbientTraceProjector K p N C hpair m hm w = 0 := by
    intro m hm
    obtain ⟨σ, hfix, hscalar⟩ := nt0133_exists_level_fixer K p m n hn
    let c : K := padicToBase K p ((generalCyclotomicCharacter K p σ).val : ℚ_[p])
    have heigen : nt0133CompletedUnionAction K p σ w = c ^ n • w := by
      apply Subtype.ext
      rw [nt0133CompletedUnionAction_coe, Submodule.coe_smul]
      change completedGaloisAut K σ x = c ^ n • x
      rw [Algebra.smul_def, map_zpow₀]
      exact (hx σ).trans (mul_comm _ _)
    have heq := nt0133AmbientProjector_invariant K p N C hpair m hm σ hfix w
    rw [heigen, map_smul] at heq
    have hz : (c ^ n - 1) • actualAmbientTraceProjector K p N C hpair m hm w = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hscalar)
  by_contra hx0
  have hw0 : w ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hden : 0 < C + 1 := by linarith
  obtain ⟨y, hy⟩ := (actualUnionEmbedding_dense K p).exists_dist_lt w (div_pos hwpos hden)
  obtain ⟨m, hm, hym⟩ := actualCyclotomicUnion_exists_level_ge K p N y
  let z : NT0133TateH020261021_L K p m := ⟨y.val, hym⟩
  have hyz : actualUnionEmbedding K p y = actualUnionEmbedding K p
      ((IntermediateField.inclusion (actualCyclotomicUnion_level_le K p m)) z) :=
    Subtype.ext rfl
  let P := actualAmbientTraceProjector K p N C hpair m hm
  have hPy : P (actualUnionEmbedding K p y) = z := by
    dsimp only [P]
    rw [hyz, actualAmbientTraceProjector_coe,
      actualUnionTrace_level K p m m (Nat.le_refl m) z,
      actualPairTrace_self]
  have hnorm : ‖actualUnionEmbedding K p y‖ ≤ C * ‖w - actualUnionEmbedding K p y‖ := by
    calc
      ‖actualUnionEmbedding K p y‖ = ‖z‖ := rfl
      _ = ‖P (actualUnionEmbedding K p y)‖ := congrArg norm hPy.symm
      _ = ‖P (actualUnionEmbedding K p y - w)‖ := by
        rw [map_sub, hzero m hm, sub_zero]
      _ ≤ C * ‖actualUnionEmbedding K p y - w‖ :=
        nt0133AmbientProjector_bound K p N C hpair m hm _
      _ = C * ‖w - actualUnionEmbedding K p y‖ := by rw [norm_sub_rev]
  have htri : ‖w‖ ≤ ‖w - actualUnionEmbedding K p y‖ + ‖actualUnionEmbedding K p y‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (w - actualUnionEmbedding K p y) (actualUnionEmbedding K p y)
  have hdist : ‖w - actualUnionEmbedding K p y‖ < ‖w‖ / (C + 1) := by
    change dist (w : Completed K) (actualUnionEmbedding K p y : Completed K) < _ at hy
    simpa only [dist_eq_norm] using hy
  have hbad : ‖w‖ < ‖w‖ := by
    calc
      ‖w‖ ≤ (C + 1) * ‖w - actualUnionEmbedding K p y‖ := by nlinarith
      _ < (C + 1) * (‖w‖ / (C + 1)) := mul_lt_mul_of_pos_left hdist hden
      _ = ‖w‖ := mul_div_cancel₀ _ hden.ne'
  exact (lt_irrefl _) hbad

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133TateH020261021 -/


/- BEGIN solutions.ProofSupport.NT0133GeneratorMultiplication: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Multiplication support for the actual generator filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

open ValuedFontaine

omit [IsDiscreteValuationRing (baseIntegers K)]
  [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
  [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] in
/-- Two selected generator units differ by the image of a unit of the
unlocalized completion. -/
theorem nt0133GeneratorUnitRatio
    (a b : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p}) :
    ∃ u : (deRhamPlus (Completed K) p)ˣ,
      generalThetaGeneratorUnit K p b =
        generalThetaGeneratorUnit K p a *
          u.map (toGeneralGeneratorDeRham K p) := by
  obtain ⟨u, hu⟩ := nt0133CompletedGeneratorsAssociated (Completed K) p a b
  refine ⟨u, ?_⟩
  apply Units.ext
  change (generalThetaGeneratorUnit K p b :
    deRhamGeneratorLocalization (Completed K) p) =
      (generalThetaGeneratorUnit K p a : _) *
        toGeneralGeneratorDeRham K p u
  have ha : (generalThetaGeneratorUnit K p a :
      deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p (toDeRhamPlus (Completed K) p a.val) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨toDeRhamPlus (Completed K) p a.val,
        Submonoid.subset_closure ⟨a.val, a.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  have hb : (generalThetaGeneratorUnit K p b :
      deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p (toDeRhamPlus (Completed K) p b.val) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨toDeRhamPlus (Completed K) p b.val,
        Submonoid.subset_closure ⟨b.val, b.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [ha, hb, ← map_mul]
  exact congrArg (toGeneralGeneratorDeRham K p) hu.symm

/-- Products of pure generators from two filtration pieces belong to the
piece indexed by the sum. -/
theorem nt0133GeneratorProductMem
    (i j : ℤ)
    (a b : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p})
    (r s : deRhamPlus (Completed K) p) :
    ((((generalThetaGeneratorUnit K p a)^i :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
        toGeneralGeneratorDeRham K p r) *
      ((((generalThetaGeneratorUnit K p b)^j :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
          toGeneralGeneratorDeRham K p s) ∈
      generalGeneratorFiltrationK K p (i + j) := by
  obtain ⟨u, hu⟩ := nt0133GeneratorUnitRatio K p a b
  have hz : (((generalThetaGeneratorUnit K p b)^j :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) :
        deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p a)^j :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p (u^j : (deRhamPlus (Completed K) p)ˣ) := by
    rw [hu, mul_zpow]
    simp only [Units.val_mul]
    congr 1
    simpa only [Units.coe_map] using congrArg Units.val
      ((Units.map (toGeneralGeneratorDeRham K p).toMonoidHom).map_zpow u j).symm
  apply Submodule.subset_span
  refine ⟨a, (u^j : (deRhamPlus (Completed K) p)ˣ) * r * s, ?_⟩
  rw [hz, map_mul, map_mul]
  have hp : (((generalThetaGeneratorUnit K p a)^i :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
      (((generalThetaGeneratorUnit K p a)^j :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) =
      (((generalThetaGeneratorUnit K p a)^(i+j) :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) := by
    rw [← Units.val_mul, ← zpow_add]
  calc
    _ = ((((generalThetaGeneratorUnit K p a)^i :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
        (((generalThetaGeneratorUnit K p a)^j :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) : _)) *
        (toGeneralGeneratorDeRham K p (u^j : (deRhamPlus (Completed K) p)ˣ) *
          toGeneralGeneratorDeRham K p r * toGeneralGeneratorDeRham K p s) := by ring
    _ = _ := by rw [hp]

/-- The constructed generator filtration is multiplicative. -/
theorem nt0133GeneratorFiltration_mul (i j : ℤ)
    (x y : deRhamGeneratorLocalization (Completed K) p)
    (hx : x ∈ generalGeneratorFiltrationK K p i)
    (hy : y ∈ generalGeneratorFiltrationK K p j) :
    x * y ∈ generalGeneratorFiltrationK K p (i + j) := by
  unfold generalGeneratorFiltrationK at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, r, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, s, rfl⟩ := hy
      exact nt0133GeneratorProductMem K p i j a b r s
    | zero => simp
    | add y z _ _ hxy hxz => simpa only [mul_add] using
        (generalGeneratorFiltrationK K p (i + j)).add_mem hxy hxz
    | smul c y _ hxy =>
      rw [mul_smul_comm]
      exact (generalGeneratorFiltrationK K p (i + j)).smul_mem c hxy
  | zero => simp
  | add x z _ _ hxy hxz => simpa only [add_mul] using
      (generalGeneratorFiltrationK K p (i + j)).add_mem hxy hxz
  | smul c x _ hxy =>
    rw [smul_mul_assoc]
    exact (generalGeneratorFiltrationK K p (i + j)).smul_mem c hxy

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END solutions.ProofSupport.NT0133GeneratorMultiplication -/


/- BEGIN solutions.ProofSupport.NT0133SingleGeneratorFiltration: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! All actual theta generators give the same period-ring filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
open scoped NNReal
open ValuedFontaine

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem generalGeneratorFiltrationK_eq_selected (i : ℤ)
    (e : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p}) :
    generalGeneratorFiltrationK K p i =
      Submodule.span K {x | ∃ b : deRhamPlus (Completed K) p,
        x = (((generalThetaGeneratorUnit K p e)^i :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
              toGeneralGeneratorDeRham K p b} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, b, rfl⟩
    obtain ⟨u, hu⟩ := nt0133GeneratorUnitRatio K p e a
    have hz : (((generalThetaGeneratorUnit K p a)^i :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p e)^i :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p (u^i : (deRhamPlus (Completed K) p)ˣ) := by
      rw [hu, mul_zpow]
      simp only [Units.val_mul]
      congr 1
      simpa only [Units.coe_map] using congrArg Units.val
        ((Units.map (toGeneralGeneratorDeRham K p).toMonoidHom).map_zpow u i).symm
    apply Submodule.subset_span
    refine ⟨(u^i : (deRhamPlus (Completed K) p)ˣ) * b, ?_⟩
    rw [hz, map_mul]
    ring
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    apply Submodule.subset_span
    exact ⟨e, b, rfl⟩

theorem generalGeneratorFiltrationK_nat_eq_projective_span (n : ℕ) :
    generalGeneratorFiltrationK K p (n : ℤ) =
      Submodule.span K
        (toGeneralGeneratorDeRham K p ''
          (deRhamProjectiveFiltration (Completed K) p n :
            Set (deRhamPlus (Completed K) p))) := by
  let e : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  let t := toDeRhamPlus (Completed K) p (explicitThetaQKernelElement (Completed K) p)
  have he : (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p t :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨t, Submonoid.subset_closure
        ⟨e.val, e.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  have hpow : (((generalThetaGeneratorUnit K p e)^((n : ℕ) : ℤ) :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) :
        deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p (t ^ n) := by
    rw [zpow_natCast]
    change (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) ^ n = _
    rw [he, map_pow]
  rw [generalGeneratorFiltrationK_eq_selected K p (n : ℤ) e]
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨t ^ n * b, ?_, ?_⟩
    · rw [deRhamProjectiveFiltration_eq_span_explicit_pow (Completed K) p n]
      exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    · rw [hpow, map_mul]
  · rintro ⟨b, hb, rfl⟩
    rw [deRhamProjectiveFiltration_eq_span_explicit_pow (Completed K) p n] at hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨c, ?_⟩
    rw [hc, map_mul, ← hpow]

theorem generalGeneratorFiltrationK_nat_eq_projective_image (n : ℕ) :
    (generalGeneratorFiltrationK K p (n : ℤ) :
      Set (deRhamGeneratorLocalization (Completed K) p)) =
      toGeneralGeneratorDeRham K p ''
        (deRhamProjectiveFiltration (Completed K) p n :
          Set (deRhamPlus (Completed K) p)) := by
  rw [generalGeneratorFiltrationK_nat_eq_projective_span K p n]
  ext x
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, (deRhamProjectiveFiltration (Completed K) p n).zero_mem,
        map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, (deRhamProjectiveFiltration (Completed K) p n).add_mem ha hb,
        map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      refine ⟨generalDeRhamLift K p c * b,
        (deRhamProjectiveFiltration (Completed K) p n).mul_mem_left _ hb, ?_⟩
      rw [map_mul]
      change c • toGeneralGeneratorDeRham K p b =
        baseToGeneratorDeRham K p c * toGeneralGeneratorDeRham K p b
      rfl
  · intro hx
    exact Submodule.subset_span hx

theorem toGeneralGeneratorDeRham_mem_filtration_iff (n : ℕ)
    (b : deRhamPlus (Completed K) p) :
    toGeneralGeneratorDeRham K p b ∈ generalGeneratorFiltrationK K p (n : ℤ) ↔
      b ∈ deRhamProjectiveFiltration (Completed K) p n := by
  rw [← SetLike.mem_coe, generalGeneratorFiltrationK_nat_eq_projective_image K p n]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hinj := toGeneratorDeRham_injective (Completed K) p
    exact (hinj heq) ▸ ha
  · intro hb
    exact ⟨b, hb, rfl⟩

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END solutions.ProofSupport.NT0133SingleGeneratorFiltration -/


/- BEGIN Common.PAdicHodge.GeneralDeRhamFiltrationAction: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! The actual absolute Galois action preserves the general-base
theta-generator filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

omit [IsDiscreteValuationRing (baseIntegers K)]
  [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
  [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] in
private theorem GeneralDeRhamFiltrationAction_galois_thetaGenerator_mem (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
      a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) a.val ∈
        ValuedFontaine.thetaKernelGenerators (Completed K) p := by
  let e := ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
    (completedGaloisValuedHom K σ)
  have h := congrArg
    (fun I : Ideal (ValuedFontaine.AInfInvertP (Completed K) p) =>
      I.map e.toRingHom) a.property
  change (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)).map e.toRingHom =
    (Ideal.span {a.val}).map e.toRingHom at h
  rw [ValuedFontaine.valuedAutomorphismAInfInvertP_mapThetaKer,
    Ideal.map_span, Set.image_singleton] at h
  exact h

private theorem GeneralDeRhamFiltrationAction_galois_thetaGeneratorUnit (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
      a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
    deRhamGaloisHom K p σ
      (generalThetaGeneratorUnit K p a :
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
      (generalThetaGeneratorUnit K p
        ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
          (completedGaloisValuedHom K σ) a.val,
          GeneralDeRhamFiltrationAction_galois_thetaGenerator_mem K p σ a⟩ :
            ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) := by
  have hu (b : {b : ValuedFontaine.AInfInvertP (Completed K) p //
      b ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
      (generalThetaGeneratorUnit K p b :
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p
          (ValuedFontaine.toDeRhamPlus (Completed K) p b.val) :=
    (IsLocalization.map_units
      (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)
      (⟨ValuedFontaine.toDeRhamPlus (Completed K) p b.val,
        Submonoid.subset_closure ⟨b.val, b.property, rfl⟩⟩ :
          ValuedFontaine.nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [hu a, deRhamGaloisHom_algebraMap]
  change toGeneralGeneratorDeRham K p
    (ValuedFontaine.valuedAutomorphismDeRhamPlus (Completed K) p
      (completedGaloisValuedHom K σ)
      (ValuedFontaine.toDeRhamPlus (Completed K) p a.val)) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlus_toDeRhamPlus]
  exact (hu ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
    (completedGaloisValuedHom K σ) a.val,
    GeneralDeRhamFiltrationAction_galois_thetaGenerator_mem K p σ a⟩).symm

/-- Every actual Galois automorphism preserves each integer-indexed
theta-generator filtration term. -/
theorem generalGeneratorFiltrationK_galois (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (i : ℤ) {x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p}
    (hx : x ∈ generalGeneratorFiltrationK K p i) :
    deRhamGaloisHom K p σ x ∈ generalGeneratorFiltrationK K p i := by
  let e := generalDeRhamGaloisAlgHom K p σ
  have hgen : ∀ y ∈ {y : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p |
      ∃ a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
        a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p},
      ∃ b : ValuedFontaine.deRhamPlus (Completed K) p,
        y = (((generalThetaGeneratorUnit K p a)^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
            ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) *
            toGeneralGeneratorDeRham K p b},
      e y ∈ generalGeneratorFiltrationK K p i := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := hy
    apply Submodule.subset_span
    let a' : {a : ValuedFontaine.AInfInvertP (Completed K) p //
        a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p} :=
      ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ) a.val,
        GeneralDeRhamFiltrationAction_galois_thetaGenerator_mem K p σ a⟩
    refine ⟨a', deRhamPlusGaloisHom K p σ b, ?_⟩
    change deRhamGaloisHom K p σ
      (((((generalThetaGeneratorUnit K p a)^i :
        (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) *
            toGeneralGeneratorDeRham K p b)) = _
    rw [map_mul, deRhamGaloisHom_algebraMap]
    have hz : deRhamGaloisHom K p σ
        (((generalThetaGeneratorUnit K p a)^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p a')^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) := by
      have hu : Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom
          (generalThetaGeneratorUnit K p a) = generalThetaGeneratorUnit K p a' := by
        apply Units.ext
        exact GeneralDeRhamFiltrationAction_galois_thetaGeneratorUnit K p σ a
      have hz' := congrArg Units.val
        ((Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom).map_zpow
          (generalThetaGeneratorUnit K p a) i)
      simpa only [Units.coe_map, hu] using hz'
    rw [hz]
  have hmap : (generalGeneratorFiltrationK K p i).map e.toLinearMap ≤
      generalGeneratorFiltrationK K p i := by
    unfold generalGeneratorFiltrationK
    exact (Submodule.map_span_le e.toLinearMap _ _).mpr hgen
  exact hmap ⟨x, hx, rfl⟩

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END Common.PAdicHodge.GeneralDeRhamFiltrationAction -/


/- BEGIN NT0133ActualLeading: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
open ValuedFontaine
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133ActualLeading_Period := deRhamGeneratorLocalization (Completed K) p
private abbrev NT0133ActualLeading_Plus := deRhamPlus (Completed K) p
private abbrev NT0133ActualLeading_theta : NT0133ActualLeading_Plus K p :=
  toDeRhamPlus (Completed K) p
    (explicitThetaQKernelElement (Completed K) p)
private abbrev NT0133ActualLeading_thetaUnit : (NT0133ActualLeading_Period K p)ˣ :=
  generalThetaGeneratorUnit K p
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩

private theorem NT0133ActualLeading_thetaUnit_val : (NT0133ActualLeading_thetaUnit K p : NT0133ActualLeading_Period K p) =
    toGeneralGeneratorDeRham K p (NT0133ActualLeading_theta K p) :=
  (IsLocalization.map_units (NT0133ActualLeading_Period K p)
    (⟨NT0133ActualLeading_theta K p, Submonoid.subset_closure
      ⟨explicitThetaQKernelElement (Completed K) p,
        explicitThetaQKernelElement_mem_generators (Completed K) p, rfl⟩⟩ :
      nativeInvertedSubmonoid (Completed K) p)).unit_spec

/-- Every element of an integer filtration step has a NT0133ActualLeading_theta-power coefficient
in the actual plus ring. -/
theorem nt0133_period_coefficient_exists (n : ℤ) (x : NT0133ActualLeading_Period K p)
    (hx : x ∈ generalGeneratorFiltrationK K p n) :
    ∃ a : NT0133ActualLeading_Plus K p,
      x = ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
        toGeneralGeneratorDeRham K p a := by
  let e : {a : AInfInvertP (Completed K) p //
      a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  rw [generalGeneratorFiltrationK_eq_selected K p n e] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [ha, hb, map_add]
      ring
  | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨generalDeRhamLift K p c * a, ?_⟩
      rw [ha, map_mul]
      change c • (_ * toGeneralGeneratorDeRham K p a) = _
      rw [Algebra.smul_def]
      change baseToGeneratorDeRham K p c * _ = _
      change toGeneralGeneratorDeRham K p (generalDeRhamLift K p c) * _ = _
      ring

private theorem NT0133ActualLeading_nt0133_period_coefficient_unique (n : ℤ)
    (a b : NT0133ActualLeading_Plus K p)
    (h : ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
          toGeneralGeneratorDeRham K p a =
        ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
          toGeneralGeneratorDeRham K p b) : a = b := by
  letI : Field (NT0133ActualLeading_Period K p) :=
    (deRhamGeneratorLocalization_isField (Completed K) p).toField
  have heq : toGeneralGeneratorDeRham K p a =
      toGeneralGeneratorDeRham K p b :=
    mul_left_cancel₀ (Units.ne_zero (NT0133ActualLeading_thetaUnit K p ^ n)) h
  exact toGeneratorDeRham_injective (Completed K) p heq

/-- The coefficient obtained by dividing a filtered period by the chosen
NT0133ActualLeading_theta uniformizer power. -/
def nt0133_periodLeadingCoefficient (n : ℤ)
    (x : {x : NT0133ActualLeading_Period K p // x ∈ generalGeneratorFiltrationK K p n}) :
    Completed K :=
  deRhamReduction (Completed K) p
    (Classical.choose (nt0133_period_coefficient_exists K p n x.val x.property))

theorem nt0133_periodLeadingCoefficient_spec (n : ℤ)
    (x : {x : NT0133ActualLeading_Period K p // x ∈ generalGeneratorFiltrationK K p n})
    (a : NT0133ActualLeading_Plus K p)
    (ha : x.val = ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
      toGeneralGeneratorDeRham K p a) :
    nt0133_periodLeadingCoefficient K p n x =
      deRhamReduction (Completed K) p a := by
  unfold nt0133_periodLeadingCoefficient
  have hc := Classical.choose_spec
    (nt0133_period_coefficient_exists K p n x.val x.property)
  exact congrArg (deRhamReduction (Completed K) p)
    (NT0133ActualLeading_nt0133_period_coefficient_unique K p n _ _ (hc.symm.trans ha))

/-- This is the concrete kernel of the leading coefficient on the actual
integer filtration. -/
theorem nt0133_periodLeadingCoefficient_eq_zero_iff (n : ℤ)
    (x : {x : NT0133ActualLeading_Period K p // x ∈ generalGeneratorFiltrationK K p n}) :
    nt0133_periodLeadingCoefficient K p n x = 0 ↔
      x.val ∈ generalGeneratorFiltrationK K p (n + 1) := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p n x.val x.property
  rw [nt0133_periodLeadingCoefficient_spec K p n x a ha]
  let e : {a : AInfInvertP (Completed K) p //
      a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  constructor
  · intro hred
    have hmem : a ∈ RingHom.ker (deRhamReduction (Completed K) p) := hred
    rw [deRhamReduction_ker_eq_span_explicit (Completed K) p,
      Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    rw [generalGeneratorFiltrationK_eq_selected K p (n + 1) e]
    apply Submodule.subset_span
    refine ⟨b, ?_⟩
    rw [ha, hb, map_mul, ← NT0133ActualLeading_thetaUnit_val K p]
    rw [show NT0133ActualLeading_thetaUnit K p ^ (n + 1) =
        NT0133ActualLeading_thetaUnit K p ^ n * NT0133ActualLeading_thetaUnit K p by rw [zpow_add, zpow_one]]
    simp only [Units.val_mul]
    ring
  · intro hnext
    obtain ⟨b, hb⟩ := nt0133_period_coefficient_exists K p (n + 1)
      x.val hnext
    have hcoef : a = NT0133ActualLeading_theta K p * b := by
      apply NT0133ActualLeading_nt0133_period_coefficient_unique K p n
      calc
        ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
            toGeneralGeneratorDeRham K p a = x.val := ha.symm
        _ = ((NT0133ActualLeading_thetaUnit K p ^ (n + 1) : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
            toGeneralGeneratorDeRham K p b := hb
        _ = ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
            toGeneralGeneratorDeRham K p (NT0133ActualLeading_theta K p * b) := by
          rw [map_mul, ← NT0133ActualLeading_thetaUnit_val K p]
          rw [show NT0133ActualLeading_thetaUnit K p ^ (n + 1) =
              NT0133ActualLeading_thetaUnit K p ^ n * NT0133ActualLeading_thetaUnit K p by rw [zpow_add, zpow_one]]
          simp only [Units.val_mul]
          ring
    rw [hcoef, map_mul]
    have ht : NT0133ActualLeading_theta K p ∈ RingHom.ker (deRhamReduction (Completed K) p) := by
      rw [deRhamReduction_ker_eq_span_explicit (Completed K) p]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker.mp ht, zero_mul]

/-- The actual leading coefficient transforms by the degree-n power of
the unit relating the Galois conjugate of NT0133ActualLeading_theta to NT0133ActualLeading_theta. -/
theorem nt0133_periodLeadingCoefficient_galois (n : ℤ)
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (u : NT0133ActualLeading_Plus K p) (hu : IsUnit u)
    (hfactor : deRhamPlusGaloisHom K p σ (NT0133ActualLeading_theta K p) =
      u * NT0133ActualLeading_theta K p)
    (x : {x : NT0133ActualLeading_Period K p // x ∈ generalGeneratorFiltrationK K p n}) :
    nt0133_periodLeadingCoefficient K p n
      ⟨deRhamGaloisHom K p σ x.val,
        generalGeneratorFiltrationK_galois K p σ n x.property⟩ =
      deRhamReduction (Completed K) p ((hu.unit ^ n : (NT0133ActualLeading_Plus K p)ˣ) : NT0133ActualLeading_Plus K p) *
        completedGaloisAut K σ (nt0133_periodLeadingCoefficient K p n x) := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p n x.val x.property
  have htheta :
      Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom (NT0133ActualLeading_thetaUnit K p) =
        Units.map (toGeneralGeneratorDeRham K p).toMonoidHom hu.unit *
          NT0133ActualLeading_thetaUnit K p := by
    apply Units.ext
    simp only [Units.coe_map, Units.val_mul, NT0133ActualLeading_thetaUnit_val]
    change deRhamGaloisHom K p σ
      (toGeneralGeneratorDeRham K p (NT0133ActualLeading_theta K p)) =
      toGeneralGeneratorDeRham K p (hu.unit : NT0133ActualLeading_Plus K p) *
        toGeneralGeneratorDeRham K p (NT0133ActualLeading_theta K p)
    rw [deRhamGaloisHom_algebraMap, hfactor, map_mul]
    rw [hu.unit_spec]
  have hpow :
      deRhamGaloisHom K p σ
        ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) =
        ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
          toGeneralGeneratorDeRham K p
            ((hu.unit ^ n : (NT0133ActualLeading_Plus K p)ˣ) : NT0133ActualLeading_Plus K p) := by
    have hmap :
        deRhamGaloisHom K p σ
          ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) =
          ((Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom
            (NT0133ActualLeading_thetaUnit K p)) ^ n : (NT0133ActualLeading_Period K p)ˣ) := by
      simpa only [Units.coe_map] using (congrArg Units.val
        ((Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom).map_zpow
          (NT0133ActualLeading_thetaUnit K p) n))
    rw [hmap, htheta, mul_zpow, Units.val_mul, mul_comm]
    congr 1
    simpa only [Units.coe_map] using (congrArg Units.val
      ((Units.map (toGeneralGeneratorDeRham K p).toMonoidHom).map_zpow
        hu.unit n)).symm
  have hrepr : deRhamGaloisHom K p σ x.val =
      ((NT0133ActualLeading_thetaUnit K p ^ n : (NT0133ActualLeading_Period K p)ˣ) : NT0133ActualLeading_Period K p) *
        toGeneralGeneratorDeRham K p
          (((hu.unit ^ n : (NT0133ActualLeading_Plus K p)ˣ) : NT0133ActualLeading_Plus K p) *
            deRhamPlusGaloisHom K p σ a) := by
    rw [ha, map_mul, hpow, deRhamGaloisHom_algebraMap, map_mul]
    ring
  rw [nt0133_periodLeadingCoefficient_spec K p n _ _ hrepr,
    map_mul, deRhamReduction_galois]
  congr 1
  exact congrArg (completedGaloisAut K σ)
    (nt0133_periodLeadingCoefficient_spec K p n x a ha).symm

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualLeading -/


/- BEGIN NT0133AmbientCoordinates: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 5000000
variable {F K B V ι : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [AddCommGroup V] [Module F V] [DecidableEq ι]

/-- The ambient tensor filtration can be checked in every coordinate of a
basis of the original representation. -/
theorem mem_ambientFiltration_iff_basis_coordinates
    (β : Module.Basis ι F V) (FilB : ℤ → Submodule K B)
    (n : ℤ) (x : B ⊗[F] V) :
    x ∈ ambientFiltration (F := F) (V := V) FilB n ↔
      ∀ i, (TensorProduct.equivFinsuppOfBasisRight (M := B) β x) i ∈ FilB n := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B) β
  have hcoordK (k : K) (y : B ⊗[F] V) (i : ι) :
      e (k • y) i = k • e y i := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        rw [TensorProduct.smul_tmul']
        change (TensorProduct.equivFinsuppOfBasisRight β) ((k • b) ⊗ₜ[F] v) i =
          k • ((TensorProduct.equivFinsuppOfBasisRight β) (b ⊗ₜ[F] v) i)
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        rw [smul_comm]
    | add y z hy hz =>
        simp only [smul_add, map_add, Finsupp.add_apply, hy, hz, smul_add]
  constructor
  · intro hx i
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨b, hb, v, rfl⟩ := hy
        change (TensorProduct.equivFinsuppOfBasisRight β) (b ⊗ₜ[F] v) i ∈ FilB n
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        rw [show (β.repr v i) • b =
          (algebraMap F K (β.repr v i)) • b from
            (IsScalarTower.algebraMap_smul K (β.repr v i) b).symm]
        exact (FilB n).smul_mem _ hb
    | zero => simp
    | add y z _ _ hy hz =>
        rw [map_add, Finsupp.add_apply]
        exact (FilB n).add_mem hy hz
    | smul k y _ hy =>
        rw [hcoordK]
        exact (FilB n).smul_mem k hy
  · intro hx
    rw [← e.symm_apply_apply x,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.subset_span ⟨e x i, hx i, β i, rfl⟩

theorem ambient_filtration_antitone
    (FilB : ℤ → Submodule K B) (hanti : Antitone FilB) :
    Antitone (ambientFiltration (F := F) (V := V) FilB) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨b, hb, v, rfl⟩
  exact ⟨b, hanti hij hb, v, rfl⟩

theorem ambient_filtration_exhaustive
    (FilB : ℤ → Submodule K B) (hanti : Antitone FilB)
    (hexhaustive : ∀ b : B, ∃ n, b ∈ FilB n) :
    ∀ x : B ⊗[F] V, ∃ n, x ∈ ambientFiltration (F := F) (V := V) FilB n := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (ambientFiltration (F := F) (V := V) FilB 0).zero_mem⟩
  | tmul b v =>
      obtain ⟨n, hn⟩ := hexhaustive b
      exact ⟨n, Submodule.subset_span ⟨b, hn, v, rfl⟩⟩
  | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨min i j, Submodule.add_mem _
        ((ambient_filtration_antitone FilB hanti) (min_le_left i j) hi)
        ((ambient_filtration_antitone FilB hanti) (min_le_right i j) hj)⟩

theorem ambient_filtration_separated
    (β : Module.Basis ι F V) (FilB : ℤ → Submodule K B)
    (hseparated : ∀ b : B, b ≠ 0 → ∃ n, b ∉ FilB n) :
    ∀ x : B ⊗[F] V, x ≠ 0 →
      ∃ n, x ∉ ambientFiltration (F := F) (V := V) FilB n := by
  intro x hx
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B) β
  have he : e x ≠ 0 := by
    intro hzero
    exact hx (e.injective (hzero.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
  obtain ⟨n, hn⟩ := hseparated (e x i) hi
  exact ⟨n, fun hmem =>
    hn ((mem_ambientFiltration_iff_basis_coordinates β FilB n x).mp hmem i)⟩

/-- A basis adapted to a decreasing integer filtration has independent
leading classes in each degree. -/
theorem adapted_basis_fiber_leading_independent
    (D : Type*) [AddCommGroup D] [Module K D]
    (β : Module.Basis ι K D) (Fil : ℤ → Submodule K D)
    (deg : ι → ℤ)
    (hAdapt : ∀ n d, d ∈ Fil n ↔ ∀ i, deg i < n → β.repr d i = 0)
    (m : ℤ) (s : Finset {i : ι // deg i = m})
    (c : {i : ι // deg i = m} → K)
    (hmem : (∑ i ∈ s, c i • β i.val) ∈ Fil (m + 1)) :
    ∀ i ∈ s, c i = 0 := by
  classical
  intro i hi
  have hcoord := (hAdapt (m + 1) _).mp hmem i.val (by omega)
  simp only [map_sum, map_smul, β.repr_self] at hcoord
  simp [Finset.sum_apply, Finsupp.single_apply] at hcoord
  have hval (j : {i : ι // deg i = m}) : (j.val = i.val) ↔ j = i :=
    Subtype.ext_iff.symm
  simp_rw [hval] at hcoord
  simpa [Finset.sum_ite_eq', hi] using hcoord

/-- The degree-m adapted basis vectors remain independent after reduction
modulo the next filtration step. -/
theorem adapted_basis_quotient_independent
    (D : Type*) [AddCommGroup D] [Module K D]
    (β : Module.Basis ι K D) (Fil : ℤ → Submodule K D)
    (deg : ι → ℤ)
    (hAdapt : ∀ n d, d ∈ Fil n ↔ ∀ i, deg i < n → β.repr d i = 0)
    (m : ℤ) :
    LinearIndependent K (fun i : {i : ι // deg i = m} =>
      (Fil (m + 1)).mkQ (β i.val)) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hzero i hi
  have hmem : (∑ j ∈ s, c j • β j.val) ∈ Fil (m + 1) := by
    rw [← (Fil (m + 1)).ker_mkQ]
    change (Fil (m + 1)).mkQ (∑ j ∈ s, c j • β j.val) = 0
    simpa only [map_sum, map_smul] using hzero
  exact adapted_basis_fiber_leading_independent D β Fil deg hAdapt m s c hmem i hi

/-- An exhaustive separated decreasing filtration on a finite-dimensional
vector space is eventually top and eventually bottom. -/
theorem finite_filtration_bounds
    (D : Type*) [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (Fil : ℤ → Submodule K D) (hanti : Antitone Fil)
    (hexhaustive : ∀ x : D, ∃ n, x ∈ Fil n)
    (hseparated : ∀ x : D, x ≠ 0 → ∃ n, x ∉ Fil n) :
    ∃ lo hi : ℤ, Fil lo = ⊤ ∧ Fil hi = ⊥ := by
  letI : IsArtinian K D := inferInstance
  have hrange : (Set.range Fil).Nonempty := ⟨Fil 0, ⟨0, rfl⟩⟩
  obtain ⟨M, ⟨lo, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr inferInstance) (Set.range Fil) hrange
  have hlo : Fil lo = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨n, hn⟩ := hexhaustive x
    rcases le_total n lo with hnl | hln
    · have hle : Fil lo ≤ Fil n := hanti hnl
      have heq : Fil lo = Fil n := by
        apply eq_of_le_of_not_lt hle
        exact hmax (Fil n) ⟨n, rfl⟩
      exact heq ▸ hn
    · exact hanti hln hn
  obtain ⟨N, ⟨hi, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (Set.range Fil) hrange
  have hhi : Fil hi = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    by_contra hx0
    obtain ⟨n, hn⟩ := hseparated x hx0
    rcases le_total n hi with hni | hin
    · exact hn (hanti hni hx)
    · have hle : Fil n ≤ Fil hi := hanti hin
      have heq : Fil n = Fil hi := by
        apply eq_of_le_of_not_lt hle
        intro hlt
        exact hmin (Fil n) ⟨n, rfl⟩ hlt
      exact hn (heq ▸ hx)
  exact ⟨lo, hi, hlo, hhi⟩

theorem finite_filtration_jumps
    (D : Type*) [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (Fil : ℤ → Submodule K D) (hanti : Antitone Fil)
    (hexhaustive : ∀ x : D, ∃ n, x ∈ Fil n)
    (hseparated : ∀ x : D, x ≠ 0 → ∃ n, x ∉ Fil n) :
    {n : ℤ | Fil n ≠ Fil (n + 1)}.Finite := by
  obtain ⟨lo, hi, hlo, hhi⟩ :=
    finite_filtration_bounds D Fil hanti hexhaustive hseparated
  apply (Set.finite_Ico lo hi).subset
  intro n hn
  have hnlo : lo ≤ n := by
    by_contra h
    have hnl : n + 1 ≤ lo := by omega
    have h0 : Fil n = ⊤ := top_unique (hlo ▸ hanti (by omega : n ≤ lo))
    have h1 : Fil (n + 1) = ⊤ := top_unique (hlo ▸ hanti hnl)
    exact hn (h0.trans h1.symm)
  have hnhi : n < hi := by
    by_contra h
    have hh : hi ≤ n := by omega
    have h0 : Fil n = ⊥ := bot_unique (hhi ▸ hanti hh)
    have h1 : Fil (n + 1) = ⊥ :=
      bot_unique (hhi ▸ hanti (by omega : hi ≤ n + 1))
    exact hn (h0.trans h1.symm)
  exact Set.mem_Ico.mpr ⟨hnlo, hnhi⟩

universe uι uD

/-- Extend a basis of a smaller subspace to one of a larger subspace, with a
sum index whose left summand is the original basis. -/
theorem basis_submodule_extend
    (D : Type uD) [AddCommGroup D] [Module K D]
    (P Q : Submodule K D) (hPQ : P ≤ Q)
    {ι : Type uι} (β : Module.Basis ι K P) :
    ∃ (κ : Type uD) (γ : Module.Basis κ K Q) (f : ι → κ),
      Function.Injective f ∧
      (∀ i : ι, (γ (f i) : D) = β i) ∧
      (∀ j : κ, j ∉ Set.range f → (γ j : D) ∉ P) := by
  let v : ι → Q := fun i => ⟨β i, hPQ (β i).property⟩
  have hv : LinearIndependent K v := by
    exact β.linearIndependent.map'
      (Submodule.inclusion hPQ)
      (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hPQ))
  let hs := hv.linearIndepOn_id
  let κ := hs.extend (Set.subset_univ _)
  let γ := Module.Basis.extend hs
  let f : ι → κ := fun i =>
    ⟨v i, (hs.subset_extend (Set.subset_univ _)) (Set.mem_range_self i)⟩
  refine ⟨κ, γ, f, ?_, ?_, ?_⟩
  · intro i j hij
    exact hv.injective (congrArg Subtype.val hij)
  · intro i
    change ((γ (f i) : Q) : D) = β i
    rw [Module.Basis.extend_apply_self]
  · intro j hj hjP
    have hjspan : (γ j : Q) ∈ Submodule.span K (Set.range v) := by
      have hmapped : (γ j : Q) ∈ Submodule.map (Submodule.inclusion hPQ)
          (Submodule.span K (Set.range β)) := by
        rw [β.span_eq]
        exact ⟨⟨γ j, hjP⟩, Submodule.mem_top, rfl⟩
      have heq : Submodule.map (Submodule.inclusion hPQ)
          (Submodule.span K (Set.range β)) = Submodule.span K (Set.range v) := by
        rw [Submodule.map_span]
        congr 1
        ext x
        constructor
        · rintro ⟨y, ⟨i, hi⟩, hy⟩
          subst y
          subst x
          exact ⟨i, rfl⟩
        · rintro ⟨i, hi⟩
          subst x
          exact ⟨β i, ⟨i, rfl⟩, rfl⟩
      exact heq ▸ hmapped
    have hsupport : ↑(γ.repr (γ j)).support ⊆ Set.range f := by
      apply (γ.mem_span_image).mp
      have heq : γ '' Set.range f = Set.range v := by
        ext x
        constructor
        · rintro ⟨k, ⟨i, rfl⟩, rfl⟩
          rw [Module.Basis.extend_apply_self]
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨f i, ⟨i, rfl⟩, by rw [Module.Basis.extend_apply_self]⟩
      rw [heq]
      exact hjspan
    have hjself : j ∈ (γ.repr (γ j)).support := by simp
    have hjrange : j ∈ Set.range f := hsupport hjself
    exact hj hjrange

/-- The coordinate and span formulations of an adapted basis are equivalent. -/
theorem adapted_basis_span_iff_coordinates
    (D : Type*) [AddCommGroup D] [Module K D]
    (β : Module.Basis ι K D) (Fil : ℤ → Submodule K D)
    (deg : ι → ℤ) :
    (∀ n, Fil n = Submodule.span K (β '' {i | n ≤ deg i})) ↔
    (∀ n d, d ∈ Fil n ↔ ∀ i, deg i < n → β.repr d i = 0) := by
  constructor
  · intro hspan n d
    rw [hspan, β.mem_span_image]
    constructor
    · intro hs i hi
      by_contra hne
      exact (not_le_of_gt hi) (hs (Finsupp.mem_support_iff.mpr hne))
    · intro h i hi
      by_contra hdeg
      exact (Finsupp.mem_support_iff.mp hi) (h i (lt_of_not_ge hdeg))
  · intro hcoord n
    ext d
    rw [hcoord, β.mem_span_image]
    constructor
    · intro h i hi
      by_contra hdeg
      exact (Finsupp.mem_support_iff.mp hi) (h i (lt_of_not_ge hdeg))
    · intro hs i hi
      by_contra hne
      exact (not_le_of_gt hi) (hs (Finsupp.mem_support_iff.mpr hne))

/-- A subspace basis spans that subspace in the ambient vector space. -/
theorem basis_submodule_span_range
    (D : Type*) [AddCommGroup D] [Module K D]
    (P : Submodule K D) {ι : Type*} (β : Module.Basis ι K P) :
    Submodule.span K (Set.range fun i => (β i : D)) = P := by
  have h := congrArg (Submodule.map P.subtype) β.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
  calc
    Submodule.span K (Set.range fun i => (β i : D)) =
        Submodule.span K (P.subtype '' Set.range β) := by
          congr 1
          ext x
          simp
    _ = P := h

/-- Finite downward induction constructs an adapted basis on every bounded
part of a decreasing filtration starting at a zero step. -/
theorem bounded_filtration_adapted_basis
    (D : Type uD) [AddCommGroup D] [Module K D]
    (Fil : ℤ → Submodule K D) (hanti : Antitone Fil)
    (hi : ℤ) (hhi : Fil hi = ⊥) (k : ℕ) :
    ∃ (κ : Type uD) (β : Module.Basis κ K (Fil (hi - k))) (deg : κ → ℤ),
      (∀ i, hi - k ≤ deg i) ∧
      ∀ n, hi - k ≤ n →
        Fil n = Submodule.span K
          ((fun i => (β i : D)) '' {i | n ≤ deg i}) := by
  classical
  induction k with
  | zero =>
      have hz : Fil (hi - (0 : ℕ)) = ⊥ := by simpa using hhi
      haveI : Subsingleton (Fil (hi - (0 : ℕ))) := by
        rw [hz]
        infer_instance
      refine ⟨PEmpty, Module.Basis.empty _, PEmpty.elim, ?_, ?_⟩
      · intro i; exact i.elim
      · intro n hn
        have hnzero : Fil n = ⊥ := le_bot_iff.mp (hhi ▸ hanti (by simpa using hn))
        rw [hnzero]
        apply le_antisymm bot_le
        apply Submodule.span_le.2
        rintro x ⟨i, -, rfl⟩
        exact i.elim
  | succ k ih =>
      obtain ⟨ι, β, deg, hdeg, hadapt⟩ := ih
      let t : ℤ := hi - (k + 1 : ℕ)
      have ht : hi - (k : ℤ) = t + 1 := by dsimp [t]; omega
      have hPQ : Fil (hi - k) ≤ Fil t := hanti (by omega)
      obtain ⟨κ, γ, f, hf, hγ, hnew⟩ := basis_submodule_extend D _ _ hPQ β
      let deg' : κ → ℤ := fun j =>
        if h : ∃ i, f i = j then deg (Classical.choose h) else t
      have hdegf (i : ι) : deg' (f i) = deg i := by
        dsimp [deg']
        rw [dif_pos ⟨i, rfl⟩]
        congr 1
        exact hf (Classical.choose_spec (show ∃ j, f j = f i from ⟨i, rfl⟩))
      have hdeg' (j : κ) : t ≤ deg' j := by
        dsimp [deg']
        split_ifs with h
        · have := hdeg (Classical.choose h); omega
        · exact le_rfl
      refine ⟨κ, γ, deg', hdeg', ?_⟩
      intro n hn
      by_cases hnt : n = t
      · subst n
        have hs : {i : κ | t ≤ deg' i} = Set.univ := by
          ext i; simp [hdeg']
        rw [hs, Set.image_univ]
        exact (basis_submodule_span_range D (Fil t) γ).symm
      · have hnt' : hi - (k : ℤ) ≤ n := by omega
        rw [hadapt n hnt']
        congr 1
        ext x
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨f i, by simpa [hdegf] using hi, hγ i⟩
        · rintro ⟨j, hj, rfl⟩
          have hrange : ∃ i, f i = j := by
            by_contra h
            have hdj : deg' j = t := by simp [deg', h]
            simp only [Set.mem_setOf_eq] at hj
            omega
          obtain ⟨i, rfl⟩ := hrange
          exact ⟨i, by simpa [hdegf] using hj, (hγ i).symm⟩

/-- Every exhaustive separated decreasing integer filtration on a finite
dimensional vector space admits a basis adapted to all filtration steps. -/
theorem finite_filtration_exists_adapted_basis
    (D : Type uD) [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (Fil : ℤ → Submodule K D) (hanti : Antitone Fil)
    (hexhaustive : ∀ x : D, ∃ n, x ∈ Fil n)
    (hseparated : ∀ x : D, x ≠ 0 → ∃ n, x ∉ Fil n) :
    ∃ (κ : Type uD) (β : Module.Basis κ K D) (deg : κ → ℤ),
      ∀ n, Fil n = Submodule.span K (β '' {i | n ≤ deg i}) := by
  classical
  obtain ⟨lo₀, hi, hlo₀, hhi⟩ :=
    finite_filtration_bounds D Fil hanti hexhaustive hseparated
  let lo := min lo₀ hi
  have hlohi : lo ≤ hi := min_le_right _ _
  have hlolo : lo ≤ lo₀ := min_le_left _ _
  have hlo : Fil lo = ⊤ := by
    apply top_unique
    exact hlo₀ ▸ hanti hlolo
  let k : ℕ := (hi - lo).toNat
  have hk : hi - (k : ℤ) = lo := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hlohi)]
    omega
  obtain ⟨κ, γ, deg, hdeg, hadapt⟩ :=
    bounded_filtration_adapted_basis D Fil hanti hi hhi k
  let e : Fil (hi - (k : ℤ)) ≃ₗ[K] D :=
    (LinearEquiv.ofEq _ _ (congrArg Fil hk)).trans
      (LinearEquiv.ofTop (Fil lo) hlo)
  let β : Module.Basis κ K D := γ.map e
  refine ⟨κ, β, deg, ?_⟩
  intro n
  by_cases hn : lo ≤ n
  · have h := hadapt n (by simpa [hk] using hn)
    have he (i : κ) : β i = (γ i : D) := by rfl
    rw [h]
    congr 1
  · have hnlo : n ≤ lo := le_of_not_ge hn
    have htop : Fil n = ⊤ := by
      apply top_unique
      exact hlo ▸ hanti hnlo
    have hs : {i : κ | n ≤ deg i} = Set.univ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hnlo.trans (by simpa [hk] using hdeg i)
    rw [htop, hs, Set.image_univ, β.span_eq]

/-- Coordinate formulation of the finite adapted basis construction. -/
theorem finite_filtration_exists_adapted_coordinates
    (D : Type uD) [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (Fil : ℤ → Submodule K D) (hanti : Antitone Fil)
    (hexhaustive : ∀ x : D, ∃ n, x ∈ Fil n)
    (hseparated : ∀ x : D, x ≠ 0 → ∃ n, x ∉ Fil n) :
    ∃ (κ : Type uD) (β : Module.Basis κ K D) (deg : κ → ℤ),
      ∀ n d, d ∈ Fil n ↔ ∀ i, deg i < n → β.repr d i = 0 := by
  classical
  obtain ⟨κ, β, deg, hspan⟩ :=
    finite_filtration_exists_adapted_basis D Fil hanti hexhaustive hseparated
  exact ⟨κ, β, deg,
    (adapted_basis_span_iff_coordinates D β Fil deg).mp hspan⟩

section SourceCoordinates

variable {G : Type*} [Group G]
variable (actB : G →* (B ≃ₐ[K] B))
variable (ρ : G →* (V ≃ₗ[F] V))

/-- In an adapted basis of the invariant space, membership in the convolution
filtration is the expected coordinatewise valuation bound. -/
theorem mem_sourceFiltration_iff_adapted_coordinates
    (β : Module.Basis ι K (invariants actB ρ))
    (FilB : ℤ → Submodule K B) (hFilB : Antitone FilB)
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ invariantFiltration actB ρ FilB n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (n : ℤ) (x : B ⊗[K] invariants actB ρ) :
    x ∈ sourceFiltration actB ρ FilB n ↔
      ∀ i, (TensorProduct.equivFinsuppOfBasisRight (M := B) β x) i ∈
        FilB (n - deg i) := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B) β
  let S : Submodule K (B ⊗[K] invariants actB ρ) :=
    ⨅ i, (FilB (n - deg i)).comap
      ((Finsupp.lapply i).comp e.toLinearMap)
  have hmemS (y : B ⊗[K] invariants actB ρ) :
      y ∈ S ↔ ∀ i, e y i ∈ FilB (n - deg i) := by
    simp [S, e]
  constructor
  · intro hx
    have hle : sourceFiltration actB ρ FilB n ≤ S := by
      unfold sourceFiltration
      apply iSup_le
      intro pq
      apply Submodule.span_le.2
      rintro y ⟨b, hb, d, hd, rfl⟩
      apply (hmemS _).mpr
      intro i
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      by_cases hdeg : deg i < pq.1.2
      · rw [(hAdapt pq.1.2 d).mp hd i hdeg, zero_smul]
        exact (FilB (n - deg i)).zero_mem
      · have hindex : n - deg i ≤ pq.1.1 := by
          have hpq := pq.property
          omega
        exact (FilB (n - deg i)).smul_mem _ (hFilB hindex hb)
    exact (hmemS x).mp (hle hx)
  · intro hx
    rw [← e.symm_apply_apply x,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    apply Submodule.sum_mem
    intro i hi
    unfold sourceFiltration
    let pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} :=
      ⟨(n - deg i, deg i), by omega⟩
    apply Submodule.mem_iSup_of_mem pq
    apply Submodule.subset_span
    refine ⟨e x i, hx i, β i, ?_, rfl⟩
    apply (hAdapt (deg i) (β i)).mpr
    intro j hj
    rw [β.repr_self, Finsupp.single_apply]
    simp only [ite_eq_right_iff]
    intro hji
    subst j
    omega

end SourceCoordinates

end
end LeanNTBench.PAdicHodge.PeriodComparison


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →*
  (V ≃ₗ[ℚ_[p]] V))

/-- The actual de Rham invariant filtration has only finitely many jumps.
The period-leading-degree and finite-dimensionality hypotheses are supplied
by separate parts of the NT0133 proof. -/
theorem nt0133_invariant_filtration_finite_jumps
    (hperiod : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      b ≠ 0 → ∃ m : ℤ,
        b ∈ generalGeneratorFiltrationK K p m ∧
        b ∉ generalGeneratorFiltrationK K p (m + 1))
    (hfinite : FiniteDimensional K (deRhamInvariants K p V ρ)) :
    {n : ℤ | PeriodComparison.invariantFiltration
      (generalDeRhamGaloisAlgHom K p) ρ
      (generalGeneratorFiltrationK K p) n ≠
      PeriodComparison.invariantFiltration
      (generalDeRhamGaloisAlgHom K p) ρ
      (generalGeneratorFiltrationK K p) (n + 1)}.Finite := by
  letI := hfinite
  let FilB := generalGeneratorFiltrationK K p
  let FilD := PeriodComparison.invariantFiltration
    (generalDeRhamGaloisAlgHom K p) ρ FilB
  have hantiB : Antitone FilB := by
    apply antitone_int_of_succ_le
    exact generalGeneratorFiltrationK_succ_le K p
  have hexB : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      ∃ n, b ∈ FilB n := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, hb ▸ (FilB 0).zero_mem⟩
    · obtain ⟨n, hn, _⟩ := hperiod b hb
      exact ⟨n, hn⟩
  have hsepB : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      b ≠ 0 → ∃ n, b ∉ FilB n := by
    intro b hb
    obtain ⟨n, _, hn⟩ := hperiod b hb
    exact ⟨n + 1, hn⟩
  have hantiD : Antitone FilD := by
    intro i j hij
    exact Submodule.comap_mono
      (PeriodComparison.ambient_filtration_antitone FilB hantiB hij)
  have hexD : ∀ d : deRhamInvariants K p V ρ, ∃ n, d ∈ FilD n := by
    intro d
    exact PeriodComparison.ambient_filtration_exhaustive FilB hantiB hexB d.val
  have hsepD : ∀ d : deRhamInvariants K p V ρ,
      d ≠ 0 → ∃ n, d ∉ FilD n := by
    intro d hd
    letI : Module.Free ℚ_[p] V := Module.Free.of_divisionRing ℚ_[p] V
    obtain ⟨n, hn⟩ := PeriodComparison.ambient_filtration_separated
      (Module.finBasis ℚ_[p] V) FilB hsepB d.val (by
        intro hz
        exact hd (Subtype.ext hz))
    exact ⟨n, hn⟩
  exact PeriodComparison.finite_filtration_jumps
    (deRhamInvariants K p V ρ) FilD hantiD hexD hsepD

/-- Coordinate form of the actual source filtration for an adapted basis of
the de Rham invariant space. -/
theorem nt0133_source_membership_adapted
    {ι : Type*} [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (n : ℤ) (x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p
      ⊗[K] deRhamInvariants K p V ρ) :
    x ∈ deRhamSourceFiltration K p V ρ n ↔
      ∀ i, (TensorProduct.equivFinsuppOfBasisRight
        (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) β x) i ∈
        generalGeneratorFiltrationK K p (n - deg i) := by
  exact PeriodComparison.mem_sourceFiltration_iff_adapted_coordinates
    (generalDeRhamGaloisAlgHom K p) ρ β
    (generalGeneratorFiltrationK K p)
    (by apply antitone_int_of_succ_le
        exact generalGeneratorFiltrationK_succ_le K p)
    deg hAdapt n x

/-- A nonzero class in the source associated graded has a coefficient with
nonzero shifted leading class. -/
theorem nt0133_source_leading_coefficient
    {ι : Type*} [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (m : ℤ) (x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p
      ⊗[K] deRhamInvariants K p V ρ)
    (hm : x ∈ deRhamSourceFiltration K p V ρ m)
    (hnext : x ∉ deRhamSourceFiltration K p V ρ (m + 1)) :
    ∃ i : ι,
      (TensorProduct.equivFinsuppOfBasisRight
        (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) β x) i ∈
          generalGeneratorFiltrationK K p (m - deg i) ∧
      (TensorProduct.equivFinsuppOfBasisRight
        (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) β x) i ∉
          generalGeneratorFiltrationK K p (m + 1 - deg i) := by
  have hcoords := (nt0133_source_membership_adapted K p V ρ β deg hAdapt m x).mp hm
  have hnot : ¬ ∀ i,
      (TensorProduct.equivFinsuppOfBasisRight
        (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) β x) i ∈
          generalGeneratorFiltrationK K p (m + 1 - deg i) := by
    intro h
    exact hnext ((nt0133_source_membership_adapted K p V ρ β deg hAdapt
      (m + 1) x).mpr h)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact ⟨i, hcoords i, hi⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133AmbientCoordinates -/


/- BEGIN NT0133StrictnessAssembly: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
open ValuedFontaine
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133StrictnessAssembly_Period := deRhamGeneratorLocalization (Completed K) p
private abbrev NT0133StrictnessAssembly_Plus := deRhamPlus (Completed K) p
private abbrev NT0133StrictnessAssembly_thetaUnit : (NT0133StrictnessAssembly_Period K p)ˣ :=
  generalThetaGeneratorUnit K p
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩

local instance : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem NT0133StrictnessAssembly_lead_add (n : ℤ)
    (x y : generalGeneratorFiltrationK K p n) :
    nt0133_periodLeadingCoefficient K p n (x + y) =
      nt0133_periodLeadingCoefficient K p n x +
        nt0133_periodLeadingCoefficient K p n y := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p n x.val x.property
  obtain ⟨b, hb⟩ := nt0133_period_coefficient_exists K p n y.val y.property
  have hadd : (x + y : generalGeneratorFiltrationK K p n).val =
      ((NT0133StrictnessAssembly_thetaUnit K p ^ n : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
        toGeneralGeneratorDeRham K p (a + b) := by
    change x.val + y.val = _
    rw [ha, hb, map_add]
    ring
  rw [nt0133_periodLeadingCoefficient_spec K p n (x + y) (a + b) hadd,
    nt0133_periodLeadingCoefficient_spec K p n x a ha,
    nt0133_periodLeadingCoefficient_spec K p n y b hb, map_add]

private theorem NT0133StrictnessAssembly_lead_smul (n : ℤ) (c : K)
    (x : generalGeneratorFiltrationK K p n) :
    nt0133_periodLeadingCoefficient K p n (c • x) =
      c • nt0133_periodLeadingCoefficient K p n x := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p n x.val x.property
  have hsmul : (c • x : generalGeneratorFiltrationK K p n).val =
      ((NT0133StrictnessAssembly_thetaUnit K p ^ n : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
        toGeneralGeneratorDeRham K p (generalDeRhamLift K p c * a) := by
    change c • x.val = _
    rw [ha, map_mul]
    rw [Algebra.smul_def]
    change baseToGeneratorDeRham K p c * _ = _
    change toGeneralGeneratorDeRham K p (generalDeRhamLift K p c) * _ = _
    ring
  rw [nt0133_periodLeadingCoefficient_spec K p n (c • x)
      (generalDeRhamLift K p c * a) hsmul,
    nt0133_periodLeadingCoefficient_spec K p n x a ha, map_mul,
    deRhamReduction_generalDeRhamLift]
  exact (Algebra.smul_def c _).symm

/-- The leading coefficient is a concrete K-linear map from each actual
period filtration layer to the completed algebraic closure. -/
def nt0133_periodLeadingMap (n : ℤ) :
    (generalGeneratorFiltrationK K p n) →ₗ[K] Completed K where
  toFun := nt0133_periodLeadingCoefficient K p n
  map_add' := NT0133StrictnessAssembly_lead_add K p n
  map_smul' := NT0133StrictnessAssembly_lead_smul K p n

theorem nt0133_periodLeadingMap_ker (n : ℤ)
    (x : generalGeneratorFiltrationK K p n) :
    nt0133_periodLeadingMap K p n x = 0 ↔
      x.val ∈ generalGeneratorFiltrationK K p (n + 1) :=
  nt0133_periodLeadingCoefficient_eq_zero_iff K p n x

/-- The actual integer filtration is multiplicative. The proof uses the
specific theta uniformizer, so it applies in every integer degree. -/
theorem nt0133_period_filtration_mul (m n : ℤ)
    (x : generalGeneratorFiltrationK K p m)
    (y : generalGeneratorFiltrationK K p n) :
    x.val * y.val ∈ generalGeneratorFiltrationK K p (m + n) := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p m x.val x.property
  obtain ⟨b, hb⟩ := nt0133_period_coefficient_exists K p n y.val y.property
  let e : {a : AInfInvertP (Completed K) p //
      a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  rw [generalGeneratorFiltrationK_eq_selected K p (m + n) e]
  apply Submodule.subset_span
  refine ⟨a * b, ?_⟩
  rw [ha, hb, map_mul]
  change ((NT0133StrictnessAssembly_thetaUnit K p ^ m : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
      toGeneralGeneratorDeRham K p a *
      (((NT0133StrictnessAssembly_thetaUnit K p ^ n : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
        toGeneralGeneratorDeRham K p b) =
      ((NT0133StrictnessAssembly_thetaUnit K p ^ (m + n) : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
        (toGeneralGeneratorDeRham K p a * toGeneralGeneratorDeRham K p b)
  rw [zpow_add, Units.val_mul]
  ring

/-- The leading coefficient of a product is the product of the actual
leading coefficients. -/
theorem nt0133_periodLeadingMap_mul (m n : ℤ)
    (x : generalGeneratorFiltrationK K p m)
    (y : generalGeneratorFiltrationK K p n) :
    nt0133_periodLeadingMap K p (m + n)
      ⟨x.val * y.val, nt0133_period_filtration_mul K p m n x y⟩ =
      nt0133_periodLeadingMap K p m x *
        nt0133_periodLeadingMap K p n y := by
  obtain ⟨a, ha⟩ := nt0133_period_coefficient_exists K p m x.val x.property
  obtain ⟨b, hb⟩ := nt0133_period_coefficient_exists K p n y.val y.property
  have hxy : x.val * y.val =
      ((NT0133StrictnessAssembly_thetaUnit K p ^ (m + n) : (NT0133StrictnessAssembly_Period K p)ˣ) : NT0133StrictnessAssembly_Period K p) *
        toGeneralGeneratorDeRham K p (a * b) := by
    rw [ha, hb, map_mul, zpow_add, Units.val_mul]
    ring
  change nt0133_periodLeadingCoefficient K p (m + n)
    ⟨x.val * y.val, nt0133_period_filtration_mul K p m n x y⟩ =
    nt0133_periodLeadingCoefficient K p m x *
      nt0133_periodLeadingCoefficient K p n y
  rw [nt0133_periodLeadingCoefficient_spec K p (m + n) _ (a * b) hxy,
    nt0133_periodLeadingCoefficient_spec K p m x a ha,
    nt0133_periodLeadingCoefficient_spec K p n y b hb, map_mul]

def nt0133_ambientCoord {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (x : deRhamAmbientFiltration K p V n) (i : ι) :
    generalGeneratorFiltrationK K p n :=
  ⟨(TensorProduct.equivFinsuppOfBasisRight
    (M := NT0133StrictnessAssembly_Period K p) β x.val) i,
    (PeriodComparison.mem_ambientFiltration_iff_basis_coordinates
      β (generalGeneratorFiltrationK K p) n x.val).mp x.property i⟩

/-- Coordinatewise reduction of an actual filtered de Rham tensor. -/
def nt0133_ambientLeading {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (x : deRhamAmbientFiltration K p V n) : Completed K ⊗[ℚ_[p]] V :=
  ∑ i : ι, (nt0133_periodLeadingMap K p n
    (nt0133_ambientCoord K p β n x i)) ⊗ₜ[ℚ_[p]] β i

theorem nt0133_ambientLeading_eq_zero_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (x : deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p β n x = 0 ↔
      x.val ∈ deRhamAmbientFiltration K p V (n + 1) := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Completed K) β
  have hcoordinate (i : ι) :
      e (nt0133_ambientLeading K p β n x) i =
        nt0133_periodLeadingMap K p n (nt0133_ambientCoord K p β n x i) := by
    simp [nt0133_ambientLeading, e, β.repr_self, Finsupp.single_apply]
  constructor
  · intro h
    apply (PeriodComparison.mem_ambientFiltration_iff_basis_coordinates
      β (generalGeneratorFiltrationK K p) (n + 1) x.val).mpr
    intro i
    have hz := congrArg (fun y => e y i) h
    dsimp only at hz
    rw [hcoordinate, map_zero, Finsupp.zero_apply] at hz
    exact (nt0133_periodLeadingMap_ker K p n _).mp hz
  · intro h
    apply e.injective
    apply Finsupp.ext
    intro i
    rw [hcoordinate, map_zero, Finsupp.zero_apply]
    apply (nt0133_periodLeadingMap_ker K p n _).mpr
    exact (PeriodComparison.mem_ambientFiltration_iff_basis_coordinates
      β (generalGeneratorFiltrationK K p) (n + 1) x.val).mp h i

theorem nt0133_ambient_filtration_smul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (m n : ℤ) (b : generalGeneratorFiltrationK K p m)
    (x : deRhamAmbientFiltration K p V n) :
    b.val • x.val ∈ deRhamAmbientFiltration K p V (m + n) := by
  have hmul (y : NT0133StrictnessAssembly_Period K p ⊗[ℚ_[p]] V)
      (hy : y ∈ deRhamAmbientFiltration K p V n) :
      b.val • y ∈ deRhamAmbientFiltration K p V (m + n) := by
    change y ∈ Submodule.span K
      {y : NT0133StrictnessAssembly_Period K p ⊗[ℚ_[p]] V |
        ∃ a ∈ generalGeneratorFiltrationK K p n,
          ∃ v : V, y = a ⊗ₜ[ℚ_[p]] v} at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨a, ha, v, rfl⟩ := hz
        rw [TensorProduct.smul_tmul']
        apply Submodule.subset_span
        exact ⟨b.val * a, nt0133_period_filtration_mul K p m n b ⟨a, ha⟩,
          v, rfl⟩
    | zero => simp
    | add u v _ _ hu hv =>
        simpa only [smul_add] using (Submodule.span K _).add_mem hu hv
    | smul c z _ hz =>
        rw [smul_comm]
        exact (Submodule.span K _).smul_mem c hz
  exact hmul x.val x.property

theorem nt0133_ambientLeading_smul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι ℚ_[p] V) (m n : ℤ)
    (b : generalGeneratorFiltrationK K p m)
    (x : deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p β (m + n)
      ⟨b.val • x.val, nt0133_ambient_filtration_smul K p m n b x⟩ =
      nt0133_periodLeadingMap K p m b • nt0133_ambientLeading K p β n x := by
  unfold nt0133_ambientLeading
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hcoord :
      (nt0133_ambientCoord K p β (m + n)
        ⟨b.val • x.val, nt0133_ambient_filtration_smul K p m n b x⟩ i).val =
      b.val * (nt0133_ambientCoord K p β n x i).val := by
    change ((TensorProduct.equivFinsuppOfBasisRight
      (M := NT0133StrictnessAssembly_Period K p) β) (b.val • x.val)) i = _
    let e := TensorProduct.equivFinsuppOfBasisRight (M := NT0133StrictnessAssembly_Period K p) β
    have he (y : NT0133StrictnessAssembly_Period K p ⊗[ℚ_[p]] V) :
        e (b.val • y) i = b.val * e y i := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
          simp only [TensorProduct.smul_tmul']
          rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
            TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
          rw [smul_comm]
          rfl
      | add y z hy hz =>
          simp only [smul_add, map_add, Finsupp.add_apply, hy, hz,
            mul_add]
    exact he x.val
  have hlead := nt0133_periodLeadingMap_mul K p m n b
    (nt0133_ambientCoord K p β n x i)
  have hEq : nt0133_ambientCoord K p β (m + n)
        ⟨b.val • x.val, nt0133_ambient_filtration_smul K p m n b x⟩ i =
      ⟨b.val * (nt0133_ambientCoord K p β n x i).val,
        nt0133_period_filtration_mul K p m n b
          (nt0133_ambientCoord K p β n x i)⟩ := Subtype.ext hcoord
  rw [hEq, hlead]
  rw [TensorProduct.smul_tmul', smul_eq_mul]


end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133StrictnessAssembly -/


/- BEGIN NT0133GradedIndependenceIntegration: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
set_option maxHeartbeats 5000000
variable {K B M G ι : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
  [Group G] [Fintype ι] [DecidableEq ι]

private theorem NT0133GradedIndependenceIntegration_degree_independent_of_fibers (deg : ι → ℤ) (v : ι → M)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i)) :
    ∀ (i : ι) (s : Finset ι) (c : ι → K), i ∈ s →
      (∀ k ∈ s, deg k ≠ deg i → c k = 0) →
      (∑ k ∈ s, c k • v k) = 0 → c i = 0 := by
  classical
  intro i s c hi hoff hsum
  let t := s.subtype (fun k => deg k = deg i)
  let c' : {k : ι // deg k = deg i} → K := fun k => c k
  have ht : (⟨i, rfl⟩ : {k : ι // deg k = deg i}) ∈ t :=
    Finset.mem_subtype.mpr hi
  have hsumt : (∑ k ∈ t, c' k • v k) = 0 := by
    change (∑ k ∈ s.subtype (fun k => deg k = deg i), c k.val • v k.val) = 0
    have hh := Finset.sum_subtype_eq_sum_filter (s := s)
      (p := fun k => deg k = deg i) (fun k => c k • v k)
    rw [hh]
    calc
      (∑ k ∈ s.filter (fun k => deg k = deg i), c k • v k) =
          ∑ k ∈ s, c k • v k := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro k hk
            by_cases hdeg : deg k = deg i
            · simp [hdeg]
            · simp [hdeg, hoff k hk hdeg]
      _ = 0 := hsum
  exact (linearIndependent_iff'.mp (hfiber (deg i))) t c' hsumt _ ht

/-- Minimal-relation descent for vectors whose Galois weights can differ.
The last hypothesis is the scalar twisted-H⁰ vanishing statement for each
unequal pair of weights. -/
theorem independent_weighted_vectors
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (deg : ι → ℤ) (w : ι → G → B)
    (hw0 : ∀ i g, w i g ≠ 0)
    (hweq : ∀ i j, deg i = deg j → ∀ g, w i g = w j g)
    (hH0 : ∀ i j, deg i ≠ deg j → ∀ c : B,
      (∀ g, actB g c * w j g = c * w i g) → c = 0)
    (v : ι → M) (hweight : ∀ g i, actM g (v i) = w i g • v i)
    (hindDegree : ∀ (i : ι) (s : Finset ι) (c : ι → K), i ∈ s →
      (∀ k ∈ s, deg k ≠ deg i → c k = 0) →
      (∑ k ∈ s, c k • v k) = 0 → c i = 0) : LinearIndependent B v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → B),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 by
    exact hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → B := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        (∑ k ∈ s, d k • v k) = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hrelWeight (g : G) :
        (∑ k ∈ s, (actB g (d k) * w k g) • v k) = 0 := by
      have h := congrArg (actM g) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hweight, mul_smul] using h
    have hrelNormalized (g : G) :
        (∑ k ∈ s, (actB g (d k) * w k g * (w i g)⁻¹) • v k) = 0 := by
      calc
        _ = (w i g)⁻¹ • ∑ k ∈ s, (actB g (d k) * w k g) • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [mul_comm (actB g (d k) * w k g), mul_smul]
        _ = 0 := by rw [hrelWeight g, smul_zero]
    have hdiff (g : G) : ∀ k ∈ s.erase i,
        actB g (d k) * w k g * (w i g)⁻¹ - d k = 0 := by
      have hsub : (∑ k ∈ s,
          (actB g (d k) * w k g * (w i g)⁻¹ - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelNormalized g, hdrel, sub_self]
      have hzeroi :
          (actB g (d i) * w i g * (w i g)⁻¹ - d i) • v i = 0 := by
        rw [hdi, map_one, one_mul, mul_inv_cancel₀ (hw0 i g), sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i,
          (actB g (d k) * w k g * (w i g)⁻¹ - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s
          (fun k => (actB g (d k) * w k g * (w i g)⁻¹ - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      exact ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actB g (d k) * w k g * (w i g)⁻¹ - d k) herase
    have htwist (k : ι) (hk : k ∈ s) (g : G) :
        actB g (d k) * w k g = d k * w i g := by
      by_cases hki : k = i
      · subst k
        simp [hdi]
      · have hh := sub_eq_zero.mp (hdiff g k (Finset.mem_erase.mpr ⟨hki, hk⟩))
        calc
          actB g (d k) * w k g =
              (actB g (d k) * w k g * (w i g)⁻¹) * w i g := by
                rw [mul_assoc, inv_mul_cancel₀ (hw0 i g), mul_one]
          _ = d k * w i g := by rw [hh]
    have hcross (k : ι) (hk : k ∈ s) (hdeg : deg k ≠ deg i) : d k = 0 :=
      hH0 i k (Ne.symm hdeg) (d k) (htwist k hk)
    have hfixed (k : ι) (hk : k ∈ s) (hdeg : deg k = deg i) :
        ∀ g, actB g (d k) = d k := by
      intro g
      have hh := htwist k hk g
      rw [hweq k i hdeg g] at hh
      exact mul_right_cancel₀ (hw0 i g) hh
    choose q hq using fun k : {k : ι // k ∈ s} =>
      if hdeg : deg k = deg i then
        hfixedB (d k) (hfixed k k.property hdeg)
      else
        ⟨0, by rw [hcross k k.property hdeg, map_zero]⟩
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K B (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        (∑ k ∈ s, q' k • v k) =
            ∑ k ∈ s, (algebraMap K B (q' k)) • v k := by
              apply Finset.sum_congr rfl
              intro k hk
              exact (IsScalarTower.algebraMap_smul B (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hq' k hk]
        _ = 0 := hdrel
    have hqoff (k : ι) (hk : k ∈ s) (hdeg : deg k ≠ deg i) : q' k = 0 := by
      apply (algebraMap K B).injective
      rw [hq' k hk, hcross k hk hdeg, map_zero]
    have hqi : q' i = 0 := hindDegree i s q' hi hqoff hqrel
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exfalso
    exact (one_ne_zero (α := B)) (hdi ▸ hdizero)

theorem independent_twist_powers
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (deg : ι → ℤ) (u : G → Bˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * (((u g)^n : Bˣ) : B)) → c = 0)
    (v : ι → M)
    (hweight : ∀ g i, actM g (v i) = (((u g)^(deg i) : Bˣ) : B) • v i)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i)) :
    LinearIndependent B v := by
  let w : ι → G → B := fun i g => (((u g)^(deg i) : Bˣ) : B)
  apply independent_weighted_vectors actB actM hsemi hfixedB deg w
  · intro i g
    exact Units.ne_zero _
  · intro i j h g
    exact congrArg (fun n : ℤ => (((u g)^n : Bˣ) : B)) h
  · intro i j hij c hc
    apply hH0 (deg i - deg j) (sub_ne_zero.mpr hij) c
    intro g
    have h := hc g
    change actB g c * (((u g)^(deg j) : Bˣ) : B) =
      c * (((u g)^(deg i) : Bˣ) : B) at h
    have huinv : (((u g)^(deg j) : Bˣ) : B) *
        (((u g)^(-(deg j)) : Bˣ) : B) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero]
      rfl
    calc
      actB g c =
          (actB g c * (((u g)^(deg j) : Bˣ) : B)) *
            (((u g)^(-(deg j)) : Bˣ) : B) := by
              rw [mul_assoc, huinv, mul_one]
      _ = (c * (((u g)^(deg i) : Bˣ) : B)) *
            (((u g)^(-(deg j)) : Bˣ) : B) := by rw [h]
      _ = c * (((u g)^(deg i - deg j) : Bˣ) : B) := by
            rw [mul_assoc, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
  · exact hweight
  · exact PeriodComparison.NT0133GradedIndependenceIntegration_degree_independent_of_fibers deg v hfiber

end
end LeanNTBench.PAdicHodge.PeriodComparison


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

local instance nt0133GradedCompletedAlgebra : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance nt0133GradedCompletedTower : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def completedGaloisAlgHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →* (Completed K ≃ₐ[K] Completed K) where
  toFun σ := { completedGaloisAut K σ with
    commutes' := completedGaloisAut_algebraMap K σ }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x) (completedGaloisHom K).map_one
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x) ((completedGaloisHom K).map_mul σ τ)

private theorem NT0133GradedIndependenceIntegration_completed_diagonal_smul
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (b : Completed K)
    (x : Completed K ⊗[ℚ_[p]] V) :
    PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ (b • x) =
      completedGaloisAut K σ b •
        PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      simp only [TensorProduct.smul_tmul', PeriodComparison.diagonal,
        TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
        AlgEquiv.restrictScalars_apply, LinearEquiv.coe_coe,
        smul_eq_mul, map_mul]
      rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Independence of actual C_p-valued Hodge–Tate leading coefficients.
The scalar H⁰ vanishing is stated for the true completed Galois action. -/
theorem nt0133_weighted_leading_independent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℤ)
    (w : ι → (Algebraic K ≃ₐ[K] Algebraic K) → Completed K)
    (hw0 : ∀ i σ, w i σ ≠ 0)
    (hweq : ∀ i j, deg i = deg j → ∀ σ, w i σ = w j σ)
    (hH0 : ∀ i j, deg i ≠ deg j → ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c * w j σ = c * w i σ) → c = 0)
    (hfixedB : ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c = c) →
      ∃ k : K, algebraMap K (Completed K) k = c)
    (v : ι → Completed K ⊗[ℚ_[p]] V)
    (hweight : ∀ σ i,
      PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ (v i) =
        w i σ • v i)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i)) :
    LinearIndependent (Completed K) v := by
  apply PeriodComparison.independent_weighted_vectors
    (completedGaloisAlgHom K)
    (fun σ => (PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ).toAddMonoidHom)
    (fun σ b x => @NT0133GradedIndependenceIntegration_completed_diagonal_smul K _ _ _ _ _ p _ _ _ _ V _ _ _ ρ σ b x)
    hfixedB
    deg w hw0 hweq hH0 v hweight
    (PeriodComparison.NT0133GradedIndependenceIntegration_degree_independent_of_fibers deg v hfiber)

theorem nt0133_weighted_leading_no_cancellation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℤ)
    (w : ι → (Algebraic K ≃ₐ[K] Algebraic K) → Completed K)
    (hw0 : ∀ i σ, w i σ ≠ 0)
    (hweq : ∀ i j, deg i = deg j → ∀ σ, w i σ = w j σ)
    (hH0 : ∀ i j, deg i ≠ deg j → ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c * w j σ = c * w i σ) → c = 0)
    (hfixedB : ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c = c) →
      ∃ k : K, algebraMap K (Completed K) k = c)
    (v : ι → Completed K ⊗[ℚ_[p]] V)
    (hweight : ∀ σ i,
      PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ (v i) =
        w i σ • v i)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i))
    (s : Finset ι) (a : ι → Completed K)
    (hzero : ∑ i ∈ s, a i • v i = 0) :
    ∀ i ∈ s, a i = 0 := by
  exact (linearIndependent_iff'.mp
    (nt0133_weighted_leading_independent K p V ρ deg w hw0 hweq hH0
      hfixedB v hweight hfiber)) s a hzero

end
end LeanNTBench.PAdicHodge.GeneralBase


/-!
  The associated-graded independence bridge used by NT-0133.

  The period calculation supplies (i) the integer degree of each adapted
  invariant vector, (ii) its nonzero cyclotomic twist, and (iii) vanishing of
  the corresponding twisted scalar H⁰.  This file packages those data into
  the precise linear-independence statement needed by the filtered comparison
  argument.  It contains no period-ring definitions and is proof support only.
-/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section

variable {K B M G ι : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
  [Group G] [Fintype ι] [DecidableEq ι]

/-- The degree-j leading map need only detect the next filtration step.
    Its image of an adapted basis fiber is automatically independent. -/
theorem nt0133_leading_fiber_independent
    {D : Type*} [AddCommGroup D] [Module K D]
    (β : Module.Basis ι K D) (Fil : ℤ → Submodule K D)
    (deg : ι → ℤ)
    (hAdapt : ∀ n d, d ∈ Fil n ↔
      ∀ i, deg i < n → β.repr d i = 0)
    (L : ℤ → D →ₗ[K] M)
    (hkernel : ∀ j d, L j d = 0 → d ∈ Fil (j + 1))
    (j : ℤ) :
    LinearIndependent K
      (fun i : {i : ι // deg i = j} => L j (β i.val)) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hsum i hi
  have hmem : (∑ k ∈ s, c k • β k.val) ∈ Fil (j + 1) := by
    apply hkernel j
    simpa only [map_sum, map_smul] using hsum
  have hcoord := (hAdapt (j + 1) _).mp hmem i.val (by omega)
  simp only [map_sum, map_smul, β.repr_self] at hcoord
  simp [Finset.sum_apply, Finsupp.single_apply] at hcoord
  have hval (k : {i : ι // deg i = j}) :
      (k.val = i.val) ↔ k = i := Subtype.ext_iff.symm
  simp_rw [hval] at hcoord
  simpa [Finset.sum_ite_eq', hi] using hcoord

theorem nt0133_graded_leading_independence_bridge
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) →
      ∃ k : K, algebraMap K B k = b)
    (deg : ι → ℤ) (u : G → Bˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * (((u g)^n : Bˣ) : B)) → c = 0)
    (v : ι → M)
    (hweight : ∀ g i,
      actM g (v i) = (((u g)^(deg i) : Bˣ) : B) • v i)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i)) :
    LinearIndependent B v := by
  exact independent_twist_powers actB actM hsemi hfixedB deg u hH0 v
    hweight hfiber

theorem nt0133_graded_leading_no_cancellation_bridge
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) →
      ∃ k : K, algebraMap K B k = b)
    (deg : ι → ℤ) (u : G → Bˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * (((u g)^n : Bˣ) : B)) → c = 0)
    (v : ι → M)
    (hweight : ∀ g i,
      actM g (v i) = (((u g)^(deg i) : Bˣ) : B) • v i)
    (hfiber : ∀ j : ℤ,
      LinearIndependent K (fun i : {i : ι // deg i = j} => v i))
    (s : Finset ι) (a : ι → B) (hzero : ∑ i ∈ s, a i • v i = 0) :
    ∀ i ∈ s, a i = 0 := by
  exact (linearIndependent_iff'.mp
    (nt0133_graded_leading_independence_bridge actB actM hsemi hfixedB
      deg u hH0 v hweight hfiber)) s a hzero

/-- An adapted basis and degree-wise leading maps reduce the graded
    independence proof to two geometric facts: detection of the next
    filtration step and the actual Galois weight formula. -/
theorem nt0133_graded_independence_of_adapted_basis
    {D : Type*} [AddCommGroup D] [Module K D]
    (β : Module.Basis ι K D) (Fil : ℤ → Submodule K D)
    (deg : ι → ℤ)
    (hAdapt : ∀ n d, d ∈ Fil n ↔
      ∀ i, deg i < n → β.repr d i = 0)
    (L : ℤ → D →ₗ[K] M)
    (hkernel : ∀ j d, L j d = 0 → d ∈ Fil (j + 1))
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) →
      ∃ k : K, algebraMap K B k = b)
    (u : G → Bˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * (((u g)^n : Bˣ) : B)) → c = 0)
    (hweight : ∀ g i,
      actM g (L (deg i) (β i)) =
        (((u g)^(deg i) : Bˣ) : B) • L (deg i) (β i)) :
    LinearIndependent B (fun i => L (deg i) (β i)) := by
  apply nt0133_graded_leading_independence_bridge actB actM hsemi hfixedB
    deg u hH0 (fun i => L (deg i) (β i)) hweight
  intro j
  have h := nt0133_leading_fiber_independent β Fil deg hAdapt L hkernel j
  convert h using 1
  funext i
  simp only [i.property]

end
end LeanNTBench.PAdicHodge.PeriodComparison


/- END NT0133GradedIndependenceIntegration -/


/- BEGIN NT0133StrictnessLinearAlgebra: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 5000000
variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))
variable (FilB : ℤ → Submodule K B)

theorem ambient_antitone (hFil : Antitone FilB) :
    Antitone (ambientFiltration (F := F) (V := V) FilB) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨b, hb, v, rfl⟩
  exact ⟨b, hFil hij hb, v, rfl⟩

theorem source_antitone (hFil : Antitone FilB) :
    Antitone (sourceFiltration actB ρ FilB) := by
  intro i j hij
  change (⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = j},
    Submodule.span K {x | ∃ b ∈ FilB pq.1.1, ∃ d : invariants actB ρ,
      d ∈ invariantFiltration actB ρ FilB pq.1.2 ∧ x = b ⊗ₜ[K] d}) ≤ _
  apply iSup_le
  intro pq
  let delta : ℤ := i - j
  let pq' : {pq : ℤ × ℤ // pq.1 + pq.2 = i} :=
    ⟨(pq.1.1 + delta, pq.1.2), by
      change pq.1.1 + delta + pq.1.2 = i
      have hpq := pq.property
      dsimp [delta]
      omega⟩
  refine le_trans ?_ (le_iSup (fun q : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
    Submodule.span K {x | ∃ b ∈ FilB q.1.1, ∃ d : invariants actB ρ,
      d ∈ invariantFiltration actB ρ FilB q.1.2 ∧ x = b ⊗ₜ[K] d}) pq')
  apply Submodule.span_mono
  rintro z ⟨b, hb, d, hd, rfl⟩
  exact ⟨b, hFil (by change pq.1.1 + delta ≤ pq.1.1; dsimp [delta]; omega) hb,
    d, hd, rfl⟩

theorem ambient_exhaustive_of_period
    (hFil : Antitone FilB)
    (hexhaustiveB : ∀ b : B, ∃ i, b ∈ FilB i) :
    ∀ y : B ⊗[F] V,
      ∃ i : ℤ, y ∈ ambientFiltration (F := F) (V := V) FilB i := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, (ambientFiltration (F := F) (V := V) FilB 0).zero_mem⟩
  | tmul b v =>
      obtain ⟨i, hi⟩ := hexhaustiveB b
      exact ⟨i, Submodule.subset_span ⟨b, hi, v, rfl⟩⟩
  | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      refine ⟨min i j, Submodule.add_mem _
        ((ambient_antitone FilB hFil) (min_le_left i j) hi)
        ((ambient_antitone FilB hFil) (min_le_right i j) hj)⟩

theorem source_exhaustive_of_period
    (hFil : Antitone FilB)
    (hexhaustiveB : ∀ b : B, ∃ i, b ∈ FilB i) :
    ∀ x : B ⊗[K] invariants actB ρ,
      ∃ i : ℤ, x ∈ sourceFiltration actB ρ FilB i := by
  have hambient := ambient_exhaustive_of_period (F := F) (V := V) FilB
    hFil hexhaustiveB
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (sourceFiltration actB ρ FilB 0).zero_mem⟩
  | tmul b d =>
      obtain ⟨i, hi⟩ := hexhaustiveB b
      obtain ⟨j, hj⟩ := hambient (d : B ⊗[F] V)
      refine ⟨i + j, ?_⟩
      unfold sourceFiltration
      apply Submodule.mem_iSup_of_mem
        (⟨(i,j), rfl⟩ : {pq : ℤ × ℤ // pq.1 + pq.2 = i + j})
      apply Submodule.subset_span
      exact ⟨b, hi, d, hj, rfl⟩
  | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      refine ⟨min i j, Submodule.add_mem _
        ((source_antitone actB ρ FilB hFil) (min_le_left i j) hi)
        ((source_antitone actB ρ FilB hFil) (min_le_right i j) hj)⟩

theorem ambient_separated_of_period
    {ι : Type*} [DecidableEq ι] (β : Module.Basis ι F V)
    (hseparatedB : ∀ b : B, b ≠ 0 → ∃ n, b ∉ FilB n) :
    ∀ y : B ⊗[F] V, y ≠ 0 →
      ∃ n, y ∉ ambientFiltration (F := F) (V := V) FilB n := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B) β
  have hcoordK (k : K) (y : B ⊗[F] V) (i : ι) :
      e (k • y) i = k • e y i := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        rw [TensorProduct.smul_tmul']
        change (TensorProduct.equivFinsuppOfBasisRight β) ((k • b) ⊗ₜ[F] v) i =
          k • ((TensorProduct.equivFinsuppOfBasisRight β) (b ⊗ₜ[F] v) i)
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        rw [smul_comm]
    | add x y hx hy => simp only [smul_add, map_add, Finsupp.add_apply, hx, hy, smul_add]
  have hcoord (n : ℤ) (y : B ⊗[F] V)
      (hy : y ∈ ambientFiltration (F := F) (V := V) FilB n) (i : ι) :
      e y i ∈ FilB n := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨b, hb, v, rfl⟩ := hy
        change (TensorProduct.equivFinsuppOfBasisRight β) (b ⊗ₜ[F] v) i ∈ FilB n
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        rw [show (β.repr v i) • b =
          (algebraMap F K (β.repr v i)) • b from
            (IsScalarTower.algebraMap_smul K (β.repr v i) b).symm]
        exact (FilB n).smul_mem _ hb
    | zero => simp
    | add x y _ _ hx hy =>
        rw [map_add, Finsupp.add_apply]
        exact (FilB n).add_mem hx hy
    | smul k y _ hy =>
        rw [hcoordK]
        exact (FilB n).smul_mem k hy
  intro y hy
  have hne : e y ≠ 0 := by
    intro h
    exact hy (e.injective (h.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  obtain ⟨n, hn⟩ := hseparatedB (e y i) hi
  exact ⟨n, fun hmem => hn (hcoord n y hmem i)⟩

theorem source_leading_of_exhaustive_separated
    (hsource : Antitone (sourceFiltration actB ρ FilB))
    (hforward : ∀ n x, x ∈ sourceFiltration actB ρ FilB n →
      comparison actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB n)
    (hinj : Function.Injective (comparison actB ρ))
    (hexhaustive : ∀ x : B ⊗[K] invariants actB ρ,
      ∃ n, x ∈ sourceFiltration actB ρ FilB n)
    (hseparated : ∀ y : B ⊗[F] V, y ≠ 0 →
      ∃ n, y ∉ ambientFiltration (F := F) (V := V) FilB n) :
    ∀ x : B ⊗[K] invariants actB ρ, x ≠ 0 →
      ∃ m : ℤ, x ∈ sourceFiltration actB ρ FilB m ∧
        x ∉ sourceFiltration actB ρ FilB (m + 1) := by
  intro x hx
  obtain ⟨lo, hlo⟩ := hexhaustive x
  obtain ⟨hi, hhi⟩ := hseparated (comparison actB ρ x)
    (by intro hzero; exact hx (hinj (hzero.trans (map_zero _).symm)))
  have hnot : x ∉ sourceFiltration actB ρ FilB hi := by
    intro hmem
    exact hhi (hforward hi x hmem)
  have hlt : lo < hi := by
    by_contra h
    exact hnot (hsource (le_of_not_gt h) hlo)
  classical
  let s : Finset ℤ := Finset.Icc lo hi
  let t : Finset ℤ := s.filter (fun m => x ∈ sourceFiltration actB ρ FilB m)
  have ht : t.Nonempty := ⟨lo, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩, hlo⟩⟩
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image id ht
  have hm' := Finset.mem_filter.mp hm
  refine ⟨m, hm'.2, ?_⟩
  intro hnext
  have hmle : m + 1 ≤ hi := by
    by_contra h
    have himeq : m = hi := by
      have := (Finset.mem_Icc.mp hm'.1).2
      omega
    exact hnot (himeq ▸ hm'.2)
  have hmin : lo ≤ m + 1 := by
    have := (Finset.mem_Icc.mp hm'.1).1
    omega
  have hmember : m + 1 ∈ t := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hmin, hmle⟩, hnext⟩
  have hmax' := hmax (m + 1) hmember
  dsimp at hmax'
  omega

/-- A bijective filtered map is strict once every nonzero source vector has a
leading filtration degree and its map is injective on each associated graded
piece. The final hypothesis is exactly injectivity of the degree-m graded
map, expressed without constructing quotient objects. -/
theorem inverse_filtered_of_graded_injective
    (hsource : Antitone (sourceFiltration actB ρ FilB))
    (hambient : Antitone (ambientFiltration (F := F) (V := V) FilB))
    (hcmp : Function.Bijective (comparison actB ρ))
    (hleading : ∀ x : B ⊗[K] invariants actB ρ, x ≠ 0 →
      ∃ m : ℤ, x ∈ sourceFiltration actB ρ FilB m ∧
        x ∉ sourceFiltration actB ρ FilB (m + 1))
    (hgr : ∀ (m : ℤ) (x : B ⊗[K] invariants actB ρ),
      x ∈ sourceFiltration actB ρ FilB m →
      comparison actB ρ x ∈ ambientFiltration (V := V) FilB (m + 1) →
      x ∈ sourceFiltration actB ρ FilB (m + 1)) :
    ∀ (n : ℤ) (y : B ⊗[F] V),
      y ∈ ambientFiltration (V := V) FilB n →
      ∃ x, x ∈ sourceFiltration actB ρ FilB n ∧ comparison actB ρ x = y := by
  intro n y hy
  obtain ⟨x, rfl⟩ := hcmp.2 y
  by_cases hx : x = 0
  · subst x
    exact ⟨0, (sourceFiltration actB ρ FilB n).zero_mem, rfl⟩
  by_cases hs : x ∈ sourceFiltration actB ρ FilB n
  · exact ⟨x, hs, rfl⟩
  obtain ⟨m, hm, hmnot⟩ := hleading x hx
  have hmn : m < n := by
    by_contra hnot
    have hle : n ≤ m := le_of_not_gt hnot
    exact hs (hsource hle hm)
  have hy' : comparison actB ρ x ∈ ambientFiltration (V := V) FilB (m + 1) :=
    hambient (by omega) hy
  exact False.elim (hmnot (hgr m x hm hy'))

/-- The practical strictness criterion: period exhaustiveness and ambient
separatedness produce a source leading degree; graded injectivity then gives
the filtered inverse. None of these hypotheses states inverse strictness. -/
theorem inverse_filtered_of_graded_injective_and_separated
    (hFil : Antitone FilB)
    (hexhaustiveB : ∀ b : B, ∃ i, b ∈ FilB i)
    (hambientSeparated : ∀ y : B ⊗[F] V, y ≠ 0 →
      ∃ n, y ∉ ambientFiltration (F := F) (V := V) FilB n)
    (hforward : ∀ n x, x ∈ sourceFiltration actB ρ FilB n →
      comparison actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB n)
    (hcmp : Function.Bijective (comparison actB ρ))
    (hgr : ∀ (m : ℤ) (x : B ⊗[K] invariants actB ρ),
      x ∈ sourceFiltration actB ρ FilB m →
      comparison actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB (m + 1) →
      x ∈ sourceFiltration actB ρ FilB (m + 1)) :
    ∀ (n : ℤ) (y : B ⊗[F] V),
      y ∈ ambientFiltration (F := F) (V := V) FilB n →
      ∃ x, x ∈ sourceFiltration actB ρ FilB n ∧ comparison actB ρ x = y := by
  have hsource := source_antitone actB ρ FilB hFil
  have hambient := ambient_antitone (F := F) (V := V) FilB hFil
  have hsourceExhaustive := source_exhaustive_of_period actB ρ FilB
    hFil hexhaustiveB
  have hleading := source_leading_of_exhaustive_separated actB ρ FilB
    hsource hforward hcmp.1 hsourceExhaustive hambientSeparated
  exact inverse_filtered_of_graded_injective actB ρ FilB
    hsource hambient hcmp hleading hgr

/-- Finite-dimensional version of the strictness criterion. Period
separatedness is checked coordinatewise in a basis of V. -/
theorem inverse_filtered_of_graded_injective_finite
    [FiniteDimensional F V]
    (hFil : Antitone FilB)
    (hexhaustiveB : ∀ b : B, ∃ i, b ∈ FilB i)
    (hseparatedB : ∀ b : B, b ≠ 0 → ∃ n, b ∉ FilB n)
    (hforward : ∀ n x, x ∈ sourceFiltration actB ρ FilB n →
      comparison actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB n)
    (hcmp : Function.Bijective (comparison actB ρ))
    (hgr : ∀ (m : ℤ) (x : B ⊗[K] invariants actB ρ),
      x ∈ sourceFiltration actB ρ FilB m →
      comparison actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB (m + 1) →
      x ∈ sourceFiltration actB ρ FilB (m + 1)) :
    ∀ (n : ℤ) (y : B ⊗[F] V),
      y ∈ ambientFiltration (F := F) (V := V) FilB n →
      ∃ x, x ∈ sourceFiltration actB ρ FilB n ∧ comparison actB ρ x = y := by
  classical
  letI : Module.Free F V := Module.Free.of_divisionRing F V
  let β := Module.finBasis F V
  exact inverse_filtered_of_graded_injective_and_separated actB ρ FilB
    hFil hexhaustiveB
    (ambient_separated_of_period FilB β hseparatedB)
    hforward hcmp hgr


end
end LeanNTBench.PAdicHodge.PeriodComparison

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →*
  (V ≃ₗ[ℚ_[p]] V))

/-- Concrete NT-0133 inverse filtration from injectivity of its actual
associated-graded comparison. The other inputs already have independent
proofs in the project: period leading degree, forward preservation, and
comparison bijectivity under nonzero twist H⁰ vanishing. -/
theorem nt0133_inverse_of_graded_injective
    (hperiod : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      b ≠ 0 → ∃ m : ℤ,
        b ∈ generalGeneratorFiltrationK K p m ∧
        b ∉ generalGeneratorFiltrationK K p (m + 1))
    (hforward : ComparisonPreservesFiltration K p V ρ)
    (hbij : Function.Bijective (deRhamComparison K p V ρ))
    (hgr : ∀ m x, x ∈ deRhamSourceFiltration K p V ρ m →
      deRhamComparison K p V ρ x ∈ deRhamAmbientFiltration K p V (m + 1) →
      x ∈ deRhamSourceFiltration K p V ρ (m + 1)) :
    ComparisonInversePreservesFiltration K p V ρ := by
  have hperExhaustive : ∀ b : ValuedFontaine.deRhamGeneratorLocalization
      (Completed K) p, ∃ m, b ∈ generalGeneratorFiltrationK K p m := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, hb ▸ (generalGeneratorFiltrationK K p 0).zero_mem⟩
    · obtain ⟨m, hm, _⟩ := hperiod b hb
      exact ⟨m, hm⟩
  have hperSeparated : ∀ b : ValuedFontaine.deRhamGeneratorLocalization
      (Completed K) p, b ≠ 0 → ∃ m, b ∉ generalGeneratorFiltrationK K p m := by
    intro b hb
    obtain ⟨m, _, hm⟩ := hperiod b hb
    exact ⟨m + 1, hm⟩
  exact PeriodComparison.inverse_filtered_of_graded_injective_finite
    (generalDeRhamGaloisAlgHom K p) ρ (generalGeneratorFiltrationK K p)
    (by apply antitone_int_of_succ_le
        exact generalGeneratorFiltrationK_succ_le K p)
    hperExhaustive hperSeparated hforward hbij hgr

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133StrictnessLinearAlgebra -/


/- BEGIN NT0133ComparisonLeading: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

private abbrev NT0133ComparisonLeading_Period := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p
private abbrev NT0133ComparisonLeading_Source := NT0133ComparisonLeading_Period K p ⊗[K] deRhamInvariants K p V ρ

local instance : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private def NT0133ComparisonLeading_ambientCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (x : deRhamAmbientFiltration K p V n) (i : ι) :
    generalGeneratorFiltrationK K p n :=
  ⟨(TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ x.val) i,
    (PeriodComparison.mem_ambientFiltration_iff_basis_coordinates
      γ (generalGeneratorFiltrationK K p) n x.val).mp x.property i⟩

private def NT0133ComparisonLeading_sourceCoord {ι : Type*} [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (m : ℤ) (x : NT0133ComparisonLeading_Source K p V ρ)
    (hx : x ∈ deRhamSourceFiltration K p V ρ m) (i : ι) :
    generalGeneratorFiltrationK K p (m - deg i) :=
  ⟨(TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) β x) i,
    (nt0133_source_membership_adapted K p V ρ β deg hAdapt m x).mp hx i⟩

def nt0133_sourceLeading {ι : Type*} [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (m : ℤ) (x : NT0133ComparisonLeading_Source K p V ρ)
    (hx : x ∈ deRhamSourceFiltration K p V ρ m) (i : ι) : Completed K :=
  nt0133_periodLeadingMap K p (m - deg i)
    (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i)

private theorem NT0133ComparisonLeading_basis_mem {ι : Type*} [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (i : ι) : (β i).val ∈ deRhamAmbientFiltration K p V (deg i) := by
  apply (hAdapt (deg i) (β i)).mpr
  intro j hj
  rw [β.repr_self, Finsupp.single_apply]
  simp only [ite_eq_right_iff]
  intro hji
  subst j
  omega

def nt0133_basisLeading {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (i : ι) : Completed K ⊗[ℚ_[p]] V :=
  nt0133_ambientLeading K p γ (deg i)
    ⟨(β i).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt i⟩

theorem ambient_lead_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (x y : deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p γ n (x + y) =
      nt0133_ambientLeading K p γ n x +
        nt0133_ambientLeading K p γ n y := by
  unfold nt0133_ambientLeading
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : NT0133ComparisonLeading_ambientCoord K p V γ n (x + y) i =
      NT0133ComparisonLeading_ambientCoord K p V γ n x i +
        NT0133ComparisonLeading_ambientCoord K p V γ n y i := by
    apply Subtype.ext
    change (TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ
      (x.val + y.val)) i =
      (TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ x.val) i +
      (TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ y.val) i
    simp
  change (nt0133_periodLeadingMap K p n)
      (NT0133ComparisonLeading_ambientCoord K p V γ n (x + y) i) ⊗ₜ[ℚ_[p]] γ i =
      (nt0133_periodLeadingMap K p n)
        (NT0133ComparisonLeading_ambientCoord K p V γ n x i) ⊗ₜ[ℚ_[p]] γ i +
      (nt0133_periodLeadingMap K p n)
        (NT0133ComparisonLeading_ambientCoord K p V γ n y i) ⊗ₜ[ℚ_[p]] γ i
  rw [hc, map_add, TensorProduct.add_tmul]

theorem ambient_lead_sum
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (γ : Module.Basis ι ℚ_[p] V) (n : ℤ)
    (s : Finset κ) (f : κ → deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p γ n (∑ i ∈ s, f i) =
      ∑ i ∈ s, nt0133_ambientLeading K p γ n (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      unfold nt0133_ambientLeading
      apply Finset.sum_eq_zero
      intro i hi
      have hc : (nt0133_periodLeadingMap K p n)
          (NT0133ComparisonLeading_ambientCoord K p V γ n 0 i) = 0 := by
        have hz : NT0133ComparisonLeading_ambientCoord K p V γ n 0 i = 0 := Subtype.ext (by simp [NT0133ComparisonLeading_ambientCoord])
        rw [hz, map_zero]
      change (nt0133_periodLeadingMap K p n)
        (NT0133ComparisonLeading_ambientCoord K p V γ n 0 i) ⊗ₜ[ℚ_[p]] γ i = 0
      rw [hc, TensorProduct.zero_tmul]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [ambient_lead_add K p V γ n, ih]

theorem ambient_lead_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis ι ℚ_[p] V) (n : ℤ) (c : K)
    (x : deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p γ n (c • x) =
      c • nt0133_ambientLeading K p γ n x := by
  unfold nt0133_ambientLeading
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : NT0133ComparisonLeading_ambientCoord K p V γ n (c • x) i =
      c • NT0133ComparisonLeading_ambientCoord K p V γ n x i := by
    apply Subtype.ext
    change (TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ
      (c • x.val)) i = c •
        (TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ x.val) i
    let e := TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) γ
    have he (y : NT0133ComparisonLeading_Period K p ⊗[ℚ_[p]] V) : e (c • y) i = c • e y i := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
          rw [TensorProduct.smul_tmul',
            TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
            TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
          rw [smul_comm]
      | add y z hy hz =>
          simp only [smul_add, map_add, Finsupp.add_apply, hy, hz]
    exact he x.val
  change (nt0133_periodLeadingMap K p n)
      (NT0133ComparisonLeading_ambientCoord K p V γ n (c • x) i) ⊗ₜ[ℚ_[p]] γ i =
      c • ((nt0133_periodLeadingMap K p n)
        (NT0133ComparisonLeading_ambientCoord K p V γ n x i) ⊗ₜ[ℚ_[p]] γ i)
  rw [hc, map_smul]
  rw [TensorProduct.smul_tmul']

private theorem NT0133ComparisonLeading_ambient_lead_congr
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis ι ℚ_[p] V) (n m : ℤ) (h : n = m)
    (x : NT0133ComparisonLeading_Period K p ⊗[ℚ_[p]] V)
    (hn : x ∈ deRhamAmbientFiltration K p V n)
    (hm : x ∈ deRhamAmbientFiltration K p V m) :
    nt0133_ambientLeading K p γ n ⟨x, hn⟩ =
      nt0133_ambientLeading K p γ m ⟨x, hm⟩ := by
  subst m
  rfl

theorem nt0133_comparison_leading_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (m : ℤ) (x : NT0133ComparisonLeading_Source K p V ρ)
    (hx : x ∈ deRhamSourceFiltration K p V ρ m)
    (hforward : deRhamComparison K p V ρ x ∈
      deRhamAmbientFiltration K p V m) :
    nt0133_ambientLeading K p γ m
      ⟨deRhamComparison K p V ρ x, hforward⟩ =
      ∑ i : ι, nt0133_sourceLeading K p V ρ β deg hAdapt m x hx i •
        nt0133_basisLeading K p V ρ β deg hAdapt γ i := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := NT0133ComparisonLeading_Period K p) β
  let f (i : ι) : deRhamAmbientFiltration K p V m :=
    ⟨(NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i).val • (β i).val,
      by
        simpa only [sub_add_cancel] using
          (nt0133_ambient_filtration_smul K p (m - deg i) (deg i)
            (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i)
            ⟨(β i).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt i⟩)⟩
  have hcompare :
      (⟨deRhamComparison K p V ρ x, hforward⟩ :
        deRhamAmbientFiltration K p V m) = ∑ i : ι, f i := by
    apply Subtype.ext
    change deRhamComparison K p V ρ x = (∑ i : ι, f i).val
    conv_lhs => rw [← e.symm_apply_apply x,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    rw [Finsupp.sum_fintype]
    · rw [map_sum]
      change (∑ i : ι, deRhamComparison K p V ρ
        ((e x i) ⊗ₜ[K] β i)) =
        ((deRhamAmbientFiltration K p V m).subtype) (∑ i : ι, f i)
      rw [map_sum]
      change (∑ i : ι, deRhamComparison K p V ρ
        ((e x i) ⊗ₜ[K] β i)) = ∑ i : ι, (f i).val
      apply Finset.sum_congr rfl
      intro i hi
      change deRhamComparison K p V ρ ((e x i) ⊗ₜ[K] β i) =
        (e x i) • (β i).val
      rfl
    · intro i
      simp
  rw [hcompare, ambient_lead_sum K p V γ m Finset.univ f]
  apply Finset.sum_congr rfl
  intro i hi
  have hterm := nt0133_ambientLeading_smul K p γ
    (m - deg i) (deg i)
    (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i)
    ⟨(β i).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt i⟩
  have hindex : m - deg i + deg i = m := by omega
  change nt0133_ambientLeading K p γ m (f i) =
    (nt0133_periodLeadingMap K p (m - deg i))
      (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i) •
      nt0133_ambientLeading K p γ (deg i)
        ⟨(β i).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt i⟩
  have heq := NT0133ComparisonLeading_ambient_lead_congr K p V γ (m - deg i + deg i) m hindex
    ((NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i).val • (β i).val)
    (nt0133_ambient_filtration_smul K p (m - deg i) (deg i)
      (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i)
      ⟨(β i).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt i⟩)
    (f i).property
  exact heq.symm.trans hterm

theorem nt0133_comparison_graded_injective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (hIndependent : LinearIndependent (Completed K)
      (nt0133_basisLeading K p V ρ β deg hAdapt γ))
    (m : ℤ) (x : NT0133ComparisonLeading_Source K p V ρ)
    (hx : x ∈ deRhamSourceFiltration K p V ρ m)
    (hforward : deRhamComparison K p V ρ x ∈
      deRhamAmbientFiltration K p V m)
    (hnext : deRhamComparison K p V ρ x ∈
      deRhamAmbientFiltration K p V (m + 1)) :
    x ∈ deRhamSourceFiltration K p V ρ (m + 1) := by
  have hzero : nt0133_ambientLeading K p γ m
      ⟨deRhamComparison K p V ρ x, hforward⟩ = 0 :=
    (nt0133_ambientLeading_eq_zero_iff K p γ m _).mpr hnext
  have hcoeff (i : ι) :
      nt0133_sourceLeading K p V ρ β deg hAdapt m x hx i = 0 := by
    apply (linearIndependent_iff'.mp hIndependent) Finset.univ
      (nt0133_sourceLeading K p V ρ β deg hAdapt m x hx)
    · rw [← nt0133_comparison_leading_sum K p V ρ β deg hAdapt γ m x hx hforward]
      exact hzero
    · exact Finset.mem_univ i
  apply (nt0133_source_membership_adapted K p V ρ β deg hAdapt
    (m + 1) x).mpr
  intro i
  have hi := (nt0133_periodLeadingMap_ker K p (m - deg i)
    (NT0133ComparisonLeading_sourceCoord K p V ρ β deg hAdapt m x hx i)).mp (hcoeff i)
  have hindex : m - deg i + 1 = m + 1 - deg i := by omega
  rw [← hindex]
  exact hi

/-- The exact `hgr` hypothesis consumed by the abstract strictness theorem. -/
theorem nt0133_hgr_of_basisLeading_independent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (hIndependent : LinearIndependent (Completed K)
      (nt0133_basisLeading K p V ρ β deg hAdapt γ))
    (hforward : ComparisonPreservesFiltration K p V ρ) :
    ∀ (m : ℤ) (x : NT0133ComparisonLeading_Source K p V ρ),
      x ∈ deRhamSourceFiltration K p V ρ m →
      deRhamComparison K p V ρ x ∈ deRhamAmbientFiltration K p V (m + 1) →
      x ∈ deRhamSourceFiltration K p V ρ (m + 1) := by
  intro m x hx hnext
  exact nt0133_comparison_graded_injective K p V ρ β deg hAdapt γ
    hIndependent m x hx (hforward m x hx) hnext

theorem nt0133_basisLeading_fiber_independent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (j : ℤ) :
    LinearIndependent K (fun i : {i : ι // deg i = j} =>
      nt0133_basisLeading K p V ρ β deg hAdapt γ i.val) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hsum i hi
  let d : deRhamInvariants K p V ρ := ∑ k ∈ s, c k • β k.val
  have hdmem : d ∈ PeriodComparison.invariantFiltration
      (generalDeRhamGaloisAlgHom K p) ρ
      (generalGeneratorFiltrationK K p) j := by
    change d.val ∈ deRhamAmbientFiltration K p V j
    have hdval : d.val = ∑ k ∈ s, c k • (β k.val).val := by simp [d]
    rw [hdval]
    apply Submodule.sum_mem
    intro k hk
    exact (deRhamAmbientFiltration K p V j).smul_mem (c k)
      (by simpa [k.property] using NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt k.val)
  have hlead : nt0133_ambientLeading K p γ j ⟨d.val, hdmem⟩ = 0 := by
    have hexpand : (⟨d.val, hdmem⟩ : deRhamAmbientFiltration K p V j) =
        ∑ k ∈ s, c k •
          ⟨(β k.val).val,
            by simpa [k.property] using NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt k.val⟩ := by
      apply Subtype.ext
      simp [d]
    rw [hexpand, ambient_lead_sum K p V γ j s]
    simp only [ambient_lead_smul K p V γ j]
    simp only [nt0133_basisLeading] at hsum
    calc
      (∑ k ∈ s, c k • nt0133_ambientLeading K p γ j
          ⟨(β k.val).val,
            by simpa [k.property] using NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt k.val⟩) =
          ∑ k ∈ s, c k • nt0133_ambientLeading K p γ (deg k.val)
            ⟨(β k.val).val, NT0133ComparisonLeading_basis_mem K p V ρ β deg hAdapt k.val⟩ := by
              apply Finset.sum_congr rfl
              intro k hk
              apply congrArg (c k • ·)
              exact NT0133ComparisonLeading_ambient_lead_congr K p V γ j (deg k.val) k.property.symm
                (β k.val).val _ _
      _ = 0 := hsum
  have hdnext := (nt0133_ambientLeading_eq_zero_iff K p γ j
    ⟨d.val, hdmem⟩).mp hlead
  have hdinv : d ∈ PeriodComparison.invariantFiltration
      (generalDeRhamGaloisAlgHom K p) ρ
      (generalGeneratorFiltrationK K p) (j + 1) := hdnext
  exact PeriodComparison.adapted_basis_fiber_leading_independent
    (deRhamInvariants K p V ρ) β
    (PeriodComparison.invariantFiltration
      (generalDeRhamGaloisAlgHom K p) ρ
      (generalGeneratorFiltrationK K p))
    deg hAdapt j s c hdinv i hi

theorem nt0133_basisLeading_weighted_independent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (w : ι → (Algebraic K ≃ₐ[K] Algebraic K) → Completed K)
    (hw0 : ∀ i σ, w i σ ≠ 0)
    (hweq : ∀ i j, deg i = deg j → ∀ σ, w i σ = w j σ)
    (hH0 : ∀ i j, deg i ≠ deg j → ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c * w j σ = c * w i σ) → c = 0)
    (hfixedB : ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c = c) →
      ∃ k : K, algebraMap K (Completed K) k = c)
    (hweight : ∀ σ i,
      PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
        (nt0133_basisLeading K p V ρ β deg hAdapt γ i) =
        w i σ • nt0133_basisLeading K p V ρ β deg hAdapt γ i) :
    LinearIndependent (Completed K)
      (nt0133_basisLeading K p V ρ β deg hAdapt γ) := by
  exact nt0133_weighted_leading_independent K p V ρ deg w hw0 hweq
    hH0 hfixedB _ hweight
    (nt0133_basisLeading_fiber_independent K p V ρ β deg hAdapt γ)

theorem nt0133_inverse_of_weighted_basisLeading
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (w : ι → (Algebraic K ≃ₐ[K] Algebraic K) → Completed K)
    (hw0 : ∀ i σ, w i σ ≠ 0)
    (hweq : ∀ i j, deg i = deg j → ∀ σ, w i σ = w j σ)
    (hH0 : ∀ i j, deg i ≠ deg j → ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c * w j σ = c * w i σ) → c = 0)
    (hfixedB : ∀ c : Completed K,
      (∀ σ, completedGaloisAut K σ c = c) →
      ∃ k : K, algebraMap K (Completed K) k = c)
    (hweight : ∀ σ i,
      PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
        (nt0133_basisLeading K p V ρ β deg hAdapt γ i) =
        w i σ • nt0133_basisLeading K p V ρ β deg hAdapt γ i)
    (hperiod : ∀ b : NT0133ComparisonLeading_Period K p,
      b ≠ 0 → ∃ m : ℤ,
        b ∈ generalGeneratorFiltrationK K p m ∧
        b ∉ generalGeneratorFiltrationK K p (m + 1))
    (hforward : ComparisonPreservesFiltration K p V ρ)
    (hbij : Function.Bijective (deRhamComparison K p V ρ)) :
    ComparisonInversePreservesFiltration K p V ρ := by
  apply nt0133_inverse_of_graded_injective K p V ρ hperiod hforward hbij
  exact nt0133_hgr_of_basisLeading_independent K p V ρ β deg hAdapt γ
    (nt0133_basisLeading_weighted_independent K p V ρ β deg hAdapt γ
      w hw0 hweq hH0 hfixedB hweight) hforward


end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ComparisonLeading -/


/- BEGIN NT0133CyclotomicPrimitiveScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

def generalCyclotomicEpsilonRoot : ValuedFontaine.Tilt (Completed K) p :=
  ⟨fun n => Ideal.Quotient.mk
    (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
    (generalCyclotomicIntegerRoot K p (n + 1)), by
    intro n
    rw [← map_pow, generalCyclotomicIntegerRoot_compatible]⟩

theorem generalCyclotomicEpsilonRoot_pow :
    generalCyclotomicEpsilonRoot K p ^ p = generalCyclotomicEpsilon K p := by
  apply Perfection.ext
  intro n
  change (Ideal.Quotient.mk
    (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
    (generalCyclotomicIntegerRoot K p (n + 1))) ^ p = _
  rw [← map_pow, generalCyclotomicIntegerRoot_compatible]
  rfl

private theorem NT0133CyclotomicPrimitiveScratch_generalCyclotomicIntegerRoot_pow (n : ℕ) :
    generalCyclotomicIntegerRoot K p (n + 1) ^ p ^ n =
      generalCyclotomicIntegerRoot K p 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p ^ (n + 1) = p * p ^ n by ring, pow_mul,
      generalCyclotomicIntegerRoot_compatible]
    exact ih

theorem sharp_generalCyclotomicEpsilonRoot :
    ValuedFontaine.sharp (Completed K) p (generalCyclotomicEpsilonRoot K p) =
      generalCyclotomicIntegerRoot K p 1 := by
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨generalCyclotomicIntegerRoot K p (n + 1), rfl, ?_⟩
  rw [NT0133CyclotomicPrimitiveScratch_generalCyclotomicIntegerRoot_pow]
  exact SModEq.refl _

private theorem NT0133CyclotomicPrimitiveScratch_completed_p_norm_lt_one : ‖(p : Completed K)‖ < 1 := by
  have hnorm : ‖(p : Completed K)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K (Completed K)) p, norm_algebraMap']
  rw [hnorm]
  exact Fact.out

theorem generalCyclotomicRoot_norm_recursion (n : ℕ) :
    ‖generalCyclotomicRoot K p 1 - 1‖ ≤
      ‖generalCyclotomicRoot K p (n + 1) - 1‖ ∧
    ‖generalCyclotomicRoot K p (n + 1) - 1‖ =
      ‖generalCyclotomicRoot K p (n + 2) - 1‖ ^ p := by
  apply cyclotomic_root_norm_recursion (Completed K) p Fact.out
    (NT0133CyclotomicPrimitiveScratch_completed_p_norm_lt_one K p) (generalCyclotomicRoot K p)
  · intro m
    exact generalCyclotomicRoot_primitive K p (m + 1)
  · intro m
    simpa only [Nat.add_assoc] using generalCyclotomicRoot_compatible K p (m + 1)

private theorem NT0133CyclotomicPrimitiveScratch_prime_root_norm_ge_p :
    ‖(p : Completed K)‖ ≤ ‖generalCyclotomicRoot K p 1 - 1‖ := by
  let r := ‖generalCyclotomicRoot K p 1 - 1‖
  have hpow : r ^ (p - 1) = ‖(p : Completed K)‖ := by
    exact primitive_prime_root_sub_one_norm_pow (Completed K) p Fact.out _
      (by simpa using generalCyclotomicRoot_primitive K p 1)
  have hrle : r ≤ 1 := by
    have hnorm : ‖generalCyclotomicRoot K p 1‖ = 1 := by
      have hh : ‖generalCyclotomicRoot K p 1‖ ^ p = 1 := by
        have he : generalCyclotomicRoot K p 1 ^ p = 1 := by
          simpa using (generalCyclotomicRoot_primitive K p 1).pow_eq_one
        simpa [norm_pow] using congrArg norm he
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).mp
        (by simpa using hh)
    calc
      r ≤ max ‖generalCyclotomicRoot K p 1‖ ‖(-1 : Completed K)‖ := by
        simpa [r, sub_eq_add_neg] using
          IsUltrametricDist.norm_add_le_max (generalCyclotomicRoot K p 1)
            (-1 : Completed K)
      _ = 1 := by simp [hnorm]
  rw [← hpow]
  have hpone : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  simpa [r] using pow_le_pow_of_le_one (norm_nonneg
    (generalCyclotomicRoot K p 1 - 1)) hrle hpone

theorem generalCyclotomicRoot_two_norm_gt_p :
    ‖(p : Completed K)‖ < ‖generalCyclotomicRoot K p 2 - 1‖ := by
  have hstep := generalCyclotomicRoot_norm_recursion K p 0
  have hstrict := cyclotomic_root_norm_step (Completed K) p Fact.out
    (generalCyclotomicRoot K p 1) (generalCyclotomicRoot K p 2)
  have hr₁pos : 0 < ‖generalCyclotomicRoot K p 1 - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr
      ((generalCyclotomicRoot_primitive K p 1).ne_one (by simpa using
        (Fact.out : p.Prime).one_lt)))
  have hr₁pow := primitive_prime_root_sub_one_norm_pow (Completed K) p Fact.out
    (generalCyclotomicRoot K p 1)
    (by simpa using generalCyclotomicRoot_primitive K p 1)
  have hr₁lt : ‖generalCyclotomicRoot K p 1 - 1‖ < 1 := by
    by_contra hn
    have hpowge : 1 ≤ ‖generalCyclotomicRoot K p 1 - 1‖ ^ (p - 1) :=
      one_le_pow₀ (le_of_not_gt hn)
    exact (not_le_of_gt (hr₁pow.trans_lt (NT0133CyclotomicPrimitiveScratch_completed_p_norm_lt_one K p))) hpowge
  have hnorm : ‖generalCyclotomicRoot K p 2‖ = 1 := by
    have hh : ‖generalCyclotomicRoot K p 2‖ ^ (p ^ 2) = 1 := by
      rw [← norm_pow, (generalCyclotomicRoot_primitive K p 2).pow_eq_one,
        norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _
      (Fact.out : p.Prime).ne_zero)).mp hh
  have hgt := hstrict hnorm (generalCyclotomicRoot_compatible K p 1)
    (by
      rw [← generalCyclotomicRoot_compatible K p 1]
      simpa only [norm_sub_rev] using norm_one_sub_pow_le (Completed K)
        (generalCyclotomicRoot K p 2) hnorm p)
    _ hr₁pos hr₁lt hr₁pow le_rfl
  exact (NT0133CyclotomicPrimitiveScratch_prime_root_norm_ge_p K p).trans_lt hgt.1

def generalCyclotomicXi : ValuedFontaine.AInf (Completed K) p :=
  ∑ i ∈ Finset.range p,
    WittVector.teichmuller p (generalCyclotomicEpsilonRoot K p) ^ i

theorem theta_generalCyclotomicXi :
    ValuedFontaine.theta (Completed K) p (generalCyclotomicXi K p) = 0 := by
  rw [generalCyclotomicXi, map_sum]
  simp_rw [map_pow, ValuedFontaine.theta_teichmuller,
    sharp_generalCyclotomicEpsilonRoot]
  apply Subtype.ext
  simpa using (generalCyclotomicRoot_primitive K p 1).geom_sum_eq_zero
    (by simpa using (Fact.out : p.Prime).one_lt)

theorem generalCyclotomicTeichmuller_sub_one_factor :
    generalCyclotomicTeichmuller K p - 1 =
      (WittVector.teichmuller p (generalCyclotomicEpsilonRoot K p) - 1) *
        generalCyclotomicXi K p := by
  rw [generalCyclotomicXi, mul_geom_sum]
  rw [← map_pow, generalCyclotomicEpsilonRoot_pow]
  rfl

private theorem NT0133CyclotomicPrimitiveScratch_cyclotomic_geom_sum_norm_gt_p :
    ‖(p : Completed K)‖ <
      ‖∑ i ∈ Finset.range p, generalCyclotomicRoot K p 2 ^ i‖ := by
  let w := generalCyclotomicRoot K p 2
  let z := generalCyclotomicRoot K p 1
  let S := ∑ i ∈ Finset.range p, w ^ i
  have hw : ‖w‖ = 1 := by
    have hh : ‖w‖ ^ (p ^ 2) = 1 := by
      have he := (generalCyclotomicRoot_primitive K p 2).pow_eq_one
      simpa [w, norm_pow] using congrArg norm he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _
      (Fact.out : p.Prime).ne_zero)).mp hh
  have hsle : ‖w - 1‖ < 1 := by
    have hpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      ((generalCyclotomicRoot_primitive K p 2).ne_one (by
        have hp2 : 1 < p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
        exact hp2)))
    have hpgt := generalCyclotomicRoot_two_norm_gt_p K p
    by_contra hn
    have hroot : ‖z - 1‖ = ‖w - 1‖ ^ p := by
      simpa [z, w] using (generalCyclotomicRoot_norm_recursion K p 0).2
    have hzle : ‖z - 1‖ ≤ 1 := by
      rw [hroot]
      exact pow_le_one₀ (norm_nonneg _) (by
        calc
          ‖w - 1‖ ≤ max ‖w‖ ‖(-1 : Completed K)‖ := by
            simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max w (-1)
          _ = 1 := by simp [hw])
    have hzeq : ‖z - 1‖ = 1 := le_antisymm hzle (by
      rw [hroot]
      exact one_le_pow₀ (le_of_not_gt hn))
    have hzpow := primitive_prime_root_sub_one_norm_pow (Completed K) p Fact.out z
      (by simpa [z] using generalCyclotomicRoot_primitive K p 1)
    have : ‖(p : Completed K)‖ = 1 := by rw [← hzpow, hzeq, one_pow]
    exact (ne_of_lt (NT0133CyclotomicPrimitiveScratch_completed_p_norm_lt_one K p)) this
  have hmul : (w - 1) * S = z - 1 := by
    dsimp [S]
    rw [mul_geom_sum, generalCyclotomicRoot_compatible K p 1]
  have hrec : ‖z - 1‖ = ‖w - 1‖ ^ p := by
    simpa [z, w] using (generalCyclotomicRoot_norm_recursion K p 0).2
  have hzpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    ((generalCyclotomicRoot_primitive K p 1).ne_one (by simpa using
      (Fact.out : p.Prime).one_lt)))
  by_contra hn
  have hS : ‖S‖ ≤ ‖(p : Completed K)‖ := le_of_not_gt hn
  have hp_le_z : ‖(p : Completed K)‖ ≤ ‖z - 1‖ := NT0133CyclotomicPrimitiveScratch_prime_root_norm_ge_p K p
  have hle : ‖z - 1‖ ≤ ‖w - 1‖ * ‖z - 1‖ := by
    calc
      ‖z - 1‖ = ‖w - 1‖ * ‖S‖ := by rw [← hmul, norm_mul]
      _ ≤ ‖w - 1‖ * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_left (hS.trans hp_le_z) (norm_nonneg _)
  have hlt : ‖w - 1‖ * ‖z - 1‖ < 1 * ‖z - 1‖ :=
    mul_lt_mul_of_pos_right hsle hzpos
  exact (not_le_of_gt (by simpa using hlt)) hle

private theorem NT0133CyclotomicPrimitiveScratch_cyclotomic_geom_sum_norm_pow :
    ‖∑ i ∈ Finset.range p, generalCyclotomicRoot K p 2 ^ i‖ ^ p =
      ‖(p : Completed K)‖ := by
  let w := generalCyclotomicRoot K p 2
  let z := generalCyclotomicRoot K p 1
  let S := ∑ i ∈ Finset.range p, w ^ i
  have hmul : (w - 1) * S = z - 1 := by
    dsimp [S]
    rw [mul_geom_sum, generalCyclotomicRoot_compatible K p 1]
  have hwpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    ((generalCyclotomicRoot_primitive K p 2).ne_one (by
      have hp2 : 1 < p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
      exact hp2)))
  have hrec : ‖z - 1‖ = ‖w - 1‖ ^ p := by
    simpa [z, w] using (generalCyclotomicRoot_norm_recursion K p 0).2
  have hS : ‖S‖ = ‖w - 1‖ ^ (p - 1) := by
    have hnorm : ‖w - 1‖ * ‖S‖ = ‖w - 1‖ ^ p := by
      rw [← norm_mul, hmul, hrec]
    have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
    apply mul_left_cancel₀ (ne_of_gt hwpos)
    calc
      ‖w - 1‖ * ‖S‖ = ‖w - 1‖ ^ p := hnorm
      _ = ‖w - 1‖ ^ (p - 1) * ‖w - 1‖ := by
        calc
          ‖w - 1‖ ^ p = ‖w - 1‖ ^ (p - 1 + 1) := by congr 1; omega
          _ = _ := pow_succ _ _
      _ = ‖w - 1‖ * ‖w - 1‖ ^ (p - 1) := mul_comm _ _
  have hprime := primitive_prime_root_sub_one_norm_pow (Completed K) p Fact.out z
    (by simpa [z] using generalCyclotomicRoot_primitive K p 1)
  change ‖S‖ ^ p = ‖(p : Completed K)‖
  calc
    ‖S‖ ^ p = (‖w - 1‖ ^ p) ^ (p - 1) := by
      rw [hS, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ‖z - 1‖ ^ (p - 1) := by rw [← hrec]
    _ = ‖(p : Completed K)‖ := hprime

def cyclotomicXiTilt : ValuedFontaine.Tilt (Completed K) p :=
  ∑ i ∈ Finset.range p, (generalCyclotomicEpsilonRoot K p) ^ i

private theorem NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one :
    PreTilt.coeff 1 (cyclotomicXiTilt K p) =
      Ideal.Quotient.mk
        (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
        (∑ i ∈ Finset.range p, generalCyclotomicIntegerRoot K p 2 ^ i) := by
  simp only [cyclotomicXiTilt, map_sum, map_pow]
  rfl

private theorem NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one_ne_zero :
    PreTilt.coeff 1 (cyclotomicXiTilt K p) ≠ 0 := by
  rw [NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one]
  apply (ModP.v_p_lt_val
    (Valuation.integer.integers (Valued.v : Valuation (Completed K) ℝ≥0))).mp
  change Valued.v (p : Completed K) <
    Valued.v ((∑ i ∈ Finset.range p,
      generalCyclotomicIntegerRoot K p 2 ^ i :
        ValuedFontaine.Integers (Completed K)) : Completed K)
  change ‖(p : Completed K)‖₊ <
    ‖((∑ i ∈ Finset.range p,
      generalCyclotomicIntegerRoot K p 2 ^ i :
        ValuedFontaine.Integers (Completed K)) : Completed K)‖₊
  have hcast : ((∑ i ∈ Finset.range p,
      generalCyclotomicIntegerRoot K p 2 ^ i :
        ValuedFontaine.Integers (Completed K)) : Completed K) =
      ∑ i ∈ Finset.range p, generalCyclotomicRoot K p 2 ^ i := by
    change ((Valued.v : Valuation (Completed K) ℝ≥0).valuationSubring.subtype)
      (∑ i ∈ Finset.range p, generalCyclotomicIntegerRoot K p 2 ^ i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_pow]
    rfl
  rw [hcast]
  apply NNReal.coe_lt_coe.mp
  simpa only [coe_nnnorm] using
    NT0133CyclotomicPrimitiveScratch_cyclotomic_geom_sum_norm_gt_p K p

theorem cyclotomicXiTilt_valuation :
    Valued.v (cyclotomicXiTilt K p) = Valued.v (p : Completed K) := by
  letI : Fact (¬ IsUnit (p : ValuedFontaine.Integers (Completed K))) :=
    ValuedFontaine.prime_not_unit (Completed K) p
  letI : Algebra (ValuedFontaine.Integers (Completed K)) (Completed K) :=
    ((Valued.v : Valuation (Completed K) ℝ≥0).valuationSubring.subtype).toAlgebra
  change PreTilt.valAux (Completed K) (Valued.v : Valuation (Completed K) ℝ≥0)
    (ValuedFontaine.Integers (Completed K)) p (cyclotomicXiTilt K p) = _
  have hval := @PreTilt.valAux_eq (Completed K) _
    (Valued.v : Valuation (Completed K) ℝ≥0)
    (ValuedFontaine.Integers (Completed K)) _
    (((Valued.v : Valuation (Completed K) ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation (Completed K) ℝ≥0))
    p _ (ValuedFontaine.prime_not_unit (Completed K) p)
    (cyclotomicXiTilt K p) 1 (NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one_ne_zero K p)
  rw [hval]
  let S : ValuedFontaine.Integers (Completed K) :=
    ∑ i ∈ Finset.range p, generalCyclotomicIntegerRoot K p 2 ^ i
  have hcoeff : PreTilt.coeff 1 (cyclotomicXiTilt K p) =
      Ideal.Quotient.mk
        (Ideal.span {(p : ValuedFontaine.Integers (Completed K))}) S := by
    exact NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one K p
  have hSmod : (Ideal.Quotient.mk
      (Ideal.span {(p : ValuedFontaine.Integers (Completed K))}) S :
      ModP (ValuedFontaine.Integers (Completed K)) p) ≠ 0 := by
    rw [← hcoeff]
    exact NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one_ne_zero K p
  have hpre := @ModP.preVal_mk (Completed K) _
    (Valued.v : Valuation (Completed K) ℝ≥0)
    (ValuedFontaine.Integers (Completed K)) _
    (((Valued.v : Valuation (Completed K) ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation (Completed K) ℝ≥0))
    p S hSmod
  rw [hcoeff, hpre]
  simp only [pow_one]
  change Valued.v (S : Completed K) ^ p = Valued.v (p : Completed K)
  apply NNReal.coe_injective
  change ‖(S : Completed K)‖ ^ p = ‖(p : Completed K)‖
  have hcast : (S : Completed K) =
      ∑ i ∈ Finset.range p, generalCyclotomicRoot K p 2 ^ i := by
    change ((Valued.v : Valuation (Completed K) ℝ≥0).valuationSubring.subtype) S = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_pow]
    rfl
  rw [hcast]
  exact NT0133CyclotomicPrimitiveScratch_cyclotomic_geom_sum_norm_pow K p

theorem generalCyclotomicXi_coeff_zero :
    WittVector.constantCoeff (p := p)
      (R := ValuedFontaine.Tilt (Completed K) p) (generalCyclotomicXi K p) =
      cyclotomicXiTilt K p := by
  simp [generalCyclotomicXi, cyclotomicXiTilt, map_sum, map_pow,
    WittVector.teichmuller_coeff_zero]

theorem witt_factor_isUnit_of_val
    {k : Type*} [CommRing k] [CharP k p] [Valued k ℝ≥0]
    (hunits : ∀ a : k, Valued.v a = 1 → IsUnit a)
    (x e u : WittVector p k) (a b : k)
    (hxe : x = e * u)
    (hxa : WittVector.constantCoeff x = a)
    (heb : WittVector.constantCoeff e = b)
    (hval : Valued.v a = Valued.v b) (hb : Valued.v b ≠ 0) : IsUnit u := by
  have hc := congrArg (WittVector.constantCoeff (p := p) (R := k)) hxe
  have hv : Valued.v a = Valued.v b *
      Valued.v (WittVector.constantCoeff (p := p) (R := k) u) := by
    rw [← hxa, ← heb]
    have hc' : WittVector.constantCoeff x =
        WittVector.constantCoeff e * WittVector.constantCoeff u := by
      simpa only [map_mul] using hc
    simpa only [map_mul] using congrArg (fun z : k => Valued.v z) hc'
  have huval : Valued.v (WittVector.constantCoeff (p := p) (R := k) u) = 1 := by
    apply mul_left_cancel₀ hb
    simpa [hval] using hv.symm
  obtain ⟨v, hv⟩ := hunits _ huval
  exact ⟨WittVector.mkUnit (A := u) hv.symm, rfl⟩

theorem cyclotomicXi_coeff_zero_ne_zero :
    WittVector.constantCoeff (p := p)
      (R := ValuedFontaine.Tilt (Completed K) p)
      (generalCyclotomicXi K p) ≠ 0 := by
  rw [generalCyclotomicXi_coeff_zero K p]
  intro hz
  have hcoeff := congrArg (PreTilt.coeff 1) hz
  rw [map_zero] at hcoeff
  exact NT0133CyclotomicPrimitiveScratch_cyclotomicXiTilt_coeff_one_ne_zero K p hcoeff

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicPrimitiveScratch -/


/- BEGIN NT0133CyclotomicPrimitiveFinish: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

private theorem NT0133CyclotomicPrimitiveFinish_tilt_val_one_isUnit (a : ValuedFontaine.Tilt (Completed K) p)
    (ha : Valued.v a = 1) : IsUnit a := by
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha
    exact zero_ne_one ha
  have hd : a ∣ (1 : ValuedFontaine.Tilt (Completed K) p) := by
    apply ValuedFontaine.tilt_dvd_of_val_le (Completed K) p ha0
    simpa [ha]
  exact isUnit_of_dvd_one hd

theorem generalCyclotomicXi_associated_explicit :
    Associated (generalCyclotomicXi K p)
      (ValuedFontaine.explicitThetaKernelElement (Completed K) p) := by
  have hmem : generalCyclotomicXi K p ∈ Ideal.span
      {ValuedFontaine.explicitThetaKernelElement (Completed K) p} := by
    rw [← ValuedFontaine.theta_ker_eq_span_explicit (Completed K) p]
    exact theta_generalCyclotomicXi K p
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hu0ne : WittVector.constantCoeff (p := p)
      (R := ValuedFontaine.Tilt (Completed K) p) u ≠ 0 := by
    intro hz
    have hc := congrArg (WittVector.constantCoeff (p := p)
      (R := ValuedFontaine.Tilt (Completed K) p)) hu
    rw [map_mul, hz, mul_zero] at hc
    exact cyclotomicXi_coeff_zero_ne_zero K p hc
  have huunit : IsUnit u := by
    exact witt_factor_isUnit_of_val p (fun a ha => NT0133CyclotomicPrimitiveFinish_tilt_val_one_isUnit K p a ha)
      (generalCyclotomicXi K p)
      (ValuedFontaine.explicitThetaKernelElement (Completed K) p) u
      (cyclotomicXiTilt K p)
      (ValuedFontaine.tiltPreimage (Completed K) p
        (p : ValuedFontaine.Integers (Completed K))) hu
      (generalCyclotomicXi_coeff_zero K p)
      (by simp [ValuedFontaine.explicitThetaKernelElement, map_sub, map_natCast,
        WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero])
      (by rw [cyclotomicXiTilt_valuation K p,
        ValuedFontaine.pFlat_valuation (Completed K) p])
      (by simpa only [ne_eq, ValuedFontaine.pFlat_valuation (Completed K) p,
        map_eq_zero] using (show (p : Completed K) ≠ 0 by exact_mod_cast
          (Fact.out : p.Prime).ne_zero))
  obtain ⟨v, hv⟩ := huunit
  refine ⟨v⁻¹, ?_⟩
  rw [hu, ← hv]
  simp [mul_assoc]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicPrimitiveFinish -/


/- BEGIN NT0133CyclotomicPrimitivePeriodFinish: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

private def NT0133CyclotomicPrimitivePeriodFinish_xiQ : ValuedFontaine.AInfInvertP (Completed K) p :=
  algebraMap _ _ (generalCyclotomicXi K p)

private def NT0133CyclotomicPrimitivePeriodFinish_etaQ : ValuedFontaine.AInfInvertP (Completed K) p :=
  algebraMap _ _ (WittVector.teichmuller p (generalCyclotomicEpsilonRoot K p) - 1)

private theorem NT0133CyclotomicPrimitivePeriodFinish_mu_factor :
    generalCyclotomicLogArgument K p = NT0133CyclotomicPrimitivePeriodFinish_etaQ K p * NT0133CyclotomicPrimitivePeriodFinish_xiQ K p := by
  unfold generalCyclotomicLogArgument NT0133CyclotomicPrimitivePeriodFinish_etaQ NT0133CyclotomicPrimitivePeriodFinish_xiQ
  rw [← map_mul, generalCyclotomicTeichmuller_sub_one_factor]

private theorem NT0133CyclotomicPrimitivePeriodFinish_theta_etaQ_ne_zero :
    ValuedFontaine.thetaQ (Completed K) p (NT0133CyclotomicPrimitivePeriodFinish_etaQ K p) ≠ 0 := by
  have hz : generalCyclotomicRoot K p 1 ≠ 1 :=
    (generalCyclotomicRoot_primitive K p 1).ne_one (by
      simpa using (Fact.out : p.Prime).one_lt)
  unfold NT0133CyclotomicPrimitivePeriodFinish_etaQ ValuedFontaine.thetaQ
  rw [IsLocalization.Away.lift_eq]
  change ((ValuedFontaine.theta (Completed K) p
    (WittVector.teichmuller p (generalCyclotomicEpsilonRoot K p) - 1) :
      ValuedFontaine.Integers (Completed K)) : Completed K) ≠ 0
  rw [map_sub, ValuedFontaine.theta_teichmuller,
    sharp_generalCyclotomicEpsilonRoot K p, map_one]
  apply sub_ne_zero.mpr
  intro h
  apply hz
  simpa [generalCyclotomicIntegerRoot] using h

private theorem NT0133CyclotomicPrimitivePeriodFinish_xiQ_associated_explicit :
    Associated (NT0133CyclotomicPrimitivePeriodFinish_xiQ K p)
      (ValuedFontaine.explicitThetaQKernelElement (Completed K) p) := by
  exact (generalCyclotomicXi_associated_explicit K p).map
    (algebraMap _ _)

private theorem NT0133CyclotomicPrimitivePeriodFinish_thetaQ_ker_eq_span_xiQ :
    RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) =
      Ideal.span {NT0133CyclotomicPrimitivePeriodFinish_xiQ K p} := by
  rw [ValuedFontaine.thetaQ_ker_eq_span_explicit (Completed K) p]
  haveI : IsDomain (ValuedFontaine.AInfInvertP (Completed K) p) :=
    ValuedFontaine.nt0133AInfInvertPDomain (Completed K) p
  exact (Ideal.span_singleton_eq_span_singleton.mpr
    (NT0133CyclotomicPrimitivePeriodFinish_xiQ_associated_explicit K p)).symm

theorem generalCyclotomicLogArgument_not_square :
    generalCyclotomicLogArgument K p ∉
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) ^ 2 := by
  intro hsq
  letI : IsDomain (ValuedFontaine.AInfInvertP (Completed K) p) :=
    ValuedFontaine.nt0133AInfInvertPDomain (Completed K) p
  rw [NT0133CyclotomicPrimitivePeriodFinish_thetaQ_ker_eq_span_xiQ K p, Ideal.span_singleton_pow] at hsq
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hsq
  have hxi : NT0133CyclotomicPrimitivePeriodFinish_xiQ K p ≠ 0 := by
    intro hz
    have he := NT0133CyclotomicPrimitivePeriodFinish_xiQ_associated_explicit K p
    rw [hz] at he
    exact ValuedFontaine.explicitThetaQKernelElement_ne_zero (Completed K) p
      ((associated_zero_iff_eq_zero _).mp he.symm)
  have hcancel : NT0133CyclotomicPrimitivePeriodFinish_etaQ K p = NT0133CyclotomicPrimitivePeriodFinish_xiQ K p * v := by
    apply mul_right_cancel₀ hxi
    calc
      NT0133CyclotomicPrimitivePeriodFinish_etaQ K p * NT0133CyclotomicPrimitivePeriodFinish_xiQ K p = generalCyclotomicLogArgument K p :=
        (NT0133CyclotomicPrimitivePeriodFinish_mu_factor K p).symm
      _ = NT0133CyclotomicPrimitivePeriodFinish_xiQ K p ^ 2 * v := hv
      _ = (NT0133CyclotomicPrimitivePeriodFinish_xiQ K p * v) * NT0133CyclotomicPrimitivePeriodFinish_xiQ K p := by ring
  have hxiθ : ValuedFontaine.thetaQ (Completed K) p (NT0133CyclotomicPrimitivePeriodFinish_xiQ K p) = 0 := by
    unfold NT0133CyclotomicPrimitivePeriodFinish_xiQ ValuedFontaine.thetaQ
    rw [IsLocalization.Away.lift_eq]
    change ((ValuedFontaine.theta (Completed K) p
      (generalCyclotomicXi K p) : ValuedFontaine.Integers (Completed K)) :
        Completed K) = 0
    rw [theta_generalCyclotomicXi K p]
    rfl
  apply NT0133CyclotomicPrimitivePeriodFinish_theta_etaQ_ne_zero K p
  rw [hcancel, map_mul, hxiθ, zero_mul]

theorem generalCyclotomicPeriod_not_square
    [IsDiscreteValuationRing (baseIntegers K)]
    [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] :
    generalCyclotomicPeriod K p ∉
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
  intro ht
  exact generalCyclotomicLogArgument_not_square K p
    ((generalCyclotomicPeriod_mem_square_iff K p).mp ht)

theorem generalCyclotomicPeriod_unit_multiple
    [IsDiscreteValuationRing (baseIntegers K)]
    [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] :
    ∃ u : ValuedFontaine.deRhamPlus (Completed K) p,
      IsUnit u ∧
      generalCyclotomicPeriod K p =
        ValuedFontaine.toDeRhamPlus (Completed K) p
          (ValuedFontaine.explicitThetaQKernelElement (Completed K) p) * u :=
  generalCyclotomicPeriod_unit_multiple_of_not_square K p
    (generalCyclotomicLogArgument_not_square K p)

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicPrimitivePeriodFinish -/


/- BEGIN NT0133CyclotomicPeriodIntegration: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
private abbrev NT0133CyclotomicPeriodIntegration_thetaUniformizer :
    ValuedFontaine.deRhamPlus (Completed K) p :=
  ValuedFontaine.toDeRhamPlus (Completed K) p
    (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)

/-- The actual reduction ideal is generated by the logarithmic cyclotomic
period. This is the precise bridge from the constructed filtration to the
textbook `t`-adic filtration. -/
theorem deRhamReduction_ker_eq_span_generalCyclotomicPeriod :
    RingHom.ker (ValuedFontaine.deRhamReduction (Completed K) p) =
      Ideal.span {generalCyclotomicPeriod K p} := by
  rw [ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p]
  obtain ⟨u, hu, ht⟩ := generalCyclotomicPeriod_unit_multiple K p
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨(↑(hu.unit⁻¹) : ValuedFontaine.deRhamPlus (Completed K) p), ?_⟩
    rw [ht, mul_assoc]
    have hunit : u * (↑(hu.unit⁻¹) : ValuedFontaine.deRhamPlus (Completed K) p) = 1 := by
      calc
        _ = (hu.unit : ValuedFontaine.deRhamPlus (Completed K) p) * ↑(hu.unit⁻¹) := by
          rw [hu.unit_spec]
        _ = 1 := Units.mul_inv _
    rw [hunit, mul_one]
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr ⟨u, ht⟩

/-- Every nonnegative projective filtration layer is the corresponding
power of the ideal generated by the logarithmic cyclotomic period. -/
theorem deRhamProjectiveFiltration_eq_span_generalCyclotomicPeriod_pow
    (n : ℕ) :
    ValuedFontaine.deRhamProjectiveFiltration (Completed K) p n =
      Ideal.span {(generalCyclotomicPeriod K p) ^ n} := by
  rw [ValuedFontaine.deRhamProjectiveFiltration_eq_adic,
    show ValuedFontaine.deRhamAdicFiltration (Completed K) p n =
      (RingHom.ker (ValuedFontaine.deRhamReduction (Completed K) p)) ^ n from rfl,
    deRhamReduction_ker_eq_span_generalCyclotomicPeriod K p,
    Ideal.span_singleton_pow]

/-- The actual cyclotomic period is invertible in the period field. -/
theorem generalCyclotomicPeriod_localized_isUnit :
    IsUnit (toGeneralGeneratorDeRham K p (generalCyclotomicPeriod K p)) := by
  obtain ⟨u, hu, ht⟩ := generalCyclotomicPeriod_unit_multiple K p
  rw [ht, map_mul]
  obtain ⟨w, hw⟩ := (IsLocalization.map_units
    (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)
    (⟨_, Submonoid.subset_closure
      ⟨ValuedFontaine.explicitThetaQKernelElement (Completed K) p,
       ValuedFontaine.explicitThetaQKernelElement_mem_generators (Completed K) p,
       rfl⟩⟩ : ValuedFontaine.nativeInvertedSubmonoid (Completed K) p))
  exact (hw ▸ Units.isUnit w).mul (hu.map (toGeneralGeneratorDeRham K p))

private def NT0133CyclotomicPeriodIntegration_cyclotomicPeriodUnit :
    (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ :=
  (generalCyclotomicPeriod_localized_isUnit K p).unit

theorem cyclotomicPeriodUnit_coe :
    (NT0133CyclotomicPeriodIntegration_cyclotomicPeriodUnit K p :
      ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p (generalCyclotomicPeriod K p) := rfl

/-- Every integer-indexed generator-filtration layer is generated by
integer powers of the actual logarithmic cyclotomic period. -/
theorem generalGeneratorFiltrationK_eq_cyclotomicPeriod (i : ℤ) :
    generalGeneratorFiltrationK K p i =
      Submodule.span K {x | ∃ b : ValuedFontaine.deRhamPlus (Completed K) p,
        x = ((NT0133CyclotomicPeriodIntegration_cyclotomicPeriodUnit K p ^ i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
            ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) *
          toGeneralGeneratorDeRham K p b} := by
  let e : {x : ValuedFontaine.AInfInvertP (Completed K) p //
      x ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p} :=
    ⟨ValuedFontaine.explicitThetaQKernelElement (Completed K) p,
      ValuedFontaine.explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  obtain ⟨u, hu, ht⟩ := generalCyclotomicPeriod_unit_multiple K p
  have he : (generalThetaGeneratorUnit K p e :
      ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p (NT0133CyclotomicPeriodIntegration_thetaUniformizer K p) :=
    (IsLocalization.map_units
      (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)
      (⟨_, Submonoid.subset_closure ⟨e.val, e.property, rfl⟩⟩ :
        ValuedFontaine.nativeInvertedSubmonoid (Completed K) p)).unit_spec
  let v := hu.unit
  have hv : NT0133CyclotomicPeriodIntegration_cyclotomicPeriodUnit K p =
      generalThetaGeneratorUnit K p e *
        Units.map (toGeneralGeneratorDeRham K p).toMonoidHom v := by
    apply Units.ext
    rw [Units.val_mul, cyclotomicPeriodUnit_coe, Units.coe_map, he, ht, map_mul]
    congr 1
  rw [generalGeneratorFiltrationK_eq_selected K p i e]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    apply Submodule.subset_span
    refine ⟨(v ^ (-i) : (ValuedFontaine.deRhamPlus (Completed K) p)ˣ) * b, ?_⟩
    have hunit : (generalThetaGeneratorUnit K p e) ^ i =
        NT0133CyclotomicPeriodIntegration_cyclotomicPeriodUnit K p ^ i *
          Units.map (toGeneralGeneratorDeRham K p).toMonoidHom (v ^ (-i)) := by
      rw [hv, mul_zpow, map_zpow]
      group
    have hval := congrArg Units.val hunit
    rw [map_mul]
    simpa only [Units.val_mul, Units.coe_map, mul_assoc] using
      congrArg (fun z : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p =>
        z * toGeneralGeneratorDeRham K p b) hval
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    apply Submodule.subset_span
    refine ⟨(v ^ i : (ValuedFontaine.deRhamPlus (Completed K) p)ˣ) * b, ?_⟩
    rw [hv, mul_zpow, Units.val_mul, map_mul]
    rw [← map_zpow]
    simp only [← mul_assoc]
    rfl

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicPeriodIntegration -/


/- BEGIN NT0133CyclotomicEquivariance: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private def NT0133CyclotomicEquivariance_cyclotomicScalar
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ValuedFontaine.AInfInvertP (Completed K) p :=
  ValuedFontaine.padicToAInfInvertP p (Completed K)
    ((generalCyclotomicCharacter K p σ).val : ℚ_[p])

private def NT0133CyclotomicEquivariance_cyclotomicScalarPlus
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ValuedFontaine.deRhamPlus (Completed K) p :=
  ValuedFontaine.toDeRhamPlus (Completed K) p (NT0133CyclotomicEquivariance_cyclotomicScalar K p σ)

/-- The actual period transforms by a unit, independently of identifying
that unit with the cyclotomic character. -/
theorem galois_generalCyclotomicPeriod_unit_factor
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ∃ u : ValuedFontaine.deRhamPlus (Completed K) p,
      IsUnit u ∧
      deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
        u * generalCyclotomicPeriod K p := by
  let t := generalCyclotomicPeriod K p
  let I := RingHom.ker (ValuedFontaine.deRhamReduction (Completed K) p)
  have hspan : I = Ideal.span {t} :=
    deRhamReduction_ker_eq_span_generalCyclotomicPeriod K p
  have ht : t ∈ I := hspan.symm ▸ Ideal.mem_span_singleton_self t
  have hmem (τ : Algebraic K ≃ₐ[K] Algebraic K) :
      deRhamPlusGaloisHom K p τ t ∈ I := by
    change ValuedFontaine.deRhamReduction (Completed K) p
      (deRhamPlusGaloisHom K p τ t) = 0
    rw [deRhamReduction_galois, show ValuedFontaine.deRhamReduction
      (Completed K) p t = 0 from ht, map_zero]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hspan ▸ hmem σ)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hspan ▸ hmem σ⁻¹)
  have ht0 : t ≠ 0 := by
    intro hz
    apply generalCyclotomicPeriod_not_square K p
    change t ∈ _
    rw [hz]
    exact (ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2).zero_mem
  have hunit : IsUnit u := by
    apply IsUnit.of_mul_eq_one (deRhamPlusGaloisHom K p σ v)
    apply mul_right_cancel₀ ht0
    calc
      u * deRhamPlusGaloisHom K p σ v * t =
          deRhamPlusGaloisHom K p σ (v * t) := by
            rw [map_mul, hu]
            ring
      _ = t := by
        rw [mul_comm v t, ← hv]
        change (deRhamPlusGaloisHom K p σ)
          ((deRhamPlusGaloisHom K p σ)⁻¹ t) = t
        exact RingEquiv.apply_symm_apply _ _
      _ = 1 * t := (one_mul t).symm
  exact ⟨u, hunit, by simpa [mul_comm] using hu⟩

/-- The first graded character is exactly the degree-two congruence for the
actual period. -/
theorem generalCyclotomicPeriod_unit_reduction_iff_square
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (u c : ValuedFontaine.deRhamPlus (Completed K) p)
    (hu : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      u * generalCyclotomicPeriod K p) :
    ValuedFontaine.deRhamReduction (Completed K) p u =
        ValuedFontaine.deRhamReduction (Completed K) p c ↔
      deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) -
          c * generalCyclotomicPeriod K p ∈
        ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
  let t := generalCyclotomicPeriod K p
  let θ := ValuedFontaine.deRhamReduction (Completed K) p
  have ht0 : t ≠ 0 := by
    intro hz
    apply generalCyclotomicPeriod_not_square K p
    change t ∈ _
    rw [hz]
    exact (ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2).zero_mem
  have hI : RingHom.ker θ = Ideal.span {t} :=
    deRhamReduction_ker_eq_span_generalCyclotomicPeriod K p
  have hI2 : ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 =
      Ideal.span {t ^ 2} :=
    deRhamProjectiveFiltration_eq_span_generalCyclotomicPeriod_pow K p 2
  constructor
  · intro hθ
    have hmem : u - c ∈ Ideal.span {t} := by
      rw [← hI, RingHom.mem_ker, map_sub, hθ, sub_self]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
    rw [hI2]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b, ?_⟩
    calc
      deRhamPlusGaloisHom K p σ t - c * t = (u - c) * t := by rw [hu]; ring
      _ = t ^ 2 * b := by rw [hb]; ring
  · intro hsq
    rw [hI2] at hsq
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hsq
    have hdiff : u - c = t * b := by
      apply mul_right_cancel₀ ht0
      calc
        (u - c) * t = deRhamPlusGaloisHom K p σ t - c * t := by rw [hu]; ring
        _ = t ^ 2 * b := hb
        _ = (t * b) * t := by ring
    have hmem : u - c ∈ RingHom.ker θ := by
      rw [hI]
      exact Ideal.mem_span_singleton.mpr ⟨b, hdiff⟩
    have hz : θ (u - c) = 0 := hmem
    rw [map_sub, sub_eq_zero] at hz
    exact hz

/-- The required finite congruence holds in degree one because the
logarithm argument lies in the theta kernel. -/
theorem galois_generalCyclotomicLogPartial_quotient_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Ideal.Quotient.mk
      ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 1)
      ((ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ))
        (generalCyclotomicLogPartial K p 1)) =
      Ideal.Quotient.mk
        ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 1)
        (NT0133CyclotomicEquivariance_cyclotomicScalar K p σ * generalCyclotomicLogPartial K p 1) := by
  have hpartial : generalCyclotomicLogPartial K p 1 =
      generalCyclotomicLogArgument K p := by
    simp [generalCyclotomicLogPartial, generalRationalToAInfInvertP]
  rw [hpartial]
  have hmem := generalCyclotomicLogArgument_mem K p
  have hleft := ValuedFontaine.valuedAutomorphismAInfInvertP_preservesThetaKer
    (Completed K) p (completedGaloisValuedHom K σ) _ hmem
  have hright := (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)).mul_mem_left
    (NT0133CyclotomicEquivariance_cyclotomicScalar K p σ) hmem
  have hleft' : (ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ)) (generalCyclotomicLogArgument K p) ∈
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) ^ 1 := by
    simpa only [pow_one] using hleft
  have hright' : NT0133CyclotomicEquivariance_cyclotomicScalar K p σ * generalCyclotomicLogArgument K p ∈
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) ^ 1 := by
    simpa only [pow_one] using hright
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr hleft').trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hright').symm

/-- The exact Galois eigenvector formula for the completed logarithm is
equivalent to its formula in every finite theta-kernel quotient. -/
theorem galois_generalCyclotomicPeriod_eq_iff_quotient
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
        NT0133CyclotomicEquivariance_cyclotomicScalarPlus K p σ * generalCyclotomicPeriod K p ↔
      ∀ n : ℕ,
        Ideal.Quotient.mk
          ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ n)
          ((ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
            (completedGaloisValuedHom K σ))
            (generalCyclotomicLogPartial K p n)) =
          Ideal.Quotient.mk
            ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ n)
            (NT0133CyclotomicEquivariance_cyclotomicScalar K p σ * generalCyclotomicLogPartial K p n) := by
  constructor
  · intro h n
    have hp := congrArg (ValuedFontaine.deRhamProjection (Completed K) p n) h
    rw [galois_generalCyclotomicPeriod_projection K p σ n,
      map_mul, generalCyclotomicPeriod_projection K p n] at hp
    simp only [NT0133CyclotomicEquivariance_cyclotomicScalarPlus, ValuedFontaine.deRhamProjection,
      ValuedFontaine.toDeRhamPlus] at hp
    simpa only [← map_mul] using hp
  · intro h
    apply AdicCompletion.ext_evalₐ
    intro n
    change ValuedFontaine.deRhamProjection (Completed K) p n _ = _
    rw [galois_generalCyclotomicPeriod_projection K p σ n, map_mul]
    change _ = ValuedFontaine.deRhamProjection (Completed K) p n
      (NT0133CyclotomicEquivariance_cyclotomicScalarPlus K p σ) *
      ValuedFontaine.deRhamProjection (Completed K) p n
      (generalCyclotomicPeriod K p)
    rw [generalCyclotomicPeriod_projection K p n]
    simp only [NT0133CyclotomicEquivariance_cyclotomicScalarPlus, ValuedFontaine.deRhamProjection,
      ValuedFontaine.toDeRhamPlus]
    simpa only [← map_mul] using h n

/-- Once the finite-quotient logarithm congruences are established, the
actual Galois action on the n-th cyclotomic period power has weight n. -/
theorem galois_generalCyclotomicPeriod_pow_of_quotient
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hquot : ∀ n : ℕ,
      Ideal.Quotient.mk
        ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ n)
        ((ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
          (completedGaloisValuedHom K σ))
          (generalCyclotomicLogPartial K p n)) =
      Ideal.Quotient.mk
        ((RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ n)
        (NT0133CyclotomicEquivariance_cyclotomicScalar K p σ * generalCyclotomicLogPartial K p n))
    (m : ℕ) :
    deRhamPlusGaloisHom K p σ ((generalCyclotomicPeriod K p) ^ m) =
      (NT0133CyclotomicEquivariance_cyclotomicScalarPlus K p σ) ^ m *
        (generalCyclotomicPeriod K p) ^ m := by
  rw [map_pow,
    (galois_generalCyclotomicPeriod_eq_iff_quotient K p σ).mpr hquot,
    mul_pow]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133CyclotomicEquivariance -/


/- BEGIN NT0133ActualFirstOrder: reused proof by the earlier NT0133/NT0110 contributors. -/


namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private theorem NT0133ActualFirstOrder_pow_one_add_mod_ideal_sq
    {R : Type*} [CommRing R] (I : Ideal R) (x : R) (hx : x ∈ I)
    (m : ℕ) :
    (1 + x) ^ m - 1 - (m : R) * x ∈ I ^ 2 := by
  let q : R →+* R ⧸ I ^ 2 := Ideal.Quotient.mk (I ^ 2)
  have hsq : q x ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx 2)
  have hpow : ∀ n : ℕ, (1 + q x) ^ n = 1 + (n : R ⧸ I ^ 2) * q x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hzero : ((n : R ⧸ I ^ 2) * q x) * q x = 0 := by
        rw [mul_assoc, ← pow_two, hsq, mul_zero]
      calc
        (1 + q x) ^ (n + 1) =
            (1 + (n : R ⧸ I ^ 2) * q x) * (1 + q x) := by
              exact (pow_succ (1 + q x) n).trans (congrArg (· * (1 + q x)) ih)
        _ = 1 + ((n : R ⧸ I ^ 2) + 1) * q x := by
              ring_nf
              simp [hsq]
        _ = 1 + ((n + 1 : ℕ) : R ⧸ I ^ 2) * q x := by push_cast; rfl
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  calc
    q ((1 + x) ^ m - 1 - (m : R) * x) =
        (1 + q x) ^ m - 1 - (m : R ⧸ I ^ 2) * q x := by simp [q]
    _ = 0 := by rw [hpow]; ring

theorem galois_generalCyclotomicRoot_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m n : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    completedGaloisAut K σ (generalCyclotomicRoot K p n) =
      (generalCyclotomicRoot K p n) ^ m := by
  rw [galois_generalCyclotomicRoot K p σ n, hχ]
  have hval : ((m : ℤ_[p]).toZModPow n).val = m % p ^ n := by
    rw [map_natCast, ZMod.val_natCast]
  rw [hval]
  have horder : generalCyclotomicRoot K p n ^ p ^ n = 1 :=
    (generalCyclotomicRoot_primitive K p n).pow_eq_one
  conv_rhs => rw [← Nat.mod_add_div m (p ^ n)]
  rw [pow_add, pow_mul, horder, one_pow, mul_one]

theorem galois_generalCyclotomicEpsilon_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p) =
      generalCyclotomicEpsilon K p ^ m := by
  apply Perfection.ext
  intro n
  rw [galois_generalCyclotomicEpsilon_coeff K p σ n, hχ]
  change _ ^ _ =
    (Perfection.coeff (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ m
  have hval : ((m : ℤ_[p]).toZModPow n).val = m % p ^ n := by
    rw [map_natCast, ZMod.val_natCast]
  rw [hval]
  have horder :
      (Perfection.coeff (ModP (ValuedFontaine.Integers (Completed K)) p) p n
        (generalCyclotomicEpsilon K p)) ^ p ^ n = 1 := by
    change (Ideal.Quotient.mk (Ideal.span {(p : ValuedFontaine.Integers (Completed K))}))
      (generalCyclotomicIntegerRoot K p n) ^ p ^ n = 1
    rw [← map_pow]
    have hh : generalCyclotomicIntegerRoot K p n ^ p ^ n = 1 :=
      Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
    rw [hh, map_one]
  conv_rhs => rw [← Nat.mod_add_div m (p ^ n)]
  rw [pow_add, pow_mul, horder, one_pow, mul_one]

theorem galois_generalCyclotomicTeichmuller_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    ValuedFontaine.valuedAutomorphismAInf (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicTeichmuller K p) =
      generalCyclotomicTeichmuller K p ^ m := by
  change WittVector.map
    (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ)).toRingHom
    (WittVector.teichmuller p (generalCyclotomicEpsilon K p)) = _
  rw [WittVector.map_teichmuller]
  change WittVector.teichmuller p
    (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p)) = _
  rw [galois_generalCyclotomicEpsilon_of_character_nat K p σ m hχ, map_pow]
  rfl

theorem galois_generalCyclotomicLogArgument_first_order_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogArgument K p) -
        (m : ValuedFontaine.AInfInvertP (Completed K) p) *
          generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  let y : ValuedFontaine.AInfInvertP (Completed K) p :=
    algebraMap (ValuedFontaine.AInf (Completed K) p)
      (ValuedFontaine.AInfInvertP (Completed K) p)
      (generalCyclotomicTeichmuller K p)
  have hx : generalCyclotomicLogArgument K p = y - 1 := by
    simp only [generalCyclotomicLogArgument, y, map_sub, map_one]
  have hσ : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) y = y ^ m := by
    change ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ)
      (algebraMap (ValuedFontaine.AInf (Completed K) p)
        (ValuedFontaine.AInfInvertP (Completed K) p)
        (generalCyclotomicTeichmuller K p)) = _
    unfold ValuedFontaine.valuedAutomorphismAInfInvertP
    rw [IsLocalization.ringEquivOfRingEquiv_eq,
      galois_generalCyclotomicTeichmuller_of_character_nat K p σ m hχ,
      map_pow]
  rw [hx, map_sub, map_one, hσ]
  have hmem : y - 1 ∈ RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) :=
    hx ▸ generalCyclotomicLogArgument_mem K p
  have h := NT0133ActualFirstOrder_pow_one_add_mod_ideal_sq
    (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) (y - 1) hmem m
  convert h using 1 <;> ring

theorem galois_generalCyclotomicLogPartial_two_first_order_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogPartial K p 2) -
        (m : ValuedFontaine.AInfInvertP (Completed K) p) *
          generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  let x := generalCyclotomicLogArgument K p
  let q := generalRationalToAInfInvertP K p ((-1 : ℚ) / 2)
  have hpartial : generalCyclotomicLogPartial K p 2 = x + q * x ^ 2 := by
    simp [x, q, generalCyclotomicLogPartial, Finset.sum_range_succ]
    norm_num
  have hx : x ∈ I := generalCyclotomicLogArgument_mem K p
  have hσx : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) x ∈ I :=
    ValuedFontaine.valuedAutomorphismAInfInvertP_preservesThetaKer
      (Completed K) p (completedGaloisValuedHom K σ) x hx
  have hquad : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (q * x ^ 2) ∈ I ^ 2 := by
    rw [map_mul, map_pow]
    exact (I ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hσx 2)
  have hlin := galois_generalCyclotomicLogArgument_first_order_of_character_nat
    K p σ m hχ
  rw [hpartial, map_add]
  convert (I ^ 2).add_mem hlin hquad using 1 <;> ring

theorem galois_generalCyclotomicPeriod_first_order_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p])) :
    deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) -
      ValuedFontaine.toDeRhamPlus (Completed K) p
        (m : ValuedFontaine.AInfInvertP (Completed K) p) *
          generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  have hq := galois_generalCyclotomicLogPartial_two_first_order_of_character_nat
    K p σ m hχ
  change ValuedFontaine.deRhamProjection (Completed K) p 2 _ = 0
  rw [map_sub, map_mul, galois_generalCyclotomicPeriod_projection]
  rw [generalCyclotomicPeriod_projection_two]
  change Ideal.Quotient.mk (I ^ 2)
      ((ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ))
        (generalCyclotomicLogPartial K p 2)) -
    Ideal.Quotient.mk (I ^ 2)
      (m : ValuedFontaine.AInfInvertP (Completed K) p) *
    Ideal.Quotient.mk (I ^ 2) (generalCyclotomicLogArgument K p) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hq

theorem generalCyclotomicPeriod_unit_reduction_of_character_nat
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (m : ℕ)
    (hχ : (generalCyclotomicCharacter K p σ).val = (m : ℤ_[p]))
    (u : ValuedFontaine.deRhamPlus (Completed K) p)
    (hu : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      u * generalCyclotomicPeriod K p) :
    ValuedFontaine.deRhamReduction (Completed K) p u = (m : Completed K) := by
  let c : ValuedFontaine.deRhamPlus (Completed K) p :=
    ValuedFontaine.toDeRhamPlus (Completed K) p
      (m : ValuedFontaine.AInfInvertP (Completed K) p)
  have hsq := galois_generalCyclotomicPeriod_first_order_of_character_nat
    K p σ m hχ
  have hθ := (generalCyclotomicPeriod_unit_reduction_iff_square
    K p σ u c hu).mpr hsq
  rw [ValuedFontaine.deRhamReduction_toDeRhamPlus, map_natCast] at hθ
  exact hθ

theorem galois_generalCyclotomicEpsilon_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1) :
    ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p) =
      generalCyclotomicEpsilon K p := by
  apply Perfection.ext
  intro n
  rw [galois_generalCyclotomicEpsilon_coeff K p σ n, hχ]
  cases n with
  | zero =>
    have hcoeff : Perfection.coeff
        (ModP (ValuedFontaine.Integers (Completed K)) p) p 0
        (generalCyclotomicEpsilon K p) = 1 := by
      change (Ideal.Quotient.mk (Ideal.span {(p : ValuedFontaine.Integers (Completed K))}))
        (1 : ValuedFontaine.Integers (Completed K)) = 1
      exact map_one _
    rw [hcoeff, one_pow]
  | succ n =>
    change _ ^ ((PadicInt.toZModPow (n + 1) (1 : ℤ_[p])).val) = _
    rw [map_one (PadicInt.toZModPow (n + 1)), ZMod.val_one_eq_one_mod]
    have hp : 1 < p ^ (n + 1) := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (by omega)
    simp [Nat.mod_eq_of_lt hp]

theorem galois_generalCyclotomicTeichmuller_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1) :
    ValuedFontaine.valuedAutomorphismAInf (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicTeichmuller K p) =
      generalCyclotomicTeichmuller K p := by
  change WittVector.map
    (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ)).toRingHom
    (WittVector.teichmuller p (generalCyclotomicEpsilon K p)) = _
  rw [WittVector.map_teichmuller]
  change WittVector.teichmuller p
    (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p)) = _
  rw [galois_generalCyclotomicEpsilon_of_character_one K p σ hχ]
  rfl

theorem galois_generalCyclotomicLogArgument_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogArgument K p) =
      generalCyclotomicLogArgument K p := by
  unfold generalCyclotomicLogArgument
  change ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
    (completedGaloisValuedHom K σ)
    (algebraMap (ValuedFontaine.AInf (Completed K) p)
      (ValuedFontaine.AInfInvertP (Completed K) p)
      (generalCyclotomicTeichmuller K p - 1)) = _
  unfold ValuedFontaine.valuedAutomorphismAInfInvertP
  rw [IsLocalization.ringEquivOfRingEquiv_eq, map_sub,
    galois_generalCyclotomicTeichmuller_of_character_one K p σ hχ]
  rw [map_one]

theorem galois_generalCyclotomicLogPartial_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1) (n : ℕ) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogPartial K p n) =
      generalCyclotomicLogPartial K p n := by
  rw [galois_generalCyclotomicLogPartial]
  simp only [galois_generalCyclotomicLogArgument_of_character_one K p σ hχ]
  rfl

theorem galois_generalCyclotomicPeriod_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1) :
    deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      generalCyclotomicPeriod K p := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change ValuedFontaine.deRhamProjection (Completed K) p n _ = _
  rw [galois_generalCyclotomicPeriod_projection]
  change _ = ValuedFontaine.deRhamProjection (Completed K) p n
    (generalCyclotomicPeriod K p)
  rw [generalCyclotomicPeriod_projection,
    galois_generalCyclotomicLogPartial_of_character_one K p σ hχ n]

theorem generalCyclotomicPeriod_unit_reduction_of_character_one
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ = 1)
    (u : ValuedFontaine.deRhamPlus (Completed K) p)
    (hu : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      u * generalCyclotomicPeriod K p) :
    ValuedFontaine.deRhamReduction (Completed K) p u = 1 := by
  have hsq : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) -
      (1 : ValuedFontaine.deRhamPlus (Completed K) p) *
        generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
    rw [galois_generalCyclotomicPeriod_of_character_one K p σ hχ, one_mul, sub_self]
    exact (ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2).zero_mem
  simpa only [map_one] using
    (generalCyclotomicPeriod_unit_reduction_iff_square K p σ u 1 hu).mpr hsq

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ActualFirstOrder -/


/- BEGIN NT0133PadicCharacterContinuity: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private theorem NT0133PadicCharacterContinuity_padic_exponent_residue_mod (a : ℤ_[p]) (n : ℕ) :
    ((a.toZModPow (n + 1)).val % p ^ n) =
      (a.toZModPow n).val := by
  have h := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ n) => f a)
    (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))
  have hc : ((a.toZModPow (n + 1)).val : ZMod (p ^ n)) =
      a.toZModPow n := by
    simpa only [RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val] using h
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast] using hv

/-- The cyclotomic p-adic exponent, defined on the compatible mod-p roots.
The exponent is integral; no topology on A_inf[1/p] is used here. -/
def generalCyclotomicEpsilonPow (a : ℤ_[p]) :
    ValuedFontaine.Tilt (Completed K) p :=
  ⟨fun n =>
    (Perfection.coeff (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ (a.toZModPow n).val, by
    intro n
    have hr := NT0133PadicCharacterContinuity_padic_exponent_residue_mod p a n
    have hp : (Perfection.coeff
        (ModP (ValuedFontaine.Integers (Completed K)) p) p n
        (generalCyclotomicEpsilon K p)) ^ p ^ n = 1 := by
      change (Ideal.Quotient.mk
        (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
        (generalCyclotomicIntegerRoot K p n)) ^ p ^ n = 1
      rw [← map_pow]
      have hroot : generalCyclotomicIntegerRoot K p n ^ p ^ n = 1 :=
        Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
      rw [hroot, map_one]
    rw [← pow_mul, mul_comm (a.toZModPow (n + 1)).val p, pow_mul,
      Perfection.coeff_pow_p' (generalCyclotomicEpsilon K p) n]
    conv_lhs => rw [← Nat.mod_add_div (a.toZModPow (n + 1)).val (p ^ n)]
    rw [pow_add, pow_mul, hp, one_pow, mul_one, hr]
  ⟩

theorem galois_generalCyclotomicEpsilon_eq_padic_pow
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicEpsilon K p) =
      generalCyclotomicEpsilonPow K p (generalCyclotomicCharacter K p σ).val := by
  apply Perfection.ext
  intro n
  exact galois_generalCyclotomicEpsilon_coeff K p σ n

@[simp] theorem generalCyclotomicEpsilonPow_natCast (m : ℕ) :
    generalCyclotomicEpsilonPow K p (m : ℤ_[p]) =
      generalCyclotomicEpsilon K p ^ m := by
  apply Perfection.ext
  intro n
  change (Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ (((m : ℤ_[p]).toZModPow n).val) =
    (Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ m
  rw [map_natCast, ZMod.val_natCast]
  have hp : (Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ p ^ n = 1 := by
    change (Ideal.Quotient.mk
      (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
      (generalCyclotomicIntegerRoot K p n)) ^ p ^ n = 1
    rw [← map_pow]
    have hroot : generalCyclotomicIntegerRoot K p n ^ p ^ n = 1 :=
      Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
    rw [hroot, map_one]
  conv_rhs => rw [← Nat.mod_add_div m (p ^ n)]
  rw [pow_add, pow_mul, hp, one_pow, mul_one]

@[simp] theorem generalCyclotomicEpsilonPow_zero :
    generalCyclotomicEpsilonPow K p 0 = 1 := by
  apply Perfection.ext
  intro n
  change (Perfection.coeff
      (ModP (ValuedFontaine.Integers (Completed K)) p) p n
      (generalCyclotomicEpsilon K p)) ^ ((0 : ℤ_[p]).toZModPow n).val = 1
  rw [map_zero, ZMod.val_zero, pow_zero]

theorem generalCyclotomicEpsilonPow_add (a b : ℤ_[p]) :
    generalCyclotomicEpsilonPow K p (a + b) =
      generalCyclotomicEpsilonPow K p a *
        generalCyclotomicEpsilonPow K p b := by
  apply Perfection.ext
  intro n
  let z := Perfection.coeff
    (ModP (ValuedFontaine.Integers (Completed K)) p) p n
    (generalCyclotomicEpsilon K p)
  have hp : z ^ p ^ n = 1 := by
    change (Ideal.Quotient.mk
      (Ideal.span {(p : ValuedFontaine.Integers (Completed K))})
      (generalCyclotomicIntegerRoot K p n)) ^ p ^ n = 1
    rw [← map_pow]
    have hroot : generalCyclotomicIntegerRoot K p n ^ p ^ n = 1 :=
      Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
    rw [hroot, map_one]
  change z ^ ((PadicInt.toZModPow n (a + b)).val) =
    z ^ (a.toZModPow n).val * z ^ (b.toZModPow n).val
  rw [map_add, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div
    ((a.toZModPow n).val + (b.toZModPow n).val) (p ^ n)]
  rw [pow_add, pow_mul, hp, one_pow, mul_one]

/-- Galois action on the actual Witt lift, with the p-adic exponent realized
in the tilt before applying the Teichmuller map. -/
theorem galois_generalCyclotomicTeichmuller_eq_padic_pow
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ValuedFontaine.valuedAutomorphismAInf (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicTeichmuller K p) =
      WittVector.teichmuller p
        (generalCyclotomicEpsilonPow K p
          (generalCyclotomicCharacter K p σ).val) := by
  change WittVector.map
    (ValuedFontaine.valuedAutomorphismTilt (Completed K) p
      (completedGaloisValuedHom K σ)).toRingHom
    (WittVector.teichmuller p (generalCyclotomicEpsilon K p)) = _
  rw [WittVector.map_teichmuller]
  exact congrArg (WittVector.teichmuller p)
    (galois_generalCyclotomicEpsilon_eq_padic_pow K p σ)

@[simp] theorem sharp_generalCyclotomicEpsilonPow (a : ℤ_[p]) :
    ValuedFontaine.sharp (Completed K) p
      (generalCyclotomicEpsilonPow K p a) = 1 := by
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨generalCyclotomicIntegerRoot K p n ^ (a.toZModPow n).val, ?_, ?_⟩
  · rw [map_pow]
    rfl
  · rw [← pow_mul]
    have hroot : generalCyclotomicIntegerRoot K p n ^ p ^ n = 1 :=
      Subtype.ext (generalCyclotomicRoot_primitive K p n).pow_eq_one
    rw [mul_comm, pow_mul, hroot, one_pow]
    rfl

/-- The logarithm argument attached to a p-adic cyclotomic exponent. -/
def generalCyclotomicPadicLogArgument (a : ℤ_[p]) :
    ValuedFontaine.AInfInvertP (Completed K) p :=
  algebraMap (ValuedFontaine.AInf (Completed K) p)
    (ValuedFontaine.AInfInvertP (Completed K) p)
    (WittVector.teichmuller p (generalCyclotomicEpsilonPow K p a) - 1)

@[simp] theorem generalCyclotomicPadicLogArgument_natCast (m : ℕ) :
    generalCyclotomicPadicLogArgument K p (m : ℤ_[p]) =
      (1 + generalCyclotomicLogArgument K p) ^ m - 1 := by
  simp only [generalCyclotomicPadicLogArgument,
    generalCyclotomicEpsilonPow_natCast, map_pow]
  unfold generalCyclotomicLogArgument generalCyclotomicTeichmuller
  simp only [map_sub, map_one, map_pow]
  ring

theorem generalCyclotomicPadicLogArgument_mem (a : ℤ_[p]) :
    generalCyclotomicPadicLogArgument K p a ∈
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) := by
  change ValuedFontaine.thetaQ (Completed K) p
    (generalCyclotomicPadicLogArgument K p a) = 0
  unfold ValuedFontaine.thetaQ generalCyclotomicPadicLogArgument
  rw [IsLocalization.Away.lift_eq]
  change ((ValuedFontaine.theta (Completed K) p
    (WittVector.teichmuller p (generalCyclotomicEpsilonPow K p a) - 1) :
      ValuedFontaine.Integers (Completed K)) : Completed K) = 0
  rw [map_sub, ValuedFontaine.theta_teichmuller,
    sharp_generalCyclotomicEpsilonPow K p a, map_one, sub_self]
  rfl

/-- The first-order class of the Witt exponent is additive in the p-adic
exponent. -/
theorem generalCyclotomicPadicLogArgument_add_mod_square (a b : ℤ_[p]) :
    generalCyclotomicPadicLogArgument K p (a + b) -
      generalCyclotomicPadicLogArgument K p a -
        generalCyclotomicPadicLogArgument K p b ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  let y (c : ℤ_[p]) : ValuedFontaine.AInf (Completed K) p :=
    WittVector.teichmuller p (generalCyclotomicEpsilonPow K p c)
  let x (c : ℤ_[p]) : ValuedFontaine.AInfInvertP (Completed K) p :=
    algebraMap (ValuedFontaine.AInf (Completed K) p)
      (ValuedFontaine.AInfInvertP (Completed K) p) (y c - 1)
  have hy : y (a + b) = y a * y b := by
    simp only [y, generalCyclotomicEpsilonPow_add, map_mul]
  have hx : x (a + b) - x a - x b = x a * x b := by
    simp only [x, hy, map_sub, map_mul, map_one]
    ring
  change x (a + b) - x a - x b ∈ _
  rw [hx]
  rw [show (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 =
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) *
        RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) by
    simp [pow_two]]
  exact Ideal.mul_mem_mul
    (show x a ∈ RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) from
      generalCyclotomicPadicLogArgument_mem K p a)
    (show x b ∈ RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) from
      generalCyclotomicPadicLogArgument_mem K p b)

theorem generalCyclotomicPadicLogArgument_nat_first_order (m : ℕ) :
    generalCyclotomicPadicLogArgument K p (m : ℤ_[p]) -
      (m : ValuedFontaine.AInfInvertP (Completed K) p) *
        generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  have hone : generalCyclotomicPadicLogArgument K p (1 : ℤ_[p]) =
      generalCyclotomicLogArgument K p := by
    simpa using generalCyclotomicPadicLogArgument_natCast K p 1
  induction m with
  | zero =>
    simp [generalCyclotomicPadicLogArgument,
      generalCyclotomicEpsilonPow_zero]
  | succ m ih =>
    have hadd := generalCyclotomicPadicLogArgument_add_mod_square K p
      (m : ℤ_[p]) 1
    have hsum := (I ^ 2).add_mem hadd ih
    rw [hone] at hsum
    convert hsum using 1 <;> push_cast <;> ring

/-- The completed cyclotomic period action factors through the actual
cyclotomic character, using the exact action of its kernel. -/
theorem galois_generalCyclotomicPeriod_eq_of_character_eq
    (σ τ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ =
      generalCyclotomicCharacter K p τ) :
    deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      deRhamPlusGaloisHom K p τ (generalCyclotomicPeriod K p) := by
  have hker : generalCyclotomicCharacter K p (τ⁻¹ * σ) = 1 := by
    simp [map_mul, hχ]
  have hfix := galois_generalCyclotomicPeriod_of_character_one K p (τ⁻¹ * σ) hker
  have hcomp := congrArg (deRhamPlusGaloisHom K p τ) hfix
  have hmul : (deRhamPlusGaloisHom K p) τ *
      (deRhamPlusGaloisHom K p) τ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul] at hcomp
  change (((deRhamPlusGaloisHom K p) τ *
      (deRhamPlusGaloisHom K p) τ⁻¹) *
      (deRhamPlusGaloisHom K p) σ) (generalCyclotomicPeriod K p) = _ at hcomp
  simpa [hmul] using hcomp

/-- The unit multiplying the period, and hence its theta reduction, depend
only on the cyclotomic character. -/
theorem generalCyclotomicPeriod_unit_eq_of_character_eq
    (σ τ : Algebraic K ≃ₐ[K] Algebraic K)
    (hχ : generalCyclotomicCharacter K p σ =
      generalCyclotomicCharacter K p τ)
    (u v : ValuedFontaine.deRhamPlus (Completed K) p)
    (hu : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      u * generalCyclotomicPeriod K p)
    (hv : deRhamPlusGaloisHom K p τ (generalCyclotomicPeriod K p) =
      v * generalCyclotomicPeriod K p) : u = v := by
  have ht : generalCyclotomicPeriod K p ≠ 0 := by
    intro hz
    apply generalCyclotomicPeriod_not_square K p
    rw [hz]
    exact (ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2).zero_mem
  apply mul_right_cancel₀ ht
  exact hu.symm.trans ((galois_generalCyclotomicPeriod_eq_of_character_eq
    K p σ τ hχ).trans hv)

end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133PadicCharacterContinuity -/


/- BEGIN NT0133GradedAction: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private abbrev NT0133GradedAction_I := RingHom.ker (ValuedFontaine.deRhamReduction (Completed K) p)
private abbrev NT0133GradedAction_B := ValuedFontaine.deRhamPlus (Completed K) p
private abbrev NT0133GradedAction_Gr (n : ℕ) := (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) ⧸
  (NT0133GradedAction_I K p • ⊤ : Submodule (NT0133GradedAction_B K p) (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)))
private abbrev NT0133GradedAction_t : NT0133GradedAction_B K p :=
  ValuedFontaine.toDeRhamPlus (Completed K) p
    (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)

private theorem NT0133GradedAction_t_mem_I : NT0133GradedAction_t K p ∈ NT0133GradedAction_I K p := by
  rw [show NT0133GradedAction_I K p = Ideal.span {NT0133GradedAction_t K p} from
    ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p]
  exact Ideal.mem_span_singleton_self _

private theorem NT0133GradedAction_t_ne_zero : NT0133GradedAction_t K p ≠ 0 :=
  ValuedFontaine.completedThetaGenerator_ne_zero (Completed K) p

private theorem NT0133GradedAction_action_mem_I (σ : Algebraic K ≃ₐ[K] Algebraic K)
    {x : NT0133GradedAction_B K p} (hx : x ∈ NT0133GradedAction_I K p) :
    deRhamPlusGaloisHom K p σ x ∈ NT0133GradedAction_I K p := by
  rw [RingHom.mem_ker] at hx ⊢
  rw [deRhamReduction_galois, hx, map_zero]

theorem action_t_factor (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ∃ u : NT0133GradedAction_B K p, deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = u * NT0133GradedAction_t K p := by
  have ht : deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) ∈ NT0133GradedAction_I K p :=
    NT0133GradedAction_action_mem_I K p σ (NT0133GradedAction_t_mem_I K p)
  rw [show NT0133GradedAction_I K p = Ideal.span {NT0133GradedAction_t K p} from
    ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p,
    Ideal.mem_span_singleton] at ht
  obtain ⟨u, hu⟩ := ht
  exact ⟨u, hu.trans (mul_comm _ _)⟩

private theorem NT0133GradedAction_action_mem_pow (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ)
    {x : NT0133GradedAction_B K p} (hx : x ∈ NT0133GradedAction_I K p ^ n) :
    deRhamPlusGaloisHom K p σ x ∈ NT0133GradedAction_I K p ^ n := by
  have hmap : (NT0133GradedAction_I K p).map (deRhamPlusGaloisHom K p σ).toRingHom ≤ NT0133GradedAction_I K p :=
    Ideal.map_le_iff_le_comap.mpr (fun _ hx => NT0133GradedAction_action_mem_I K p σ hx)
  have hpow : (NT0133GradedAction_I K p ^ n).map (deRhamPlusGaloisHom K p σ).toRingHom ≤ NT0133GradedAction_I K p ^ n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left₀ bot_le hmap _
  exact hpow (Ideal.mem_map_of_mem _ hx)

private def NT0133GradedAction_actionOnPow (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) →ₛₗ[(deRhamPlusGaloisHom K p σ).toRingHom]
      (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) :=
  ((deRhamPlusGaloisHom K p σ).toRingHom.toSemilinearMap.domRestrict
    (NT0133GradedAction_I K p ^ n)).codRestrict (NT0133GradedAction_I K p ^ n)
      (fun x => NT0133GradedAction_action_mem_pow K p σ n x.property)

private theorem NT0133GradedAction_action_mem_next (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ)
    {x : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))}
    (hx : x ∈ (NT0133GradedAction_I K p • ⊤ : Submodule (NT0133GradedAction_B K p) (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)))) :
    NT0133GradedAction_actionOnPow K p σ n x ∈
      (NT0133GradedAction_I K p • ⊤ : Submodule (NT0133GradedAction_B K p) (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))) := by
  rw [Submodule.mem_smul_top_iff] at hx ⊢
  change (NT0133GradedAction_actionOnPow K p σ n x).val ∈ NT0133GradedAction_I K p • (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))
  have h : NT0133GradedAction_I K p • (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) = NT0133GradedAction_I K p ^ (n+1) := by
    rw [smul_eq_mul, pow_succ]
    exact mul_comm _ _
  rw [h] at hx ⊢
  exact NT0133GradedAction_action_mem_pow K p σ (n+1) hx

private def NT0133GradedAction_actionOnGr (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    NT0133GradedAction_Gr K p n →ₛₗ[(deRhamPlusGaloisHom K p σ).toRingHom] NT0133GradedAction_Gr K p n :=
  (NT0133GradedAction_I K p • ⊤ : Submodule (NT0133GradedAction_B K p) (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))).mapQ _
    (NT0133GradedAction_actionOnPow K p σ n) (fun x hx => NT0133GradedAction_action_mem_next K p σ n hx)

theorem actionOnGr_mk (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ)
    (x : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))) :
    NT0133GradedAction_actionOnGr K p σ n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (NT0133GradedAction_actionOnPow K p σ n x) := by
  exact Submodule.mapQ_apply _ _ _ _

private def NT0133GradedAction_classOf (n : ℕ) (a : NT0133GradedAction_B K p) : NT0133GradedAction_Gr K p n :=
  Submodule.Quotient.mk
    (⟨a * (NT0133GradedAction_t K p)^n, Ideal.mul_mem_left _ _
      (Ideal.pow_mem_pow (NT0133GradedAction_t_mem_I K p) n)⟩ : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)))

theorem classOf_eq_zero_iff (n : ℕ) (a : NT0133GradedAction_B K p) :
    NT0133GradedAction_classOf K p n a = 0 ↔
      ValuedFontaine.deRhamReduction (Completed K) p a = 0 := by
  letI : IsDomain (NT0133GradedAction_B K p) := ValuedFontaine.deRhamPlus_isDomain (Completed K) p
  unfold NT0133GradedAction_classOf
  rw [Submodule.Quotient.mk_eq_zero]
  change (⟨a * (NT0133GradedAction_t K p)^n, _⟩ : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))) ∈
    (NT0133GradedAction_I K p • ⊤ : Submodule (NT0133GradedAction_B K p) (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p))) ↔ _
  rw [Submodule.mem_smul_top_iff]
  change a * (NT0133GradedAction_t K p)^n ∈ NT0133GradedAction_I K p • (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) ↔ _
  have hpow : NT0133GradedAction_I K p • (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) =
      Ideal.span {(NT0133GradedAction_t K p)^(n+1)} := by
    rw [show NT0133GradedAction_I K p = Ideal.span {NT0133GradedAction_t K p} from
      ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p,
      smul_eq_mul, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, pow_succ,
      mul_comm (NT0133GradedAction_t K p) ((NT0133GradedAction_t K p)^n)]
  rw [hpow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    have h : a = NT0133GradedAction_t K p * b := by
      apply mul_right_cancel₀ (pow_ne_zero n (NT0133GradedAction_t_ne_zero K p))
      calc
        a * (NT0133GradedAction_t K p)^n = (NT0133GradedAction_t K p)^(n+1) * b := hb
        _ = (NT0133GradedAction_t K p * b) * (NT0133GradedAction_t K p)^n := by ring
    rw [h]
    rw [map_mul, RingHom.mem_ker.mp (NT0133GradedAction_t_mem_I K p), zero_mul]
  · intro ha
    have hai : a ∈ NT0133GradedAction_I K p := RingHom.mem_ker.mpr ha
    rw [show NT0133GradedAction_I K p = Ideal.span {NT0133GradedAction_t K p} from
      ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p,
      Ideal.mem_span_singleton] at hai
    obtain ⟨b, hb⟩ := hai
    refine ⟨b, ?_⟩
    rw [hb]
    ring

theorem action_t_factor_unit (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (u : NT0133GradedAction_B K p)
    (hu : deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = u * NT0133GradedAction_t K p) :
    IsUnit u := by
  letI : IsDomain (NT0133GradedAction_B K p) := ValuedFontaine.deRhamPlus_isDomain (Completed K) p
  obtain ⟨v, hv⟩ := action_t_factor K p σ⁻¹
  let e := deRhamPlusGaloisHom K p σ
  let e' := deRhamPlusGaloisHom K p σ⁻¹
  have he : e' (e (NT0133GradedAction_t K p)) = NT0133GradedAction_t K p := by
    have heq : e' = e.symm := by
      change deRhamPlusGaloisHom K p σ⁻¹ = (deRhamPlusGaloisHom K p σ)⁻¹
      exact map_inv (deRhamPlusGaloisHom K p) σ
    rw [heq]
    exact e.symm_apply_apply _
  have hunit : e' u * v = 1 := by
    apply mul_right_cancel₀ (NT0133GradedAction_t_ne_zero K p)
    calc
      (e' u * v) * NT0133GradedAction_t K p = e' u * (v * NT0133GradedAction_t K p) := by ring
      _ = e' (u * NT0133GradedAction_t K p) := by rw [← hv, map_mul]
      _ = NT0133GradedAction_t K p := by rw [← hu]; exact he
      _ = 1 * NT0133GradedAction_t K p := (one_mul _).symm
  have hunit' := congrArg e hunit
  have hu' : u * e v = 1 := by
    simpa only [map_mul, map_one, show e (e' u) = u by
      have heq : e' = e.symm := by
        change deRhamPlusGaloisHom K p σ⁻¹ = (deRhamPlusGaloisHom K p σ)⁻¹
        exact map_inv (deRhamPlusGaloisHom K p) σ
      rw [heq]
      exact e.apply_symm_apply _] using hunit'
  exact isUnit_iff_exists_inv.mpr ⟨e v, hu'⟩

theorem action_t_factor_reduction_ne_zero (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (u : NT0133GradedAction_B K p)
    (hu : deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = u * NT0133GradedAction_t K p) :
    ValuedFontaine.deRhamReduction (Completed K) p u ≠ 0 :=
  (ValuedFontaine.deRhamPlus_isUnit_iff_reduction_ne_zero (Completed K) p u).mp
    (action_t_factor_unit K p σ u hu)

private def NT0133GradedAction_actionFactor (σ : Algebraic K ≃ₐ[K] Algebraic K) : NT0133GradedAction_B K p :=
  Classical.choose (action_t_factor K p σ)

private theorem NT0133GradedAction_actionFactor_spec (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = NT0133GradedAction_actionFactor K p σ * NT0133GradedAction_t K p :=
  Classical.choose_spec (action_t_factor K p σ)

def thetaTwistUnit (σ : Algebraic K ≃ₐ[K] Algebraic K) : (Completed K)ˣ :=
  (isUnit_iff_ne_zero.mpr
    (action_t_factor_reduction_ne_zero K p σ (NT0133GradedAction_actionFactor K p σ)
      (NT0133GradedAction_actionFactor_spec K p σ))).unit

@[simp] theorem thetaTwistUnit_coe (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    (thetaTwistUnit K p σ : Completed K) =
      ValuedFontaine.deRhamReduction (Completed K) p (NT0133GradedAction_actionFactor K p σ) :=
  IsUnit.unit_spec _

theorem classOf_sub (n : ℕ) (a b : NT0133GradedAction_B K p) :
    NT0133GradedAction_classOf K p n (a - b) = NT0133GradedAction_classOf K p n a - NT0133GradedAction_classOf K p n b := by
  let x : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) :=
    ⟨(a - b) * (NT0133GradedAction_t K p)^n,
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (NT0133GradedAction_t_mem_I K p) n)⟩
  let y : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) :=
    ⟨a * (NT0133GradedAction_t K p)^n,
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (NT0133GradedAction_t_mem_I K p) n)⟩
  let z : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) :=
    ⟨b * (NT0133GradedAction_t K p)^n,
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (NT0133GradedAction_t_mem_I K p) n)⟩
  have hval : (a - b) * (NT0133GradedAction_t K p)^n =
      a * (NT0133GradedAction_t K p)^n - b * (NT0133GradedAction_t K p)^n := sub_mul _ _ _
  have hxyz : x = y - z := Subtype.ext hval
  let q : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)) →ₗ[NT0133GradedAction_B K p] NT0133GradedAction_Gr K p n :=
    Submodule.mkQ (NT0133GradedAction_I K p • ⊤)
  change q x = q y - q z
  calc
    q x = q (y - z) := congrArg q hxyz
    _ = q y - q z := map_sub q y z

theorem classOf_eq_iff (n : ℕ) (a b : NT0133GradedAction_B K p) :
    NT0133GradedAction_classOf K p n a = NT0133GradedAction_classOf K p n b ↔
      ValuedFontaine.deRhamReduction (Completed K) p a =
        ValuedFontaine.deRhamReduction (Completed K) p b := by
  rw [← sub_eq_zero, ← classOf_sub, classOf_eq_zero_iff, map_sub, sub_eq_zero]

theorem actionOnGr_classOf (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (n : ℕ) (a u : NT0133GradedAction_B K p)
    (hu : deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = u * NT0133GradedAction_t K p) :
    NT0133GradedAction_actionOnGr K p σ n (NT0133GradedAction_classOf K p n a) =
      NT0133GradedAction_classOf K p n (deRhamPlusGaloisHom K p σ a * u^n) := by
  change NT0133GradedAction_actionOnGr K p σ n (Submodule.Quotient.mk
    (⟨a * (NT0133GradedAction_t K p)^n, _⟩ : (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)))) =
    Submodule.Quotient.mk
      (⟨(deRhamPlusGaloisHom K p σ a * u^n) * (NT0133GradedAction_t K p)^n, _⟩ :
        (NT0133GradedAction_I K p ^ n : Ideal (NT0133GradedAction_B K p)))
  rw [actionOnGr_mk]
  congr 1
  apply Subtype.ext
  change deRhamPlusGaloisHom K p σ (a * (NT0133GradedAction_t K p)^n) =
    (deRhamPlusGaloisHom K p σ a * u^n) * (NT0133GradedAction_t K p)^n
  rw [map_mul, map_pow, hu, mul_pow, mul_assoc]

theorem fixed_class_coefficient (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (n : ℕ) (a u : NT0133GradedAction_B K p)
    (hu : deRhamPlusGaloisHom K p σ (NT0133GradedAction_t K p) = u * NT0133GradedAction_t K p)
    (hfix : NT0133GradedAction_actionOnGr K p σ n (NT0133GradedAction_classOf K p n a) = NT0133GradedAction_classOf K p n a) :
    completedGaloisAut K σ (ValuedFontaine.deRhamReduction (Completed K) p a) *
        (ValuedFontaine.deRhamReduction (Completed K) p u)^n =
      ValuedFontaine.deRhamReduction (Completed K) p a := by
  rw [actionOnGr_classOf K p σ n a u hu, classOf_eq_iff] at hfix
  rw [map_mul, map_pow, deRhamReduction_galois] at hfix
  exact hfix

theorem fixed_class_coefficient_twist (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (n : ℕ) (a : NT0133GradedAction_B K p)
    (hfix : NT0133GradedAction_actionOnGr K p σ n (NT0133GradedAction_classOf K p n a) = NT0133GradedAction_classOf K p n a) :
    completedGaloisAut K σ (ValuedFontaine.deRhamReduction (Completed K) p a) *
        ((thetaTwistUnit K p σ)^n : (Completed K)ˣ) =
      ValuedFontaine.deRhamReduction (Completed K) p a := by
  have h := fixed_class_coefficient K p σ n a (NT0133GradedAction_actionFactor K p σ)
    (NT0133GradedAction_actionFactor_spec K p σ) hfix
  simpa only [Units.val_pow_eq_pow_val, thetaTwistUnit_coe] using h

/-- Coordinates identify the graded piece with the completed closure as a
set. The action on these coordinates is conjugated from the actual quotient
action, so the uniformizer-dependent twist is retained exactly. -/
private def NT0133GradedAction_gradedEquiv (n : ℕ) : Completed K ≃ NT0133GradedAction_Gr K p n := by
  letI : IsDomain (NT0133GradedAction_B K p) := ValuedFontaine.deRhamPlus_isDomain (Completed K) p
  have hI : (NT0133GradedAction_I K p).IsPrincipal := by
    rw [show NT0133GradedAction_I K p = Ideal.span
      {ValuedFontaine.toDeRhamPlus (Completed K) p
        (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)} from
      ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p]
    infer_instance
  have hI0 : NT0133GradedAction_I K p ≠ ⊥ := by
    intro h
    have ht : ValuedFontaine.toDeRhamPlus (Completed K) p
        (ValuedFontaine.explicitThetaQKernelElement (Completed K) p) ∈ NT0133GradedAction_I K p := by
      rw [show NT0133GradedAction_I K p = Ideal.span
        {ValuedFontaine.toDeRhamPlus (Completed K) p
          (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)} from
        ValuedFontaine.deRhamReduction_ker_eq_span_explicit (Completed K) p]
      exact Ideal.mem_span_singleton_self _
    rw [h] at ht
    exact ValuedFontaine.completedThetaGenerator_ne_zero (Completed K) p
      (Ideal.mem_bot.mp ht)
  exact (ValuedFontaine.deRhamResidueEquiv (Completed K) p).symm.toEquiv.trans
    (Ideal.quotEquivPowQuotPowSuccEquiv hI hI0 n)

private def NT0133GradedAction_coordinateAction (σ : Algebraic K ≃ₐ[K] Algebraic K) (n : ℕ) :
    Completed K → Completed K :=
  (NT0133GradedAction_gradedEquiv K p n).symm ∘ NT0133GradedAction_actionOnGr K p σ n ∘ NT0133GradedAction_gradedEquiv K p n

theorem gradedEquiv_action (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (n : ℕ) (c : Completed K) :
    NT0133GradedAction_gradedEquiv K p n (NT0133GradedAction_coordinateAction K p σ n c) =
      NT0133GradedAction_actionOnGr K p σ n (NT0133GradedAction_gradedEquiv K p n c) := by
  simp [NT0133GradedAction_coordinateAction]



end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133GradedAction -/


/- BEGIN NT0133ConormalTopology: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private def NT0133ConormalTopology_integralPadicLogArgument (a : ℤ_[p]) :
    ValuedFontaine.AInf (Completed K) p :=
  WittVector.teichmuller p (generalCyclotomicEpsilonPow K p a) - 1

private theorem NT0133ConormalTopology_integralPadicLogArgument_mem_theta (a : ℤ_[p]) :
    NT0133ConormalTopology_integralPadicLogArgument K p a ∈
      RingHom.ker (ValuedFontaine.theta (Completed K) p) := by
  rw [RingHom.mem_ker]
  simp [NT0133ConormalTopology_integralPadicLogArgument, ValuedFontaine.theta_teichmuller,
    sharp_generalCyclotomicEpsilonPow K p a]

private theorem NT0133ConormalTopology_theta_ker_eq_span_xi :
    RingHom.ker (ValuedFontaine.theta (Completed K) p) =
      Ideal.span {generalCyclotomicXi K p} := by
  rw [ValuedFontaine.theta_ker_eq_span_explicit (Completed K) p]
  exact (Ideal.span_singleton_eq_span_singleton.mpr
    (generalCyclotomicXi_associated_explicit K p)).symm

private theorem NT0133ConormalTopology_exists_integral_conormalCoefficient (a : ℤ_[p]) :
    ∃ u : ValuedFontaine.AInf (Completed K) p,
      NT0133ConormalTopology_integralPadicLogArgument K p a = generalCyclotomicXi K p * u := by
  have h := NT0133ConormalTopology_integralPadicLogArgument_mem_theta K p a
  rw [NT0133ConormalTopology_theta_ker_eq_span_xi K p, Ideal.mem_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu⟩

private def NT0133ConormalTopology_integralConormalCoefficient (a : ℤ_[p]) :
    ValuedFontaine.AInf (Completed K) p :=
  Classical.choose (NT0133ConormalTopology_exists_integral_conormalCoefficient K p a)

private theorem NT0133ConormalTopology_integral_factor (a : ℤ_[p]) :
    NT0133ConormalTopology_integralPadicLogArgument K p a = generalCyclotomicXi K p *
      NT0133ConormalTopology_integralConormalCoefficient K p a :=
  Classical.choose_spec (NT0133ConormalTopology_exists_integral_conormalCoefficient K p a)

/-- The theta reduction of the coefficient after division by the integral
kernel generator.  It takes values in the valuation ring, hence is bounded. -/
def cyclotomicConormalCoefficient (a : ℤ_[p]) : Completed K :=
  (ValuedFontaine.theta (Completed K) p
    (NT0133ConormalTopology_integralConormalCoefficient K p a) : Completed K)

theorem cyclotomicConormalCoefficient_norm_le_one (a : ℤ_[p]) :
    ‖cyclotomicConormalCoefficient K p a‖ ≤ 1 := by
  exact (ValuedFontaine.theta (Completed K) p
    (NT0133ConormalTopology_integralConormalCoefficient K p a)).property

private theorem NT0133ConormalTopology_xi_ne_zero : generalCyclotomicXi K p ≠ 0 := by
  intro h
  have ha := generalCyclotomicXi_associated_explicit K p
  rw [h] at ha
  exact ValuedFontaine.explicitThetaKernelElement_ne_zero (Completed K) p
    ((associated_zero_iff_eq_zero _).mp ha.symm)

theorem cyclotomicConormalCoefficient_add (a b : ℤ_[p]) :
    cyclotomicConormalCoefficient K p (a + b) =
      cyclotomicConormalCoefficient K p a + cyclotomicConormalCoefficient K p b := by
  let y (c : ℤ_[p]) : ValuedFontaine.AInf (Completed K) p :=
    WittVector.teichmuller p (generalCyclotomicEpsilonPow K p c)
  let u (c : ℤ_[p]) : ValuedFontaine.AInf (Completed K) p :=
    NT0133ConormalTopology_integralConormalCoefficient K p c
  let ξ := generalCyclotomicXi K p
  have hy : y (a + b) - 1 = (y a - 1) + (y b - 1) + (y a - 1) * (y b - 1) := by
    simp only [y, generalCyclotomicEpsilonPow_add, map_mul]
    ring
  have hf (c : ℤ_[p]) : y c - 1 = ξ * u c := by
    exact NT0133ConormalTopology_integral_factor K p c
  rw [hf (a + b), hf a, hf b] at hy
  have hc : u (a + b) = u a + u b + ξ * (u a * u b) := by
    apply mul_left_cancel₀ (NT0133ConormalTopology_xi_ne_zero K p)
    dsimp [ξ]
    calc
      generalCyclotomicXi K p * u (a + b) =
          generalCyclotomicXi K p * u a + generalCyclotomicXi K p * u b +
            (generalCyclotomicXi K p * u a) *
              (generalCyclotomicXi K p * u b) := hy
      _ = generalCyclotomicXi K p *
          (u a + u b + generalCyclotomicXi K p * (u a * u b)) := by ring
  unfold cyclotomicConormalCoefficient
  change ((ValuedFontaine.theta (Completed K) p (u (a + b)) :
    ValuedFontaine.Integers (Completed K)) : Completed K) = _
  rw [hc, map_add, map_add, map_mul, theta_generalCyclotomicXi K p]
  simp only [zero_mul, add_zero]
  rfl

@[simp] theorem cyclotomicConormalCoefficient_zero :
    cyclotomicConormalCoefficient K p 0 = 0 := by
  have h := cyclotomicConormalCoefficient_add K p 0 0
  simpa using h

theorem cyclotomicConormalCoefficient_nat (m : ℕ) :
    cyclotomicConormalCoefficient K p (m : ℤ_[p]) =
      (m : Completed K) * cyclotomicConormalCoefficient K p 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, cyclotomicConormalCoefficient_add, ih]
    push_cast
    ring

/-- Quantitative continuity of the conormal coefficient: multiplication of the
p-adic exponent by `p^n` shrinks its image by at least `‖p‖^n`. -/
theorem cyclotomicConormalCoefficient_pow_mul_norm_le (n : ℕ) (a : ℤ_[p]) :
    ‖cyclotomicConormalCoefficient K p ((p : ℤ_[p]) ^ n * a)‖ ≤
      ‖(p : Completed K)‖ ^ n := by
  have hadd (r : ℕ) (b : ℤ_[p]) :
      cyclotomicConormalCoefficient K p ((r : ℤ_[p]) * b) =
        (r : Completed K) * cyclotomicConormalCoefficient K p b := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, add_mul, cyclotomicConormalCoefficient_add, ih]
      push_cast
      ring
  rw [← Nat.cast_pow, hadd, norm_mul, Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (cyclotomicConormalCoefficient_norm_le_one K p a)

private def NT0133ConormalTopology_integralPadicScalar : ℤ_[p] →+* ValuedFontaine.AInf (Completed K) p :=
  (WittVector.map
    (ZMod.castHom (dvd_refl p) (ValuedFontaine.Tilt (Completed K) p))).comp
      (WittVector.equiv p).symm.toRingHom

private def NT0133ConormalTopology_conormalPadicScalar : ℤ_[p] →+* Completed K :=
  (algebraMap (ValuedFontaine.Integers (Completed K)) (Completed K)).comp
    ((ValuedFontaine.theta (Completed K) p).comp (NT0133ConormalTopology_integralPadicScalar K p))

private theorem NT0133ConormalTopology_conormalPadicScalar_norm_le_one (a : ℤ_[p]) :
    ‖NT0133ConormalTopology_conormalPadicScalar K p a‖ ≤ 1 := by
  exact (ValuedFontaine.theta (Completed K) p (NT0133ConormalTopology_integralPadicScalar K p a)).property

/-- The integral conormal coefficient is linear for the canonical p-adic
constants.  The residue representative at level `n` controls the error by
`‖p‖^n`, which tends to zero. -/
theorem cyclotomicConormalCoefficient_padic (a : ℤ_[p]) :
    cyclotomicConormalCoefficient K p a =
      NT0133ConormalTopology_conormalPadicScalar K p a * cyclotomicConormalCoefficient K p 1 := by
  let f : ℤ_[p] → Completed K := cyclotomicConormalCoefficient K p
  let g : ℤ_[p] →+* Completed K := NT0133ConormalTopology_conormalPadicScalar K p
  have hfadd (x y : ℤ_[p]) : f (x + y) = f x + f y :=
    cyclotomicConormalCoefficient_add K p x y
  have hfnat (m : ℕ) : f (m : ℤ_[p]) = (m : Completed K) * f 1 :=
    cyclotomicConormalCoefficient_nat K p m
  have hmultiple (n : ℕ) (b : ℤ_[p]) :
      f ((p : ℤ_[p]) ^ n * b) =
        (p : Completed K) ^ n * f b := by
    have hadd (r : ℕ) (c : ℤ_[p]) :
        f ((r : ℤ_[p]) * c) = (r : Completed K) * f c := by
      induction r with
      | zero => simp [f]
      | succ r ih =>
        rw [Nat.cast_succ, add_mul, hfadd, ih]
        push_cast
        ring
    simpa only [← Nat.cast_pow, Nat.cast_pow] using hadd (p ^ n) b
  have hbound (b : ℤ_[p]) : ‖f b‖ ≤ 1 :=
    cyclotomicConormalCoefficient_norm_le_one K p b
  have hg_bound (b : ℤ_[p]) : ‖g b‖ ≤ 1 :=
    NT0133ConormalTopology_conormalPadicScalar_norm_le_one K p b
  have herror (n : ℕ) :
      ‖f a - g a * f 1‖ ≤ ‖(p : Completed K)‖ ^ n := by
    let m := (a.toZModPow n).val
    have hr : a - (m : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
      simp [m]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr
    have ha : a = (m : ℤ_[p]) + (p : ℤ_[p]) ^ n * b := by
      linear_combination hb
    have hdiff : f a - g a * f 1 =
        (p : Completed K) ^ n * (f b - g b * f 1) := by
      rw [ha, hfadd, map_add, hfnat, map_natCast, hmultiple,
        map_mul, map_pow, map_natCast]
      ring
    rw [hdiff, norm_mul, norm_pow]
    apply mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    calc
      ‖f b - g b * f 1‖ ≤ max (‖f b‖) (‖g b * f 1‖) :=
        by simpa only [sub_eq_add_neg, norm_neg] using
          (IsUltrametricDist.norm_add_le_max (f b) (-(g b * f 1)))
      _ ≤ 1 := max_le (hbound b) (by
        rw [norm_mul]
        exact mul_le_one₀ (hg_bound b) (norm_nonneg _) (hbound 1))
  have hp : ‖(p : Completed K)‖ < 1 := by
    have hnorm : ‖(p : Completed K)‖ = ‖(p : K)‖ := by
      rw [← map_natCast (algebraMap K (Completed K)) p, norm_algebraMap']
    rw [hnorm]
    exact Fact.out
  have heq : f a - g a * f 1 = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · exact le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
        simpa only [zero_add] using (herror n).trans (le_of_lt hn)
    · exact norm_nonneg _
  exact sub_eq_zero.mp heq

private theorem NT0133ConormalTopology_integralPadicScalar_localized (a : ℤ_[p]) :
    algebraMap (ValuedFontaine.AInf (Completed K) p)
      (ValuedFontaine.AInfInvertP (Completed K) p)
        (NT0133ConormalTopology_integralPadicScalar K p a) =
      ValuedFontaine.padicToAInfInvertP p (Completed K) (a : ℚ_[p]) := by
  rw [ValuedFontaine.padicToAInfInvertP_coe]
  rfl

/-- The Witt lift with arbitrary p-adic exponent has the expected first-order
class in the theta-kernel filtration. -/
theorem generalCyclotomicPadicLogArgument_first_order (a : ℤ_[p]) :
    generalCyclotomicPadicLogArgument K p a -
      ValuedFontaine.padicToAInfInvertP p (Completed K) (a : ℚ_[p]) *
        generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  let ξ := generalCyclotomicXi K p
  let u (c : ℤ_[p]) := NT0133ConormalTopology_integralConormalCoefficient K p c
  let s := NT0133ConormalTopology_integralPadicScalar K p a
  let v := u a - s * u 1
  have hv : v ∈ RingHom.ker (ValuedFontaine.theta (Completed K) p) := by
    rw [RingHom.mem_ker]
    change ValuedFontaine.theta (Completed K) p (u a - s * u 1) = 0
    rw [map_sub, map_mul, sub_eq_zero]
    have hlin := cyclotomicConormalCoefficient_padic K p a
    exact Subtype.ext hlin
  have hξ : ξ ∈ RingHom.ker (ValuedFontaine.theta (Completed K) p) :=
    theta_generalCyclotomicXi K p
  have hprod : ξ * v ∈ (RingHom.ker (ValuedFontaine.theta (Completed K) p)) ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hξ hv
  have hloc : (algebraMap (ValuedFontaine.AInf (Completed K) p)
      (ValuedFontaine.AInfInvertP (Completed K) p)) (ξ * v) ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
    have hmap (x : ValuedFontaine.AInf (Completed K) p)
        (hx : x ∈ RingHom.ker (ValuedFontaine.theta (Completed K) p)) :
        (algebraMap (ValuedFontaine.AInf (Completed K) p)
          (ValuedFontaine.AInfInvertP (Completed K) p)) x ∈
          RingHom.ker (ValuedFontaine.thetaQ (Completed K) p) := by
      rw [RingHom.mem_ker] at hx ⊢
      unfold ValuedFontaine.thetaQ
      rw [IsLocalization.Away.lift_eq]
      simpa [hx]
    rw [map_mul, pow_two]
    apply Ideal.mul_mem_mul
    · exact hmap ξ hξ
    · exact hmap v hv
  convert hloc using 1
  simp only [generalCyclotomicPadicLogArgument,
    generalCyclotomicLogArgument, NT0133ConormalTopology_integralPadicLogArgument, v]
  rw [← NT0133ConormalTopology_integralPadicScalar_localized K p a]
  rw [← map_mul]
  have hone : generalCyclotomicTeichmuller K p - 1 =
      NT0133ConormalTopology_integralPadicLogArgument K p 1 := by
    change WittVector.teichmuller p (generalCyclotomicEpsilon K p) - 1 =
      WittVector.teichmuller p (generalCyclotomicEpsilonPow K p 1) - 1
    have he : generalCyclotomicEpsilonPow K p (1 : ℤ_[p]) =
        generalCyclotomicEpsilon K p := by
      simpa using (generalCyclotomicEpsilonPow_natCast K p 1)
    rw [he]
  rw [hone, ← map_sub]
  change (algebraMap (ValuedFontaine.AInf (Completed K) p)
    (ValuedFontaine.AInfInvertP (Completed K) p))
      (NT0133ConormalTopology_integralPadicLogArgument K p a - s * NT0133ConormalTopology_integralPadicLogArgument K p 1) = _
  rw [NT0133ConormalTopology_integral_factor K p a,
    NT0133ConormalTopology_integral_factor K p 1]
  simp only [ξ, u, s]
  congr 1
  ring

theorem galois_generalCyclotomicLogArgument_first_order
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogArgument K p) -
        ValuedFontaine.padicToAInfInvertP p (Completed K)
          ((generalCyclotomicCharacter K p σ).val : ℚ_[p]) *
          generalCyclotomicLogArgument K p ∈
      (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ^ 2 := by
  have hact : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogArgument K p) =
      generalCyclotomicPadicLogArgument K p
        (generalCyclotomicCharacter K p σ).val := by
    unfold generalCyclotomicLogArgument generalCyclotomicPadicLogArgument
    unfold ValuedFontaine.valuedAutomorphismAInfInvertP
    rw [IsLocalization.ringEquivOfRingEquiv_eq, map_sub, map_one,
      galois_generalCyclotomicTeichmuller_eq_padic_pow K p σ]
  rw [hact]
  exact generalCyclotomicPadicLogArgument_first_order K p
    (generalCyclotomicCharacter K p σ).val

theorem galois_generalCyclotomicPeriod_first_order
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) -
      ValuedFontaine.toDeRhamPlus (Completed K) p
        (ValuedFontaine.padicToAInfInvertP p (Completed K)
          ((generalCyclotomicCharacter K p σ).val : ℚ_[p])) *
        generalCyclotomicPeriod K p ∈
      ValuedFontaine.deRhamProjectiveFiltration (Completed K) p 2 := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  let x := generalCyclotomicLogArgument K p
  let q := generalRationalToAInfInvertP K p ((-1 : ℚ) / 2)
  let c := ValuedFontaine.padicToAInfInvertP p (Completed K)
    ((generalCyclotomicCharacter K p σ).val : ℚ_[p])
  have hpartial : generalCyclotomicLogPartial K p 2 = x + q * x ^ 2 := by
    simp [x, q, generalCyclotomicLogPartial, Finset.sum_range_succ]
    norm_num
  have hx : x ∈ I := generalCyclotomicLogArgument_mem K p
  have hσx : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) x ∈ I :=
    ValuedFontaine.valuedAutomorphismAInfInvertP_preservesThetaKer
      (Completed K) p (completedGaloisValuedHom K σ) x hx
  have hquad : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (q * x ^ 2) ∈ I ^ 2 := by
    rw [map_mul, map_pow]
    exact (I ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hσx 2)
  have hlin := galois_generalCyclotomicLogArgument_first_order K p σ
  have hq : ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (generalCyclotomicLogPartial K p 2) -
        c * x ∈ I ^ 2 := by
    rw [hpartial, map_add]
    convert (I ^ 2).add_mem hlin hquad using 1 <;> ring
  change ValuedFontaine.deRhamProjection (Completed K) p 2 _ = 0
  rw [map_sub, map_mul, galois_generalCyclotomicPeriod_projection]
  rw [generalCyclotomicPeriod_projection_two]
  change Ideal.Quotient.mk (I ^ 2)
      ((ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ))
        (generalCyclotomicLogPartial K p 2)) -
    Ideal.Quotient.mk (I ^ 2) c *
    Ideal.Quotient.mk (I ^ 2) (generalCyclotomicLogArgument K p) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hq

private theorem NT0133ConormalTopology_thetaQ_padic_scalar (z : ℚ_[p]) :
    ValuedFontaine.thetaQ (Completed K) p
      (ValuedFontaine.padicToAInfInvertP p (Completed K) z) =
      algebraMap K (Completed K) (padicToBase K p z) := by
  let k := IsLocalRing.ResidueField (baseIntegers K)
  let h := cohenToCompletedIntegers K p
  calc
    ValuedFontaine.thetaQ (Completed K) p
        (ValuedFontaine.padicToAInfInvertP p (Completed K) z) =
      ValuedFontaine.thetaQ (Completed K) p
        (cohenToAInfInvertP K p
          (ValuedFontaine.padicToWittCoefficient p k z)) := by
          congr 1
          exact (RingHom.congr_fun
            (ValuedFontaine.wittConstantsQ_padic p k (Completed K) h) z).symm
    _ = cohenCoefficientToCompleted K p
          (ValuedFontaine.padicToWittCoefficient p k z) := by
          exact congrArg (fun f : CoefficientField K p →+* Completed K =>
            f (ValuedFontaine.padicToWittCoefficient p k z))
            (thetaQ_cohenToAInfInvertP K p)
    _ = algebraMap K (Completed K) (padicToBase K p z) := by
          rw [cohenCoefficientToCompleted_eq_base]
          rfl

/-- The period unit acts on the first graded piece by the actual
cyclotomic character, embedded through the base field. -/
theorem generalCyclotomicPeriod_unit_reduction_of_character
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (u : ValuedFontaine.deRhamPlus (Completed K) p)
    (hu : deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) =
      u * generalCyclotomicPeriod K p) :
    ValuedFontaine.deRhamReduction (Completed K) p u =
      algebraMap K (Completed K)
        (padicToBase K p ((generalCyclotomicCharacter K p σ).val : ℚ_[p])) := by
  let c := ValuedFontaine.toDeRhamPlus (Completed K) p
    (ValuedFontaine.padicToAInfInvertP p (Completed K)
      ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))
  have hsq := galois_generalCyclotomicPeriod_first_order K p σ
  have hθ := (generalCyclotomicPeriod_unit_reduction_iff_square
    K p σ u c hu).mpr hsq
  rw [ValuedFontaine.deRhamReduction_toDeRhamPlus,
    NT0133ConormalTopology_thetaQ_padic_scalar K p] at hθ
  exact hθ

/-- The explicit theta generator and the cyclotomic logarithm have twists
related by a single nonzero coefficient in the completed closure. -/
theorem exists_explicitTheta_twist_coboundary :
    ∃ c : Completed K, c ≠ 0 ∧
      ∀ (σ : Algebraic K ≃ₐ[K] Algebraic K)
        (u : ValuedFontaine.deRhamPlus (Completed K) p),
        deRhamPlusGaloisHom K p σ
          (ValuedFontaine.toDeRhamPlus (Completed K) p
            (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)) =
          u * (ValuedFontaine.toDeRhamPlus (Completed K) p
            (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)) →
        ValuedFontaine.deRhamReduction (Completed K) p u *
          completedGaloisAut K σ c =
          algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p])) * c := by
  let t := ValuedFontaine.toDeRhamPlus (Completed K) p
    (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)
  obtain ⟨v, hv, htv⟩ := generalCyclotomicPeriod_unit_multiple K p
  let c := ValuedFontaine.deRhamReduction (Completed K) p v
  have hc : c ≠ 0 :=
    (ValuedFontaine.deRhamPlus_isUnit_iff_reduction_ne_zero
      (Completed K) p v).mp hv
  refine ⟨c, hc, ?_⟩
  intro σ u hu
  obtain ⟨q, hqunit, hq⟩ := galois_generalCyclotomicPeriod_unit_factor K p σ
  have hqred := generalCyclotomicPeriod_unit_reduction_of_character K p σ q hq
  have ht0 : t ≠ 0 := ValuedFontaine.completedThetaGenerator_ne_zero
    (Completed K) p
  have hcoef : u * deRhamPlusGaloisHom K p σ v = q * v := by
    apply mul_right_cancel₀ ht0
    calc
      (u * deRhamPlusGaloisHom K p σ v) * t =
          deRhamPlusGaloisHom K p σ (generalCyclotomicPeriod K p) := by
            rw [htv, map_mul, hu]
            ring
      _ = q * generalCyclotomicPeriod K p := hq
      _ = (q * v) * t := by rw [htv]; ring
  have hred := congrArg (ValuedFontaine.deRhamReduction (Completed K) p) hcoef
  rw [map_mul, map_mul, deRhamReduction_galois, hqred] at hred
  exact hred

/-- Galois action on every integer graded layer, expressed in the explicit
theta coordinate used by `nt0133_periodLeadingMap`. -/
theorem nt0133_periodLeadingMap_galois_twist (n : ℤ)
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : generalGeneratorFiltrationK K p n) :
    nt0133_periodLeadingMap K p n
      ⟨deRhamGaloisHom K p σ x.val,
        generalGeneratorFiltrationK_galois K p σ n x.property⟩ =
      ((thetaTwistUnit K p σ : Completed K) ^ n) *
        completedGaloisAut K σ (nt0133_periodLeadingMap K p n x) := by
  let u := Classical.choose (action_t_factor K p σ)
  have hu : deRhamPlusGaloisHom K p σ
      (ValuedFontaine.toDeRhamPlus (Completed K) p
        (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)) =
      u * (ValuedFontaine.toDeRhamPlus (Completed K) p
        (ValuedFontaine.explicitThetaQKernelElement (Completed K) p)) :=
    Classical.choose_spec (action_t_factor K p σ)
  have hunit : IsUnit u := action_t_factor_unit K p σ u hu
  have hlead := nt0133_periodLeadingCoefficient_galois K p n σ u hunit hu x
  change nt0133_periodLeadingCoefficient K p n _ = _
  rw [hlead]
  congr 1
  calc
    ValuedFontaine.deRhamReduction (Completed K) p
        ((hunit.unit ^ n : (ValuedFontaine.deRhamPlus (Completed K) p)ˣ) :
          ValuedFontaine.deRhamPlus (Completed K) p) =
      ((Units.map (ValuedFontaine.deRhamReduction (Completed K) p).toMonoidHom
        hunit.unit ^ n : (Completed K)ˣ) : Completed K) := by
          rw [← map_zpow]
          rfl
    _ = ((ValuedFontaine.deRhamReduction (Completed K) p u) ^ n) := by
          rw [Units.val_zpow_eq_zpow_val]
          have hmap : ((Units.map
              (ValuedFontaine.deRhamReduction (Completed K) p).toMonoidHom
              hunit.unit : (Completed K)ˣ) : Completed K) =
              ValuedFontaine.deRhamReduction (Completed K) p u := by
            rw [Units.coe_map, hunit.unit_spec]
            rfl
          rw [hmap]
    _ = (thetaTwistUnit K p σ : Completed K) ^ n := by
          change (ValuedFontaine.deRhamReduction (Completed K) p u) ^ n = _
          rw [thetaTwistUnit_coe]
          rfl

/-- The explicit-theta twist has no nonzero fixed scalar in a nonzero
integer degree whenever the corresponding cyclotomic twist does not. -/
theorem explicitTheta_twisted_fixed_zero
    (hH0χ : ∀ n : ℤ, n ≠ 0 → ∀ b : Completed K,
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
        completedGaloisAut K σ b = b *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) → b = 0)
    (n : ℤ) (hn : n ≠ 0) (a : Completed K)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ a =
        a * (thetaTwistUnit K p σ : Completed K) ^ n) :
    a = 0 := by
  obtain ⟨c, hc, hcob⟩ := exists_explicitTheta_twist_coboundary K p
  have hχ (σ : Algebraic K ≃ₐ[K] Algebraic K) :
      (thetaTwistUnit K p σ : Completed K) *
        completedGaloisAut K σ c =
      algebraMap K (Completed K)
        (padicToBase K p
          ((generalCyclotomicCharacter K p σ).val : ℚ_[p])) * c := by
    let u := Classical.choose (action_t_factor K p σ)
    have hu := Classical.choose_spec (action_t_factor K p σ)
    have h := hcob σ u hu
    simpa only [thetaTwistUnit_coe] using h
  have hb : a * c ^ n = 0 := hH0χ n hn (a * c ^ n) (by
    intro σ
    rw [map_mul, map_zpow₀, ha σ]
    have hpow := congrArg (fun z : Completed K => z ^ n) (hχ σ)
    dsimp only at hpow
    rw [mul_zpow, mul_zpow] at hpow
    calc
      (a * (thetaTwistUnit K p σ : Completed K) ^ n) *
          (completedGaloisAut K σ c) ^ n =
        a * ((thetaTwistUnit K p σ : Completed K) ^ n *
          (completedGaloisAut K σ c) ^ n) := by ring
      _ = a * ((algebraMap K (Completed K)
          (padicToBase K p
            ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n * c ^ n) := by
            rw [hpow]
      _ = (a * c ^ n) *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n := by ring)
  exact (mul_eq_zero.mp hb).resolve_right (zpow_ne_zero n hc)

theorem explicitTheta_weight_pairwise_H0
    (hH0χ : ∀ n : ℤ, n ≠ 0 → ∀ b : Completed K,
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
        completedGaloisAut K σ b = b *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) → b = 0)
    (i j : ℤ) (hij : i ≠ j) (a : Completed K)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ a *
          (thetaTwistUnit K p σ : Completed K) ^ j =
        a * (thetaTwistUnit K p σ : Completed K) ^ i) :
    a = 0 := by
  apply explicitTheta_twisted_fixed_zero K p hH0χ (i - j)
    (sub_ne_zero.mpr hij) a
  intro σ
  have h := ha σ
  have hw : (thetaTwistUnit K p σ : Completed K) ≠ 0 := Units.ne_zero _
  have hj : ((thetaTwistUnit K p σ : Completed K) ^ j) ≠ 0 :=
    zpow_ne_zero j hw
  apply mul_right_cancel₀ hj
  calc
    completedGaloisAut K σ a *
        (thetaTwistUnit K p σ : Completed K) ^ j =
      a * (thetaTwistUnit K p σ : Completed K) ^ i := h
    _ = (a * (thetaTwistUnit K p σ : Completed K) ^ (i - j)) *
        (thetaTwistUnit K p σ : Completed K) ^ j := by
          rw [mul_assoc, ← zpow_add₀ hw, sub_add_cancel]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ConormalTopology -/


/- BEGIN NT0133ComparisonConcrete: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

local instance comparisonConcreteAlgebra : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance comparisonConcreteTower : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem nt0133_inverse_of_explicitTheta_weight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (hH0χ : ∀ n : ℤ, n ≠ 0 → ∀ b : Completed K,
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
        completedGaloisAut K σ b = b *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) → b = 0)
    (hweight : ∀ σ i,
      PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
        (nt0133_basisLeading K p V ρ β deg hAdapt γ i) =
        ((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) •
          nt0133_basisLeading K p V ρ β deg hAdapt γ i)
    (hperiod : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      b ≠ 0 → ∃ m : ℤ,
        b ∈ generalGeneratorFiltrationK K p m ∧
        b ∉ generalGeneratorFiltrationK K p (m + 1))
    (hforward : ComparisonPreservesFiltration K p V ρ)
    (hbij : Function.Bijective (deRhamComparison K p V ρ)) :
    ComparisonInversePreservesFiltration K p V ρ := by
  let w : ι → (Algebraic K ≃ₐ[K] Algebraic K) → Completed K :=
    fun i σ => (thetaTwistUnit K p σ : Completed K) ^ (-deg i)
  apply nt0133_inverse_of_weighted_basisLeading K p V ρ β deg hAdapt γ w
  · intro i σ
    exact zpow_ne_zero _ (Units.ne_zero _)
  · intro i j hij σ
    simp only [w, hij]
  · intro i j hij c hc
    exact explicitTheta_weight_pairwise_H0 K p hH0χ (-deg i) (-deg j)
      (by omega) c hc
  · intro c hc
    exact (completed_fixed_iff_base_via_ax_fact K p c).mp hc
  · exact hweight
  · exact hperiod
  · exact hforward
  · exact hbij

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133ComparisonConcrete -/


/- BEGIN NT0133AmbientTmul: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V]

local instance ambientTmulAlgebra : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance ambientTmulTower : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem nt0133_ambient_lead_tmul
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (n : ℤ) (b : generalGeneratorFiltrationK K p n) (v : V)
    (x : deRhamAmbientFiltration K p V n)
    (hx : x.val = b.val ⊗ₜ[ℚ_[p]] v) :
    nt0133_ambientLeading K p γ n x =
      nt0133_periodLeadingMap K p n b ⊗ₜ[ℚ_[p]] v := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Completed K) γ
  apply e.injective
  apply Finsupp.ext
  intro i
  have hc : nt0133_ambientCoord K p γ n
      x i = (γ.repr v i) • b := by
    apply Subtype.ext
    change ((TensorProduct.equivFinsuppOfBasisRight
      (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) γ)
        x.val) i = _
    rw [hx]
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    rfl
  simp only [nt0133_ambientLeading, map_sum, Finsupp.sum_apply, e]
  simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    γ.repr_self, Finsupp.single_apply, hc, map_smul]

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133AmbientTmul -/


/- BEGIN NT0133BasisLeadingWeight: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

local instance : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem NT0133BasisLeadingWeight_diagonal_sum_tmul {ι : Type*} [Fintype ι]
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (a : ι → Completed K) (v : ι → V) :
    PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
      (∑ i, a i ⊗ₜ[ℚ_[p]] v i) =
      ∑ i, completedGaloisAut K σ (a i) ⊗ₜ[ℚ_[p]] ρ σ (v i) := by
  simp [PeriodComparison.diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

private theorem NT0133BasisLeadingWeight_diagonal_smul_K
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (c : K)
    (x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p ⊗[ℚ_[p]] V) :
    PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ (c • x) =
      c • PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul a v =>
      simp only [TensorProduct.smul_tmul', PeriodComparison.diagonal,
        TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
        AlgEquiv.restrictScalars_apply, LinearEquiv.coe_coe, map_smul]

private theorem NT0133BasisLeadingWeight_diagonal_mem_ambientFiltration
    (n : ℤ) (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p ⊗[ℚ_[p]] V)
    (hx : x ∈ deRhamAmbientFiltration K p V n) :
    PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x ∈
      deRhamAmbientFiltration K p V n := by
  change x ∈ Submodule.span K
    {y : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p ⊗[ℚ_[p]] V |
      ∃ a ∈ generalGeneratorFiltrationK K p n,
        ∃ v : V, y = a ⊗ₜ[ℚ_[p]] v} at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, v, rfl⟩ := hz
      change deRhamGaloisHom K p σ a ⊗ₜ[ℚ_[p]] ρ σ v ∈ _
      exact Submodule.subset_span
        ⟨deRhamGaloisHom K p σ a,
          generalGeneratorFiltrationK_galois K p σ n ha, ρ σ v, rfl⟩
  | zero => exact (deRhamAmbientFiltration K p V n).zero_mem
  | add x y _ _ hx hy =>
      rw [map_add]
      exact (deRhamAmbientFiltration K p V n).add_mem hx hy
  | smul c x _ hx =>
      rw [NT0133BasisLeadingWeight_diagonal_smul_K K p V ρ σ c x]
      exact (deRhamAmbientFiltration K p V n).smul_mem c hx

private theorem NT0133BasisLeadingWeight_ambient_lead_zero
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (n : ℤ) :
    nt0133_ambientLeading K p γ n (0 : deRhamAmbientFiltration K p V n) = 0 := by
  unfold nt0133_ambientLeading
  apply Finset.sum_eq_zero
  intro i hi
  have hc : nt0133_ambientCoord K p γ n
      (0 : deRhamAmbientFiltration K p V n) i = 0 := by
    apply Subtype.ext
    change ((TensorProduct.equivFinsuppOfBasisRight
      (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) γ) 0) i = 0
    simp
  rw [hc, map_zero, TensorProduct.zero_tmul]

theorem nt0133_ambientLeading_galois_twist
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (n : ℤ) (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : deRhamAmbientFiltration K p V n) :
    nt0133_ambientLeading K p γ n
        ⟨PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x.val,
          NT0133BasisLeadingWeight_diagonal_mem_ambientFiltration K p V ρ n σ x.val x.property⟩ =
      ((thetaTwistUnit K p σ : Completed K) ^ n) •
        PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
          (nt0133_ambientLeading K p γ n x) := by
  let b (i : Fin (Module.finrank ℚ_[p] V)) := nt0133_ambientCoord K p γ n x i
  let f (i : Fin (Module.finrank ℚ_[p] V)) :
      deRhamAmbientFiltration K p V n :=
    ⟨deRhamGaloisHom K p σ (b i).val ⊗ₜ[ℚ_[p]] ρ σ (γ i),
      Submodule.subset_span
        ⟨deRhamGaloisHom K p σ (b i).val,
          generalGeneratorFiltrationK_galois K p σ n (b i).property,
          ρ σ (γ i), rfl⟩⟩
  have hxsum : x.val = ∑ i, (b i).val ⊗ₜ[ℚ_[p]] γ i := by
    let e := TensorProduct.equivFinsuppOfBasisRight
      (M := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) γ
    conv_lhs => rw [← e.symm_apply_apply x.val,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    rw [Finsupp.sum_fintype]
    · rfl
    · intro i
      exact TensorProduct.zero_tmul _ _
  have hdiag :
      (⟨PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x.val,
          NT0133BasisLeadingWeight_diagonal_mem_ambientFiltration K p V ρ n σ x.val x.property⟩ :
        deRhamAmbientFiltration K p V n) = ∑ i, f i := by
    apply Subtype.ext
    change PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x.val =
      (deRhamAmbientFiltration K p V n).subtype (∑ i, f i)
    conv_lhs => rw [hxsum]
    rw [map_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  rw [hdiag, ambient_lead_sum K p V γ n Finset.univ]
  unfold nt0133_ambientLeading
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have htmul := nt0133_ambient_lead_tmul K p V γ n
    ⟨deRhamGaloisHom K p σ (b i).val,
      generalGeneratorFiltrationK_galois K p σ n (b i).property⟩
    (ρ σ (γ i)) (f i) rfl
  change nt0133_ambientLeading K p γ n (f i) = _
  rw [htmul]
  rw [nt0133_periodLeadingMap_galois_twist K p n σ (b i)]
  change (((thetaTwistUnit K p σ : Completed K) ^ n) *
      completedGaloisAut K σ (nt0133_periodLeadingMap K p n (b i))) ⊗ₜ[ℚ_[p]]
        ρ σ (γ i) = _
  simp only [PeriodComparison.diagonal, TensorProduct.map_tmul,
    AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
    LinearEquiv.coe_coe]
  rfl

theorem nt0133_basisLeading_explicitTheta_weight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Module.Basis ι K (deRhamInvariants K p V ρ))
    (deg : ι → ℤ)
    (hAdapt : ∀ n d,
      d ∈ PeriodComparison.invariantFiltration
        (generalDeRhamGaloisAlgHom K p) ρ
        (generalGeneratorFiltrationK K p) n ↔
        ∀ i, deg i < n → β.repr d i = 0)
    (γ : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (i : ι) :
    PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
        (nt0133_basisLeading K p V ρ β deg hAdapt γ i) =
      ((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) •
        nt0133_basisLeading K p V ρ β deg hAdapt γ i := by
  have hmem : (β i).val ∈ deRhamAmbientFiltration K p V (deg i) := by
    apply (hAdapt (deg i) (β i)).mpr
    intro j hj
    rw [β.repr_self, Finsupp.single_apply]
    simp only [ite_eq_right_iff]
    intro hji
    subst j
    omega
  let x : deRhamAmbientFiltration K p V (deg i) := ⟨(β i).val, hmem⟩
  have hfixed : PeriodComparison.diagonal
      (generalDeRhamGaloisAlgHom K p) ρ σ x.val = x.val :=
    (β i).property σ
  have htwist := nt0133_ambientLeading_galois_twist
    K p V ρ γ (deg i) σ x
  have hleft : nt0133_ambientLeading K p γ (deg i)
      ⟨PeriodComparison.diagonal (generalDeRhamGaloisAlgHom K p) ρ σ x.val,
        NT0133BasisLeadingWeight_diagonal_mem_ambientFiltration K p V ρ (deg i) σ x.val x.property⟩ =
      nt0133_ambientLeading K p γ (deg i) x := by
    apply congrArg (nt0133_ambientLeading K p γ (deg i))
    apply Subtype.ext
    exact hfixed
  rw [hleft] at htwist
  have hw : (thetaTwistUnit K p σ : Completed K) ≠ 0 := Units.ne_zero _
  have hone :
      (thetaTwistUnit K p σ : Completed K) ^ (-deg i) *
          (thetaTwistUnit K p σ : Completed K) ^ (deg i) = 1 := by
    rw [← zpow_add₀ hw, neg_add_cancel, zpow_zero]
  have hsolve : PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
        (nt0133_ambientLeading K p γ (deg i) x) =
      ((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) •
        nt0133_ambientLeading K p γ (deg i) x := by
    calc
      _ = 1 • PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
          (nt0133_ambientLeading K p γ (deg i) x) := by simp
      _ = (((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) *
            (thetaTwistUnit K p σ : Completed K) ^ (deg i)) •
          PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
            (nt0133_ambientLeading K p γ (deg i) x) := by
              rw [hone]
              simp
      _ = ((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) •
          (((thetaTwistUnit K p σ : Completed K) ^ (deg i)) •
            PeriodComparison.diagonal (completedGaloisAlgHom K) ρ σ
              (nt0133_ambientLeading K p γ (deg i) x)) := by rw [smul_smul]
      _ = ((thetaTwistUnit K p σ : Completed K) ^ (-deg i)) •
          nt0133_ambientLeading K p γ (deg i) x := by rw [← htwist]
  exact hsolve


end
end LeanNTBench.PAdicHodge.GeneralBase

/- END NT0133BasisLeadingWeight -/


/- BEGIN NT0133PeriodFixedScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge

/-- The filtered-field step in the proof that the period field has no
Galois-fixed elements beyond the base field. The analytic content is
isolated in the degreewise graded vanishing and degree-zero lift. -/
theorem fixed_field_of_graded_vanishing
    {K B G : Type*} [Field K] [Field B]
    (j : K →+* B) (σ : G → B ≃+* B) (F : ℤ → Set B)
    (hbase : ∀ g c, σ g (j c) = j c)
    (hfil : ∀ i j : ℤ, i ≤ j → F j ⊆ F i)
    (hleading : ∀ b : B, b ≠ 0 → ∃ n : ℤ, b ∈ F n ∧ b ∉ F (n + 1))
    (hgraded : ∀ (n : ℤ), n ≠ 0 → ∀ b : B,
      (∀ g, σ g b = b) → b ∈ F n → b ∈ F (n + 1))
    (hres : ∀ b : B, (∀ g, σ g b = b) → b ∈ F 0 →
      ∃ c : K, b - j c ∈ F 1)
    (b : B) (hb : ∀ g, σ g b = b) :
    ∃ c : K, j c = b := by
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  obtain ⟨n, hn, hnnext⟩ := hleading b hb0
  have hnzero : n = 0 := by
    by_contra hh
    exact hnnext (hgraded n hh b hb hn)
  subst n
  obtain ⟨c, hc⟩ := hres b hb hn
  let e := b - j c
  have hefix : ∀ g, σ g e = e := by
    intro g
    simp only [e, map_sub, hb g, hbase]
  by_cases he0 : e = 0
  · exact ⟨c, sub_eq_zero.mp he0 |>.symm⟩
  obtain ⟨m, hm, hmnext⟩ := hleading e he0
  have hmpos : 0 < m := by
    by_contra hh
    have hle : m + 1 ≤ 1 := by omega
    exact hmnext (hfil (m + 1) 1 hle hc)
  exact False.elim (hmnext (hgraded m (ne_of_gt hmpos) e hefix hm))

end LeanNTBench.PAdicHodge


/- END NT0133PeriodFixedScratch -/


/- BEGIN solutions.ProofSupport.NT0133DimensionComparison: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Linear algebra reduction of the dimension criterion to bijectivity of
the canonical comparison. Period fieldhood and comparison injectivity must
be proved independently for the actual period objects. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct

variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [Field B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))

/-- For a field of periods, injectivity plus the source's dimension
condition makes the canonical comparison bijective. -/
theorem comparison_bijective_of_injective_and_dimension
    [FiniteDimensional K (invariants actB ρ)]
    (hdim : Module.finrank K (invariants actB ρ) = Module.finrank F V)
    (hinj : Function.Injective (comparison actB ρ)) :
    Function.Bijective (comparison actB ρ) := by
  have hfinrank : Module.finrank B (B ⊗[K] invariants actB ρ) =
      Module.finrank B (B ⊗[F] V) := by
    haveI : Module.Free K (invariants actB ρ) :=
      Module.Free.of_divisionRing K (invariants actB ρ)
    rw [Module.finrank_baseChange, Module.finrank_baseChange]
    exact hdim
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

end
end LeanNTBench.PAdicHodge.PeriodComparison

/- END solutions.ProofSupport.NT0133DimensionComparison -/


/- BEGIN solutions.ProofSupport.NT0133InvariantIndependence: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Algebraic descent for the injectivity of period comparison. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable {K B M G ι : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
  [Group G] [DecidableEq ι]

private theorem NT0133InvariantIndependence_independent_fixed_vectors [Fintype ι]
    (actB : G →* (B ≃ₐ[K] B)) (actM : G → M →+ M)
    (hsemi : ∀ g b x, actM g (b • x) = actB g b • actM g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (v : ι → M) (hfixedV : ∀ g i, actM g (v i) = v i)
    (hind : LinearIndependent K v) : LinearIndependent B v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → B),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 by
    exact hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → B := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        (∑ k ∈ s, d k • v k) = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hdiff (g : G) : ∀ k ∈ s.erase i,
        actB g (d k) - d k = 0 := by
      have htrans : (∑ k ∈ s, actB g (d k) • v k) = 0 := by
        have h := congrArg (actM g) hdrel
        rw [map_zero, map_sum] at h
        simpa only [hsemi, hfixedV] using h
      have hsub : (∑ k ∈ s, (actB g (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [htrans, hdrel, sub_self]
      have hzeroi : (actB g (d i) - d i) • v i = 0 := by
        rw [hdi, map_one, sub_self, zero_smul]
      have herase :
          (∑ k ∈ s.erase i, (actB g (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actB g (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      exact ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actB g (d k) - d k) herase
    have hfixed : ∀ k ∈ s, ∀ g : G, actB g (d k) = d k := by
      intro k hk g
      by_cases hki : k = i
      · subst k
        simp [hdi]
      · exact sub_eq_zero.mp (hdiff g k (Finset.mem_erase.mpr ⟨hki, hk⟩))
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedB (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K B (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        (∑ k ∈ s, q' k • v k) =
            ∑ k ∈ s, (algebraMap K B (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul B (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hind) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exfalso
    exact (one_ne_zero (α := B)) (hdi ▸ hdizero)

end
end LeanNTBench.PAdicHodge.PeriodComparison

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [Field B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))

private theorem NT0133InvariantIndependence_basis_subtype_independent {M : Type*} [AddCommGroup M] [Module K M]
    (D : Submodule K M) {ι : Type*} (β : Module.Basis ι K D) :
    LinearIndependent K (fun i => (β i : M)) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hc i hi
  have hcD : (∑ j ∈ s, c j • β j : D) = 0 := by
    apply D.injective_subtype
    simpa only [map_sum, map_smul, map_zero] using hc
  exact (linearIndependent_iff'.mp β.linearIndependent) s c hcD i hi

private theorem NT0133InvariantIndependence_diagonal_smul_period (g : G) (b : B) (x : B ⊗[F] V) :
    diagonal actB ρ g (b • x) = actB g b • diagonal actB ρ g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [TensorProduct.smul_tmul', diagonal, TensorProduct.map_tmul,
      AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
      LinearEquiv.coe_coe, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem comparison_injective_of_fixed_field
    [FiniteDimensional K (invariants actB ρ)]
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b) :
    Function.Injective (comparison actB ρ) := by
  classical
  let D := invariants actB ρ
  haveI : Module.Free K D := Module.Free.of_divisionRing K D
  let β := Module.finBasis K D
  let βB := β.baseChange B
  have hK : LinearIndependent K (fun i => ((β i : D) : B ⊗[F] V)) := by
    exact NT0133InvariantIndependence_basis_subtype_independent D β
  have hB : LinearIndependent B (fun i => ((β i : D) : B ⊗[F] V)) := by
    apply NT0133InvariantIndependence_independent_fixed_vectors actB
      (fun g => (diagonal actB ρ g).toAddMonoidHom)
      (fun g b x => NT0133InvariantIndependence_diagonal_smul_period actB ρ g b x) hfixedB
      (fun i => ((β i : D) : B ⊗[F] V))
    · intro g i
      exact (β i).property g
    · exact hK
  have himage : LinearIndependent B
      (fun i => comparison actB ρ (βB i)) := by
    convert hB using 1
    ext i
    simp [βB, comparison, LinearMap.liftBaseChange_tmul]
  intro x y hxy
  have hz : comparison actB ρ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsum : ∑ i, βB.repr (x - y) i • comparison actB ρ (βB i) = 0 := by
    calc
      _ = comparison actB ρ (∑ i, βB.repr (x - y) i • βB i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = comparison actB ρ (x - y) := by rw [βB.sum_repr]
      _ = 0 := hz
  have hcoeff := (Fintype.linearIndependent_iff.mp himage)
    (fun i => βB.repr (x - y) i) hsum
  have hrepr : βB.repr (x - y) = 0 := by
    ext i
    exact hcoeff i
  have hzero : x - y = 0 := βB.repr.injective (by simpa using hrepr)
  exact sub_eq_zero.mp hzero

theorem comparison_bijective_of_fixed_field_and_dimension
    [FiniteDimensional F V] [FiniteDimensional K (invariants actB ρ)]
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) → ∃ k : K, algebraMap K B k = b)
    (hdim : Module.finrank K (invariants actB ρ) = Module.finrank F V) :
    Function.Bijective (comparison actB ρ) :=
  comparison_bijective_of_injective_and_dimension actB ρ hdim
    (comparison_injective_of_fixed_field actB ρ hfixedB)

end
end LeanNTBench.PAdicHodge.PeriodComparison

/- END solutions.ProofSupport.NT0133InvariantIndependence -/


/- BEGIN NT0133PeriodValuationScratch: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open ValuedFontaine
open scoped NNReal
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- A nonzero element of the actual de Rham period field is a theta power
times a plus-ring unit. -/
theorem nt0133_period_power_unit_decomposition
    (x : deRhamGeneratorLocalization (Completed K) p) (hx : x ≠ 0) :
    ∃ n : ℤ, ∃ u : deRhamPlus (Completed K) p,
      IsUnit u ∧
      x = (((generalThetaGeneratorUnit K p
        ⟨explicitThetaQKernelElement (Completed K) p,
          explicitThetaQKernelElement_mem_generators (Completed K) p⟩)^n :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p u := by
  let R := deRhamPlus (Completed K) p
  let B := deRhamGeneratorLocalization (Completed K) p
  letI : IsDomain R := deRhamPlus_isDomain (Completed K) p
  letI : Field B := (deRhamGeneratorLocalization_isField (Completed K) p).toField
  letI : IsFractionRing R B := deRhamGeneratorLocalization_isFractionRing (Completed K) p
  let t : R := toDeRhamPlus (Completed K) p
    (explicitThetaQKernelElement (Completed K) p)
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro hzero
    apply hx
    simpa [hzero] using hab.symm
  obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition (Completed K) p ha0
  obtain ⟨m, v, hv, hbv⟩ := deRhamPlus_unit_pow_decomposition (Completed K) p hb0
  let w : R := u * (hv.unit⁻¹ : Rˣ)
  have hw : IsUnit w := hu.mul (Units.isUnit _)
  refine ⟨(n : ℤ) - (m : ℤ), w, hw, ?_⟩
  let e : {a : AInfInvertP (Completed K) p //
    a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  have he : (generalThetaGeneratorUnit K p e : B) =
      toGeneralGeneratorDeRham K p t :=
    (IsLocalization.map_units B
      (⟨t, Submonoid.subset_closure ⟨e.val, e.property, rfl⟩⟩ :
        nativeInvertedSubmonoid (Completed K) p)).unit_spec
  change x = ((generalThetaGeneratorUnit K p e ^ ((n : ℤ) - (m : ℤ)) : Bˣ) : B) *
    toGeneralGeneratorDeRham K p w
  rw [Units.val_zpow_eq_zpow_val]
  rw [← hab, hau, hbv, map_mul, map_pow, map_mul, map_pow]
  dsimp only [t, toGeneralGeneratorDeRham] at he
  rw [← he, ← zpow_natCast, ← zpow_natCast]
  simp only [zpow_sub, div_eq_mul_inv, w, map_mul]
  have hvInv : (algebraMap R B) (↑(hv.unit⁻¹ : Rˣ)) =
      ((algebraMap R B) v)⁻¹ := by
    calc
      (algebraMap R B) (↑(hv.unit⁻¹ : Rˣ)) =
          ((Units.map (algebraMap R B).toMonoidHom hv.unit⁻¹ : Bˣ) : B) := rfl
      _ = ((Units.map (algebraMap R B).toMonoidHom hv.unit : Bˣ) : B)⁻¹ := by
        rw [map_inv, Units.val_inv_eq_inv_val]
      _ = ((algebraMap R B) v)⁻¹ := by
        congr 1
  dsimp only [toGeneralGeneratorDeRham] at *
  rw [hvInv]
  simp only [mul_inv_rev]
  rw [← zpow_neg]
  have he0 : (generalThetaGeneratorUnit K p e : B) ≠ 0 := Units.ne_zero _
  rw [sub_eq_add_neg, zpow_add₀ he0]
  ring

private theorem NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff
    (i : ℤ) (e : {a : AInfInvertP (Completed K) p //
      a ∈ thetaKernelGenerators (Completed K) p})
    (x : deRhamGeneratorLocalization (Completed K) p) :
    x ∈ generalGeneratorFiltrationK K p i ↔
      ∃ b : deRhamPlus (Completed K) p,
        x = (((generalThetaGeneratorUnit K p e)^i :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) *
            toGeneralGeneratorDeRham K p b := by
  rw [generalGeneratorFiltrationK_eq_selected K p i e]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        refine ⟨a + b, ?_⟩
        rw [ha, hb, map_add]
        ring
    | smul c x _ hx =>
        obtain ⟨b, hb⟩ := hx
        refine ⟨generalDeRhamLift K p c * b, ?_⟩
        rw [hb, map_mul]
        change c • (_ * toGeneralGeneratorDeRham K p b) = _
        rw [Algebra.smul_def]
        change baseToGeneratorDeRham K p c * _ = _
        change toGeneralGeneratorDeRham K p (generalDeRhamLift K p c) * _ = _
        ring
  · rintro ⟨b, rfl⟩
    exact Submodule.subset_span ⟨b, rfl⟩

private theorem NT0133PeriodValuationScratch_nt0133_unit_not_theta_multiple
    (u : deRhamPlus (Completed K) p) (hu : IsUnit u) :
    ¬ ∃ b : deRhamPlus (Completed K) p,
      u = toDeRhamPlus (Completed K) p
        (explicitThetaQKernelElement (Completed K) p) * b := by
  rintro ⟨b, hb⟩
  have hunit : IsUnit (toDeRhamPlus (Completed K) p
      (explicitThetaQKernelElement (Completed K) p)) := by
    apply isUnit_of_mul_isUnit_left
    rw [← hb]
    exact hu
  have hne := (deRhamPlus_isUnit_iff_reduction_ne_zero (Completed K) p _).mp hunit
  have ht : toDeRhamPlus (Completed K) p
      (explicitThetaQKernelElement (Completed K) p) ∈
      RingHom.ker (deRhamReduction (Completed K) p) := by
    rw [deRhamReduction_ker_eq_span_explicit]
    exact Ideal.mem_span_singleton_self _
  exact hne ht

private theorem NT0133PeriodValuationScratch_nt0133_power_unit_not_next_filtration
    (n : ℤ) (u : deRhamPlus (Completed K) p) (hu : IsUnit u) :
    (((generalThetaGeneratorUnit K p
      ⟨explicitThetaQKernelElement (Completed K) p,
        explicitThetaQKernelElement_mem_generators (Completed K) p⟩)^n :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
        deRhamGeneratorLocalization (Completed K) p) *
      toGeneralGeneratorDeRham K p u ∉
        generalGeneratorFiltrationK K p (n + 1) := by
  letI : Field (deRhamGeneratorLocalization (Completed K) p) :=
    (deRhamGeneratorLocalization_isField (Completed K) p).toField
  let e : {a : AInfInvertP (Completed K) p //
    a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  intro h
  obtain ⟨b, hb⟩ := (NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff K p (n + 1) e _).mp h
  have heq : toGeneralGeneratorDeRham K p u =
      (generalThetaGeneratorUnit K p e :
        deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p b := by
    have he0 : (((generalThetaGeneratorUnit K p e)^n :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) ≠ 0 := Units.ne_zero _
    apply (mul_left_cancel₀ he0)
    calc
      _ = (((generalThetaGeneratorUnit K p e) ^ (n + 1) :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) *
          toGeneralGeneratorDeRham K p b := hb
      _ = _ := by
        rw [show (generalThetaGeneratorUnit K p e) ^ (n + 1) =
            (generalThetaGeneratorUnit K p e) ^ n * (generalThetaGeneratorUnit K p e) by
          rw [zpow_add, zpow_one]]
        simp only [Units.val_mul]
        ring
  have he : (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p
        (toDeRhamPlus (Completed K) p
          (explicitThetaQKernelElement (Completed K) p)) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨_, Submonoid.subset_closure ⟨e.val, e.property, rfl⟩⟩ :
        nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [he, ← map_mul] at heq
  have hplus := (toGeneratorDeRham_injective (Completed K) p) heq
  exact NT0133PeriodValuationScratch_nt0133_unit_not_theta_multiple K p u hu ⟨b, hplus⟩

/-- Every nonzero period has a first nonzero term in the integer filtration. -/
theorem nt0133_period_leading_filtration
    (x : deRhamGeneratorLocalization (Completed K) p) (hx : x ≠ 0) :
    ∃ n : ℤ,
      x ∈ generalGeneratorFiltrationK K p n ∧
      x ∉ generalGeneratorFiltrationK K p (n + 1) := by
  obtain ⟨n, u, hu, rfl⟩ :=
    nt0133_period_power_unit_decomposition K p x hx
  let e : {a : AInfInvertP (Completed K) p //
    a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  refine ⟨n, ?_, NT0133PeriodValuationScratch_nt0133_power_unit_not_next_filtration K p n u hu⟩
  exact (NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff K p n e _).mpr ⟨u, rfl⟩

theorem nt0133_period_filtration_antitone :
    Antitone (generalGeneratorFiltrationK K p) := by
  apply antitone_int_of_succ_le
  exact generalGeneratorFiltrationK_succ_le K p

/-- A fixed element of degree zero has a base-field lift modulo degree one. -/
theorem nt0133_fixed_degree_zero_residue
    (x : deRhamGeneratorLocalization (Completed K) p)
    (hfixed : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      deRhamGaloisHom K p σ x = x)
    (hx : x ∈ generalGeneratorFiltrationK K p 0) :
    ∃ c : K, x - baseToGeneratorDeRham K p c ∈
      generalGeneratorFiltrationK K p 1 := by
  let e : {a : AInfInvertP (Completed K) p //
    a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  obtain ⟨a, ha⟩ := (NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff K p 0 e x).mp hx
  have ha' : x = toGeneralGeneratorDeRham K p a := by simpa using ha
  have hplus : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      deRhamPlusGaloisHom K p σ a = a := by
    intro σ
    apply toGeneratorDeRham_injective (Completed K) p
    change toGeneralGeneratorDeRham K p (deRhamPlusGaloisHom K p σ a) =
      toGeneralGeneratorDeRham K p a
    rw [← deRhamGaloisHom_algebraMap K p σ a, ← ha', hfixed σ, ha']
  have hred : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ (deRhamReduction (Completed K) p a) =
        deRhamReduction (Completed K) p a := by
    intro σ
    rw [← deRhamReduction_galois K p σ a, hplus σ]
  obtain ⟨c, hc⟩ :=
    (completed_fixed_iff_base_via_ax_fact K p
      (deRhamReduction (Completed K) p a)).mp hred
  refine ⟨c, ?_⟩
  have hker : a - generalDeRhamLift K p c ∈
      deRhamProjectiveFiltration (Completed K) p 1 := by
    rw [← deRhamReductionIdeal_eq_projective_one]
    change deRhamReduction (Completed K) p
      (a - generalDeRhamLift K p c) = 0
    rw [map_sub, deRhamReduction_generalDeRhamLift, hc, sub_self]
  rw [ha']
  change toGeneralGeneratorDeRham K p a -
    toGeneralGeneratorDeRham K p (generalDeRhamLift K p c) ∈ _
  rw [← map_sub]
  exact (toGeneralGeneratorDeRham_mem_filtration_iff K p 1 _).mpr hker

/-- Coefficientwise reduction vanishing implies the exact graded-filtration
vanishing needed for the fixed-field argument. -/
theorem nt0133_graded_vanishing_of_coefficient_reduction
    (hcoeff : ∀ (n : ℤ), n ≠ 0 →
      ∀ a : deRhamPlus (Completed K) p,
        (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
          deRhamGaloisHom K p σ
            ((((generalThetaGeneratorUnit K p
              ⟨explicitThetaQKernelElement (Completed K) p,
                explicitThetaQKernelElement_mem_generators (Completed K) p⟩)^n :
                (deRhamGeneratorLocalization (Completed K) p)ˣ) :
                deRhamGeneratorLocalization (Completed K) p) *
              toGeneralGeneratorDeRham K p a) =
            (((generalThetaGeneratorUnit K p
              ⟨explicitThetaQKernelElement (Completed K) p,
                explicitThetaQKernelElement_mem_generators (Completed K) p⟩)^n :
                (deRhamGeneratorLocalization (Completed K) p)ˣ) :
                deRhamGeneratorLocalization (Completed K) p) *
              toGeneralGeneratorDeRham K p a) →
        deRhamReduction (Completed K) p a = 0) :
    ∀ (n : ℤ), n ≠ 0 →
      ∀ x : deRhamGeneratorLocalization (Completed K) p,
        (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
          deRhamGaloisHom K p σ x = x) →
        x ∈ generalGeneratorFiltrationK K p n →
        x ∈ generalGeneratorFiltrationK K p (n + 1) := by
  intro n hn x hfixed hx
  let e : {a : AInfInvertP (Completed K) p //
    a ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  obtain ⟨a, rfl⟩ := (NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff K p n e x).mp hx
  have hred := hcoeff n hn a hfixed
  have ha : a ∈ RingHom.ker (deRhamReduction (Completed K) p) := hred
  rw [deRhamReduction_ker_eq_span_explicit (Completed K) p,
    Ideal.mem_span_singleton] at ha
  obtain ⟨b, hb⟩ := ha
  apply (NT0133PeriodValuationScratch_nt0133_selected_filtration_mem_iff K p (n + 1) e _).mpr
  refine ⟨b, ?_⟩
  have he : (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p
        (toDeRhamPlus (Completed K) p
          (explicitThetaQKernelElement (Completed K) p)) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨_, Submonoid.subset_closure ⟨e.val, e.property, rfl⟩⟩ :
        nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [hb, map_mul, ← he]
  rw [show (generalThetaGeneratorUnit K p e) ^ (n + 1) =
      (generalThetaGeneratorUnit K p e) ^ n *
        generalThetaGeneratorUnit K p e by rw [zpow_add, zpow_one]]
  simp only [Units.val_mul]
  ring

/-- Concrete reduction of the fixed-field theorem to nonzero graded vanishing. -/
theorem nt0133_period_fixed_field_of_graded_vanishing
    (hgraded : ∀ (n : ℤ), n ≠ 0 →
      ∀ x : deRhamGeneratorLocalization (Completed K) p,
        (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
          deRhamGaloisHom K p σ x = x) →
        x ∈ generalGeneratorFiltrationK K p n →
        x ∈ generalGeneratorFiltrationK K p (n + 1))
    (x : deRhamGeneratorLocalization (Completed K) p)
    (hfixed : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      deRhamGaloisHom K p σ x = x) :
    ∃ c : K, baseToGeneratorDeRham K p c = x := by
  letI : Field (deRhamGeneratorLocalization (Completed K) p) :=
    (deRhamGeneratorLocalization_isField (Completed K) p).toField
  apply fixed_field_of_graded_vanishing
    (baseToGeneratorDeRham K p)
    (deRhamGaloisHom K p)
    (fun n => generalGeneratorFiltrationK K p n)
    (fun σ c => galois_baseToGeneratorDeRham K p σ c)
    (fun _ _ hij => nt0133_period_filtration_antitone K p hij)
    (nt0133_period_leading_filtration K p)
    hgraded
    (nt0133_fixed_degree_zero_residue K p)
    x hfixed

/-- The comparison is bijective under the remaining graded vanishing input. -/
theorem nt0133_comparison_bijective_of_graded_vanishing
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →*
      (V ≃ₗ[ℚ_[p]] V))
    (hdeRham : IsDeRhamByDimension K p V ρ)
    (hgraded : ∀ (n : ℤ), n ≠ 0 →
      ∀ x : deRhamGeneratorLocalization (Completed K) p,
        (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
          deRhamGaloisHom K p σ x = x) →
        x ∈ generalGeneratorFiltrationK K p n →
        x ∈ generalGeneratorFiltrationK K p (n + 1)) :
    Function.Bijective (deRhamComparison K p V ρ) := by
  letI : Field (deRhamGeneratorLocalization (Completed K) p) :=
    (deRhamGeneratorLocalization_isField (Completed K) p).toField
  letI : FiniteDimensional K (deRhamInvariants K p V ρ) := hdeRham.1
  apply PeriodComparison.comparison_bijective_of_fixed_field_and_dimension
    (generalDeRhamGaloisAlgHom K p) ρ
  · intro b hb
    exact nt0133_period_fixed_field_of_graded_vanishing K p hgraded b hb
  · exact hdeRham.2

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133PeriodValuationScratch -/


/- BEGIN solutions.ProofSupport.NT0133FilteredComparison: reused proof by the earlier NT0133/NT0110 contributors. -/

/-! Proof support for the filtration component of NT-0133. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct

variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))
variable (FilB : ℤ → Submodule K B)

/-- Multiplication of period filtration pieces implies forward filtration
preservation for the canonical tensor comparison. -/
theorem comparison_preserves_of_mul
    (hmul : ∀ i j (a b : B), a ∈ FilB i → b ∈ FilB j → a * b ∈ FilB (i + j))
    (n : ℤ) (x : B ⊗[K] invariants (F := F) actB ρ)
    (hx : x ∈ sourceFiltration (F := F) actB ρ FilB n) :
    comparison (F := F) actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB n := by
  let T := ambientFiltration (F := F) (V := V) FilB n
  have hsmul (i j : ℤ) (a : B) (ha : a ∈ FilB i)
      (y : B ⊗[F] V) (hy : y ∈ ambientFiltration (F := F) (V := V) FilB j) :
      a • y ∈ ambientFiltration (F := F) (V := V) FilB (i + j) := by
    unfold ambientFiltration at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, v, rfl⟩ := hz
      rw [TensorProduct.smul_tmul']
      apply Submodule.subset_span
      exact ⟨a * b, hmul i j a b ha hb, v, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => simpa only [smul_add] using (Submodule.span K _).add_mem hu hv
    | smul c z _ hz =>
      rw [smul_comm]
      exact (Submodule.span K _).smul_mem c hz
  let cmpK : (B ⊗[K] invariants (F := F) actB ρ) →ₗ[K] (B ⊗[F] V) :=
    (comparison (F := F) actB ρ).restrictScalars K
  have hsource : sourceFiltration (F := F) actB ρ FilB n ≤ T.comap cmpK := by
    unfold sourceFiltration
    refine iSup_le fun pq => Submodule.span_le.mpr ?_
    rintro z ⟨a, ha, d, hd, rfl⟩
    change comparison (F := F) actB ρ (a ⊗ₜ[K] d) ∈ T
    rw [comparison, LinearMap.liftBaseChange_tmul]
    change a • (d : B ⊗[F] V) ∈ T
    change (d : B ⊗[F] V) ∈ ambientFiltration (F := F) (V := V) FilB pq.1.2 at hd
    have hs := hsmul pq.1.1 pq.1.2 a ha d hd
    simpa only [pq.property] using hs
  exact hsource hx

end
end LeanNTBench.PAdicHodge.PeriodComparison

/- END solutions.ProofSupport.NT0133FilteredComparison -/


/- BEGIN NT0133FinalAssembly: reused proof by the earlier NT0133/NT0110 contributors. -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance finalAssemblyAlgebra : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance finalAssemblyTower : IsScalarTower ℚ_[p] K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem nt0133_graded_vanishing_of_cyclotomic_H0
    (hH0χ : ∀ n : ℤ, n ≠ 0 → ∀ b : Completed K,
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
        completedGaloisAut K σ b = b *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) → b = 0) :
    ∀ (n : ℤ), n ≠ 0 →
      ∀ x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
        (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
          deRhamGaloisHom K p σ x = x) →
        x ∈ generalGeneratorFiltrationK K p n →
        x ∈ generalGeneratorFiltrationK K p (n + 1) := by
  intro n hn x hfixed hx
  let y : generalGeneratorFiltrationK K p n := ⟨x, hx⟩
  let a := nt0133_periodLeadingMap K p n y
  have ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ a =
        a * (thetaTwistUnit K p σ : Completed K) ^ (-n) := by
    intro σ
    have hlead := nt0133_periodLeadingMap_galois_twist K p n σ y
    have hleft : nt0133_periodLeadingMap K p n
        ⟨deRhamGaloisHom K p σ y.val,
          generalGeneratorFiltrationK_galois K p σ n y.property⟩ = a := by
      apply congrArg (nt0133_periodLeadingMap K p n)
      apply Subtype.ext
      exact hfixed σ
    rw [hleft] at hlead
    have hw : (thetaTwistUnit K p σ : Completed K) ≠ 0 := Units.ne_zero _
    apply (mul_left_cancel₀ (zpow_ne_zero n hw))
    calc
      (thetaTwistUnit K p σ : Completed K) ^ n *
          completedGaloisAut K σ a = a := hlead.symm
      _ = (thetaTwistUnit K p σ : Completed K) ^ n *
          (a * (thetaTwistUnit K p σ : Completed K) ^ (-n)) := by
            rw [mul_comm a, ← mul_assoc, ← zpow_add₀ hw,
              add_neg_cancel, zpow_zero, one_mul]
  have hazero : a = 0 :=
    explicitTheta_twisted_fixed_zero K p hH0χ (-n) (neg_ne_zero.mpr hn) a ha
  exact (nt0133_periodLeadingMap_ker K p n y).mp hazero

theorem nt0133_forward_filtration
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V)) :
    ComparisonPreservesFiltration K p V ρ := by
  intro n x hx
  exact PeriodComparison.comparison_preserves_of_mul
    (generalDeRhamGaloisAlgHom K p) ρ (generalGeneratorFiltrationK K p)
    (fun i j a b ha hb => nt0133GeneratorFiltration_mul K p i j a b ha hb)
    n x hx

theorem nt0133_filtered_comparison_of_cyclotomic_H0
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))
    (hdeRham : IsDeRhamByDimension K p V ρ)
    (hH0χ : ∀ n : ℤ, n ≠ 0 → ∀ b : Completed K,
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
        completedGaloisAut K σ b = b *
          (algebraMap K (Completed K)
            (padicToBase K p
              ((generalCyclotomicCharacter K p σ).val : ℚ_[p]))) ^ n) → b = 0) :
    FilteredDeRhamComparison K p V ρ := by
  letI : FiniteDimensional K (deRhamInvariants K p V ρ) := hdeRham.1
  let FilB := generalGeneratorFiltrationK K p
  let FilD := PeriodComparison.invariantFiltration
    (generalDeRhamGaloisAlgHom K p) ρ FilB
  have hantiB : Antitone FilB := by
    apply antitone_int_of_succ_le
    exact generalGeneratorFiltrationK_succ_le K p
  have hexB : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      ∃ n, b ∈ FilB n := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, hb ▸ (FilB 0).zero_mem⟩
    · obtain ⟨n, hn, _⟩ := nt0133_period_leading_filtration K p b hb
      exact ⟨n, hn⟩
  have hsepB : ∀ b : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p,
      b ≠ 0 → ∃ n, b ∉ FilB n := by
    intro b hb
    obtain ⟨n, _, hn⟩ := nt0133_period_leading_filtration K p b hb
    exact ⟨n + 1, hn⟩
  have hantiD : Antitone FilD := by
    intro i j hij
    exact Submodule.comap_mono
      (PeriodComparison.ambient_filtration_antitone FilB hantiB hij)
  have hexD : ∀ d : deRhamInvariants K p V ρ, ∃ n, d ∈ FilD n := by
    intro d
    exact PeriodComparison.ambient_filtration_exhaustive FilB hantiB hexB d.val
  have hsepD : ∀ d : deRhamInvariants K p V ρ,
      d ≠ 0 → ∃ n, d ∉ FilD n := by
    intro d hd
    letI : Module.Free ℚ_[p] V := Module.Free.of_divisionRing ℚ_[p] V
    obtain ⟨n, hn⟩ := PeriodComparison.ambient_filtration_separated
      (Module.finBasis ℚ_[p] V) FilB hsepB d.val (by
        intro hz
        exact hd (Subtype.ext hz))
    exact ⟨n, hn⟩
  obtain ⟨κ, β, deg, hAdapt⟩ :=
    PeriodComparison.finite_filtration_exists_adapted_coordinates
      (deRhamInvariants K p V ρ) FilD hantiD hexD hsepD
  letI : Fintype κ := @FiniteDimensional.fintypeBasisIndex
    K (deRhamInvariants K p V ρ) _ _ _ κ hdeRham.1 β
  letI : DecidableEq κ := Classical.decEq κ
  let γ := Module.finBasis ℚ_[p] V
  have hgraded := nt0133_graded_vanishing_of_cyclotomic_H0 K p hH0χ
  have hbij : Function.Bijective (deRhamComparison K p V ρ) :=
    nt0133_comparison_bijective_of_graded_vanishing K p V ρ hdeRham hgraded
  have hinverse : ComparisonInversePreservesFiltration K p V ρ :=
    nt0133_inverse_of_explicitTheta_weight K p V ρ β deg hAdapt γ hH0χ
      (nt0133_basisLeading_explicitTheta_weight K p V ρ β deg hAdapt γ)
      (nt0133_period_leading_filtration K p)
      (nt0133_forward_filtration K p V ρ) hbij
  exact ⟨hbij, nt0133_forward_filtration K p V ρ, hinverse⟩

end
end LeanNTBench.PAdicHodge.GeneralBase


/- END NT0133FinalAssembly -/

namespace BrinonConrad_Prop_6_3_7.PAdicHodge.Section06
noncomputable section
open LeanNTBench.PAdicHodge.GeneralBase
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

/-- The actual de Rham comparison is an isomorphism preserving the
filtrations in both directions, for every de Rham p-adic representation. -/
theorem prop_6_3_7
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))
    (hρ : Continuous (fun z : (Algebraic K ≃ₐ[K] Algebraic K) × V => ρ z.1 z.2))
    (hdeRham : IsDeRhamByDimension K p V ρ) :
    Function.Bijective (deRhamComparison K p V ρ) ∧
      ComparisonPreservesFiltration K p V ρ ∧
      ComparisonInversePreservesFiltration K p V ρ := by
  exact nt0133_filtered_comparison_of_cyclotomic_H0 K p V ρ hdeRham
    (nt0133_cyclotomic_H0 K p)

end
end BrinonConrad_Prop_6_3_7.PAdicHodge.Section06

#print axioms BrinonConrad_Prop_6_3_7.PAdicHodge.Section06.prop_6_3_7
