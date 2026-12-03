/- @problem
id:          NT-0113
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.2.1.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Prop_2_1_2.lean
status:      in-review
targets:     prop_2_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/122
upstream:
reviewed_by:
defects:
-/
import Mathlib
/- Algebraic/completed closure construction inlined from this project’s
Common/PAdicHodge/GeneralCompletedClosure.lean for this proof. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open UniformSpace Filter Topology
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The actual algebraic closure with its spectral norm. -/
def Algebraic := AlgebraicClosure K
instance algebraicField : Field (Algebraic K) := inferInstanceAs (Field (AlgebraicClosure K))
instance algebraicAlgebra : Algebra K (Algebraic K) :=
  inferInstanceAs (Algebra K (AlgebraicClosure K))
instance algebraicIsAlgebraic : Algebra.IsAlgebraic K (Algebraic K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))
instance algebraicIsAlgClosed : IsAlgClosed (Algebraic K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))
instance algebraicNormedField : NontriviallyNormedField (Algebraic K) :=
  spectralNorm.nontriviallyNormedField K (Algebraic K)
instance algebraicNormedAlgebra : NormedAlgebra K (Algebraic K) :=
  spectralNorm.normedAlgebra K (Algebraic K)
instance algebraicUltrametric : IsUltrametricDist (Algebraic K) :=
  IsUltrametricDist.of_normedAlgebra K

/-- Completion of the actual normed algebraic closure of K. -/
abbrev Completed := Completion (Algebraic K)
instance completedUltrametric : IsUltrametricDist (Completed K) :=
  IsUltrametricDist.of_normedAlgebra K
instance completedValued : Valued (Completed K) ℝ≥0 := NormedField.toValued
instance completedNontriviallyNormedField : NontriviallyNormedField (Completed K) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K (Completed K) x, by simpa only [norm_algebraMap'] using hx⟩
instance algebraicCharZero [CharZero K] : CharZero (Algebraic K) :=
  (RingHom.charZero_iff (algebraMap K (Algebraic K)).injective).mp inferInstance
instance completedCharZero [CharZero K] : CharZero (Completed K) :=
  (RingHom.charZero_iff (algebraMap K (Completed K)).injective).mp inferInstance
instance completedIsAlgClosed [CharZero K] : IsAlgClosed (Completed K) :=
  IsAlgClosed.of_denseRange (K := Algebraic K) Completion.denseRange_coe

/-- Actual K-automorphisms are isometric for the uniquely extended norm. -/
theorem galois_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) : Isometry σ := by
  apply AddMonoidHomClass.isometry_of_norm σ
  intro x
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Canonical extension to the completed algebraic closure. -/
def completedGaloisAut (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Completed K ≃+* Completed K :=
  Completion.mapRingEquiv σ.toRingEquiv (galois_isometry K σ).continuous
    (galois_isometry K σ.symm).continuous

@[simp]
theorem completedGaloisAut_coe (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    completedGaloisAut K σ (x : Completed K) = (σ x : Completed K) :=
  Completion.mapRingHom_coe (galois_isometry K σ).continuous x

theorem completedGaloisAut_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Isometry (completedGaloisAut K σ) := (galois_isometry K σ).completion_map

/-- The action preserves the actual norm valuation on the completed closure. -/
theorem completedGaloisAut_valuation (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : Completed K) : Valued.v (completedGaloisAut K σ x) = Valued.v x := by
  change ‖completedGaloisAut K σ x‖₊ = ‖x‖₊
  apply NNReal.coe_injective
  exact (completedGaloisAut_isometry K σ).norm_map_of_map_zero
    (map_zero (completedGaloisAut K σ)) x

/-- The extension fixes the original base field. -/
@[simp]
theorem completedGaloisAut_algebraMap (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : K) :
    completedGaloisAut K σ (algebraMap K (Completed K) x) = algebraMap K (Completed K) x := by
  rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
  change completedGaloisAut K σ ((algebraMap K (Algebraic K) x : Algebraic K) : Completed K) = _
  rw [completedGaloisAut_coe, σ.commutes]
  rfl


end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge
noncomputable section

/-! The coefficient estimate below is inlined from the earlier
`NT0133AxRootCoefficient` proof by the NT-0133 contributors. -/

private theorem norm_finset_sum_le {C α : Type*}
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
  apply norm_finset_sum_le (Finset.univ.powersetCard n)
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

private theorem norm_multiset_product (s : Multiset C) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih, norm_mul]

private theorem exists_small_factor_of_norm_prod_le
    (s : Multiset C) (hs : s ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (hprod : ‖s.prod‖ ≤ r ^ s.card) :
    ∃ x ∈ s, ‖x‖ ≤ r := by
  by_contra h
  have hlarge : ∀ x ∈ s, r < ‖x‖ := by
    intro x hx
    exact lt_of_not_ge (by intro hle; exact h ⟨x, hx, hle⟩)
  have hnorm := norm_multiset_product s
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
    exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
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
    exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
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

private theorem pow_succ_sub_one_eq (p k : ℕ) (hp : 0 < p) :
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
      have hlarge := pow_succ_sub_one_eq p (k + 1) hp.pos
      have hsmall := pow_succ_sub_one_eq p k hp.pos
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

private theorem hasseDeriv_split_top_coeff (z : ι → C) (q : ℕ)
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

private theorem norm_hasseDeriv_split_constant_le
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
    exact (congrArg norm (hasseDeriv_split_top_coeff z q hq.le)).trans hchoose
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    norm_hasseDeriv_split_constant_le z r hr hz q hq.le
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
      hasseDeriv_split_top_coeff z q hq.le]
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    norm_hasseDeriv_split_constant_le z r hr hz q hq.le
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

#print axioms LeanNTBench.PAdicHodge.exists_hasseDeriv_root_in_disk_prime_power
#print axioms LeanNTBench.PAdicHodge.exists_hasseDeriv_root_in_disk_p_power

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

private theorem real_radius_scale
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

private noncomputable def axExponent (k : ℕ) : ℝ := 2 - 2 / (2 : ℝ) ^ k

private theorem axExponent_zero : axExponent 0 = 0 := by
  norm_num [axExponent]

private theorem axExponent_succ (k : ℕ) :
    axExponent (k + 1) = axExponent k + ((2 : ℝ) ^ k)⁻¹ := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold axExponent
  rw [pow_succ]
  field_simp
  ring

private theorem axExponent_nonneg (k : ℕ) : 0 ≤ axExponent k := by
  induction k with
  | zero => simp [axExponent_zero]
  | succ k ih =>
      rw [show k + 1 = Nat.succ k from rfl, axExponent_succ]
      positivity

private theorem axExponent_le_two (k : ℕ) : axExponent k ≤ 2 := by
  unfold axExponent
  exact sub_le_self _ (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))

private theorem axExponent_mono : Monotone axExponent := by
  apply monotone_nat_of_le_succ
  intro k
  rw [axExponent_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by norm_num) _))

private noncomputable def axWeight (t : ℝ) (k : ℕ) : ℝ :=
  t⁻¹ ^ axExponent k

private theorem axWeight_mono (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    Monotone (axWeight t) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1)
    (axExponent_mono hij)

private theorem axWeight_zero (t : ℝ) : axWeight t 0 = 1 := by
  simp [axWeight, axExponent_zero]

private theorem axWeight_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    axWeight t k ≤ t⁻¹ ^ (2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) (axExponent_le_two k)

private theorem ax_step_degree (p k : ℕ) (hp : p.Prime) :
    2 ^ k ≤ p ^ (k + 1) - p ^ k := by
  have htwo : 2 ^ k ≤ p ^ k := by gcongr; exact hp.two_le
  have htwop : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp.two_le
  have hpower : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
  omega

private theorem axWeight_scale (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (p k : ℕ) (hp : p.Prime) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : t * R ^ (p ^ (k + 1) - p ^ k) =
      r ^ (p ^ (k + 1) - p ^ k)) :
    R * axWeight t k ≤ r * axWeight t (k + 1) := by
  let d := p ^ (k + 1) - p ^ k
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (by omega : 0 < (2:ℕ)) _) (ax_step_degree p k hp)
  have hq : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdreal : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast ax_step_degree p k hp
  have hinv : (d : ℝ)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ hq hdreal
  have hb : t⁻¹ ^ ((d : ℝ)⁻¹) ≤ t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) hinv
  have hformula : R = r * t⁻¹ ^ ((d : ℝ)⁻¹) :=
    real_radius_scale t r R ht hr hR d hd h
  have hwpos : 0 ≤ axWeight t k :=
    Real.rpow_nonneg (inv_nonneg.mpr ht.le) _
  have hwstep : axWeight t (k + 1) =
      axWeight t k * t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) := by
    unfold axWeight
    rw [axExponent_succ, Real.rpow_add (inv_pos.mpr ht)]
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
    (axWeight t) (axWeight_mono t ht ht1)
    (by rw [axWeight_zero])
    (fun k r R hr hR h => axWeight_scale t ht ht1 p k hp r R hr hR h)
    (t⁻¹ ^ (2 : ℝ)) (axWeight_bound t ht ht1) a r hr ha

private theorem completed_fixed_of_uniform_approximation_local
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
    apply completed_fixed_of_uniform_approximation_local K C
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


namespace NT0113Scratch

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [IsGalois K Ω]

theorem open_fixedField_finite
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (hclosed : IsClosed (H : Set (Ω ≃ₐ[K] Ω)))
    (hopen : IsOpen (H : Set (Ω ≃ₐ[K] Ω))) :
    Module.Finite K (IntermediateField.fixedField H) := by
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  have hopen' : IsOpen ((IntermediateField.fixedField H).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) := by simpa only [hfix] using hopen
  exact (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp hopen'

end NT0113Scratch

namespace NT0113FieldMap

variable {K Ω C : Type*} [Field K] [Field Ω] [Field C]
  [Algebra K Ω] [Algebra K C]

theorem mapped_finite (L : IntermediateField K Ω) (f : Ω →ₐ[K] C)
    [Module.Finite K L] : Module.Finite K (L.map f) :=
  LinearEquiv.finiteDimensional (IntermediateField.equivMap L f).toLinearEquiv

end NT0113FieldMap

namespace NT0113MappedFixed

variable {K Ω C : Type*} [Field K] [Field Ω] [Field C]
  [Algebra K Ω] [Algebra Ω C] [Algebra K C] [IsScalarTower K Ω C]
  [IsGalois K Ω]
  [MulSemiringAction (Ω ≃ₐ[K] Ω) C]

theorem open_mapped_fixed_finite
    (H : Subgroup (Ω ≃ₐ[K] Ω))
    (hclosed : IsClosed (H : Set (Ω ≃ₐ[K] Ω)))
    (hopen : IsOpen (H : Set (Ω ≃ₐ[K] Ω)))
    (hcompat : ∀ (g : Ω ≃ₐ[K] Ω) (a : Ω),
      g • (algebraMap Ω C a) = algebraMap Ω C (g a)) :
    ∃ Lsub : IntermediateField K C,
      (Lsub : Set C) = {x | x ∈ Set.range (algebraMap Ω C) ∧
        ∀ g ∈ H, g • x = x} ∧ Module.Finite K Lsub := by
  let f : Ω →ₐ[K] C := IsScalarTower.toAlgHom K Ω C
  let Lsub : IntermediateField K C := (IntermediateField.fixedField H).map f
  haveI : Module.Finite K (IntermediateField.fixedField H) :=
    NT0113Scratch.open_fixedField_finite H hclosed hopen
  haveI : Module.Finite K Lsub := NT0113FieldMap.mapped_finite _ f
  refine ⟨Lsub, ?_, inferInstance⟩
  ext x
  simp only [Lsub, IntermediateField.coe_map, Set.mem_image,
    Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    intro g hg
    change g • (algebraMap Ω C a) = algebraMap Ω C a
    rw [hcompat]
    exact congrArg (algebraMap Ω C)
      ((IntermediateField.mem_fixedField_iff (H := H) a).mp ha g hg)
  · rintro ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_, rfl⟩
    apply (IntermediateField.mem_fixedField_iff (H := H) a).mpr
    intro g hg
    apply (algebraMap Ω C).injective
    rw [← hcompat]
    exact ha g hg

end NT0113MappedFixed

namespace NT0113FiniteClosed

variable {K C : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedField C] [NormedAlgebra K C]

theorem finite_intermediateField_closed (L : IntermediateField K C)
    [Module.Finite K L] : IsClosed (L : Set C) := by
  have hclosed := Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  exact hclosed

end NT0113FiniteClosed

namespace NT0113Topological

variable {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X]

private def fixedSet (H : Subgroup G) : Set X :=
  {x | ∀ g ∈ H, g • x = x}

theorem fixedSet_closed (H : Subgroup G) : IsClosed (fixedSet H : Set X) := by
  have hset : fixedSet H = ⋂ g : H, {x : X | (g : G) • x = x} := by
    ext x
    simp [fixedSet]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul (g : G)) continuous_id

theorem closure_fixed_intersection (H : Subgroup G) (A : Set X) :
    closure (A ∩ fixedSet H) ∩ A = A ∩ fixedSet H := by
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hx.2, ?_⟩
    have hsub : closure (A ∩ fixedSet H) ⊆ fixedSet H :=
      closure_minimal (Set.inter_subset_right) (fixedSet_closed H)
    exact hsub hx.1
  · intro x hx
    exact ⟨subset_closure hx, hx.1⟩

theorem closure_fixed_subset (H : Subgroup G) (A : Set X) :
    closure (A ∩ fixedSet H) ⊆ fixedSet H :=
  closure_minimal Set.inter_subset_right (fixedSet_closed H)

end NT0113Topological

namespace NT0113RelativeApproximation

open UniformSpace

variable {Ω G : Type*} [NormedField Ω] [Group G] [MulAction G Ω]
  [UniformContinuousConstSMul G Ω]

theorem completed_fixed_subset_closure
    (H : Subgroup G) (C : ℝ) (hC : 0 ≤ C)
    (hisom : ∀ g : G,
      Isometry (fun x : Completion Ω => g • x))
    (happrox : ∀ (a : Ω) (r : ℝ), 0 < r →
      (∀ g ∈ H, dist a (g • a) ≤ r) →
      ∃ b : Ω, (∀ g ∈ H, g • b = b) ∧ dist a b ≤ C * r)
    (x : Completion Ω) (hx : ∀ g ∈ H, g • x = x) :
    x ∈ closure ((fun a : Ω => (a : Completion Ω)) ''
      {a : Ω | ∀ g ∈ H, g • a = a}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (2 * C + 1)
  have hden : 0 < 2 * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨a, ha⟩ := Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ g ∈ H, dist a (g • a) ≤ 2 * δ := by
    intro g hg
    have he : dist x ((g • a : Ω) : Completion Ω) =
        dist x (a : Completion Ω) := by
      have hh := (hisom g).dist_eq x (a : Completion Ω)
      simpa only [hx g hg, ← Completion.coe_smul] using hh
    have ht := dist_triangle (a : Completion Ω) x ((g • a : Ω) : Completion Ω)
    rw [Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completion Ω) x] at ht
    linarith
  obtain ⟨b, hb, hnear⟩ := happrox a (2 * δ) (by positivity) hdisp
  refine ⟨(b : Completion Ω), ⟨b, hb, rfl⟩, ?_⟩
  have hnear' : dist (a : Completion Ω) (b : Completion Ω) ≤ C * (2 * δ) := by
    simpa only [Completion.dist_eq] using hnear
  have ht := dist_triangle x (a : Completion Ω) (b : Completion Ω)
  dsimp [δ] at *
  nlinarith [div_mul_cancel₀ ε (ne_of_gt hden)]

end NT0113RelativeApproximation

namespace NT0113CompletedFixedField

variable {K Ω C : Type*} [Field K] [Field Ω] [NontriviallyNormedField C]
  [CompleteSpace C] [Algebra K Ω] [Algebra Ω C] [Algebra K C]
  [IsScalarTower K Ω C]

noncomputable def closedField (L : IntermediateField K Ω) : Subfield C :=
  ((L.map (IsScalarTower.toAlgHom K Ω C)).toSubfield).topologicalClosure

theorem closedField_isClosed (L : IntermediateField K Ω) :
    IsClosed (closedField (C := C) L : Set C) :=
  Subfield.isClosed_topologicalClosure _

noncomputable instance closedField_complete (L : IntermediateField K Ω) :
    CompleteSpace (closedField (C := C) L) :=
  (closedField_isClosed L).completeSpace_coe

theorem algebraic_fixed_mem_closedField (L : IntermediateField K Ω)
    (a : L) : algebraMap Ω C a ∈ closedField (C := C) L := by
  apply Subfield.le_topologicalClosure
  change algebraMap Ω C a ∈ L.map (IsScalarTower.toAlgHom K Ω C)
  exact (IntermediateField.map_mem_map (S := L)
    (IsScalarTower.toAlgHom K Ω C)).mpr a.2

end NT0113CompletedFixedField

namespace NT0113BaseChange

variable {K Ω C : Type*} [Field K] [Field Ω] [NontriviallyNormedField C]
  [CompleteSpace C] [Algebra K Ω] [Algebra Ω C] [Algebra K C]
  [IsScalarTower K Ω C] [Algebra.IsAlgebraic K Ω]
  [IsAlgClosed Ω]

private noncomputable abbrev F (L : IntermediateField K Ω) :=
  NT0113CompletedFixedField.closedField (C := C) L

/- The completed fixed field F lives inside C, while Ω need not contain F.
For the relative Ax argument one must form the algebraic closure of F
*inside C* and identify its absolute Galois group with H. -/

end NT0113BaseChange

namespace NT0113FiniteLayer

variable {K Ω : Type*} [Field K] [NormedField Ω] [Algebra K Ω]
  [IsGalois K Ω]

/-- For one algebraic element, adjoining the fixing subgroup of a finite normal
layer to `H` produces an open supergroup with exactly the same orbit on that
element.  This is the finite-layer reduction used in the relative Ax argument. -/
theorem exists_open_supergroup_same_orbit
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (a : Ω) :
    ∃ U : Subgroup (Ω ≃ₐ[K] Ω),
      H ≤ U ∧ IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧
      ∀ u ∈ U, ∃ h ∈ H, u • a = h • a := by
  let A : IntermediateField K Ω := IntermediateField.adjoin K ({a} : Set Ω)
  let E : IntermediateField K Ω := IntermediateField.normalClosure K A Ω
  let N : Subgroup (Ω ≃ₐ[K] Ω) := E.fixingSubgroup
  let U : Subgroup (Ω ≃ₐ[K] Ω) := H ⊔ N
  have hAfin : FiniteDimensional K A :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  letI : FiniteDimensional K A := hAfin
  have hEfin : FiniteDimensional K E :=
    normalClosure.is_finiteDimensional K A Ω
  letI : FiniteDimensional K E := hEfin
  haveI : Normal K E := normalClosure.normal K A Ω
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
    apply (mem_fixingSubgroup_iff (Ω ≃ₐ[K] Ω)).mp hn
    exact IntermediateField.le_normalClosure A
      (IntermediateField.subset_adjoin K ({a} : Set Ω) (Set.mem_singleton a))

/-- A uniform approximation theorem for open subgroups automatically extends
to arbitrary subgroups.  The proof uses a finite normal layer adapted to the
single algebraic element being approximated. -/
theorem relative_uniform_approximation_of_open
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (C : ℝ)
    (hopenApprox : ∀ (U : Subgroup (Ω ≃ₐ[K] Ω)),
      IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → ∀ (a : Ω) (r : ℝ),
      (∀ u ∈ U, dist a (u • a) ≤ r) →
      ∃ b : Ω, (∀ u ∈ U, u • b = b) ∧ dist a b ≤ C * r) :
    ∀ (a : Ω) (r : ℝ),
      (∀ h ∈ H, dist a (h • a) ≤ r) →
      ∃ b : Ω, (∀ h ∈ H, h • b = b) ∧ dist a b ≤ C * r := by
  intro a r ha
  obtain ⟨U, hHU, hUopen, horbit⟩ := exists_open_supergroup_same_orbit H a
  obtain ⟨b, hbU, hdist⟩ := hopenApprox U hUopen a r (by
    intro u hu
    obtain ⟨h, hh, heq⟩ := horbit u hu
    rw [heq]
    exact ha h hh)
  exact ⟨b, fun h hh => hbU h (hHU hh), hdist⟩

end NT0113FiniteLayer

namespace NT0113AxTransport

open LeanNTBench.PAdicHodge.GeneralBase

variable (F Ω : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
  [CompleteSpace F] [CharZero F]
  [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω]
  [IsAlgClosed Ω]

noncomputable def algebraicEquiv : Algebraic F ≃ₐ[F] Ω :=
  letI : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  letI : IsAlgClosure F (Algebraic F) := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equiv F (Algebraic F) Ω

theorem algebraicEquiv_isometry : Isometry (algebraicEquiv F Ω) := by
  apply AddMonoidHomClass.isometry_of_norm (algebraicEquiv F Ω)
  intro x
  rw [NormedAlgebra.norm_eq_spectralNorm F (algebraicEquiv F Ω x),
    NormedAlgebra.norm_eq_spectralNorm F x]
  simp only [spectralNorm, minpoly.algEquiv_eq]

theorem ax_uniform_approximation
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Ω)‖ < 1)
    (a : Ω) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Ω ≃ₐ[F] Ω, dist a (σ a) ≤ r) :
    ∃ c : F, dist a (algebraMap F Ω c) ≤
      (‖(p : Ω)‖⁻¹ ^ (2 : ℝ)) * r := by
  let e := algebraicEquiv F Ω
  have he : Isometry e := algebraicEquiv_isometry F Ω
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
    simpa only [map_natCast e p] using (he.norm_map_of_map_zero (map_zero e) (p : Algebraic F)).symm
  have hc' : dist (e (e.symm a)) (e ((algebraMap F (Algebraic F)) c)) ≤
      (‖(p : Algebraic F)‖⁻¹ ^ (2 : ℝ)) * r := by
    simpa only [he.dist_eq] using hc
  simpa only [e.apply_symm_apply, e.commutes, hnorm] using hc'

end NT0113AxTransport
namespace NT0113AxTransport

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

theorem open_subgroup_ax_approximation
    (U : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    (hU : IsOpen (U : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)))
    (a : PadicAlgCl p) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ u ∈ U, dist a (u • a) ≤ r) :
    ∃ b : PadicAlgCl p, (∀ u ∈ U, u • b = b) ∧
      dist a b ≤ (‖(p : PadicAlgCl p)‖⁻¹ ^ (2 : ℝ)) * r := by
  let F := IntermediateField.fixedField U
  have hclosed : IsClosed (U : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) :=
    OpenSubgroup.isClosed ⟨U, hU⟩
  have hfix : F.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, hclosed⟩
  haveI : Module.Finite K F := NT0113Scratch.open_fixedField_finite U hclosed hU
  haveI : NormedAlgebra ℚ_[p] K := inferInstance
  haveI : IsUniformAddGroup K := IsUniformAddGroup.comap K.val
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let hCK : CompleteSpace K := inferInstance
  haveI : IsScalarTower ℚ_[p] K (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact rfl
  haveI : NormedAlgebra K (PadicAlgCl p) :=
    { (inferInstance : Algebra K (PadicAlgCl p)) with
      norm_smul_le := by
        intro x y
        change ‖(x : PadicAlgCl p) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        refine ⟨algebraMap K F x, ?_⟩
        simpa using hx }
  haveI : NormedAlgebra K F :=
    { (inferInstance : Algebra K F) with
      norm_smul_le := by
        intro x y
        change ‖(algebraMap K F x) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  haveI : ContinuousMul F := continuousMul_induced (SubsemiringClass.subtype F)
  haveI : IsUniformAddGroup F := IsUniformAddGroup.comap F.val
  haveI : ContinuousSMul K F := continuousSMul_of_algebraMap K F (by
    change Continuous (fun x : K => (⟨(x : PadicAlgCl p), F.algebraMap_mem x⟩ : F))
    exact (continuous_subtype_val : Continuous (fun x : K => (x : PadicAlgCl p))).subtype_mk _)
  let hCS : ContinuousSMul K F := inferInstance
  haveI : CompleteSpace F := by
    exact @FiniteDimensional.complete K F _ hCK _ _ _ _ _ hCS _
  letI : NormedAlgebra F (PadicAlgCl p) :=
    { (inferInstance : Algebra F (PadicAlgCl p)) with
      norm_smul_le := by
        intro x y
        change ‖(x : PadicAlgCl p) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  haveI : IsScalarTower K F (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact rfl
  haveI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let hUK : IsUltrametricDist K := inferInstance
  haveI : IsUltrametricDist F := @IsUltrametricDist.of_normedAlgebra K F _ _ _ hUK
  let hUF : IsUltrametricDist F := inferInstance
  let hTower : IsScalarTower K F (PadicAlgCl p) := inferInstance
  let hNF : NontriviallyNormedField F := inferInstance
  let hCF : CompleteSpace F := inferInstance
  let hAF : Algebra.IsAlgebraic F (PadicAlgCl p) := inferInstance
  let hNO : NormedAlgebra F (PadicAlgCl p) := inferInstance
  have hpnorm : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,
      norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ :=
    @NT0113AxTransport.ax_uniform_approximation F (PadicAlgCl p)
      hNF hUF hCF inferInstance inferInstance hNO hAF inferInstance
      p (Fact.out : p.Prime) hpnorm a r hr (by
        intro σ
        let τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := σ.restrictScalars K
        have hτ : τ ∈ U := by
          rw [← hfix]
          apply (mem_fixingSubgroup_iff (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)).mpr
          intro x hx
          simpa only [τ, AlgEquiv.smul_def] using σ.commutes ⟨x, hx⟩
        simpa only [τ, AlgEquiv.smul_def] using ha τ hτ)
  refine ⟨algebraMap F (PadicAlgCl p) c, ?_, hc⟩
  intro u hu
  exact ((mem_fixingSubgroup_iff (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)).mp
    (show u ∈ F.fixingSubgroup by simpa only [hfix] using hu))
      (algebraMap F (PadicAlgCl p) c) c.2

end NT0113AxTransport

namespace BrinonConrad_Prop_2_1_2


namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

section BrinonConrad_2_2_7
noncomputable section
open scoped NNReal
namespace PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- `PadicAlgCl p` is algebraic over the intermediate field `K`. -/
instance isAlgebraic_algClosure_over_K : Algebra.IsAlgebraic K (PadicAlgCl p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)

/-- `C_K = \widehat{\overline K}`, the `p`-adic complex field of `K` (defeq `ℂ_[p]`).
The `K`-algebra structure, scalar towers, norm, completeness, and algebraic closedness
all come from Mathlib's `ℂ_[p]` (`Mathlib/NumberTheory/Padics/Complex.lean`). -/
abbrev CK := ℂ_[p]

omit [FiniteDimensional ℚ_[p] K] in
/-- `G_K = Gal(\overline K / K)`, the absolute Galois group of `K`. -/
abbrev GK := PadicAlgCl p ≃ₐ[K] PadicAlgCl p

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
/-- Each `σ : G_K` is an isometry of `\overline K` (it preserves the spectral norm). -/
theorem isometry_smul (σ : GK p K) : Isometry (fun x : PadicAlgCl p => σ • x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm, AlgEquiv.smul_def]
  rw [← map_sub, ← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) (x - y)).symm

variable (p K)

instance uniformContinuousConstSMulGK : UniformContinuousConstSMul (GK p K) (PadicAlgCl p) :=
  ⟨fun σ => (isometry_smul σ).uniformContinuous⟩

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
theorem smul_coe (σ : GK p K) (x : PadicAlgCl p) :
    σ • (x : CK p) = ((σ • x : PadicAlgCl p) : CK p) :=
  (UniformSpace.Completion.coe_smul σ x).symm

variable (p K)

/-- The Galois action of `G_K` on `C_K`, extending the action on `\overline K`. -/
instance mulSemiringActionGK : MulSemiringAction (GK p K) (CK p) :=
  { (inferInstance : DistribMulAction (GK p K) (CK p)) with
    smul_one := fun σ => by
      rw [show (1 : CK p) = ((1 : PadicAlgCl p) : CK p) from rfl,
        smul_coe σ (1 : PadicAlgCl p), smul_one σ]
    smul_mul := fun σ a b => by
      refine UniformSpace.Completion.induction_on₂ a b (isClosed_eq ?_ ?_) ?_
      · exact (continuous_const_smul σ).comp (continuous_fst.mul continuous_snd)
      · exact (continuous_fst.const_smul σ).mul (continuous_snd.const_smul σ)
      · intro x y
        rw [← UniformSpace.Completion.coe_mul, smul_coe σ (x * y),
          smul_coe σ x, smul_coe σ y, smul_mul' σ x y,
          UniformSpace.Completion.coe_mul] }

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
variable (p K)
end PadicField
end
end BrinonConrad_2_2_7
section BrinonConrad_2_1_2
open PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [prop:2.1.2] Let `H` be a closed subgroup of `G_K`. Then `C_K^H` is the completion
`\widehat L` of `L = \overline K^H` for the valuation `v`. In particular, if `H` is open
then `C_K^H` is the finite extension `L = \overline K^H` of `K`, and `\widehat L ∩ \overline K = L`.

Constructed pinning (see module docstring): `K` a finite intermediate field of
`PadicAlgCl p = \overline{ℚ_p}`; `CK p = C_K = \widehat{\overline K}` (defeq `ℂ_[p]`);
`G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` carries the Krull topology and acts
isometrically on `CK p` via the constructed `mulSemiringActionGK`; `\overline K` is the
image of `PadicAlgCl p` in `CK p`; `H` a Krull-closed subgroup.
Conclusion: the fixed set `C_K^H` equals the topological closure of `L = Kbar^H`, with
`closure L ∩ Kbar = L`; and if `H` is moreover open then no completion is needed
(`C_K^H = L`) and `L` is the carrier of a finite extension of `K` inside `CK p`. -/
theorem prop_2_1_2
    (H : Subgroup (GK p K))
    (hH : IsClosed (H : Set (GK p K))) :
    let CKH : Set (CK p) := { x | ∀ g ∈ H, g • x = x }
    let L : Set (CK p) := { x | x ∈ Set.range ((↑) : PadicAlgCl p → CK p) ∧ ∀ g ∈ H, g • x = x }
    -- `C_K^H = \widehat L` and `\widehat L ∩ \overline K = L`:
    (CKH = closure L ∧ closure L ∩ Set.range ((↑) : PadicAlgCl p → CK p) = L) ∧
    -- if `H` is open then `C_K^H` is the finite extension `\overline K^H` of `K`:
    (IsOpen (H : Set (GK p K)) →
      CKH = L ∧
      ∃ Lsub : IntermediateField K (CK p), (Lsub : Set (CK p)) = L ∧ Module.Finite K Lsub) := by
  let C : ℝ := ‖(p : PadicAlgCl p)‖⁻¹ ^ (2 : ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
  have hApprox : ∀ (a : PadicAlgCl p) (r : ℝ),
      (∀ g ∈ H, dist a (g • a) ≤ r) →
      ∃ b : PadicAlgCl p, (∀ g ∈ H, g • b = b) ∧ dist a b ≤ C * r := by
    apply NT0113FiniteLayer.relative_uniform_approximation_of_open H C
    intro U hU a r ha
    have hr : 0 ≤ r := by
      have h := ha 1 U.one_mem
      simpa using h
    exact NT0113AxTransport.open_subgroup_ax_approximation p K U hU a r hr ha
  have hIsom : ∀ g : GK p K, Isometry (fun x : CK p => g • x) := by
    intro g
    refine Isometry.of_dist_eq fun x y => ?_
    refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq ?_ ?_) ?_
    · exact (continuous_const_smul g |>.comp continuous_fst).dist
        (continuous_const_smul g |>.comp continuous_snd)
    · exact continuous_fst.dist continuous_snd
    · intro a b
      simpa only [smul_coe, UniformSpace.Completion.dist_eq] using
        (isometry_smul (p := p) (K := K) g).dist_eq a b
  let CKH : Set (CK p) := {x | ∀ g ∈ H, g • x = x}
  let L : Set (CK p) :=
    {x | x ∈ Set.range ((↑) : PadicAlgCl p → CK p) ∧ ∀ g ∈ H, g • x = x}
  have hLform : ((fun a : PadicAlgCl p => (a : CK p)) ''
      {a : PadicAlgCl p | ∀ g ∈ H, g • a = a}) = L := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, fun g hg => by
        simpa only [smul_coe] using congrArg (fun z : PadicAlgCl p => (z : CK p)) (ha g hg)⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      refine ⟨a, ?_, rfl⟩
      intro g hg
      apply UniformSpace.Completion.coe_injective
      simpa only [smul_coe] using ha g hg
  have hMain : CKH = closure L := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' := NT0113RelativeApproximation.completed_fixed_subset_closure
        H C hC hIsom (fun a r _ ha => hApprox a r ha) x hx
      rw [hLform] at hx'
      exact hx'
    · have hclosed : IsClosed CKH := by
        have heq : CKH = ⋂ g : H, {x : CK p | (g : GK p K) • x = x} := by
          ext x
          simp [CKH]
        rw [heq]
        exact isClosed_iInter fun g => isClosed_eq
          (continuous_const_smul (g : GK p K)) continuous_id
      apply closure_minimal
      · intro x hx
        exact hx.2
      · exact hclosed
  change (CKH = closure L ∧ closure L ∩ Set.range ((↑) : PadicAlgCl p → CK p) = L) ∧
    (IsOpen (H : Set (GK p K)) → CKH = L ∧
      ∃ Lsub : IntermediateField K (CK p), (Lsub : Set (CK p)) = L ∧ Module.Finite K Lsub)
  constructor
  · refine ⟨hMain, ?_⟩
    rw [← hMain]
    ext x
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, hrange⟩
      exact ⟨hrange, hx⟩
    · rintro ⟨hrange, hx⟩
      exact ⟨hx, hrange⟩
  · intro hOpen
    obtain ⟨Lsub, hLsub, hFinite⟩ :=
      NT0113MappedFixed.open_mapped_fixed_finite (C := CK p) H hH hOpen (by
        intro g a
        change g • (a : CK p) = ((g a : PadicAlgCl p) : CK p)
        exact smul_coe g a)
    haveI : Module.Finite K Lsub := hFinite
    letI : NormedAlgebra ℚ_[p] K := inferInstance
    letI : IsUniformAddGroup K := IsUniformAddGroup.comap K.val
    letI : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
    let hCK : CompleteSpace K := inferInstance
    letI : ContinuousSMul K (CK p) := continuousSMul_of_algebraMap K (CK p) (by
      change Continuous (fun x : K => ((x : PadicAlgCl p) : CK p))
      exact (UniformSpace.Completion.continuous_coe (PadicAlgCl p) :
        Continuous ((↑) : PadicAlgCl p → CK p)).comp
          (continuous_subtype_val : Continuous (fun x : K => (x : PadicAlgCl p))))
    let hCS : ContinuousSMul K (CK p) := inferInstance
    have hLsub' : (Lsub : Set (CK p)) = L := by
      simpa only [L] using hLsub
    have hLclosed : IsClosed L := by
      rw [← hLsub']
      exact @Submodule.closed_of_finiteDimensional K (CK p) _ hCK _ _ _ _ hCS _
        Lsub.toSubalgebra.toSubmodule _
    refine ⟨?_, Lsub, hLsub', hFinite⟩
    rw [hMain, hLclosed.closure_eq]

end BrinonConrad_2_1_2

end PAdicHodge.Section02

end BrinonConrad_Prop_2_1_2

#print axioms BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.prop_2_1_2
