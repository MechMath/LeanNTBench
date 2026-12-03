/- @problem
id:          NT-0117
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.2.4.11
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Thm_2_4_11.lean
status:      in-review
targets:     thm_2_4_11
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/126
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Common.PAdicHodge.CyclotomicCharacterAction
import Common.PAdicHodge.DeRhamStatement
import Common.PAdicHodge.GeneralCohenAction
import Common.PAdicHodge.GeneralCompletedClosure
import Common.PAdicHodge.GeneralDeRhamAction
import Common.PAdicHodge.GeneralPeriodObjects
import Common.PAdicHodge.ValuedThetaSurjectivity
import Common.PAdicHodge.WittCoefficientField
import Mathlib
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.Completion

/- NT-0110 standalone reference proof. Proof-only declarations below are inlined
from the attributed draft and ProofSupport sources named at each BEGIN marker.
The compact explicitThetaQKernelElement_ne_zero argument follows
solutions/BrinonConrad_Prop_4_4_6.lean. -/
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 10000000

/- BEGIN NT0133AxLemma2Scratch (.workspace/tmp/nt0133/NT0133AxLemma2Scratch.lean) -/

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

#print axioms LeanNTBench.PAdicHodge.minpoly_natDegree_lt_of_mapped_hasseDeriv_root
#print axioms LeanNTBench.PAdicHodge.GeneralBase.algebraic_orbit_radius_le_of_center_radius

#print axioms LeanNTBench.PAdicHodge.GeneralBase.ax_approximation_of_weight
#print axioms LeanNTBench.PAdicHodge.GeneralBase.ax_uniform_approximation_of_bounded_weight
#print axioms LeanNTBench.PAdicHodge.GeneralBase.ax_uniform_approximation
#print axioms LeanNTBench.PAdicHodge.GeneralBase.completed_fixed_iff_base_via_ax
#print axioms LeanNTBench.PAdicHodge.GeneralBase.completed_fixed_iff_base_via_ax_fact
/- END NT0133AxLemma2Scratch -/

/- BEGIN NT0113OpenFinite (.workspace/tmp/NT0113OpenFinite.lean) -/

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

private def NT0113OpenFinite_fixedSet (H : Subgroup G) : Set X :=
  {x | ∀ g ∈ H, g • x = x}

theorem fixedSet_closed (H : Subgroup G) : IsClosed (NT0113OpenFinite_fixedSet H : Set X) := by
  have hset : NT0113OpenFinite_fixedSet H = ⋂ g : H, {x : X | (g : G) • x = x} := by
    ext x
    simp [NT0113OpenFinite_fixedSet]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul (g : G)) continuous_id

theorem closure_fixed_intersection (H : Subgroup G) (A : Set X) :
    closure (A ∩ NT0113OpenFinite_fixedSet H) ∩ A = A ∩ NT0113OpenFinite_fixedSet H := by
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hx.2, ?_⟩
    have hsub : closure (A ∩ NT0113OpenFinite_fixedSet H) ⊆ NT0113OpenFinite_fixedSet H :=
      closure_minimal (Set.inter_subset_right) (fixedSet_closed H)
    exact hsub hx.1
  · intro x hx
    exact ⟨subset_closure hx, hx.1⟩

theorem closure_fixed_subset (H : Subgroup G) (A : Set X) :
    closure (A ∩ NT0113OpenFinite_fixedSet H) ⊆ NT0113OpenFinite_fixedSet H :=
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

private noncomputable abbrev NT0113OpenFinite_F (L : IntermediateField K Ω) :=
  NT0113CompletedFixedField.closedField (C := C) L

/- The completed fixed field NT0113OpenFinite_F lives inside C, while Ω need not contain NT0113OpenFinite_F.
For the relative Ax argument one must form the algebraic closure of NT0113OpenFinite_F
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

#print axioms NT0113Scratch.open_fixedField_finite
#print axioms NT0113MappedFixed.open_mapped_fixed_finite
#print axioms NT0113FiniteClosed.finite_intermediateField_closed
#print axioms NT0113Topological.closure_fixed_intersection
#print axioms NT0113RelativeApproximation.completed_fixed_subset_closure
#print axioms NT0113CompletedFixedField.algebraic_fixed_mem_closedField
#print axioms NT0113FiniteLayer.exists_open_supergroup_same_orbit
#print axioms NT0113FiniteLayer.relative_uniform_approximation_of_open
/- END NT0113OpenFinite -/

/- BEGIN NT0113AxTransport (.workspace/tmp/NT0113AxTransport.lean) -/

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

#check @NT0113AxTransport.ax_uniform_approximation

namespace NT0113AxTransport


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

#print axioms NT0113AxTransport.open_subgroup_ax_approximation

#print axioms NT0113AxTransport.ax_uniform_approximation
/- END NT0113AxTransport -/

/- BEGIN NT0113Final (.workspace/tmp/NT0113Final.lean) -/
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
/- END NT0113Final -/

/- BEGIN NT0110CyclotomicFixedField (.workspace/tmp/NT0110CyclotomicFixedField.lean) -/

namespace NT0110CyclotomicFixedField

noncomputable section

private theorem NT0110CyclotomicFixedField_primitive_pth_root (p : ℕ) [Fact p.Prime] {n : ℕ} {z w : PadicAlgCl p}
    (hz : IsPrimitiveRoot z (p ^ (n + 1))) (hw : w ^ p = z) :
    IsPrimitiveRoot w (p ^ (n + 2)) := by
  have hp : p.Prime := Fact.out
  have hw1 : w ^ (p ^ (n + 2)) = 1 := by
    rw [show p ^ (n + 2) = p * p ^ (n + 1) by ring, pow_mul, hw, hz.pow_eq_one]
  have hd := orderOf_dvd_of_pow_eq_one hw1
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hnj : n + 1 < j := by
    by_contra! h
    have hpow : w ^ (p ^ (n + 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (he ▸ Nat.pow_dvd_pow p h)
    have hzpow : z ^ (p ^ n) = 1 := by
      rw [← hw, ← pow_mul, ← pow_succ']
      exact hpow
    exact hz.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
      (Nat.pow_lt_pow_right hp.one_lt (by omega)) hzpow
  have hj' : j = n + 2 := by omega
  exact IsPrimitiveRoot.iff_orderOf.mpr (he.trans (by rw [hj']))

/-- A compatible primitive `p`-power root tower in the algebraic closure. -/
def algebraicCyclotomicTower (p : ℕ) [Fact p.Prime] :
    (n : ℕ) → {z : PadicAlgCl p // IsPrimitiveRoot z (p ^ (n + 1))}
  | 0 => by
      haveI : NeZero (p : PadicAlgCl p) :=
        ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
      let h := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
      exact ⟨h.choose, by simpa using h.choose_spec⟩
  | n + 1 =>
      let h := IsAlgClosed.exists_pow_nat_eq (algebraicCyclotomicTower p n).val
        (Fact.out : p.Prime).pos
      ⟨h.choose, NT0110CyclotomicFixedField_primitive_pth_root p
        (algebraicCyclotomicTower p n).property h.choose_spec⟩

def algebraicCyclotomicRoot (p : ℕ) [Fact p.Prime] : ℕ → PadicAlgCl p
  | 0 => 1
  | n + 1 => (algebraicCyclotomicTower p n).val

theorem algebraicCyclotomicRoot_primitive (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsPrimitiveRoot (algebraicCyclotomicRoot p n) (p ^ n) := by
  cases n with
  | zero => simp [algebraicCyclotomicRoot]
  | succ n => exact (algebraicCyclotomicTower p n).property

theorem algebraicCyclotomicRoot_compatible (p : ℕ) [Fact p.Prime] (n : ℕ) :
    algebraicCyclotomicRoot p (n + 1) ^ p = algebraicCyclotomicRoot p n := by
  cases n with
  | zero => simpa [algebraicCyclotomicRoot] using
      (algebraicCyclotomicTower p 0).property.pow_eq_one
  | succ n =>
      exact (IsAlgClosed.exists_pow_nat_eq (algebraicCyclotomicTower p n).val
        (Fact.out : p.Prime).pos).choose_spec

private abbrev NT0110CyclotomicFixedField_G (p : ℕ) [Fact p.Prime] :=
  PadicAlgCl p ≃ₐ[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))] PadicAlgCl p

private theorem NT0110CyclotomicFixedField_coe_pow (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p) (k : ℕ) :
    ((z ^ k : PadicAlgCl p) : ℂ_[p]) = (z : ℂ_[p]) ^ k := by
  induction k with
  | zero => simpa using (UniformSpace.Completion.coe_one (α := PadicAlgCl p))
  | succ k ih =>
      rw [pow_succ, UniformSpace.Completion.coe_mul, ih, pow_succ]

/-- The defining cyclotomic character formula applied to the algebraic root
tower, viewed in the completion. -/
theorem galois_algebraicCyclotomicRoot (p : ℕ) [Fact p.Prime] (g : NT0110CyclotomicFixedField_G p) (n : ℕ) :
    g (algebraicCyclotomicRoot p n) =
      algebraicCyclotomicRoot p n ^
        ((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p (⊥ :
          IntermediateField ℚ_[p] (PadicAlgCl p)) g).val.toZModPow n).val := by
  apply UniformSpace.Completion.coe_injective
  have hs := cyclotomicCharacter.spec (n := n) p
    (LeanNTBench.PAdicHodge.completedGaloisAut p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) g)
    ((algebraicCyclotomicRoot p n : PadicAlgCl p) : ℂ_[p])
    (by
      have hh := (algebraicCyclotomicRoot_primitive p n).pow_eq_one
      have hc := congrArg (fun z : PadicAlgCl p => (z : ℂ_[p])) hh
      simpa only [NT0110CyclotomicFixedField_coe_pow, UniformSpace.Completion.coe_one] using hc)
  simpa only [LeanNTBench.PAdicHodge.completedGaloisAut_coe,
    ← NT0110CyclotomicFixedField_coe_pow] using hs

/-- The kernel of the cyclotomic character consists exactly of the
automorphisms fixing every root in the algebraic tower. -/
theorem mem_character_kernel_iff_fixed_roots
    (p : ℕ) [Fact p.Prime] (g : NT0110CyclotomicFixedField_G p) :
    g ∈ (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker ↔
      ∀ n : ℕ, g (algebraicCyclotomicRoot p n) = algebraicCyclotomicRoot p n := by
  let χ := LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
  constructor
  · intro hg n
    have hχ : χ g = 1 := hg
    rw [galois_algebraicCyclotomicRoot, hχ]
    cases n with
    | zero => simp [algebraicCyclotomicRoot]
    | succ n =>
        have hgt : 1 < p ^ (n + 1) :=
          one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
        have hv : ((1 : ℤ_[p]).toZModPow (n + 1)).val = 1 := by
          rw [map_one]
          exact ZMod.val_one'' hgt.ne'
        simpa only [Units.val_one, hv, pow_one]
  · intro hg
    change χ g = 1
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
        haveI : Subsingleton (ZMod (p ^ 0)) :=
          ZMod.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _
    | succ n =>
        have hgt : 1 < p ^ (n + 1) :=
          one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
        have hfixed := hg (n + 1)
        rw [galois_algebraicCyclotomicRoot] at hfixed
        have hroot := algebraicCyclotomicRoot_primitive p (n + 1)
        have hv : ((χ g).val.toZModPow (n + 1)).val = 1 :=
          hroot.pow_inj (ZMod.val_lt _) hgt (by simpa only [pow_one] using hfixed)
        apply ZMod.val_injective
        rw [hv]
        have hone : ((1 : ℤ_[p]).toZModPow (n + 1)).val = 1 := by
          rw [map_one]
          exact ZMod.val_one'' hgt.ne'
        exact hone.symm

/-- The algebraic union of the finite cyclotomic layers, expressed as one
intermediate field generated by the chosen compatible root tower. -/
def cyclotomicUnion (p : ℕ) [Fact p.Prime] :
    IntermediateField (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p) :=
  IntermediateField.adjoin (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
    (Set.range (algebraicCyclotomicRoot p))

theorem fixingSubgroup_cyclotomicUnion (p : ℕ) [Fact p.Prime] :
    (cyclotomicUnion p).fixingSubgroup =
      (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff,
    mem_character_kernel_iff_fixed_roots]
  constructor
  · intro hg n
    exact hg _ (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩)
  · intro hg
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hg n
    | algebraMap x =>
      exact g.commutes x
    | add x y _ _ hx hy =>
      simpa [map_add] using congrArg₂ (· + ·) hx hy
    | inv x _ hx =>
      simpa [map_inv₀] using congrArg Inv.inv hx
    | mul x y _ _ hx hy =>
      simpa [map_mul] using congrArg₂ (· * ·) hx hy

/-- Infinite Galois correspondence identifies the fixed field of the
cyclotomic-character kernel with the algebraic cyclotomic union. -/
theorem fixedField_character_kernel (p : ℕ) [Fact p.Prime] :
    IntermediateField.fixedField
      (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker =
      cyclotomicUnion p := by
  rw [← fixingSubgroup_cyclotomicUnion p,
    InfiniteGalois.fixedField_fixingSubgroup]

/-- The algebraic cyclotomic union is dense in the completed fixed space of
the cyclotomic-character kernel. -/
theorem cyclotomicUnion_dense_in_completed_fixed (p : ℕ) [Fact p.Prime] :
    {x : ℂ_[p] | ∀ g ∈
      (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker,
      g • x = x} =
      closure ((fun a : PadicAlgCl p => (a : ℂ_[p])) ''
        (cyclotomicUnion p : Set (PadicAlgCl p))) := by
  let H := (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker
  have hclosed : IsClosed (H : Set (NT0110CyclotomicFixedField_G p)) := by
    change IsClosed ((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker : Set (NT0110CyclotomicFixedField_G p))
    rw [← fixingSubgroup_cyclotomicUnion p]
    exact InfiniteGalois.fixingSubgroup_isClosed (cyclotomicUnion p)
  have hmain :=
    BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.prop_2_1_2 p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) H hclosed
  have hset :
      {x : ℂ_[p] | x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ∧
        ∀ g ∈ H, g • x = x} =
      ((fun a : PadicAlgCl p => (a : ℂ_[p])) ''
        (cyclotomicUnion p : Set (PadicAlgCl p))) := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      refine ⟨a, ?_, rfl⟩
      rw [← fixedField_character_kernel p]
      intro g
      apply UniformSpace.Completion.coe_injective
      simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
        AlgEquiv.smul_def] using ha g.1 g.2
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, rfl⟩, ?_⟩
      rw [← fixedField_character_kernel p] at ha
      intro g hg
      have hga : g a = a := ha ⟨g, hg⟩
      rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
        AlgEquiv.smul_def, hga]
  exact hset ▸ hmain.1.1

/-- The action formula appearing in the benchmark statement uniquely pins
an abstract character to the actual cyclotomic character. -/
theorem character_eq_periodCyclotomicCharacter
    (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (χ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
          g • ζ = ζ ^ k) :
    χ = LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) :=
        ZMod.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
  | succ n =>
      let ζ := LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot p (n + 1)
      let a := ((χ g : ℤ_[p]).toZModPow (n + 1)).val
      let b := (PadicInt.toZModPow (n + 1)
        (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g : ℤ_[p])).val
      have haCong : ((χ g : ℤ_[p]) - (a : ℤ_[p])) ∈
          Ideal.span {((p : ℤ_[p]) ^ (n + 1))} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr (by
          change (χ g : ℤ_[p]).toZModPow (n + 1) =
            ((a : ℤ_[p]).toZModPow (n + 1))
          apply ZMod.val_injective
          rw [map_natCast]
          change ((χ g : ℤ_[p]).toZModPow (n + 1)).val =
            ((a : ZMod (p ^ (n + 1)))).val
          rw [ZMod.val_cast_of_lt]
          exact ZMod.val_lt _)
      have ha : g • ζ = ζ ^ a :=
        hχ_cyclo (n + 1) ζ
          (LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot_primitive p (n + 1))
          g a haCong
      have hb : g • ζ = ζ ^ b :=
        LeanNTBench.PAdicHodge.Fontaine.galois_cyclotomicRoot p K g (n + 1)
      have hgt : 1 < p ^ (n + 1) :=
        one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
      have hab : a = b :=
        (LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot_primitive p (n + 1)).pow_inj
          (ZMod.val_lt _) (ZMod.val_lt _) (ha.symm.trans hb)
      apply ZMod.val_injective
      exact hab

end
end NT0110CyclotomicFixedField

#print axioms NT0110CyclotomicFixedField.fixedField_character_kernel
#print axioms NT0110CyclotomicFixedField.cyclotomicUnion_dense_in_completed_fixed
#print axioms NT0110CyclotomicFixedField.character_eq_periodCyclotomicCharacter
/- END NT0110CyclotomicFixedField -/

/- BEGIN NT0110QpCyclotomicArithmetic (.workspace/tmp/NT0110QpCyclotomicArithmetic.lean) -/

namespace NT0110QpCyclotomicArithmetic

open Polynomial


/-- Every shifted prime-power cyclotomic polynomial remains Eisenstein after
mapping its integer coefficients into `ℤ_p`. -/
theorem shifted_cyclotomic_eisenstein_padic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℤ_[p])).IsEisensteinAt
        (Ideal.span {(p : ℤ_[p])}) := by
  let f : ℤ[X] := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)
  have hE : f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    exact cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
  have hmonic : f.Monic := by
    dsimp [f]
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hnotSq : (p : ℤ_[p]) ∉ (Ideal.span {(p : ℤ_[p])}) ^ 2 := by
    intro h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    have hpIrr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
    have hle : 2 ≤ 1 :=
      (pow_dvd_pow_iff hpIrr.ne_zero hpIrr.not_isUnit).mp
        (by simpa only [pow_one] using h)
    omega
  have hconst : f.coeff 0 = (p : ℤ) := by
    simp [f, coeff_zero_eq_eval_zero, eval_comp]
  apply (hmonic.map (Int.castRingHom ℤ_[p])).isEisensteinAt_of_mem_of_notMem
  · intro ht
    exact (PadicInt.irreducible_p (p := p)).not_isUnit
      (Ideal.span_singleton_eq_top.mp ht)
  · intro k hk
    rw [hmonic.natDegree_map] at hk
    have hm := hE.mem hk
    rw [Ideal.mem_span_singleton] at hm
    obtain ⟨d, hd⟩ := hm
    rw [coeff_map, hd, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · simpa [coeff_map, hconst] using hnotSq

/-- The shifted prime-power cyclotomic polynomial is irreducible over the
padic integers. -/
theorem shifted_cyclotomic_irreducible_padicInt
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℤ_[p]))) := by
  let f : ℤ_[p][X] := ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom ℤ_[p])
  have hmonic : f.Monic := by
    dsimp [f]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hprime : (Ideal.span {(p : ℤ_[p])}).IsPrime :=
    (Ideal.span_singleton_prime (PadicInt.irreducible_p.ne_zero)).2
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp PadicInt.irreducible_p)
  apply (shifted_cyclotomic_eisenstein_padic p n).irreducible hprime hmonic.isPrimitive
  have hbaseMonic : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).Monic := by
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  rw [hbaseMonic.natDegree_map]
  rw [natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  exact Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)

/-- Gauss' lemma transfers the shifted irreducibility to `ℚ_p`. -/
theorem shifted_cyclotomic_irreducible_padic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible ((((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℚ_[p]))) := by
  let f : ℤ_[p][X] := ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
    (Int.castRingHom ℤ_[p])
  have hmonic : f.Monic := by
    dsimp [f]
    apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  have hirr := (hmonic.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[p])).mp (shifted_cyclotomic_irreducible_padicInt p n)
  simpa [f, map_comp] using hirr

/-- The shifted polynomial is the minimal polynomial over `ℚ_p` of a
primitive algebraic `p^(n+1)`-root minus one. -/
theorem minpoly_algebraicCyclotomicRoot_sub_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    minpoly ℚ_[p]
        (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1) - 1) =
      ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom ℚ_[p]) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact shifted_cyclotomic_irreducible_padic p n
  · let ζ := NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)
    have hroot : (cyclotomic (p ^ (n + 1)) (PadicAlgCl p)).eval ζ = 0 := by
      exact (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
        (n + 1)).isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
    change eval₂ (algebraMap ℚ_[p] (PadicAlgCl p)) (ζ - 1)
      (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
        (Int.castRingHom ℚ_[p])) = 0
    rw [eval₂_map, eval₂_comp]
    simp only [eval₂_add, eval₂_X, eval₂_one, sub_add_cancel]
    rw [eval₂_eq_eval_map]
    have hm : Polynomial.map
        ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (Int.castRingHom ℚ_[p]))
        (cyclotomic (p ^ (n + 1)) ℤ) =
        cyclotomic (p ^ (n + 1)) (PadicAlgCl p) := by
      rw [← map_map]
      rw [map_cyclotomic_int]
      exact map_cyclotomic (p ^ (n + 1))
        (algebraMap ℚ_[p] (PadicAlgCl p))
    rw [hm]
    exact hroot
  · apply Polynomial.Monic.map
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)

/-- The `n+1`-st Qp cyclotomic level has its expected absolute degree. -/
theorem finrank_cyclotomic_level
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Module.finrank ℚ_[p]
      (IntermediateField.adjoin ℚ_[p]
        {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)}) =
      (p ^ (n + 1)).totient := by
  let ζ := NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)
  have hfield : IntermediateField.adjoin ℚ_[p] {ζ - 1} =
      IntermediateField.adjoin ℚ_[p] {ζ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl
      exact (IntermediateField.adjoin ℚ_[p] {ζ}).sub_mem
        (IntermediateField.subset_adjoin ℚ_[p] {ζ} (Set.mem_singleton ζ))
        (IntermediateField.algebraMap_mem _ 1)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl
      have hz := IntermediateField.subset_adjoin ℚ_[p] {ζ - 1}
        (Set.mem_singleton (ζ - 1))
      simpa using
        (IntermediateField.adjoin ℚ_[p] {ζ - 1}).add_mem hz
          (IntermediateField.algebraMap_mem _ 1)
  change Module.finrank ℚ_[p] ↥(IntermediateField.adjoin ℚ_[p] {ζ}) = _
  rw [← hfield]
  have hζint : IsIntegral ℚ_[p] ζ :=
    ((NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
      (n + 1)).isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top
  rw [IntermediateField.adjoin.finrank (hζint.sub isIntegral_one)]
  rw [minpoly_algebraicCyclotomicRoot_sub_one p n]
  have hbaseMonic : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).Monic := by
    convert (cyclotomic.monic (p ^ (n + 1)) ℤ).comp
      (monic_X_add_C 1) (by
        intro h
        rw [natDegree_X_add_C] at h
        exact zero_ne_one h.symm)
  rw [hbaseMonic.natDegree_map, natDegree_comp,
    show (X + 1 : ℤ[X]) = X + C 1 by simp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic]

/-- Consecutive nontrivial cyclotomic levels have relative degree `p`. -/
theorem finrank_cyclotomic_step
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let F := IntermediateField.adjoin ℚ_[p]
      {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)}
    let E := IntermediateField.adjoin ℚ_[p]
      {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
    letI : Algebra F E := (IntermediateField.inclusion (by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rcases hx with rfl
      rw [← NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)]
      change NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2) ^ p ∈ _
      exact pow_mem
        (IntermediateField.subset_adjoin ℚ_[p]
          {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
          (Set.mem_singleton _)) p)).toAlgebra
    Module.finrank F E = p := by
  dsimp
  let F := IntermediateField.adjoin ℚ_[p]
    {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)}
  let E := IntermediateField.adjoin ℚ_[p]
    {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
  have hle : F ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hx with rfl
    rw [← NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)]
    change NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2) ^ p ∈ _
    exact pow_mem
      (IntermediateField.subset_adjoin ℚ_[p]
        {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
        (Set.mem_singleton _)) p
  letI : Algebra F E := (IntermediateField.inclusion hle).toAlgebra
  letI : IsScalarTower ℚ_[p] F E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    rfl
  haveI : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional
      (((NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
        (n + 2)).isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top)
  haveI : FiniteDimensional ℚ_[p] F :=
    IntermediateField.adjoin.finiteDimensional
      (((NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
        (n + 1)).isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top)
  haveI : FiniteDimensional F E :=
    Module.Finite.of_restrictScalars_finite ℚ_[p] F E
  have hdegree := Module.finrank_mul_finrank ℚ_[p] F E
  rw [finrank_cyclotomic_level p n,
    finrank_cyclotomic_level p (n + 1)] at hdegree
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n),
    Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos (n + 1))] at hdegree
  simp only [Nat.succ_sub_one] at hdegree
  rw [pow_succ] at hdegree
  have hp0 : 0 < p - 1 := by have := (Fact.out : p.Prime).one_lt; omega
  have hpow0 : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have hfactor : 0 < p ^ n * (p - 1) := mul_pos hpow0 hp0
  have hcancel : Module.finrank F E = p := by nlinarith [hdegree, hfactor]
  exact hcancel

namespace LocalStructure

open scoped NNReal NormedField

noncomputable def level (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  IntermediateField.adjoin ℚ_[p]
    {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)}

instance levelFiniteDimensional (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional ℚ_[p] (level p n) :=
  IntermediateField.adjoin.finiteDimensional
    (((NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
      (n + 1)).isIntegral (pow_pos (Fact.out : p.Prime).pos _)).tower_top)

instance levelUltrametric (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUltrametricDist (level p n) := IsUltrametricDist.of_normedAlgebra ℚ_[p]

instance levelProperSpace (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ProperSpace (level p n) :=
  FiniteDimensional.proper ℚ_[p] (level p n)

theorem level_closed_unit_ball_compact (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsCompact (Metric.closedBall (0 : level p n) 1) :=
  isCompact_closedBall _ _

end LocalStructure

end NT0110QpCyclotomicArithmetic

#print axioms NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step
#print axioms NT0110QpCyclotomicArithmetic.shifted_cyclotomic_eisenstein_padic
#print axioms NT0110QpCyclotomicArithmetic.minpoly_algebraicCyclotomicRoot_sub_one
#print axioms NT0110QpCyclotomicArithmetic.LocalStructure.level_closed_unit_ball_compact
/- END NT0110QpCyclotomicArithmetic -/

/- BEGIN NT0110RelativeStepPolynomial (.workspace/tmp/NT0110RelativeStepPolynomial.lean) -/

namespace NT0110RelativeStepPolynomial

open Polynomial


theorem natDegree_minpoly_of_generator
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (z : E) (hz : IsIntegral F z)
    (hgen : IntermediateField.adjoin F ({z} : Set E) = ⊤) :
    (minpoly F z).natDegree = Module.finrank F E := by
  have hd := IntermediateField.adjoin.finrank hz
  rw [hgen] at hd
  simpa using hd.symm

theorem minpoly_sub_one_of_degree_p
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) (hp : 0 < p) (ζ : E) (ω : F)
    (hpow : ζ ^ p = algebraMap F E ω)
    (hdegree : (minpoly F (ζ - 1)).natDegree = p) :
    minpoly F (ζ - 1) = (X + 1) ^ p - C ω := by
  let f : F[X] := (X + 1) ^ p - C ω
  have hfmonic : f.Monic := by
    dsimp [f]
    apply Polynomial.Monic.sub_of_left ((monic_X_add_C (1 : F)).pow p)
    apply Polynomial.degree_lt_degree
    simpa only [natDegree_C, natDegree_pow_X_add_C] using hp
  have hfroot : aeval (ζ - 1) f = 0 := by
    simp [f, hpow]
  have hint : IsIntegral F (ζ - 1) := ⟨f, hfmonic, hfroot⟩
  have hfnat : f.natDegree = p := by
    dsimp [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simpa only [map_one] using natDegree_pow_X_add_C (R := F) p (1 : F)
    · have hpowdeg : ((X + 1 : F[X]) ^ p).natDegree = p := by
        simpa only [map_one] using natDegree_pow_X_add_C (R := F) p (1 : F)
      simpa only [natDegree_C, hpowdeg] using hp
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint) hfmonic (minpoly.dvd F (ζ - 1) hfroot)
    (by rw [hdegree, hfnat])).symm

theorem minpoly_sub_one_of_generator_degree_p
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E]
    (p : ℕ) (hp : 0 < p) (ζ : E) (ω : F)
    (hpow : ζ ^ p = algebraMap F E ω)
    (hgen : IntermediateField.adjoin F ({ζ - 1} : Set E) = ⊤)
    (hrank : Module.finrank F E = p) :
    minpoly F (ζ - 1) = (X + 1) ^ p - C ω := by
  have hint : IsIntegral F (ζ - 1) := IsIntegral.of_finite F _
  exact minpoly_sub_one_of_degree_p p hp ζ ω hpow
    ((natDegree_minpoly_of_generator (ζ - 1) hint hgen).trans hrank)

end NT0110RelativeStepPolynomial
/- END NT0110RelativeStepPolynomial -/

/- BEGIN NT0133CyclotomicEisensteinScratch (.workspace/tmp/nt0133/NT0133CyclotomicEisensteinScratch.lean) -/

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

#print axioms LeanNTBench.PAdicHodge.cyclotomicStepPolynomial_eisenstein
#print axioms LeanNTBench.PAdicHodge.cyclotomicStepPolynomial_root_derivative
#print axioms LeanNTBench.PAdicHodge.cyclotomicStepPolynomial_irreducible
#print axioms LeanNTBench.PAdicHodge.cyclotomicStepPolynomial_irreducible_fraction
#print axioms LeanNTBench.PAdicHodge.firstCyclotomic_eisenstein
#print axioms LeanNTBench.PAdicHodge.firstCyclotomic_eisenstein_of_irreducible
#print axioms LeanNTBench.PAdicHodge.firstCyclotomic_eisenstein_witt
#print axioms LeanNTBench.PAdicHodge.firstCyclotomic_irreducible_fraction_witt
#print axioms LeanNTBench.PAdicHodge.integral_mem_adjoin_of_eisenstein_uniformizer
#print axioms LeanNTBench.PAdicHodge.integral_mem_adjoin_of_eisenstein_witt
#print axioms LeanNTBench.PAdicHodge.trace_eq_zero_of_nontrivial_eigenvalue
#print axioms LeanNTBench.PAdicHodge.trace_adjoin_divisible_of_trace_powers
#print axioms LeanNTBench.PAdicHodge.trace_powers_divisible_of_cyclic_root
#print axioms LeanNTBench.PAdicHodge.normalizedTrace_integral_of_cyclic_eisenstein
#print axioms LeanNTBench.PAdicHodge.normalizedTrace_integral_of_cyclic_eisenstein_dvr
/- END NT0133CyclotomicEisensteinScratch -/

/- BEGIN NT0133EisensteinLocalScratch (.workspace/tmp/nt0133/NT0133EisensteinLocalScratch.lean) -/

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

#print axioms LeanNTBench.PAdicHodge.eisenstein_powerBasis_isLocal
#print axioms LeanNTBench.PAdicHodge.eisenstein_powerBasis_isDVR
#print axioms LeanNTBench.PAdicHodge.eisensteinIntegralClosurePowerBasis_gen
#print axioms LeanNTBench.PAdicHodge.eisenstein_integralClosure_isDVR
/- END NT0133EisensteinLocalScratch -/

/- BEGIN NT0110EisensteinUniformizer (.workspace/tmp/NT0110EisensteinUniformizer.lean) -/

open Polynomial

namespace LeanNTBench.PAdicHodge

theorem norm_isUnit_iff_of_finite_free
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S] (x : S) :
    IsUnit (Algebra.norm R x) ↔ IsUnit x := by
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det,
    Algebra.lmul_isUnit_iff]

theorem irreducible_of_mem_maximalIdeal_not_mem_sq
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R)
    (ha2 : a ∉ IsLocalRing.maximalIdeal R ^ 2) :
    Irreducible a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ha0 : a ≠ 0 := by
    intro h
    exact ha2 (by simp [h])
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    simp only [pow_zero, mul_one] at hu
    have hau : IsUnit a := hu ▸ u.isUnit
    exact (IsLocalRing.mem_maximalIdeal a).mp ha hau
  have hnle : n < 2 := by
    by_contra hn
    push Not at hn
    apply ha2
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine ⟨(u : R) * π ^ (n - 2), ?_⟩
    rw [hu]
    nth_rewrite 1 [show n = n - 2 + 2 by omega]
    rw [pow_add]
    ring
  have hn : n = 1 := by omega
  rw [hn, pow_one] at hu
  have hassoc : Associated a π := by
    rw [hu]
    exact associated_unit_mul_left π u u.isUnit
  exact hassoc.irreducible_iff.mpr hπ

theorem powerBasis_gen_irreducible_of_eisenstein_dvr
    {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (B : PowerBasis R S)
    (hE : (minpoly R B.gen).IsEisensteinAt
      (IsLocalRing.maximalIdeal R)) :
    Irreducible B.gen := by
  letI : Module.Finite R S := B.finite
  letI : Module.Free R S := Module.Free.of_basis B.basis
  have hc : Irreducible ((minpoly R B.gen).coeff 0) :=
    irreducible_of_mem_maximalIdeal_not_mem_sq
      (hE.mem (by
        rw [B.natDegree_minpoly]
        exact B.dim_pos)) hE.notMem
  have hnorm : Irreducible (Algebra.norm R B.gen) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    exact (associated_unit_mul_left _ _ (isUnit_neg_one.pow B.dim)).irreducible_iff.mpr hc
  letI : IsLocalHom (Algebra.norm R : S →* R) :=
    ⟨fun x hx => (norm_isUnit_iff_of_finite_free x).mp hx⟩
  exact hnorm.of_map

theorem eisensteinIntegralClosurePowerBasis_gen_irreducible
    {R F L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R] [Field F] [Field L]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (B : PowerBasis F L) (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt
      (IsLocalRing.maximalIdeal R)) :
    Irreducible (eisensteinIntegralClosurePowerBasis B hB hE).gen := by
  let BI := eisensteinIntegralClosurePowerBasis B hB hE
  letI : IsDiscreteValuationRing (integralClosure R L) :=
    eisenstein_integralClosure_isDVR B hB hE
  apply powerBasis_gen_irreducible_of_eisenstein_dvr BI
  have hmin : minpoly R BI.gen = minpoly R B.gen := by
    calc
      minpoly R BI.gen = minpoly R ((BI.gen : integralClosure R L) : L) :=
        (minpoly.algHom_eq (integralClosure R L).val Subtype.val_injective BI.gen).symm
      _ = minpoly R B.gen := by
        rw [eisensteinIntegralClosurePowerBasis_gen]
  simpa [hmin] using hE

end LeanNTBench.PAdicHodge
/- END NT0110EisensteinUniformizer -/

/- BEGIN NT0110ShiftedCyclicTrace (.workspace/tmp/NT0110ShiftedCyclicTrace.lean) -/

open scoped nonZeroDivisors

namespace LeanNTBench.PAdicHodge


theorem trace_shifted_powers_divisible_of_cyclic_root
    {R F E : Type*} [CommRing R] [Field F] [Field E]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [FiniteDimensional F E]
    (p : ℕ) [Fact p.Prime] (hrank : Module.finrank F E = p)
    (x : E) (β : R) (hxpow : x ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ x = ω • x) (j : ℕ) :
    ∃ c : R, Algebra.trace F E ((x - 1) ^ j) =
      (p : F) * algebraMap R F c := by
  classical
  have hp := trace_powers_divisible_of_cyclic_root
    p hrank x β hxpow ω hω γ hγ
  choose c hc using hp
  refine ⟨∑ k ∈ Finset.range (j + 1),
    (-1 : R) ^ (k + j) * (j.choose k : R) * c k, ?_⟩
  have hshift : (x - 1) ^ j = ∑ k ∈ Finset.range (j + 1),
      algebraMap R E ((-1 : R) ^ (k + j) * (j.choose k : R)) * x ^ k := by
    rw [sub_pow]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [hshift, map_sum, map_sum]
  simp_rw [show algebraMap R E ((-1 : R) ^ (_ + j) * (j.choose _ : R)) * x ^ _ =
      algebraMap R F ((-1 : R) ^ (_ + j) * (j.choose _ : R)) • x ^ _ by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R F E]]
  simp_rw [LinearMap.map_smul_of_tower, hc]
  simp_rw [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Algebra.smul_def]
  push_cast
  ring

/-- The cyclotomic trace-integrality lemma in the form matching the actual
Eisenstein generator: the power basis is generated by `x - 1`, while the
cyclic action scales `x`. -/
theorem normalizedTrace_integral_of_shifted_cyclic_eisenstein
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [IsFractionRing R F]
    [Algebra.IsSeparable F E]
    (π : R) (hπ : Prime π)
    (hfactor : ∀ d : R, d ≠ 0 → ∃ (n : ℕ) (u : Rˣ), d = π ^ n * u)
    (p : ℕ) [Fact p.Prime] (B : PowerBasis F E)
    (hrank : Module.finrank F E = p)
    (x : E) (hgen : B.gen = x - 1)
    (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    (β : R) (hxpow : x ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ x = ω • x)
    {z : E} (hz : IsIntegral R z) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  letI := B.finite
  have hzAdjoin := integral_mem_adjoin_of_eisenstein_uniformizer
    π hπ hfactor B hB hE hz
  rw [hgen] at hzAdjoin
  obtain ⟨c, hc⟩ := trace_adjoin_divisible_of_trace_powers p (x - 1)
    (trace_shifted_powers_divisible_of_cyclic_root
      p hrank x β hxpow ω hω γ hγ) hzAdjoin
  refine ⟨c, ?_⟩
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, hc, hrank]
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [smul_eq_mul, hp0]

theorem normalizedTrace_integral_of_shifted_cyclic_eisenstein_dvr
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R]
    [Field F] [Field E] [CharZero F]
    [Algebra R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] [IsFractionRing R F]
    [Algebra.IsSeparable F E]
    (π : R) (hπ : Irreducible π)
    (p : ℕ) [Fact p.Prime] (B : PowerBasis F E)
    (hrank : Module.finrank F E = p)
    (x : E) (hgen : B.gen = x - 1)
    (hB : IsIntegral R B.gen)
    (hE : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    (β : R) (hxpow : x ^ p = algebraMap R E β)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ x = ω • x)
    {z : E} (hz : IsIntegral R z) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  apply normalizedTrace_integral_of_shifted_cyclic_eisenstein
    π (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ)
    (fun d hd => by
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hπ
      exact ⟨n, u, by simpa [mul_comm] using hu⟩)
    p B hrank x hgen hB hE β hxpow ω hω γ hγ hz

end LeanNTBench.PAdicHodge
/- END NT0110ShiftedCyclicTrace -/

/- BEGIN NT0110RelativeEisensteinStep (.workspace/tmp/NT0110RelativeEisensteinStep.lean) -/

namespace LeanNTBench.PAdicHodge

open Polynomial

theorem relative_shifted_minpoly_eisenstein
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R] [Field F] [Field E]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    [FiniteDimensional F E]
    (p : ℕ) [Fact p.Prime]
    (x : E) (ζ : R)
    (hxpow : x ^ p = algebraMap R E ζ)
    (hgen : IntermediateField.adjoin F ({x - 1} : Set E) = ⊤)
    (hrank : Module.finrank F E = p)
    (hint : IsIntegral R (x - 1))
    (hπ : Irreducible (1 - ζ))
    (hpmem : (p : R) ∈ IsLocalRing.maximalIdeal R) :
    (minpoly R (x - 1)).IsEisensteinAt
      (IsLocalRing.maximalIdeal R) := by
  have hxpowF : x ^ p = algebraMap F E (algebraMap R F ζ) := by
    rw [← IsScalarTower.algebraMap_apply R F E]
    exact hxpow
  have hminF : minpoly F (x - 1) =
      (X + 1) ^ p - C (algebraMap R F ζ) :=
    NT0110RelativeStepPolynomial.minpoly_sub_one_of_generator_degree_p
      p (Fact.out : p.Prime).pos x (algebraMap R F ζ) hxpowF hgen hrank
  have hminR : minpoly R (x - 1) = (X + 1) ^ p - C ζ := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint] at hminF
    apply Polynomial.map_injective (algebraMap R F)
      (IsFractionRing.injective R F)
    simpa using hminF
  have hconst : 1 - ζ ∈ IsLocalRing.maximalIdeal R := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self _
  have hnotSq : 1 - ζ ∉ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro hdvd
    have hle : 2 ≤ 1 :=
      (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp
        (by simpa only [pow_one] using hdvd)
    omega
  rw [hminR]
  exact cyclotomicStepPolynomial_eisenstein p (Fact.out : p.Prime)
    (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top hpmem ζ hconst hnotSq

/-- The normalized trace preserves the lower integer ring in a degree-`p`
cyclotomic step. All hypotheses here are direct tower data: the shifted
generator, root power relation, primitive root action, and lower uniformizer. -/
theorem relative_cyclotomic_normalizedTrace_integral
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R] [Field F] [Field E] [CharZero F]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    [Algebra.IsSeparable F E]
    (p : ℕ) [Fact p.Prime]
    (B : PowerBasis F E) (x : E) (ζ : R)
    (hrank : Module.finrank F E = p)
    (hgen : B.gen = x - 1)
    (hxpow : x ^ p = algebraMap R E ζ)
    (hB : IsIntegral R B.gen)
    (hπ : Irreducible (1 - ζ))
    (hpmem : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (ω : F) (hω : IsPrimitiveRoot ω p)
    (γ : E ≃ₐ[F] E) (hγ : γ x = ω • x)
    {z : E} (hz : IsIntegral R z) :
    ∃ c : R, Algebra.normalizedTrace F E z = algebraMap R F c := by
  letI := B.finite
  have hadjoin : IntermediateField.adjoin F ({x - 1} : Set E) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact Algebra.IsAlgebraic.isAlgebraic (x - 1)) |>.mpr
    rw [← hgen]
    exact B.adjoin_gen_eq_top
  have hxint : IsIntegral R (x - 1) := by simpa [← hgen] using hB
  have hE := relative_shifted_minpoly_eisenstein p x ζ hxpow hadjoin
    hrank hxint hπ hpmem
  have hEB : (minpoly R B.gen).IsEisensteinAt (Ideal.span {1 - ζ}) := by
    rw [hgen, ← hπ.maximalIdeal_eq]
    exact hE
  apply normalizedTrace_integral_of_shifted_cyclic_eisenstein_dvr
    (1 - ζ) hπ p B hrank x hgen hB hEB ζ hxpow ω hω γ hγ hz

end LeanNTBench.PAdicHodge
/- END NT0110RelativeEisensteinStep -/

/- BEGIN NT0110QpLevelDVR (.workspace/tmp/NT0110QpLevelDVR.lean) -/

namespace NT0110QpLevelDVR

open scoped NNReal NormedField
open NT0110QpCyclotomicArithmetic.LocalStructure


theorem level_integer_dvr (p : ℕ) [Fact p.Prime] (n : ℕ) :
    letI : Valued (level p n) ℝ≥0 :=
      @NormedField.toValued (level p n) inferInstance (levelUltrametric p n)
    IsDiscreteValuationRing (Valued.integer (level p n)) := by
  letI : Valued (level p n) ℝ≥0 :=
    @NormedField.toValued (level p n) inferInstance (levelUltrametric p n)
  haveI : (Valued.v : Valuation (level p n) ℝ≥0).IsNontrivial := by
    apply (Valuation.isNontrivial_iff_exists_lt_one (Valued.v :
      Valuation (level p n) ℝ≥0)).mpr
    let x : level p n := algebraMap ℚ_[p] (level p n) p
    refine ⟨x, ?_, ?_⟩
    · dsimp [x]
      simpa only [map_zero] using (algebraMap ℚ_[p] (level p n)).injective.ne
        (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    · change ‖x‖₊ < 1
      apply NNReal.coe_lt_coe.mp
      dsimp [x]
      have heq : ‖algebraMap ℚ_[p] (level p n) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ :=
        norm_algebraMap' _ _
      rw [heq]
      exact Padic.norm_p_lt_one
  haveI : CompactSpace (Valued.integer (level p n)) := by
    have h : IsCompact {x : level p n | (Valued.v : Valuation (level p n) ℝ≥0) x ≤ 1} := by
      convert level_closed_unit_ball_compact p n using 1
      ext x
      simp only [Set.mem_setOf_eq, Metric.mem_closedBall]
      rw [show (Valued.v : Valuation (level p n) ℝ≥0) x = ‖x‖₊ from rfl,
        Subtype.dist_eq]
      change ‖x‖₊ ≤ 1 ↔ dist (x : PadicAlgCl p) 0 ≤ 1
      rw [dist_zero_right]
      exact_mod_cast Iff.rfl
    exact isCompact_iff_compactSpace.mp h
  exact @Valued.integer.isDiscreteValuationRing_of_compactSpace
    (level p n) ℝ≥0 inferInstance inferInstance
    (@NormedField.toValued (level p n) inferInstance (levelUltrametric p n))
    (inferInstance : (Valued.v : Valuation (level p n) ℝ≥0).IsNontrivial)
    (inferInstance : CompactSpace (Valued.integer (level p n)))

#print axioms NT0110QpLevelDVR.level_integer_dvr

end NT0110QpLevelDVR
/- END NT0110QpLevelDVR -/

/- BEGIN NT0110UnitBallIntegralClosure (.workspace/tmp/NT0110UnitBallIntegralClosure.lean) -/

namespace NT0110UnitBallIntegralClosure

open scoped NNReal NormedField

theorem isIntegral_of_norm_le_one_of_isIntegralClosure
    {R O E : Type*} [CommRing R] [CommRing O]
    [NontriviallyNormedField E] [IsUltrametricDist E]
    [Algebra R O] [Algebra O E] [Algebra R E] [IsScalarTower R O E]
    (hO : Valuation.Integers (NormedField.valuation (K := E)) O)
    (hIC : IsIntegralClosure O R E)
    (z : E) (hz : ‖z‖ ≤ 1) : IsIntegral R z := by
  have hz' : (NormedField.valuation (K := E)) z ≤ 1 := by
    change ‖z‖₊ ≤ 1
    exact_mod_cast hz
  obtain ⟨o, ho⟩ := hO.exists_of_le_one hz'
  exact (hIC.isIntegral_iff).mpr ⟨o, ho⟩

end NT0110UnitBallIntegralClosure

#print axioms NT0110UnitBallIntegralClosure.isIntegral_of_norm_le_one_of_isIntegralClosure
/- END NT0110UnitBallIntegralClosure -/

/- BEGIN BuildActualCyclotomicTrace (.workspace/tmp/BuildActualCyclotomicTrace.lean) -/

namespace NT0110BuildActualCyclotomicTrace

open Polynomial
open scoped NNReal NormedField
open NT0110QpCyclotomicArithmetic.LocalStructure


/-- At an actual finite Qp cyclotomic level, the ambient spectral norm's
unit ball is exactly integral over `ℤ_p`. This is the concrete bridge needed
before applying the Eisenstein normalized-trace theorem. -/
theorem level_norm_le_one_isIntegral_padicInt
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : level p n) (hz : ‖z‖ ≤ 1) :
    IsIntegral ℤ_[p] z := by
  have halg : IsAlgebraic ℚ_[p] z := Algebra.IsAlgebraic.isAlgebraic z
  have hsp : spectralNorm ℚ_[p] (level p n) z ≤ 1 := by
    simpa only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] z] using hz
  have hcoeffQ : ∀ i : ℕ, ‖(minpoly ℚ_[p] z).coeff i‖ ≤ 1 :=
    (spectralValue_le_one_iff (minpoly.monic halg.isIntegral)).mp hsp
  have hlifts : minpoly ℚ_[p] z ∈ Polynomial.lifts PadicInt.Coe.ringHom :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr (fun i =>
      ⟨⟨(minpoly ℚ_[p] z).coeff i, hcoeffQ i⟩, rfl⟩)
  obtain ⟨q, hq⟩ := hlifts
  have hqmonic : q.Monic := by
    have hmapped : (q.map PadicInt.Coe.ringHom).Monic := by
      change (Polynomial.mapRingHom PadicInt.Coe.ringHom q).Monic
      rw [hq]
      exact minpoly.monic halg.isIntegral
    apply PadicInt.ext
    change ((q.leadingCoeff : ℤ_[p]) : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p])
    calc
      ((q.leadingCoeff : ℤ_[p]) : ℚ_[p]) =
          (q.map (PadicInt.Coe.ringHom (p := p))).leadingCoeff := by
            symm
            exact @Polynomial.leadingCoeff_map_of_injective ℤ_[p] ℚ_[p]
              (inferInstance : Semiring ℤ_[p]) (inferInstance : Semiring ℚ_[p])
              (PadicInt.Coe.ringHom (p := p))
              (fun a b h => PadicInt.ext h) q
      _ = 1 := by
        show (q.map (PadicInt.Coe.ringHom (p := p))).leadingCoeff = 1
        exact hmapped
      _ = ((1 : ℤ_[p]) : ℚ_[p]) := rfl
  refine ⟨q, hqmonic, ?_⟩
  change Polynomial.eval₂ (algebraMap ℤ_[p] (level p n)) z q = 0
  have hmap : q.map PadicInt.Coe.ringHom = minpoly ℚ_[p] z := hq
  have htower : (algebraMap ℚ_[p] (level p n)).comp PadicInt.Coe.ringHom =
      algebraMap ℤ_[p] (level p n) := by
    apply RingHom.ext
    intro a
    change algebraMap ℚ_[p] (level p n) (algebraMap ℤ_[p] ℚ_[p] a) = _
    exact (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (level p n) a).symm
  rw [← htower, ← eval₂_map, hmap]
  exact minpoly.aeval ℚ_[p] z

end NT0110BuildActualCyclotomicTrace

namespace NT0110BuildActualCyclotomicTrace

open NT0110QpCyclotomicArithmetic.LocalStructure


noncomputable def levelInclusion (p : ℕ) [Fact p.Prime] (n : ℕ) :
    level p n →ₐ[ℚ_[p]] level p (n + 1) :=
  IntermediateField.inclusion (by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hx with rfl
    rw [← NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)]
    exact pow_mem
      (IntermediateField.subset_adjoin ℚ_[p]
        {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
        (Set.mem_singleton _)) p)

noncomputable instance levelStepAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (level p n) (level p (n + 1)) :=
  (levelInclusion p n).toAlgebra

instance levelStepScalarTower (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsScalarTower ℚ_[p] (level p n) (level p (n + 1)) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  rfl

instance levelStepFiniteDimensional (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional (level p n) (level p (n + 1)) :=
  Module.Finite.of_restrictScalars_finite ℚ_[p] (level p n) (level p (n + 1))

instance levelStepSeparable (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra.IsSeparable (level p n) (level p (n + 1)) := by
  infer_instance

noncomputable instance padicIntLevelAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra ℤ_[p] (level p n) :=
  ((algebraMap ℚ_[p] (level p n)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

instance padicIntLevelScalarTower (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsScalarTower ℤ_[p] ℚ_[p] (level p n) := IsScalarTower.of_algebraMap_eq' rfl

end NT0110BuildActualCyclotomicTrace

#print axioms NT0110BuildActualCyclotomicTrace.level_norm_le_one_isIntegral_padicInt
#print axioms NT0110BuildActualCyclotomicTrace.levelInclusion

namespace NT0110BuildActualCyclotomicTrace

open NT0110QpCyclotomicArithmetic.LocalStructure

noncomputable instance levelCyclotomic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsCyclotomicExtension {p ^ (n + 1)} ℚ_[p] (level p n) :=
  IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension
    (K := ℚ_[p])
    (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1))

noncomputable def levelAbsoluteSubOnePowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerBasis ℚ_[p] (level p n) :=
  let ζ : level p n :=
    ⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
      IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) := by
    apply IsPrimitiveRoot.of_map_of_injective
      (f := IntermediateField.val (level p n))
      (hf := Subtype.val_injective)
    exact NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1)
  hζ.subOnePowerBasis ℚ_[p]

@[simp] theorem levelAbsoluteSubOnePowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (levelAbsoluteSubOnePowerBasis p n).gen =
      (⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n) - 1 := by
  simp [levelAbsoluteSubOnePowerBasis]

end NT0110BuildActualCyclotomicTrace

namespace NT0110BuildActualCyclotomicTrace

open NT0110QpCyclotomicArithmetic.LocalStructure
open Polynomial


/-- The converse half of the actual level integer-ring identification. -/
theorem level_isIntegral_padicInt_norm_le_one
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : level p n) (hz : IsIntegral ℤ_[p] z) : ‖z‖ ≤ 1 := by
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hz
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] z]
  apply (spectralValue_le_one_iff (minpoly.monic
    (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)).mpr
  intro i
  have hc := congrArg (fun f : ℚ_[p][X] => f.coeff i) hmin
  change (minpoly ℚ_[p] z).coeff i = _ at hc
  simp only [coeff_map] at hc
  calc
    ‖(minpoly ℚ_[p] z).coeff i‖ =
        ‖algebraMap ℤ_[p] ℚ_[p] ((minpoly ℤ_[p] z).coeff i)‖ := congrArg norm hc
    _ = ‖(minpoly ℤ_[p] z).coeff i‖ := rfl
    _ ≤ 1 := PadicInt.norm_le_one _

/-- At each actual level, the spectral unit ball is exactly the integral
closure of `ℤ_p`. -/
theorem level_norm_le_one_iff_isIntegral_padicInt
    (p : ℕ) [Fact p.Prime] (n : ℕ) (z : level p n) :
    ‖z‖ ≤ 1 ↔ IsIntegral ℤ_[p] z :=
  ⟨level_norm_le_one_isIntegral_padicInt p n z,
    level_isIntegral_padicInt_norm_le_one p n z⟩

end NT0110BuildActualCyclotomicTrace

#print axioms NT0110BuildActualCyclotomicTrace.level_norm_le_one_iff_isIntegral_padicInt
/- END BuildActualCyclotomicTrace -/

/- BEGIN NT0110CoherentTowerTraceH0 (.workspace/tmp/NT0110CoherentTowerTraceH0.lean) -/

namespace NT0110CoherentTowerTraceH0

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace


private theorem NT0110CoherentTowerTraceH0_level_step_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    level p n ≤ level p (n + 1) := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases hx with rfl
  rw [← NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)]
  exact pow_mem
    (IntermediateField.subset_adjoin ℚ_[p]
      {NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2)}
      (Set.mem_singleton _)) p

/-- The concrete cyclotomic fields form an increasing tower inside the single
ambient field `PadicAlgCl p`. -/
theorem level_mono (p : ℕ) [Fact p.Prime] {n m : ℕ} (h : n ≤ m) :
    level p n ≤ level p m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
      exact ih.trans (NT0110CoherentTowerTraceH0_level_step_le p m)

/-- The canonical inclusion between any two finite levels.  Its underlying
map is literally inclusion in the common algebraic closure. -/
noncomputable def levelInclusionOfLE (p : ℕ) [Fact p.Prime]
    {n m : ℕ} (h : n ≤ m) : level p n →ₐ[ℚ_[p]] level p m :=
  IntermediateField.inclusion (level_mono p h)

private noncomputable instance arbitraryLevelIntegral (p : ℕ) [Fact p.Prime]
    {n m : ℕ} (h : n ≤ m) :
    letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
    Algebra.IsIntegral (level p n) (level p m) := by
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
  letI : IsScalarTower ℚ_[p] (level p n) (level p m) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    rfl
  exact Algebra.IsIntegral.tower_top ℚ_[p]

/-- The normalized trace projector from a higher finite cyclotomic level onto
a lower one, regarded as an endomorphism of the higher level. -/
noncomputable def towerProjector (p : ℕ) [Fact p.Prime]
    {n m : ℕ} (h : n ≤ m) : level p m →+ level p m := by
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
  exact ((Algebra.linearMap (level p n) (level p m)).comp
    (Algebra.normalizedTrace (level p n) (level p m))).toAddMonoidHom

@[simp] theorem towerProjector_apply (p : ℕ) [Fact p.Prime]
    {n m : ℕ} (h : n ≤ m) (x : level p m) :
    towerProjector p h x = by
      letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
      exact algebraMap (level p n) (level p m)
        (Algebra.normalizedTrace (level p n) (level p m) x) := rfl

/-- Normalized trace is coherent in three concrete cyclotomic levels.  This is
the finite-level identity needed to compose the consecutive projectors. -/
theorem normalizedTrace_coherent (p : ℕ) [Fact p.Prime]
    {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (x : level p k) :
    letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p hnm).toAlgebra
    letI : Algebra (level p m) (level p k) := (levelInclusionOfLE p hmk).toAlgebra
    letI : Algebra (level p n) (level p k) :=
      (levelInclusionOfLE p (hnm.trans hmk)).toAlgebra
    Algebra.normalizedTrace (level p n) (level p m)
        (Algebra.normalizedTrace (level p m) (level p k) x) =
      Algebra.normalizedTrace (level p n) (level p k) x := by
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p hnm).toAlgebra
  letI : Algebra (level p m) (level p k) := (levelInclusionOfLE p hmk).toAlgebra
  letI : Algebra (level p n) (level p k) :=
    (levelInclusionOfLE p (hnm.trans hmk)).toAlgebra
  letI : IsScalarTower (level p n) (level p m) (level p k) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply Subtype.ext
    rfl
  exact Algebra.normalizedTrace_trans_apply (level p n) (level p m) (level p k) x

/-- Applying the upper trace and then the lower projector is the direct
projector from the top level.  All maps here are the actual maps between the
chosen cyclotomic subfields of `PadicAlgCl p`. -/
theorem towerProjector_coherent (p : ℕ) [Fact p.Prime]
    {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (x : level p k) :
    letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p hnm).toAlgebra
    letI : Algebra (level p m) (level p k) := (levelInclusionOfLE p hmk).toAlgebra
    letI : Algebra (level p n) (level p k) :=
      (levelInclusionOfLE p (hnm.trans hmk)).toAlgebra
    algebraMap (level p m) (level p k)
        (algebraMap (level p n) (level p m)
          (Algebra.normalizedTrace (level p n) (level p m)
            (Algebra.normalizedTrace (level p m) (level p k) x))) =
      towerProjector p (hnm.trans hmk) x := by
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p hnm).toAlgebra
  letI : Algebra (level p m) (level p k) := (levelInclusionOfLE p hmk).toAlgebra
  letI : Algebra (level p n) (level p k) :=
    (levelInclusionOfLE p (hnm.trans hmk)).toAlgebra
  rw [normalizedTrace_coherent p hnm hmk x]
  apply Subtype.ext
  rfl

end NT0110CoherentTowerTraceH0

#print axioms NT0110CoherentTowerTraceH0.normalizedTrace_coherent
#print axioms NT0110CoherentTowerTraceH0.towerProjector_coherent
/- END NT0110CoherentTowerTraceH0 -/

/- BEGIN NT0110RelativeCyclicTraceAction (.workspace/tmp/NT0110RelativeCyclicTraceAction.lean) -/

namespace NT0110RelativeCyclicTraceAction

set_option autoImplicit false

/-- A ring automorphism commuting with a generator also commutes with every
nonnegative iterate of that generator. -/
theorem commute_iterate
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (tau : E ≃ₐ[F] E) (gamma : E ≃+* E)
    (hcomm : ∀ x : E, gamma (tau x) = tau (gamma x)) :
    ∀ (n : ℕ) (x : E), gamma ((tau ^ n) x) = (tau ^ n) (gamma x) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      intro x
      rw [pow_succ]
      change gamma ((tau ^ n) (tau x)) = (tau ^ n) (tau (gamma x))
      rw [ih, hcomm]

/-- A ring automorphism that centralizes the relative Galois group commutes
with the normalized trace projection, even if it acts nontrivially on the
lower field. -/
theorem normalizedTrace_commutes_of_centralizer
    {F E : Type*} [Field F] [Field E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (gamma : E ≃+* E)
    (hcentral : ∀ sigma : E ≃ₐ[F] E, ∀ x : E,
      gamma (sigma x) = sigma (gamma x))
    (x : E) :
    gamma (algebraMap F E (Algebra.normalizedTrace F E x)) =
      algebraMap F E (Algebra.normalizedTrace F E (gamma x)) := by
  classical
  let d := Module.finrank F E
  have hnormalized (y : E) :
      algebraMap F E (Algebra.normalizedTrace F E y) =
        (d : E)⁻¹ * algebraMap F E (Algebra.trace F E y) := by
    dsimp [d]
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply]
    simp only [Algebra.smul_def, map_mul, map_inv₀, map_natCast]
  rw [hnormalized, hnormalized, map_mul, map_inv₀, map_natCast]
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun sigma _ => hcentral sigma x)

/-- In a cyclic relative Galois extension it is enough to check that the
ambient action commutes with one chosen generator.  Consequently it commutes
with the relative normalized trace projection. -/
theorem normalizedTrace_commutes_of_cyclic_generator
    {F E : Type*} [Field F] [Field E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (tau : E ≃ₐ[F] E)
    (enum : Fin (Module.finrank F E) ≃ (E ≃ₐ[F] E))
    (henum : ∀ i : Fin (Module.finrank F E), enum i = tau ^ i.val)
    (gamma : E ≃+* E)
    (hcomm : ∀ x : E, gamma (tau x) = tau (gamma x))
    (x : E) :
    gamma (algebraMap F E (Algebra.normalizedTrace F E x)) =
      algebraMap F E (Algebra.normalizedTrace F E (gamma x)) := by
  apply normalizedTrace_commutes_of_centralizer gamma
  intro sigma y
  obtain ⟨i, rfl⟩ := enum.surjective sigma
  rw [henum]
  exact commute_iterate tau gamma hcomm i.val y

end NT0110RelativeCyclicTraceAction

#print axioms NT0110RelativeCyclicTraceAction.normalizedTrace_commutes_of_cyclic_generator
/- END NT0110RelativeCyclicTraceAction -/

/- BEGIN NT0133TateSenInduction (.workspace/tmp/nt0133/NT0133TateSenInduction.lean) -/

namespace LeanNTBench.PAdicHodge

/-- The numerical part of Tate--Sen induction: errors of size `exp (b*q^m)`
at successive levels have a level-independent accumulated bound. -/
theorem tateSen_recurrence_uniform
    (A b q : ℝ) (n : ℕ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : ℕ,
      Nat.recOn k (0 : ℝ)
        (fun j C => max A (C * Real.exp (b * q ^ (n + j)))) ≤
      A * Real.exp (b * q ^ n * (1 - q)⁻¹) := by
  let C : ℕ → ℝ := fun k => Nat.recOn k (0 : ℝ)
    (fun j D => max A (D * Real.exp (b * q ^ (n + j))))
  have hpartial : ∀ k : ℕ,
      C k ≤ A * Real.exp (b * ∑ j ∈ Finset.range k, q ^ (n + j)) := by
    intro k
    induction k with
    | zero => simp [C, hA]
    | succ k ih =>
        have hsum : 0 ≤ b * ∑ j ∈ Finset.range k, q ^ (n + j) := by
          apply mul_nonneg hb
          exact Finset.sum_nonneg fun j _ => pow_nonneg hq0.le _
        have hAstep : A ≤ A * Real.exp
            (b * ∑ j ∈ Finset.range (k + 1), q ^ (n + j)) := by
          have hsum' : 0 ≤ b * ∑ j ∈ Finset.range (k + 1), q ^ (n + j) := by
            apply mul_nonneg hb
            exact Finset.sum_nonneg fun j _ => pow_nonneg hq0.le _
          exact le_mul_of_one_le_right hA (Real.one_le_exp hsum')
        have hmul : C k * Real.exp (b * q ^ (n + k)) ≤
            A * Real.exp (b * ∑ j ∈ Finset.range (k + 1), q ^ (n + j)) := by
          rw [Finset.sum_range_succ, mul_add, Real.exp_add]
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        change max A (C k * Real.exp (b * q ^ (n + k))) ≤ _
        exact max_le hAstep hmul
  intro k
  have hgeom : (∑ j ∈ Finset.range k, q ^ (n + j)) ≤
      q ^ n * (1 - q)⁻¹ := by
    calc
      _ = q ^ n * (∑ j ∈ Finset.range k, q ^ j) := by
        simp_rw [pow_add]
        rw [Finset.mul_sum]
      _ ≤ q ^ n * (1 - q)⁻¹ := by
        have hpartialgeom : (∑ j ∈ Finset.range k, q ^ j) ≤ (1 - q)⁻¹ := by
          rw [geom_sum_eq hq1.ne k]
          have hform : (q ^ k - 1) / (q - 1) =
              (1 - q ^ k) * (1 - q)⁻¹ := by
            rw [← div_eq_mul_inv]
            simpa only [neg_sub] using
              (neg_div_neg_eq (1 - q ^ k) (1 - q))
          rw [hform]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right
              (sub_le_self 1 (pow_nonneg hq0.le k))
              (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
        exact mul_le_mul_of_nonneg_left hpartialgeom (pow_nonneg hq0.le _)
  change C k ≤ _
  exact (hpartial k).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgeom hb)) hA)

/-- The finite-level induction in Tate--Sen's proof, stated for a fixed
ambient ultrametric Banach space. `P m` is normalized trace from level `m+1`
to `m`, while `R` is the compatible trace projector to the chosen base level.
The hypotheses `hstep` and `hmove` are the precise arithmetic inputs supplied
by the different; the induction itself does not assume the final gap bound. -/
theorem tateSen_finite_level_induction
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (B : ℕ → ℝ)
    (hBn : ∀ m, 0 ≤ B m)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hmove : ∀ m, ∀ x ∈ level (m + 1),
      ‖γ (P m x) - P m x‖ ≤ B m * ‖γ x - x‖) :
    ∀ m ≥ n, ∀ x ∈ level m,
      ‖x - R x‖ ≤
        (Nat.recOn (m - n) (0 : ℝ)
          (fun j C => max A (C * B (n + j)))) * ‖γ x - x‖ := by
  intro m hmn
  induction m, hmn using Nat.le_induction with
  | base =>
      intro x hx
      simp [hbase x hx]
  | succ m hmn ih =>
      intro x hx
      let y := P m x
      have hy : y ∈ level m := hdown m x hx
      have hR : R y = R x := hcompat m x hx
      have htriangle : ‖x - R x‖ ≤ max ‖x - y‖ ‖y - R y‖ := by
        simpa only [hR, sub_add_sub_cancel] using
          (IsUltrametricDist.norm_add_le_max (x - y) (y - R y))
      have hfirst : ‖x - y‖ ≤ A * ‖γ x - x‖ := hstep m x hx
      have hsecond : ‖y - R y‖ ≤
          (Nat.recOn (m - n) (0 : ℝ)
            (fun j C => max A (C * B (n + j)))) *
            (B m * ‖γ x - x‖) :=
        (ih y hy).trans
          (mul_le_mul_of_nonneg_left (hmove m x hx) (by
            induction m - n with
            | zero => simp
            | succ j ihj => exact le_max_of_le_right (mul_nonneg ihj (hBn _))))
      have hdiff : m + 1 - n = (m - n) + 1 := by omega
      rw [hdiff]
      change ‖x - R x‖ ≤
        (max A ((Nat.recOn (m - n) (0 : ℝ)
          (fun j C => max A (C * B (n + j)))) * B (n + (m - n)))) * ‖γ x - x‖
      calc
        ‖x - R x‖ ≤ max ‖x - y‖ ‖y - R y‖ := htriangle
        _ ≤ max (A * ‖γ x - x‖)
            (((Nat.recOn (m - n) (0 : ℝ)
              (fun j C => max A (C * B (n + j)))) * B m) * ‖γ x - x‖) := by
                exact max_le_max hfirst (by simpa only [mul_assoc] using hsecond)
        _ = (max A ((Nat.recOn (m - n) (0 : ℝ)
              (fun j C => max A (C * B (n + j)))) * B m)) * ‖γ x - x‖ := by
                exact (max_mul_of_nonneg A _ (norm_nonneg _)).symm
        _ = _ := by
            have hm : n + (m - n) = m := by omega
            rw [hm]

/-- The uniform finite-tower form of the Tate--Sen trace-gap induction. -/
theorem tateSen_finite_tower_uniform
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A b q : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hq0 : 0 < q) (hq1 : q < 1)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hmove : ∀ m, ∀ x ∈ level (m + 1),
      ‖γ (P m x) - P m x‖ ≤
        Real.exp (b * q ^ m) * ‖γ x - x‖) :
    ∀ m ≥ n, ∀ x ∈ level m,
      ‖x - R x‖ ≤
        (A * Real.exp (b * q ^ n * (1 - q)⁻¹)) * ‖γ x - x‖ := by
  intro m hmn x hx
  have hfinite := tateSen_finite_level_induction level R P γ n A
    (fun j => Real.exp (b * q ^ j))
    (fun j => (Real.exp_pos _).le) hbase hdown hcompat hstep hmove m hmn x hx
  exact hfinite.trans
    (mul_le_mul_of_nonneg_right
      (tateSen_recurrence_uniform A b q n hA hb hq0 hq1 (m - n))
      (norm_nonneg _))

/-- On the trace-zero complement, the same uniform bound is the required
inverse estimate for `γ - 1`. -/
theorem tateSen_finite_tower_traceZero_gap
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A b q : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hq0 : 0 < q) (hq1 : q < 1)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hmove : ∀ m, ∀ x ∈ level (m + 1),
      ‖γ (P m x) - P m x‖ ≤
        Real.exp (b * q ^ m) * ‖γ x - x‖) :
    ∀ m ≥ n, ∀ x ∈ level m, R x = 0 →
      ‖x‖ ≤ (A * Real.exp (b * q ^ n * (1 - q)⁻¹)) * ‖γ x - x‖ := by
  intro m hmn x hx hzero
  simpa only [hzero, sub_zero] using
    tateSen_finite_tower_uniform level R P γ n A b q hA hb hq0 hq1
      hbase hdown hcompat hstep hmove m hmn x hx

end LeanNTBench.PAdicHodge

#print axioms LeanNTBench.PAdicHodge.tateSen_recurrence_uniform
#print axioms LeanNTBench.PAdicHodge.tateSen_finite_level_induction
#print axioms LeanNTBench.PAdicHodge.tateSen_finite_tower_uniform
#print axioms LeanNTBench.PAdicHodge.tateSen_finite_tower_traceZero_gap
/- END NT0133TateSenInduction -/

/- BEGIN NT0133TraceStepScratch (.workspace/tmp/nt0133/NT0133TraceStepScratch.lean) -/

namespace LeanNTBench.PAdicHodge

private theorem NT0133TraceStepScratch_norm_finset_sum_le {E ι : Type*}
    [NormedAddCommGroup E] [IsUltrametricDist E] [DecidableEq ι]
    (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private theorem NT0133TraceStepScratch_isometry_iterate {E : Type*} [NormedAddCommGroup E]
    (γ : E ≃+ E) (hγ : Isometry γ) (i : ℕ) :
    Isometry (γ ^ i : E ≃+ E) := by
  induction i with
  | zero => simpa using isometry_id
  | succ i ih =>
    simpa [pow_succ, Equiv.Perm.mul_apply] using ih.comp hγ

private theorem NT0133TraceStepScratch_norm_sub_iterate_le {E : Type*}
    [NormedAddCommGroup E] [IsUltrametricDist E]
    (γ : E ≃+ E) (hγ : Isometry γ) (i : ℕ) (x : E) :
    ‖x - (γ ^ i) x‖ ≤ ‖x - γ x‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : ‖(γ ^ i) x - (γ ^ (i + 1)) x‖ = ‖x - γ x‖ := by
      rw [pow_succ]
      change ‖(γ ^ i) x - (γ ^ i) (γ x)‖ = _
      simpa only [dist_eq_norm] using (NT0133TraceStepScratch_isometry_iterate γ hγ i).dist_eq x (γ x)
    calc
      ‖x - (γ ^ (i + 1)) x‖ ≤
          max ‖x - (γ ^ i) x‖ ‖(γ ^ i) x - (γ ^ (i + 1)) x‖ := by
            simpa only [sub_add_sub_cancel] using
              (IsUltrametricDist.norm_add_le_max
                (x - (γ ^ i) x) ((γ ^ i) x - (γ ^ (i + 1)) x))
      _ ≤ ‖x - γ x‖ := by rw [hstep]; exact max_le ih le_rfl

/-- The elementary cyclic trace estimate used in the TS3 induction.
The sum becomes the field trace once `γ` generates a cyclic Galois step. -/
theorem norm_nsmul_sub_orbitSum_le {E : Type*}
    [NormedAddCommGroup E] [IsUltrametricDist E]
    (γ : E ≃+ E) (hγ : Isometry γ) (p : ℕ) (x : E) :
    ‖p • x - ∑ i ∈ Finset.range p, (γ ^ i) x‖ ≤ ‖γ x - x‖ := by
  have hp : p • x = ∑ _i ∈ Finset.range p, x := by simp
  rw [hp, ← Finset.sum_sub_distrib]
  apply NT0133TraceStepScratch_norm_finset_sum_le
  · exact norm_nonneg _
  · intro i _
    simpa only [norm_sub_rev] using NT0133TraceStepScratch_norm_sub_iterate_le γ hγ i x

/-- The first estimate in the normalized-trace induction for an actual
cyclic Galois extension, expressed using Mathlib's field trace. -/
theorem norm_natCast_sub_galoisTrace_le
    {F E : Type*} [Field F] [NontriviallyNormedField E]
    [IsUltrametricDist E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (p : ℕ) (γ : E ≃ₐ[F] E) (hγ : Isometry γ)
    (e : Fin p ≃ (E ≃ₐ[F] E)) (he : ∀ i : Fin p, e i = γ ^ i.val)
    (x : E) :
    ‖(p : E) * x - algebraMap F E (Algebra.trace F E x)‖ ≤ ‖γ x - x‖ := by
  let f : ℕ → E := fun i => (γ ^ i) x
  have htrace : algebraMap F E (Algebra.trace F E x) =
      ∑ i : Fin p, f i.val := by
    rw [trace_eq_sum_automorphisms]
    rw [← Finset.sum_equiv e]
    · intro i
      simp
    · intro i _
      exact congrArg (fun u : E ≃ₐ[F] E => u x) (he i).symm
  rw [htrace, Fin.sum_univ_eq_sum_range f p]
  have hpow (i : ℕ) : ((γ.toAddEquiv ^ i) x) = (γ ^ i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ']
      exact congrArg γ ih
  simpa only [f, hpow, nsmul_eq_mul, Nat.cast_smul_eq_nsmul] using
    (norm_nsmul_sub_orbitSum_le γ.toAddEquiv hγ p x)

/-- A degree-`p` cyclotomic step's normalized trace approximation bound.
The remaining TS3 input is the ramification estimate on the different. -/
theorem norm_sub_normalizedGaloisTrace_le
    {F E : Type*} [Field F] [NontriviallyNormedField E]
    [IsUltrametricDist E] [CharZero E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (p : ℕ) (hp : 0 < p) (γ : E ≃ₐ[F] E) (hγ : Isometry γ)
    (e : Fin p ≃ (E ≃ₐ[F] E)) (he : ∀ i : Fin p, e i = γ ^ i.val)
    (x : E) :
    ‖x - (p : E)⁻¹ * algebraMap F E (Algebra.trace F E x)‖ ≤
      ‖(p : E)‖⁻¹ * ‖γ x - x‖ := by
  have hp0 : (p : E) ≠ 0 := by exact_mod_cast hp.ne'
  have hrewrite : x - (p : E)⁻¹ * algebraMap F E (Algebra.trace F E x) =
      (p : E)⁻¹ * ((p : E) * x - algebraMap F E (Algebra.trace F E x)) := by
    field_simp
  rw [hrewrite, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left
    (norm_natCast_sub_galoisTrace_le p γ hγ e he x)
    (inv_nonneg.mpr (norm_nonneg _))

theorem norm_sub_normalizedTrace_le
    {F E : Type*} [Field F] [NontriviallyNormedField E]
    [IsUltrametricDist E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (p : ℕ) (hp : 0 < p) (hrank : Module.finrank F E = p)
    (γ : E ≃ₐ[F] E) (hγ : Isometry γ)
    (e : Fin p ≃ (E ≃ₐ[F] E)) (he : ∀ i : Fin p, e i = γ ^ i.val)
    (x : E) :
    ‖x - algebraMap F E (Algebra.normalizedTrace F E x)‖ ≤
      ‖(p : E)‖⁻¹ * ‖γ x - x‖ := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, hrank]
  change ‖x - algebraMap F E ((p : F)⁻¹ * Algebra.trace F E x)‖ ≤ _
  rw [map_mul, map_inv₀, map_natCast]
  exact norm_sub_normalizedGaloisTrace_le p hp γ hγ e he x

end LeanNTBench.PAdicHodge

#print axioms LeanNTBench.PAdicHodge.norm_nsmul_sub_orbitSum_le
#print axioms LeanNTBench.PAdicHodge.norm_natCast_sub_galoisTrace_le
#print axioms LeanNTBench.PAdicHodge.norm_sub_normalizedGaloisTrace_le
#print axioms LeanNTBench.PAdicHodge.norm_sub_normalizedTrace_le
/- END NT0133TraceStepScratch -/

/- BEGIN NT0110QpTrace (.workspace/tmp/NT0110QpTrace.lean) -/

namespace NT0110QpTrace


/-- A cyclic Galois step has the exact uniform step constant `‖p‖⁻¹`.
The remaining norm contractivity of the projection follows from the
integral normalized-trace calculation for a cyclotomic Eisenstein step. -/
theorem cyclic_step_bound
    {F E : Type*} [Field F] [NontriviallyNormedField E]
    [IsUltrametricDist E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (p : ℕ) (hp : 0 < p) (hrank : Module.finrank F E = p)
    (γ : E ≃ₐ[F] E) (hγ : Isometry γ)
    (e : Fin p ≃ (E ≃ₐ[F] E)) (he : ∀ i : Fin p, e i = γ ^ i.val)
    (x : E) :
    ‖x - algebraMap F E (Algebra.normalizedTrace F E x)‖ ≤
      ‖(p : E)‖⁻¹ * ‖γ x - x‖ :=
  LeanNTBench.PAdicHodge.norm_sub_normalizedTrace_le
    p hp hrank γ hγ e he x

/-- A finite Galois automorphism commutes with the normalized-trace
projection. This is the action compatibility required in the induction. -/
theorem cyclic_step_projection_commutes
    {F E : Type*} [Field F] [Field E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (γ : E ≃ₐ[F] E) (x : E) :
    γ (algebraMap F E (Algebra.normalizedTrace F E x)) =
      algebraMap F E (Algebra.normalizedTrace F E (γ x)) := by
  have hn := Algebra.normalizedTrace_map F E γ x
  change Algebra.normalizedTrace F E (γ x) =
      Algebra.normalizedTrace F E x at hn
  rw [γ.commutes, hn]

/-- A global automorphism commuting with the relative Galois group also
commutes with normalized trace, even when it moves the lower layer. -/
theorem normalizedTrace_commutes_of_centralizer
    {F E : Type*} [Field F] [Field E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (γ : E ≃+* E)
    (hcentral : ∀ σ : E ≃ₐ[F] E, ∀ x : E, γ (σ x) = σ (γ x))
    (x : E) :
    γ (algebraMap F E (Algebra.normalizedTrace F E x)) =
      algebraMap F E (Algebra.normalizedTrace F E (γ x)) := by
  classical
  let d := Module.finrank F E
  have hn (y : E) :
      algebraMap F E (Algebra.normalizedTrace F E y) =
        (d : E)⁻¹ * algebraMap F E (Algebra.trace F E y) := by
    dsimp [d]
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply]
    simp only [Algebra.smul_def, map_mul, map_inv₀, map_natCast]
  rw [hn, hn, map_mul, map_inv₀, map_natCast]
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  rw [map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun σ _ => hcentral σ x)

/-- The Eisenstein computation supplies the unit-ball trace estimate for a
cyclic cyclotomic step. The norm/integrality equivalences are the canonical
valuation-ring properties of the chosen p-adic layer. -/
theorem cyclic_eisenstein_trace_unit_ball
    {R F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDiscreteValuationRing R]
    [NontriviallyNormedField F] [NontriviallyNormedField E] [CharZero F]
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
    (hint : ∀ z : E, ‖z‖ ≤ 1 → IsIntegral R z)
    (hcoeff : ∀ c : R, ‖algebraMap R F c‖ ≤ 1)
    (hiso : ∀ a : F, ‖algebraMap F E a‖ = ‖a‖)
    (z : E) (hz : ‖z‖ ≤ 1) :
    ‖algebraMap F E (Algebra.normalizedTrace F E z)‖ ≤ 1 := by
  obtain ⟨c, hc⟩ :=
    LeanNTBench.PAdicHodge.normalizedTrace_integral_of_cyclic_eisenstein_dvr
      π hπ p B hrank hB hE β hxpow ω hω γ hγ (hint z hz)
  rw [hc, hiso]
  exact hcoeff c

/-- A unit-ball estimate gives the correct operator bound after rounding by
a base-layer scalar. In the cyclotomic tower this scalar is a uniformizer,
and the resulting factors tend geometrically to one. -/
theorem projection_norm_le_of_unit_ball_and_rounding
    {F E : Type*} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [NormedAlgebra F E]
    (P : E →ₗ[F] E) (B : ℝ)
    (hunit : ∀ z : E, ‖z‖ ≤ 1 → ‖P z‖ ≤ 1)
    (hround : ∀ z : E, z ≠ 0 →
      ∃ a : F, a ≠ 0 ∧ ‖z‖ ≤ ‖a‖ ∧ ‖a‖ ≤ B * ‖z‖)
    (z : E) : ‖P z‖ ≤ B * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨a, ha, hza, haz⟩ := hround z hz
  have haNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hscaled : ‖a⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖a‖⁻¹ * ‖z‖ ≤ ‖a‖⁻¹ * ‖a‖ :=
        mul_le_mul_of_nonneg_left hza (inv_nonneg.mpr haNorm.le)
      _ = 1 := inv_mul_cancel₀ haNorm.ne'
  have hp := hunit (a⁻¹ • z) hscaled
  rw [map_smul, norm_smul, norm_inv] at hp
  calc
    ‖P z‖ = ‖a‖ * (‖a‖⁻¹ * ‖P z‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ haNorm.ne', one_mul]
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hp haNorm.le
    _ = ‖a‖ := mul_one _
    _ ≤ B * ‖z‖ := haz

/-- Passing from a global cyclotomic generator to the power generating one
relative degree-`p` step does not enlarge displacement. -/
private theorem NT0110QpTrace_isometry_pow
    {E : Type*} [NormedAddCommGroup E]
    (γ : E ≃+ E) (hγ : Isometry γ) (k : ℕ) :
    Isometry (γ ^ k : E ≃+ E) := by
  induction k with
  | zero => simpa using isometry_id
  | succ k ih =>
      simpa [pow_succ, Equiv.Perm.mul_apply] using ih.comp hγ

theorem norm_sub_isometric_iterate_le
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (γ : E ≃+ E) (hγ : Isometry γ) (k : ℕ) (x : E) :
    ‖x - (γ ^ k) x‖ ≤ ‖x - γ x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : ‖(γ ^ k) x - (γ ^ (k + 1)) x‖ = ‖x - γ x‖ := by
        rw [pow_succ]
        change ‖(γ ^ k) x - (γ ^ k) (γ x)‖ = _
        simpa only [dist_eq_norm] using (NT0110QpTrace_isometry_pow γ hγ k).dist_eq x (γ x)
      calc
        ‖x - (γ ^ (k + 1)) x‖ ≤
            max ‖x - (γ ^ k) x‖ ‖(γ ^ k) x - (γ ^ (k + 1)) x‖ := by
          simpa only [sub_add_sub_cancel] using
            (IsUltrametricDist.norm_add_le_max
              (x - (γ ^ k) x) ((γ ^ k) x - (γ ^ (k + 1)) x))
        _ ≤ ‖x - γ x‖ := by rw [hstep]; exact max_le ih le_rfl

/-- Contractive trace projections make the Tate--Sen constant independent of
the height in a cyclotomic tower. The arithmetic input at each step is the
cyclic degree-`p` estimate and integrality of normalized trace. -/
theorem uniform_tower_gap_of_contracting_projections
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hcomm : ∀ m x, γ (P m x) = P m (γ x))
    (hcontract : ∀ m x, ‖P m x‖ ≤ ‖x‖) :
    ∀ m ≥ n, ∀ x ∈ level m,
      ‖x - R x‖ ≤ A * ‖γ x - x‖ := by
  have hmove : ∀ m, ∀ x ∈ level (m + 1),
      ‖γ (P m x) - P m x‖ ≤ ‖γ x - x‖ := by
    intro m x _
    rw [hcomm, ← map_sub]
    exact hcontract m _
  have h := LeanNTBench.PAdicHodge.tateSen_finite_tower_uniform
    level R P γ n A 0 (1 / 2) hA (le_refl 0)
    (by norm_num) (by norm_num) hbase hdown hcompat hstep
    (by intro m x hx; simpa using hmove m x hx)
  intro m hm x hx
  simpa using h m hm x hx

end NT0110QpTrace
/- END NT0110QpTrace -/

/- BEGIN NT0110ActualCyclicTraceAction (.workspace/tmp/NT0110ActualCyclicTraceAction.lean) -/

namespace NT0110ActualTraceInstantiation

open Polynomial
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace


noncomputable def lowerRoot (p : ℕ) [Fact p.Prime] (n : ℕ) : level p n :=
  ⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
    IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩

noncomputable def upperRoot (p : ℕ) [Fact p.Prime] (n : ℕ) : level p (n + 1) :=
  ⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 2),
    IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩

noncomputable def relativePrimitiveRoot (p : ℕ) [Fact p.Prime] (n : ℕ) : level p n :=
  lowerRoot p n ^ (p ^ n)

@[simp] theorem upperRoot_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    upperRoot p n ^ p = algebraMap (level p n) (level p (n + 1)) (lowerRoot p n) := by
  apply Subtype.ext
  exact NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)

theorem relativePrimitiveRoot_primitive (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsPrimitiveRoot (relativePrimitiveRoot p n) p := by
  have h := (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1)).pow
    (a := p ^ n) (b := p) (pow_pos (Fact.out : p.Prime).pos (n + 1))
    (show p ^ (n + 1) = p ^ n * p by rw [pow_succ])
  apply IsPrimitiveRoot.of_map_of_injective
    (f := IntermediateField.val (level p n)) (hf := Subtype.val_injective)
  simpa only [relativePrimitiveRoot, lowerRoot, IntermediateField.coe_pow] using h

theorem upperRoot_adjoin_eq_top (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IntermediateField.adjoin (level p n) ({upperRoot p n} : Set (level p (n + 1))) = ⊤ := by
  apply (IntermediateField.restrictScalars_eq_top_iff (K := ℚ_[p])).mp
  apply top_unique
  have habs : IntermediateField.adjoin ℚ_[p]
      ({(levelAbsoluteSubOnePowerBasis p (n + 1)).gen} : Set (level p (n + 1))) = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)).mpr
    exact (levelAbsoluteSubOnePowerBasis p (n + 1)).adjoin_gen_eq_top
  rw [← habs]
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  rcases hz with rfl
  rw [levelAbsoluteSubOnePowerBasis_gen]
  have hroot := IntermediateField.subset_adjoin (level p n)
    ({upperRoot p n} : Set (level p (n + 1))) (Set.mem_singleton _)
  exact (IntermediateField.adjoin (level p n) ({upperRoot p n} : Set _)).sub_mem
    hroot (IntermediateField.algebraMap_mem _ 1)


theorem relative_kummer_irreducible (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (X ^ p - C (lowerRoot p n) : (level p n)[X]) := by
  have hpow : upperRoot p n ^ Module.finrank (level p n) (level p (n + 1)) =
      algebraMap (level p n) (level p (n + 1)) (lowerRoot p n) := by
    rw [show Module.finrank (level p n) (level p (n + 1)) = p from
      NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n]
    exact upperRoot_pow p n
  have h := irreducible_X_pow_sub_C_of_root_adjoin_eq_top hpow
    (upperRoot_adjoin_eq_top p n)
  simpa [show Module.finrank (level p n) (level p (n + 1)) = p from
    NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n] using h

noncomputable instance relativeSplittingField (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsSplittingField (level p n) (level p (n + 1))
      (X ^ p - C (lowerRoot p n)) := by
  have hfin : Module.finrank (level p n) (level p (n + 1)) = p :=
    NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n
  have hprimitive : IsPrimitiveRoot (relativePrimitiveRoot p n)
      (Module.finrank (level p n) (level p (n + 1))) := by
    rw [hfin]
    exact relativePrimitiveRoot_primitive p n
  have hnonempty :
      (primitiveRoots (Module.finrank (level p n) (level p (n + 1)))
        (level p n)).Nonempty :=
    ⟨relativePrimitiveRoot p n,
      (mem_primitiveRoots Module.finrank_pos).mpr hprimitive⟩
  have hpow : upperRoot p n ^ Module.finrank (level p n) (level p (n + 1)) =
      algebraMap (level p n) (level p (n + 1)) (lowerRoot p n) := by
    rw [hfin]
    exact upperRoot_pow p n
  have hs := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hnonempty hpow
    (upperRoot_adjoin_eq_top p n)
  rw [hfin] at hs
  exact hs

noncomputable def relativeAutEquivZMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (level p (n + 1) ≃ₐ[level p n] level p (n + 1)) ≃* Multiplicative (ZMod p) :=
  autEquivZmod (relative_kummer_irreducible p n) (level p (n + 1))
    (relativePrimitiveRoot_primitive p n)

noncomputable def relativeGenerator (p : ℕ) [Fact p.Prime] (n : ℕ) :
    level p (n + 1) ≃ₐ[level p n] level p (n + 1) :=
  (relativeAutEquivZMod p n).symm (Multiplicative.ofAdd (1 : ZMod p))

@[simp] theorem relativeGenerator_upperRoot (p : ℕ) [Fact p.Prime] (n : ℕ) :
    relativeGenerator p n (upperRoot p n) =
      relativePrimitiveRoot p n • upperRoot p n := by
  simpa [relativeGenerator] using (autEquivZmod_symm_apply_natCast
    (relative_kummer_irreducible p n) (level p (n + 1))
    (upperRoot_pow p n) (relativePrimitiveRoot_primitive p n) 1)

noncomputable def relativeAutEnumeration (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fin p ≃ (level p (n + 1) ≃ₐ[level p n] level p (n + 1)) :=
  (ZMod.finEquiv p).toEquiv.trans Multiplicative.toAdd.symm |>.trans
    (relativeAutEquivZMod p n).symm.toEquiv

@[simp] theorem relativeAutEnumeration_apply (p : ℕ) [Fact p.Prime] (n : ℕ)
    (i : Fin p) :
    relativeAutEnumeration p n i = relativeGenerator p n ^ i.val := by
  apply (relativeAutEquivZMod p n).injective
  simp [relativeAutEnumeration, relativeGenerator, map_pow]
  cases p with
  | zero => exact Fin.elim0 i
  | succ p =>
      change Multiplicative.ofAdd ((i : Fin (p + 1)) : ZMod (p + 1)) =
        (Multiplicative.ofAdd (1 : ZMod (p + 1))) ^ i.val
      apply Multiplicative.ext
      change ((i : Fin (p + 1)) : ZMod (p + 1)) = i.val • (1 : ZMod (p + 1))
      rw [nsmul_eq_mul]
      simp only [mul_one]
      let z : ZMod (p + 1) := ZMod.finEquiv (p + 1) i
      change z = (z.val : ZMod (p + 1))
      exact (ZMod.natCast_zmod_val z).symm

end NT0110ActualTraceInstantiation

#print axioms NT0110ActualTraceInstantiation.relativeGenerator_upperRoot
#print axioms NT0110ActualTraceInstantiation.relativeAutEnumeration_apply
/- END NT0110ActualCyclicTraceAction -/

/- BEGIN NT0110ActualTraceInstantiation (.workspace/tmp/NT0110ActualTraceInstantiation.lean) -/

namespace NT0110ActualTraceInstantiation

open Polynomial
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open scoped NNReal NormedField

noncomputable def relativeSubOnePowerBasis (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerBasis (level p n) (level p (n + 1)) := by
  apply PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite _ (upperRoot p n - 1))
  rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (fun x hx =>
    Algebra.IsAlgebraic.isAlgebraic x)]
  have hu := upperRoot_adjoin_eq_top p n
  apply le_antisymm le_top
  rw [← hu]
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with rfl
  have hsub := IntermediateField.subset_adjoin (level p n)
    ({upperRoot p n - 1} : Set (level p (n + 1))) (Set.mem_singleton _)
  have hone : (1 : level p (n + 1)) ∈
      IntermediateField.adjoin (level p n) ({upperRoot p n - 1} : Set _) := by
    simpa using (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (level p n) ({upperRoot p n - 1} : Set _)) (1 : level p n))
  have hadd := (IntermediateField.adjoin (level p n)
    ({upperRoot p n - 1} : Set _)).add_mem hsub hone
  convert hadd using 1 <;> ring

@[simp] theorem relativeSubOnePowerBasis_gen (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (relativeSubOnePowerBasis p n).gen = upperRoot p n - 1 := by
  simp [relativeSubOnePowerBasis]

noncomputable def lowerIntegers (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  integralClosure ℤ_[p] (level p n)

noncomputable def lowerRootInteger (p : ℕ) [Fact p.Prime] (n : ℕ) :
    lowerIntegers p n :=
  ⟨lowerRoot p n, level_norm_le_one_isIntegral_padicInt p n _ (by
    have hroot : IsPrimitiveRoot (lowerRoot p n) (p ^ (n + 1)) := by
      apply IsPrimitiveRoot.of_map_of_injective
        (f := IntermediateField.val (level p n)) (hf := Subtype.val_injective)
      exact NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1)
    have hfin : IsOfFinOrder (lowerRoot p n) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p ^ (n + 1), pow_pos (Fact.out : p.Prime).pos _, hroot.pow_eq_one⟩
    rw [hfin.norm_eq_one])⟩

noncomputable def lowerUniformizer (p : ℕ) [Fact p.Prime] (n : ℕ) :
    lowerIntegers p n := lowerRootInteger p n - 1

noncomputable instance lowerIntegersDVR (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsDiscreteValuationRing (lowerIntegers p n) := by
  let B := levelAbsoluteSubOnePowerBasis p n
  letI : IsUltrametricDist (level p n) := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hB : IsIntegral ℤ_[p] B.gen := by
    apply level_norm_le_one_isIntegral_padicInt p n
    rw [levelAbsoluteSubOnePowerBasis_gen]
    have hζ : ‖(⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n)‖ = 1 := by
      apply IsOfFinOrder.norm_eq_one
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact ⟨p ^ (n + 1), pow_pos (Fact.out : p.Prime).pos _, by
        apply Subtype.ext
        exact (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
          (n + 1)).pow_eq_one⟩
    rw [sub_eq_add_neg]
    simpa [hζ] using (@IsUltrametricDist.norm_add_le_max (level p n) _ (IsUltrametricDist.of_normedAlgebra ℚ_[p])
      ((⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n))
      (-1 : level p n))
  have hEspan : (minpoly ℤ_[p] B.gen).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
    have hmin : minpoly ℤ_[p] B.gen =
        ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
          (Int.castRingHom ℤ_[p]) := by
      apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p])
        (IsFractionRing.injective ℤ_[p] ℚ_[p])
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hB]
      rw [levelAbsoluteSubOnePowerBasis_gen]
      rw [IntermediateField.minpoly_eq]
      change minpoly ℚ_[p]
        (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1) - 1) = _
      rw [NT0110QpCyclotomicArithmetic.minpoly_algebraicCyclotomicRoot_sub_one p n]
      simp [map_comp]
    rw [hmin]
    exact NT0110QpCyclotomicArithmetic.shifted_cyclotomic_eisenstein_padic p n
  have hmax : Ideal.span {(p : ℤ_[p])} = IsLocalRing.maximalIdeal ℤ_[p] :=
    (PadicInt.irreducible_p (p := p)).maximalIdeal_eq.symm
  rw [hmax] at hEspan
  exact LeanNTBench.PAdicHodge.eisenstein_integralClosure_isDVR B hB hEspan

 theorem lowerUniformizer_irreducible (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (lowerUniformizer p n) := by
  let B := levelAbsoluteSubOnePowerBasis p n
  letI : IsUltrametricDist (level p n) := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hB : IsIntegral ℤ_[p] B.gen := by
    apply level_norm_le_one_isIntegral_padicInt p n
    rw [levelAbsoluteSubOnePowerBasis_gen]
    have hζ : ‖(⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n)‖ = 1 := by
      apply IsOfFinOrder.norm_eq_one
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact ⟨p ^ (n + 1), pow_pos (Fact.out : p.Prime).pos _, by
        apply Subtype.ext
        exact (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
          (n + 1)).pow_eq_one⟩
    rw [sub_eq_add_neg]
    simpa [hζ] using (@IsUltrametricDist.norm_add_le_max (level p n) _ (IsUltrametricDist.of_normedAlgebra ℚ_[p])
      ((⟨NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n))
      (-1 : level p n))
  have hEspan : (minpoly ℤ_[p] B.gen).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
    have hmin : minpoly ℤ_[p] B.gen =
        ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map
          (Int.castRingHom ℤ_[p]) := by
      apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p])
        (IsFractionRing.injective ℤ_[p] ℚ_[p])
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hB]
      rw [levelAbsoluteSubOnePowerBasis_gen]
      rw [IntermediateField.minpoly_eq]
      change minpoly ℚ_[p]
        (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1) - 1) = _
      rw [NT0110QpCyclotomicArithmetic.minpoly_algebraicCyclotomicRoot_sub_one p n]
      simp [map_comp]
    rw [hmin]
    exact NT0110QpCyclotomicArithmetic.shifted_cyclotomic_eisenstein_padic p n
  have hmax : Ideal.span {(p : ℤ_[p])} = IsLocalRing.maximalIdeal ℤ_[p] :=
    (PadicInt.irreducible_p (p := p)).maximalIdeal_eq.symm
  rw [hmax] at hEspan
  have hirr := LeanNTBench.PAdicHodge.eisensteinIntegralClosurePowerBasis_gen_irreducible
    B hB hEspan
  have hgen : (LeanNTBench.PAdicHodge.eisensteinIntegralClosurePowerBasis B hB hEspan).gen =
      lowerUniformizer p n := by
    apply Subtype.ext
    rw [LeanNTBench.PAdicHodge.eisensteinIntegralClosurePowerBasis_gen]
    simp [B, lowerUniformizer, lowerRootInteger, levelAbsoluteSubOnePowerBasis_gen,
      lowerRoot]
  rwa [hgen] at hirr

end NT0110ActualTraceInstantiation

namespace NT0110ActualTraceInstantiation

open Polynomial
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open scoped NNReal NormedField


noncomputable def upperIntegers (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  integralClosure (lowerIntegers p n) (level p (n + 1))

noncomputable def actualRelativeSubOnePowerBasis (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerBasis (level p n) (level p (n + 1)) :=
  relativeSubOnePowerBasis p n

@[simp] theorem actualRelativeSubOnePowerBasis_gen (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (actualRelativeSubOnePowerBasis p n).gen = upperRoot p n - 1 :=
  relativeSubOnePowerBasis_gen p n

 theorem actual_normalizedTrace_integral
    (p : ℕ) [Fact p.Prime] (n : ℕ) {z : level p (n + 1)}
    (hz : IsIntegral (lowerIntegers p n) z) :
    ∃ c : lowerIntegers p n,
      Algebra.normalizedTrace (level p n) (level p (n + 1)) z =
        algebraMap (lowerIntegers p n) (level p n) c := by
  let B := actualRelativeSubOnePowerBasis p n
  letI : IsFractionRing (lowerIntegers p n) (level p n) :=
    integralClosure.isFractionRing_of_finite_extension ℚ_[p] (level p n)
  letI : Module.Finite (level p n) (level p (n + 1)) := by
    exact B.finite
  letI : IsScalarTower ℤ_[p] (lowerIntegers p n) (level p (n + 1)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hB0 : IsIntegral ℤ_[p] B.gen := by
    apply level_norm_le_one_isIntegral_padicInt p (n + 1)
    rw [actualRelativeSubOnePowerBasis_gen]
    have hx : ‖upperRoot p n‖ = 1 := by
      apply IsOfFinOrder.norm_eq_one
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact ⟨p ^ (n + 2), pow_pos (Fact.out : p.Prime).pos _, by
        apply Subtype.ext
        exact (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p
          (n + 2)).pow_eq_one⟩
    rw [sub_eq_add_neg]
    simpa [hx] using (@IsUltrametricDist.norm_add_le_max (level p (n + 1)) _
      (IsUltrametricDist.of_normedAlgebra ℚ_[p]) (upperRoot p n)
      (-1 : level p (n + 1)))
  have hB : IsIntegral (lowerIntegers p n) B.gen := hB0.tower_top
  have hxpow : upperRoot p n ^ p =
      algebraMap (lowerIntegers p n) (level p (n + 1)) (lowerRootInteger p n) := by
    apply Subtype.ext
    exact NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (n + 1)
  have hpBase : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hpMem : (p : lowerIntegers p n) ∈
      IsLocalRing.maximalIdeal (lowerIntegers p n) := by
    letI : Algebra.IsIntegral ℤ_[p] (lowerIntegers p n) :=
      ⟨integralClosure.isIntegral⟩
    letI : FaithfulSMul ℤ_[p] (lowerIntegers p n) :=
      (faithfulSMul_iff_algebraMap_injective ℤ_[p] (lowerIntegers p n)).mpr fun a b hab => by
        exact (IsFractionRing.injective ℤ_[p] ℚ_[p])
          ((algebraMap ℚ_[p] (level p n)).injective (congrArg Subtype.val hab))
    haveI : IsLocalHom (algebraMap ℤ_[p] (lowerIntegers p n)) :=
      Algebra.IsIntegral.isLocalHom ℤ_[p] (lowerIntegers p n)
    rw [IsLocalRing.mem_maximalIdeal] at hpBase ⊢
    intro hpunit
    apply hpBase
    exact IsLocalHom.map_nonunit (f := algebraMap ℤ_[p] (lowerIntegers p n))
      (p : ℤ_[p]) (by simpa using hpunit)
  exact LeanNTBench.PAdicHodge.relative_cyclotomic_normalizedTrace_integral
    p B (upperRoot p n) (lowerRootInteger p n)
    (NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n)
    (actualRelativeSubOnePowerBasis_gen p n) hxpow hB
    (by
      have hneg : Irreducible (-(lowerUniformizer p n)) :=
        (Associated.refl (lowerUniformizer p n)).neg_right.irreducible
          (lowerUniformizer_irreducible p n)
      simpa [lowerUniformizer] using hneg) hpMem
    (relativePrimitiveRoot p n) (relativePrimitiveRoot_primitive p n)
    (relativeGenerator p n) (relativeGenerator_upperRoot p n) hz

end NT0110ActualTraceInstantiation
/- END NT0110ActualTraceInstantiation -/

/- BEGIN NT0110ActualTraceNormBound (.workspace/tmp/NT0110ActualTraceNormBound.lean) -/

namespace NT0110ActualTraceNormBound

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace


/-- Once normalized trace is known to preserve the actual lower integer ring,
the unit-ball characterization of the two cyclotomic levels turns it into the
required operator bound. -/
theorem actual_normalizedTrace_norm_le_one
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hint : ∀ {z : level p (n + 1)},
      IsIntegral (integralClosure ℤ_[p] (level p n)) z →
      ∃ c : integralClosure ℤ_[p] (level p n),
        Algebra.normalizedTrace (level p n) (level p (n + 1)) z =
          algebraMap (integralClosure ℤ_[p] (level p n)) (level p n) c)
    (z : level p (n + 1)) (hz : ‖z‖ ≤ 1) :
    ‖algebraMap (level p n) (level p (n + 1))
      (Algebra.normalizedTrace (level p n) (level p (n + 1)) z)‖ ≤ 1 := by
  have hzintZ : IsIntegral ℤ_[p] z :=
    level_norm_le_one_isIntegral_padicInt p (n + 1) z hz
  have hzint : IsIntegral (integralClosure ℤ_[p] (level p n)) z := by
    apply IsIntegral.map_of_comp_eq
      (algebraMap ℤ_[p] (integralClosure ℤ_[p] (level p n)))
      (RingHom.id (level p (n + 1))) ?_ hzintZ
    apply RingHom.ext
    intro a
    apply Subtype.ext
    rfl
  obtain ⟨c, hc⟩ := hint hzint
  have htraceInt : IsIntegral ℤ_[p]
      (Algebra.normalizedTrace (level p n) (level p (n + 1)) z) := by
    rw [hc]
    exact c.property
  exact level_isIntegral_padicInt_norm_le_one p n _ htraceInt

end NT0110ActualTraceNormBound

#print axioms NT0110ActualTraceNormBound.actual_normalizedTrace_norm_le_one
/- END NT0110ActualTraceNormBound -/

/- BEGIN NT0110CompleteTraceH0Integration (.workspace/tmp/NT0110CompleteTraceH0Integration.lean) -/

namespace NT0110CompleteTraceH0Integration

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace


/-- The actual normalized trace between consecutive finite cyclotomic levels
preserves the spectral unit ball.  This combines the Kummer/Eisenstein
integrality computation with the unit-ball characterization of the integer
rings at the two levels. -/
theorem actual_normalizedTrace_norm_le_one
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : level p (n + 1)) (hz : ‖z‖ ≤ 1) :
    ‖algebraMap (level p n) (level p (n + 1))
      (Algebra.normalizedTrace (level p n) (level p (n + 1)) z)‖ ≤ 1 := by
  exact NT0110ActualTraceNormBound.actual_normalizedTrace_norm_le_one p n
    (fun {z} hz =>
      NT0110ActualTraceInstantiation.actual_normalizedTrace_integral p n hz)
    z hz

end NT0110CompleteTraceH0Integration

#print axioms NT0110CompleteTraceH0Integration.actual_normalizedTrace_norm_le_one
/- END NT0110CompleteTraceH0Integration -/

/- BEGIN NT0133GeneralCyclotomicScratch (.workspace/tmp/nt0133/NT0133GeneralCyclotomicScratch.lean) -/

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

#print axioms LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut_rootOfUnity
/- END NT0133GeneralCyclotomicScratch -/

/- BEGIN NT0133CyclotomicRootNormScratch (.workspace/tmp/nt0133/NT0133CyclotomicRootNormScratch.lean) -/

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

#print axioms LeanNTBench.PAdicHodge.primitive_prime_square_root_sub_one_norm_gt
#print axioms LeanNTBench.PAdicHodge.primitive_prime_root_sub_one_norm_pow
/- END NT0133CyclotomicRootNormScratch -/

/- BEGIN solutions.ProofSupport.NT0133PeriodDomain (solutions/ProofSupport/NT0133PeriodDomain.lean) -/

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

/- BEGIN solutions.ProofSupport.NT0133ThetaKernelElement (solutions/ProofSupport/NT0133ThetaKernelElement.lean) -/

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
private theorem solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero : sharp C p 0 = 0 := by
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
      _ = 0 := solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero C p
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
      _ = 0 := solutions.ProofSupport.NT0133ThetaKernelElement_sharp_zero C p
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

/- BEGIN solutions.ProofSupport.NT0133TiltReductionKernel (solutions/ProofSupport/NT0133TiltReductionKernel.lean) -/

/-! Valuation facts for the concrete `p^flat` used in the theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
local instance : Algebra (Integers C) C :=
  ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra

private def solutions.ProofSupport.NT0133TiltReductionKernel_pRoot : Integers C := integerRootTower C p (p : Integers C) 1

private theorem solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_pow : solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p ^ p = (p : Integers C) := by
  exact integerRootTower_compatible C p (p : Integers C) 0

private theorem solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_pow :
    Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p : Integers C) : C) ^ p = Valued.v (p : C) := by
  rw [← map_pow]
  exact congrArg (fun x : C => Valued.v x)
    (congrArg Subtype.val (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_pow C p))

private theorem solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_gt_p :
    Valued.v (p : C) < Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p : Integers C) : C) := by
  have hpos : 0 < Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p : Integers C) : C) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have := solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_pow C p
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero] at this
    exact (Fact.out : Valued.v (p : C) ≠ 0) this.symm
  have hlt : Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p : Integers C) : C) < 1 := by
    apply lt_of_pow_lt_pow_left₀ p zero_le_one
    simpa [solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_pow C p] using
      (Fact.out : Valued.v (p : C) < 1)
  rw [← solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_pow C p]
  exact pow_lt_self_of_lt_one₀ hpos hlt (Fact.out : p.Prime).one_lt

theorem pFlat_coeff_one_ne_zero :
    PreTilt.coeff 1 (tiltPreimage C p (p : Integers C)) ≠ 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p) : ModP (Integers C) p) ≠ 0
  exact (ModP.v_p_lt_val
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mp
      (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_gt_p C p)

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
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p)) ^ p ^ 1 = _
  have hcoeff := pFlat_coeff_one_ne_zero C p
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p) : ModP (Integers C) p) ≠ 0 at hcoeff
  have hpre := @ModP.preVal_mk C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p (solutions.ProofSupport.NT0133TiltReductionKernel_pRoot C p) hcoeff
  rw [hpre]
  simpa only [pow_one] using solutions.ProofSupport.NT0133TiltReductionKernel_pRoot_valuation_pow C p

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

private def solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot (x : Tilt C p) (n : ℕ) : Integers C :=
  sharp C p (((frobeniusEquiv (Tilt C p) p).symm^[n]) x)

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_pow (x : Tilt C p) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n ^ p ^ n = sharp C p x :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_compatible (x : Tilt C p) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x (n + 1) ^ p = solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n := by
  unfold solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot
  rw [Function.iterate_succ_apply']
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv (Tilt C p) p).apply_symm_apply _

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_coeff (x : Tilt C p) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n) =
      PreTilt.coeff n x := by
  simp [solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot, sharp]

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_nonzero {x : Tilt C p} (hx : x ≠ 0) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n ≠ 0 := by
  intro hz
  have hpow := solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_pow C p x n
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
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_dvd_of_val_le {x t : Tilt C p}
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t n ∣ solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n := by
  have hpow : Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n : Integers C) : C) ^ p ^ n ≤
      Valued.v ((solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t n : Integers C) : C) ^ p ^ n := by
    rw [← map_pow, ← map_pow]
    change Valued.v (((solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n ^ p ^ n : Integers C) : C)) ≤
      Valued.v (((solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t n ^ p ^ n : Integers C) : C))
    rw [solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_pow, solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_pow]
    simpa only [← tilt_value_eq_sharp C p] using hval
  have hroot := le_of_pow_le_pow_left₀
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero) (zero_le _) hpow
  exact (Valuation.integer.integers
    (Valued.v : Valuation C ℝ≥0)).le_iff_dvd.mp hroot

private def solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) : Integers C :=
  (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_dvd_of_val_le C p hval n).choose

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_spec (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n = solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t n * solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval n :=
  (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_dvd_of_val_le C p hval n).choose_spec

omit [IsAlgClosed C] in
private theorem solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_compatible (x t : Tilt C p)
    (ht : t ≠ 0) (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval (n + 1) ^ p =
      solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval n := by
  have hnext := congrArg (fun z : Integers C => z ^ p)
    (solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_spec C p x t hval (n + 1))
  change solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x (n + 1) ^ p =
    (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t (n + 1) * solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval (n + 1)) ^ p at hnext
  rw [mul_pow, solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_compatible C p x n,
    solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_compatible C p t n, solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_spec C p x t hval n] at hnext
  exact mul_left_cancel₀ (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_nonzero C p ht n) hnext.symm

omit [IsAlgClosed C] in
/-- The actual integral tilt is a valuation ring: a valuation inequality gives
a quotient constructed from exact compatible untilt root towers. -/
theorem tilt_dvd_of_val_le {x t : Tilt C p} (ht : t ≠ 0)
    (hval : Valued.v x ≤ Valued.v t) : t ∣ x := by
  let y : Tilt C p :=
    ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval n), by
      intro n
      rw [← map_pow, solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_compatible C p x t ht hval n]⟩
  refine ⟨y, ?_⟩
  apply Perfection.ext
  intro n
  change PreTilt.coeff n x = PreTilt.coeff n t * PreTilt.coeff n y
  rw [← solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_coeff C p x n, ← solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot_coeff C p t n]
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
    (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p x n) =
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (solutions.ProofSupport.NT0133TiltReductionKernel_exactRoot C p t n) *
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient C p x t hval n)
  rw [← map_mul, ← solutions.ProofSupport.NT0133TiltReductionKernel_rootQuotient_spec C p x t hval n]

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

/- BEGIN solutions.ProofSupport.NT0133ThetaKernelLifting (solutions/ProofSupport/NT0133ThetaKernelLifting.lean) -/

/-! The first `p`-adic division step for the actual Fontaine theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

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

/- BEGIN solutions.ProofSupport.NT0133ThetaPrincipal (solutions/ProofSupport/NT0133ThetaPrincipal.lean) -/

/-! Principal generation of the integral Fontaine theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

private abbrev solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal : Ideal (AInf C p) := Ideal.span {(p : AInf C p)}
private abbrev solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel : Ideal (AInf C p) := RingHom.ker (theta C p)

private def solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul : AInf C p →ₗ[AInf C p] solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p :=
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

private instance thetaKernel_hausdorff :
    IsHausdorff (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p) := by
  constructor
  intro x hx
  apply Subtype.ext
  haveI : IsHausdorff (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) (AInf C p) := inferInstance
  apply (IsHausdorff.haus (I := solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p)
    (inferInstance : IsHausdorff (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) (AInf C p)) (x : AInf C p))
  intro n
  have hmem : (x : AInf C p) ∈
      (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) ^ n • (⊤ : Submodule (AInf C p) (AInf C p)) := by
    have hxmem : x ∈ (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) ^ n •
        (⊤ : Submodule (AInf C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p)) := by
      simpa only [SModEq.sub_mem, sub_zero] using hx n
    have hsub := (Submodule.mem_smul_top_iff
      (I := (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) ^ n)
      ((solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) x).mp hxmem
    exact (Submodule.smul_mono le_rfl le_top) hsub
  simpa only [SModEq.sub_mem, sub_zero] using hmem

private theorem solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul_surjective_mod_p :
    Function.Surjective
      ((Submodule.mkQ ((solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) •
        (⊤ : Submodule (AInf C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p)))).comp
          (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul C p)) := by
  intro w
  obtain ⟨z, rfl⟩ :=
    (Submodule.Quotient.mk_surjective
      ((solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p)))) w
  obtain ⟨u, v, huv, hv⟩ := thetaKernel_oneStep C p z.val z.property
  refine ⟨u, ?_⟩
  apply (Submodule.Quotient.eq
    ((solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p)))).mpr
  rw [← neg_sub z (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul C p u)]
  apply Submodule.neg_mem
  change z - solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul C p u ∈
    (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) • (⊤ : Submodule (AInf C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p))
  apply (Submodule.mem_smul_top_iff
    (I := solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p)
    ((solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) _).mpr
  have hvker : v ∈ solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p := hv
  have hp : (p : AInf C p) ∈ solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p := Ideal.mem_span_singleton_self _
  have hpv : (p : AInf C p) * v ∈
      (solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) • ((solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernel C p) : Submodule (AInf C p) (AInf C p)) := by
    exact Submodule.smul_mem_smul hp hvker
  convert hpv using 1
  change (z : AInf C p) - explicitThetaKernelElement C p * u = (p : AInf C p) * v
  rw [huv]
  ring

theorem theta_ker_eq_span_explicit :
    RingHom.ker (theta C p) = Ideal.span {explicitThetaKernelElement C p} := by
  have hsurj : Function.Surjective (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul C p) :=
    surjective_of_mkQ_comp_surjective
      (I := solutions.ProofSupport.NT0133ThetaPrincipal_pIdeal C p) (solutions.ProofSupport.NT0133ThetaPrincipal_thetaKernelMul_surjective_mod_p C p)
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

/- BEGIN solutions.ProofSupport.NT0133DeRhamNondegenerate (solutions/ProofSupport/NT0133DeRhamNondegenerate.lean) -/

/-! Nonvanishing of the actual theta generator in the de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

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

/- BEGIN solutions.ProofSupport.NT0133CompletedLocal (solutions/ProofSupport/NT0133CompletedLocal.lean) -/

/-! Residue and local structure of the actual de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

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

private theorem solutions.ProofSupport.NT0133CompletedLocal_ker_evalOne_eq_mapped_ideal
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
  have hker := solutions.ProofSupport.NT0133CompletedLocal_ker_evalOne_eq_mapped_ideal I hI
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

private theorem solutions.ProofSupport.NT0133CompletedLocal_ker_eval_eq_mapped_pow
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
  have hker := solutions.ProofSupport.NT0133CompletedLocal_ker_eval_eq_mapped_pow I hI n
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
end
end LeanNTBench.PAdicHodge.ValuedFontaine
/- END solutions.ProofSupport.NT0133CompletedLocal -/

/- BEGIN NT0133GeneralCyclotomicPeriodScratch (.workspace/tmp/nt0133/NT0133GeneralCyclotomicPeriodScratch.lean) -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal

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

#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicIntegerRoot_compatible
#print axioms LeanNTBench.PAdicHodge.GeneralBase.galois_generalCyclotomicRoot
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicEpsilon_ne_one
#print axioms LeanNTBench.PAdicHodge.GeneralBase.galois_generalCyclotomicEpsilon_coeff
#print axioms LeanNTBench.PAdicHodge.GeneralBase.theta_generalCyclotomicTeichmuller
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicLogArgument_ne_zero
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicPeriod_projection
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicPeriod_reduction_zero
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicPeriod_projection_two
#print axioms LeanNTBench.PAdicHodge.GeneralBase.galois_generalCyclotomicPeriod_projection
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicPeriod_mem_square_iff
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicPeriod_unit_multiple_of_not_square
/- END NT0133GeneralCyclotomicPeriodScratch -/

/- BEGIN NT0133CyclotomicPrimitiveScratch (.workspace/tmp/nt0133/NT0133CyclotomicPrimitiveScratch.lean) -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal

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

#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicEpsilonRoot_pow
#print axioms LeanNTBench.PAdicHodge.GeneralBase.sharp_generalCyclotomicEpsilonRoot
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_norm_recursion
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_two_norm_gt_p
#print axioms LeanNTBench.PAdicHodge.GeneralBase.theta_generalCyclotomicXi
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicTeichmuller_sub_one_factor
/- END NT0133CyclotomicPrimitiveScratch -/

/- BEGIN NT0110CyclotomicRounding (.workspace/tmp/NT0110CyclotomicRounding.lean) -/

namespace NT0110CyclotomicRounding


/-- If a family of positive rounding factors starts at `1 + c` and its excess
is divided by at least `p` at each step, then the accumulated rounding loss is
summable. This is the numerical endpoint of the cyclotomic uniformizer norm
calculation: `‖ζ_(p^(n+1))-1‖ = ‖ζ_(p^n)-1‖^(1/p)` makes the logarithmic
rounding exponents geometric. -/
theorem summable_excess_of_geometric_decay
    (p : ℕ) (hp : 1 < p) (B : ℕ → ℝ)
    (hB : ∀ n, 1 ≤ B n)
    (hdecay : ∀ n, B (n + 1) - 1 ≤ (B n - 1) / p) :
    Summable (fun n => B n - 1) := by
  let q : ℝ := (p : ℝ)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hq1 : q < 1 := by
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have hgeom : Summable (fun n : ℕ => (B 0 - 1) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (B 0 - 1)
  apply Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (hB n)) _ hgeom
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        B (n + 1) - 1 ≤ (B n - 1) / p := hdecay n
        _ = (B n - 1) * q := by rw [div_eq_mul_inv]
        _ ≤ ((B 0 - 1) * q ^ n) * q :=
          mul_le_mul_of_nonneg_right ih hq0
        _ = (B 0 - 1) * q ^ (n + 1) := by rw [pow_succ]; ring

/-- Taking reciprocals of a positive scale satisfying `r n = r (n+1)^p`
produces rounding factors whose excess above one decreases geometrically. -/
theorem reciprocal_excess_decay
    (p : ℕ) (hp : 0 < p) (r : ℕ → ℝ)
    (hrpos : ∀ n, 0 < r n) (hrle : ∀ n, r n ≤ 1)
    (hrec : ∀ n, r n = r (n + 1) ^ p) (n : ℕ) :
    (r (n + 1))⁻¹ - 1 ≤ ((r n)⁻¹ - 1) / p := by
  have hinv_ge : 1 ≤ (r (n + 1))⁻¹ :=
    (one_le_inv₀ (hrpos (n + 1))).mpr (hrle (n + 1))
  have hbern := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ (r (n + 1))⁻¹ - 1 by linarith) p
  have hinvrec : (r n)⁻¹ = ((r (n + 1))⁻¹) ^ p := by
    rw [hrec n, inv_pow]
  have hpcast : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (le_div_iff₀ hpcast).mpr
  rw [hinvrec]
  have hone : 1 + ((r (n + 1))⁻¹ - 1) = (r (n + 1))⁻¹ := by ring
  rw [hone] at hbern
  linarith

/-- The cyclotomic root norms give the exact geometric scale needed for
rounding.  This packages the recursion already proved for the concrete root
tower, with positivity and strict subunit bounds. -/
theorem concrete_cyclotomic_uniformizer_scale
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)] (n : ℕ) :
    let r : ℕ → ℝ := fun m =>
      ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (m + 1) - 1‖
    0 < r n ∧ r n < 1 ∧ r n = (r (n + 1)) ^ p := by
  dsimp
  have hprim := LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_primitive K p (n + 1)
  have horder : 1 < p ^ (n + 1) := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact one_lt_pow₀ hp (Nat.succ_ne_zero n)
  have hpos : 0 < ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hprim.ne_one horder))
  refine ⟨hpos, ?_, ?_⟩
  · have hnorm :
        ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1)‖ = 1 := by
      have he := (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_primitive K p
        (n + 1)).pow_eq_one
      have hpne : p ^ (n + 1) ≠ 0 :=
        pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpne).mp
      simpa [norm_pow] using congrArg norm he
    have hle :
        ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖ ≤ 1 := by
      calc
        _ ≤ max
            ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1)‖
            ‖(-1 : LeanNTBench.PAdicHodge.GeneralBase.Completed K)‖ := by
          simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max
            (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1))
            (-1 : LeanNTBench.PAdicHodge.GeneralBase.Completed K)
        _ = 1 := by simp [hnorm]
    have hbase_lt :
        ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1 - 1‖ < 1 := by
      have hpNorm := LeanNTBench.PAdicHodge.primitive_prime_root_sub_one_norm_pow
        (LeanNTBench.PAdicHodge.GeneralBase.Completed K) p Fact.out
        (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1)
        (by simpa using LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_primitive K p 1)
      by_contra hn
      have hpow : 1 ≤ ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1 - 1‖ ^ (p - 1) :=
        one_le_pow₀ (le_of_not_gt hn)
      have hpCompleted : ‖(p : LeanNTBench.PAdicHodge.GeneralBase.Completed K)‖ < 1 := by
        have heq : ‖(p : LeanNTBench.PAdicHodge.GeneralBase.Completed K)‖ = ‖(p : K)‖ := by
          rw [← map_natCast (algebraMap K (LeanNTBench.PAdicHodge.GeneralBase.Completed K)) p,
            norm_algebraMap']
        rw [heq]
        exact Fact.out
      exact (not_le_of_gt (hpNorm.trans_lt hpCompleted)) hpow
    have hpowdown : ∀ m : ℕ,
        ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1 - 1‖ =
          ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (m + 1) - 1‖ ^
            (p ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [ih]
          rw [LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_norm_recursion K p m |>.2]
          rw [← pow_mul, pow_succ]
          simp only [Nat.add_assoc]
          congr 1
          exact Nat.mul_comm _ _
    exact lt_of_le_of_ne hle (fun heq => by
      have hbase_eq :
          ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1 - 1‖ = 1 := by
        rw [hpowdown n, heq, one_pow]
      exact (ne_of_lt hbase_lt) hbase_eq)
  · simpa only [Nat.add_assoc] using
      (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot_norm_recursion K p n).2

/-- The actual cyclotomic uniformizers yield summable scalar-rounding losses.
The factor at level `n` is the reciprocal norm of `ζ_(p^(n+1))-1`. -/
theorem summable_concrete_cyclotomic_rounding_excess
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)] :
    Summable (fun n : ℕ =>
      (‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖ : ℝ)⁻¹ - 1) := by
  let r : ℕ → ℝ := fun n =>
    ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖
  have hs (n : ℕ) : 0 < r n ∧ r n < 1 ∧ r n = (r (n + 1)) ^ p :=
    concrete_cyclotomic_uniformizer_scale K p n
  have hB (n : ℕ) : 1 ≤ (r n)⁻¹ :=
    (one_le_inv₀ (hs n).1).mpr (hs n).2.1.le
  have hd (n : ℕ) : (r (n + 1))⁻¹ - 1 ≤ ((r n)⁻¹ - 1) / p :=
    reciprocal_excess_decay p (Fact.out : p.Prime).pos r
      (fun m => (hs m).1) (fun m => (hs m).2.1.le)
      (fun m => (hs m).2.2) n
  exact summable_excess_of_geometric_decay p (Fact.out : p.Prime).one_lt
    (fun n => (r n)⁻¹) hB hd

end NT0110CyclotomicRounding
/- END NT0110CyclotomicRounding -/

/- BEGIN NT0133CyclotomicFieldsScratch (.workspace/tmp/nt0133/NT0133CyclotomicFieldsScratch.lean) -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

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

#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldRoot_primitive
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField_isCyclotomicExtension
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField_finiteDimensional
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldPowerBasis_gen
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField_le_succ
#print axioms LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldRoot_pow
/- END NT0133CyclotomicFieldsScratch -/

/- BEGIN NT0110ValuationWitness (.workspace/tmp/NT0110ValuationWitness.lean) -/

namespace NT0110ValuationWitness


/-- Powers of any strict subunit scalar round the norm of an element from
above, with loss at most the inverse norm of that scalar.  For a finite
cyclotomic layer the scalar is the preceding layer's uniformizer. -/
theorem uniformizer_power_rounding
    {F E : Type*} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [NormedAlgebra F E]
    (ϖ : F) (hϖ : 0 < ‖ϖ‖) (hϖ₁ : ‖ϖ‖ < 1)
    (z : E) (hz : z ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ‖z‖ ≤ ‖a‖ ∧ ‖a‖ ≤ ‖ϖ‖⁻¹ * ‖z‖ := by
  have hzNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hbase : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hϖ).2 hϖ₁
  obtain ⟨n, hnlo, hnhi⟩ := exists_mem_Ico_zpow hzNorm hbase
  let a : F := ϖ ^ (-(n + 1))
  refine ⟨a, zpow_ne_zero _ (norm_pos_iff.mp hϖ), ?_, ?_⟩
  · rw [norm_zpow, show (-(n + 1) : ℤ) = -(n + 1) by rfl, zpow_neg]
    rw [← inv_zpow]
    exact hnhi.le
  · rw [norm_zpow, show (-(n + 1) : ℤ) = -(n + 1) by rfl, zpow_neg]
    rw [← inv_zpow]
    rw [show (‖ϖ‖⁻¹ : ℝ) ^ (n + 1) = ‖ϖ‖⁻¹ ^ n * ‖ϖ‖⁻¹ from
      zpow_add_one₀ (inv_ne_zero hϖ.ne') n]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hnlo (inv_nonneg.mpr hϖ.le)

/-- The unit-ball estimate for normalized trace therefore gives a concrete
finite-layer operator norm bound using the previous layer's uniformizer. -/
theorem projection_norm_le_uniformizer_inv
    {F E : Type*} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [NormedAlgebra F E]
    (P : E →ₗ[F] E) (ϖ : F) (hϖ : 0 < ‖ϖ‖) (hϖ₁ : ‖ϖ‖ < 1)
    (hunit : ∀ z : E, ‖z‖ ≤ 1 → ‖P z‖ ≤ 1) (z : E) :
    ‖P z‖ ≤ ‖ϖ‖⁻¹ * ‖z‖ := by
  exact NT0110QpTrace.projection_norm_le_of_unit_ball_and_rounding
    P ‖ϖ‖⁻¹ hunit (uniformizer_power_rounding ϖ hϖ hϖ₁) z

/-- The preceding concrete cyclotomic field supplies the strict subunit
scalar needed to round elements of the completed algebraic closure. -/
theorem cyclotomic_layer_rounding
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    [IsDiscreteValuationRing (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)]
    [CharP (IsLocalRing.ResidueField
      (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField
      (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)) p]
    (n : ℕ)
    {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra
      (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)) E]
    (z : E)
    (hz : z ≠ 0) :
    let F := LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)
    let ϖ : F := LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldRoot K p (n + 1) - 1
    ∃ a : F, a ≠ 0 ∧ ‖z‖ ≤ ‖a‖ ∧ ‖a‖ ≤ ‖ϖ‖⁻¹ * ‖z‖ := by
  dsimp
  let ϖ : LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1) :=
    LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldRoot K p (n + 1) - 1
  have hnorm : ‖ϖ‖ =
      ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖ := rfl
  have hs := NT0110CyclotomicRounding.concrete_cyclotomic_uniformizer_scale K p n
  have hpos : 0 < ‖ϖ‖ := by
    rw [hnorm]
    exact hs.1
  have hlt : ‖ϖ‖ < 1 := by
    rw [hnorm]
    exact hs.2.1
  letI : NontriviallyNormedField
      (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)) :=
    NontriviallyNormedField.ofNormNeOne ⟨ϖ, norm_ne_zero_iff.mp hpos.ne', ne_of_lt hlt⟩
  exact uniformizer_power_rounding ϖ hpos hlt z hz

/-- A linear projection preserving the unit ball of an actual cyclotomic
layer has the precise norm bound used in the tower induction. -/
theorem cyclotomic_layer_projection_bound
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    [IsDiscreteValuationRing (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)]
    [CharP (IsLocalRing.ResidueField
      (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField
      (LeanNTBench.PAdicHodge.GeneralBase.baseIntegers K)) p]
    (n : ℕ)
    {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra
      (LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)) E]
    (P : E →ₗ[LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)] E)
    (hunit : ∀ z : E, ‖z‖ ≤ 1 → ‖P z‖ ≤ 1)
    (z : E) :
    ‖P z‖ ≤
      ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (n + 1) - 1‖⁻¹ * ‖z‖ := by
  let F := LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicField K p (n + 1)
  let ϖ : F := LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicFieldRoot K p (n + 1) - 1
  have hs := NT0110CyclotomicRounding.concrete_cyclotomic_uniformizer_scale K p n
  have hpos : 0 < ‖ϖ‖ := hs.1
  have hlt : ‖ϖ‖ < 1 := hs.2.1
  letI : NontriviallyNormedField F :=
    NontriviallyNormedField.ofNormNeOne ⟨ϖ, norm_ne_zero_iff.mp hpos.ne', ne_of_lt hlt⟩
  exact projection_norm_le_uniformizer_inv P ϖ hpos hlt hunit z

end NT0110ValuationWitness
/- END NT0110ValuationWitness -/

/- BEGIN NT0110TraceProjectorsActual (.workspace/tmp/NT0110TraceProjectorsActual.lean) -/

namespace NT0110TraceProjectorsActual

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open NT0110ActualTraceInstantiation


noncomputable def stepProjector (p : ℕ) [Fact p.Prime] (n : ℕ) :
    level p (n + 1) →ₗ[level p n] level p (n + 1) :=
  (Algebra.linearMap (level p n) (level p (n + 1))).comp
    (Algebra.normalizedTrace (level p n) (level p (n + 1)))

@[simp] theorem stepProjector_apply (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p (n + 1)) :
    stepProjector p n x = algebraMap (level p n) (level p (n + 1))
      (Algebra.normalizedTrace (level p n) (level p (n + 1)) x) := rfl

@[simp] theorem stepProjector_algebraMap (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p n) :
    stepProjector p n (algebraMap (level p n) (level p (n + 1)) x) =
      algebraMap (level p n) (level p (n + 1)) x := by
  simp [stepProjector]

@[simp] theorem stepProjector_idem (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p (n + 1)) :
    stepProjector p n (stepProjector p n x) = stepProjector p n x := by
  simp [stepProjector]

end NT0110TraceProjectorsActual

namespace NT0110TraceProjectorsActual

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open NT0110ActualTraceInstantiation

/-- The actual step projector preserves the spectral unit ball. -/
theorem stepProjector_norm_le_one (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p (n + 1)) (hx : ‖x‖ ≤ 1) :
    ‖stepProjector p n x‖ ≤ 1 :=
  NT0110CompleteTraceH0Integration.actual_normalizedTrace_norm_le_one p n x hx

/-- The actual projector commutes with every relative Galois automorphism,
in particular with the chosen cyclic generator. -/
theorem relativeGenerator_stepProjector (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p (n + 1)) :
    relativeGenerator p n (stepProjector p n x) =
      stepProjector p n (relativeGenerator p n x) := by
  letI : IsGalois (level p n) (level p (n + 1)) := by
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact isGalois_of_isSplittingField_X_pow_sub_C
      (L := level p (n + 1))
      ⟨relativePrimitiveRoot p n,
        (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr
          (relativePrimitiveRoot_primitive p n)⟩
      (relative_kummer_irreducible p n)
  exact NT0110QpTrace.cyclic_step_projection_commutes (relativeGenerator p n) x

end NT0110TraceProjectorsActual

#print axioms NT0110TraceProjectorsActual.stepProjector_norm_le_one
#print axioms NT0110TraceProjectorsActual.relativeGenerator_stepProjector
/- END NT0110TraceProjectorsActual -/

/- BEGIN NT0110ActualTateSenGapEstimate (.workspace/tmp/NT0110ActualTateSenGapEstimate.lean) -/

namespace NT0110ActualTateSenGapEstimate

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual


/-- Every automorphism of one of the concrete cyclotomic layers preserves
the spectral norm. -/
theorem relativeGenerator_isometry (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Isometry (relativeGenerator p n) := by
  refine Isometry.of_dist_eq fun x y => ?_
  change ‖relativeGenerator p n x - relativeGenerator p n y‖ = ‖x - y‖
  rw [← map_sub]
  change ‖((relativeGenerator p n) (x - y) : level p (n + 1))‖ = ‖x - y‖
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact (spectralNorm_eq_of_equiv
    ((relativeGenerator p n).restrictScalars ℚ_[p]) (x - y)).symm

/-- The concrete degree-`p` cyclotomic step satisfies Tate's trace-gap
estimate, with the exact constant `‖p‖⁻¹`.  Both the projector and the
automorphism are the actual maps on the chosen subfields of `PadicAlgCl p`.
-/
theorem actual_step_gap (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p (n + 1)) :
    ‖x - stepProjector p n x‖ ≤
      ‖(p : level p (n + 1))‖⁻¹ * ‖relativeGenerator p n x - x‖ := by
  letI : IsUltrametricDist (level p (n + 1)) :=
    NT0110QpCyclotomicArithmetic.LocalStructure.levelUltrametric p (n + 1)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrank : Module.finrank (level p n) (level p (n + 1)) = p :=
    NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n
  letI : IsGalois (level p n) (level p (n + 1)) := by
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact isGalois_of_isSplittingField_X_pow_sub_C
      (L := level p (n + 1))
      ⟨relativePrimitiveRoot p n,
        (mem_primitiveRoots hp).mpr (relativePrimitiveRoot_primitive p n)⟩
      (relative_kummer_irreducible p n)
  simpa only [stepProjector_apply] using
    (@NT0110QpTrace.cyclic_step_bound
      (level p n) (level p (n + 1)) inferInstance inferInstance
      (NT0110QpCyclotomicArithmetic.LocalStructure.levelUltrametric p (n + 1))
      inferInstance inferInstance inferInstance inferInstance
      p hp hrank (relativeGenerator p n) (relativeGenerator_isometry p n)
      (relativeAutEnumeration p n) (relativeAutEnumeration_apply p n) x)

end NT0110ActualTateSenGapEstimate

#print axioms NT0110ActualTateSenGapEstimate.relativeGenerator_isometry
#print axioms NT0110ActualTateSenGapEstimate.actual_step_gap
/- END NT0110ActualTateSenGapEstimate -/

/- BEGIN NT0110GlobalCyclotomicAutomorphismCompatible (.workspace/tmp/NT0110GlobalCyclotomicAutomorphismCompatible.lean) -/

namespace NT0110GlobalCyclotomicAutomorphismCompatible

open Polynomial
open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110CoherentTowerTraceH0


noncomputable section

abbrev G (p : ℕ) [Fact p.Prime] := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

/-- An integer unit gives a compatible power action on the chosen root tower.
The choice is `p+1` for odd `p` and `5` for `p=2`. -/
def exponent (p : ℕ) : ℕ := if p = 2 then 5 else p + 1

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_exponent_coprime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.Coprime (exponent p) (p ^ (n + 1)) := by
  apply (Fact.out : p.Prime).coprime_pow_of_not_dvd
  simp only [exponent]
  split_ifs with hp
  · subst p
    norm_num
  · intro h
    exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr (by simpa [add_comm] using h))

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_poweredRoot_primitive (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsPrimitiveRoot
      (algebraicCyclotomicRoot p (n + 1) ^ exponent p)
      (p ^ (n + 1)) :=
  (algebraicCyclotomicRoot_primitive p (n + 1)).pow_of_coprime _
    (NT0110GlobalCyclotomicAutomorphismCompatible_exponent_coprime p n)

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_cyclotomic_irreducible_padic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ (n + 1)) ℚ_[p]) := by
  have hs := shifted_cyclotomic_irreducible_padic p n
  simp only [map_comp, map_cyclotomic_int] at hs
  have hm : map (Int.castRingHom ℚ_[p]) (X + 1 : ℤ[X]) = (X + 1 : ℚ_[p][X]) := by simp
  rw [hm] at hs
  rw [comp_eq_aeval] at hs
  let e : ℚ_[p][X] ≃+* ℚ_[p][X] := algEquivAevalXAddC (1 : ℚ_[p])
  change Irreducible (e (cyclotomic (p ^ (n + 1)) ℚ_[p])) at hs
  have h := Irreducible.map e.toMulEquiv.symm hs
  convert h using 1
  exact (e.toMulEquiv.symm_apply_apply _).symm

/-- The finite-level cyclotomic automorphism sending the chosen primitive
`p^(n+1)`-root to its `exponent p`-th power. -/
noncomputable def finiteCyclotomicAut (p : ℕ) [Fact p.Prime] (n : ℕ) :
    level p n ≃ₐ[ℚ_[p]] level p n := by
  let ζ : level p n :=
    ⟨algebraicCyclotomicRoot p (n + 1),
      IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective
      (f := IntermediateField.val (level p n))
      (algebraicCyclotomicRoot_primitive p (n + 1)) Subtype.val_injective
  let η : level p n := ζ ^ exponent p
  have hη : IsPrimitiveRoot η (p ^ (n + 1)) := hζ.pow_of_coprime _ (NT0110GlobalCyclotomicAutomorphismCompatible_exponent_coprime p n)
  exact (hζ.powerBasis ℚ_[p]).equivOfMinpoly (hη.powerBasis ℚ_[p])
    ((hζ.minpoly_eq_cyclotomic_of_irreducible (NT0110GlobalCyclotomicAutomorphismCompatible_cyclotomic_irreducible_padic p n)).symm.trans
      (hη.minpoly_eq_cyclotomic_of_irreducible (NT0110GlobalCyclotomicAutomorphismCompatible_cyclotomic_irreducible_padic p n)))

@[simp] theorem finiteCyclotomicAut_root (p : ℕ) [Fact p.Prime] (n : ℕ) :
    finiteCyclotomicAut p n
      ⟨algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ =
      (⟨algebraicCyclotomicRoot p (n + 1),
        IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p n) ^
        exponent p := by
  let ζ : level p n :=
    ⟨algebraicCyclotomicRoot p (n + 1),
      IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective
      (f := IntermediateField.val (level p n))
      (algebraicCyclotomicRoot_primitive p (n + 1)) Subtype.val_injective
  change finiteCyclotomicAut p n ζ = ζ ^ exponent p
  unfold finiteCyclotomicAut
  rw [← IsPrimitiveRoot.powerBasis_gen ℚ_[p] hζ]
  rw [PowerBasis.equivOfMinpoly_gen]
  rw [IsPrimitiveRoot.powerBasis_gen]
  rfl

private instance levelNormal (p : ℕ) [Fact p.Prime] (n : ℕ) : Normal ℚ_[p] (level p n) := by
  let ζ : PadicAlgCl p := algebraicCyclotomicRoot p (n + 1)
  letI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) :=
    algebraicCyclotomicRoot_primitive p (n + 1)
  letI : IsCyclotomicExtension {p ^ (n + 1)} ℚ_[p] (level p n) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  letI : IsGalois ℚ_[p] (level p n) :=
    IsCyclotomicExtension.isGalois {p ^ (n + 1)} ℚ_[p] (level p n)
  exact IsGalois.to_normal

/-- Global automorphisms inducing the desired finite-level action. -/
def realizingSet (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (G p) :=
  {g | (AlgEquiv.restrictNormalHom (F := ℚ_[p]) (K₁ := PadicAlgCl p) (level p n)) g = finiteCyclotomicAut p n}

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_nonempty (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (realizingSet p n).Nonempty := by
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective
    (E := PadicAlgCl p) (finiteCyclotomicAut p n)
  exact ⟨g, hg⟩

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_closed (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsClosed (realizingSet p n) := by
  change IsClosed ((AlgEquiv.restrictNormalHom (F := ℚ_[p])
    (K₁ := PadicAlgCl p) (level p n)) ⁻¹' {finiteCyclotomicAut p n})
  exact isClosed_singleton.preimage
    (InfiniteGalois.restrictNormalHom_continuous (level p n))

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_finiteAut_compatible (p : ℕ) [Fact p.Prime] {n m : ℕ} (h : n ≤ m) :
    letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
    AlgEquiv.restrictNormal (finiteCyclotomicAut p m) (level p n) = finiteCyclotomicAut p n := by
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
  letI : IsScalarTower ℚ_[p] (level p n) (level p m) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    rfl
  let ζ : level p n :=
    ⟨algebraicCyclotomicRoot p (n + 1),
      IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective
      (f := IntermediateField.val (level p n))
      (algebraicCyclotomicRoot_primitive p (n + 1)) Subtype.val_injective
  apply AlgEquiv.coe_algHom_injective
  apply (hζ.powerBasis ℚ_[p]).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  apply_fun (algebraMap (level p n) (level p m)) using
    (algebraMap (level p n) (level p m)).injective
  change (algebraMap (level p n) (level p m))
      ((AlgEquiv.restrictNormal (finiteCyclotomicAut p m) (level p n)) ζ) = _
  rw [AlgEquiv.restrictNormal_commutes]
  change finiteCyclotomicAut p m
      (algebraMap (level p n) (level p m) ζ) =
    algebraMap (level p n) (level p m) (finiteCyclotomicAut p n ζ)
  have hrootgap :
      algebraicCyclotomicRoot p (m + 1) ^ (p ^ (m - n)) =
        algebraicCyclotomicRoot p (n + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hr : ∀ d : ℕ,
        algebraicCyclotomicRoot p (n + d + 1) ^ p ^ d =
          algebraicCyclotomicRoot p (n + 1) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          rw [show n + (d + 1) + 1 = (n + d + 1) + 1 by omega,
            pow_succ', pow_mul, algebraicCyclotomicRoot_compatible]
          exact ih
    simpa [Nat.add_sub_cancel_left] using hr d
  have hζmap :
      algebraMap (level p n) (level p m) ζ =
        (⟨algebraicCyclotomicRoot p (m + 1),
          IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩ : level p m) ^
            p ^ (m - n) := by
    apply Subtype.ext
    exact hrootgap.symm
  rw [hζmap, map_pow, finiteCyclotomicAut_root, finiteCyclotomicAut_root, map_pow]
  apply Subtype.ext
  change (algebraicCyclotomicRoot p (m + 1) ^ exponent p) ^ p ^ (m - n) =
    algebraicCyclotomicRoot p (n + 1) ^ exponent p
  rw [← pow_mul, mul_comm, pow_mul, hrootgap]

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_antitone (p : ℕ) [Fact p.Prime] {n m : ℕ} (h : n ≤ m) :
    realizingSet p m ⊆ realizingSet p n := by
  intro g hg
  change (AlgEquiv.restrictNormalHom (F := ℚ_[p]) (K₁ := PadicAlgCl p)
    (level p n)) g = finiteCyclotomicAut p n
  rw [← NT0110GlobalCyclotomicAutomorphismCompatible_finiteAut_compatible p h, ← hg]
  letI : Algebra (level p n) (level p m) := (levelInclusionOfLE p h).toAlgebra
  letI : IsScalarTower ℚ_[p] (level p n) (level p m) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    rfl
  letI : IsScalarTower (level p n) (level p m) (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  exact IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply (level p n) (level p m) g

private theorem NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_directed (p : ℕ) [Fact p.Prime] :
    Directed (· ⊇ ·) (realizingSet p) := by
  intro n m
  refine ⟨max n m, NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_antitone p (Nat.le_max_left _ _),
    NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_antitone p (Nat.le_max_right _ _)⟩

/-- A single actual automorphism of the algebraic closure which acts by
`ζ_(p^(n+1)) ↦ ζ_(p^(n+1))^(exponent p)` at every finite level. -/
noncomputable def globalCyclotomicAut (p : ℕ) [Fact p.Prime] : G p :=
  (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (realizingSet p) (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_directed p) (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_nonempty p)
    (fun _ => isCompact_univ.of_isClosed_subset (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_closed p _) (Set.subset_univ _))
    (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_closed p)).choose

theorem globalCyclotomicAut_restrict (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AlgEquiv.restrictNormal (globalCyclotomicAut p) (level p n) = finiteCyclotomicAut p n := by
  have h := (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (realizingSet p) (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_directed p) (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_nonempty p)
    (fun _ => isCompact_univ.of_isClosed_subset (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_closed p _) (Set.subset_univ _))
    (NT0110GlobalCyclotomicAutomorphismCompatible_realizingSet_closed p)).choose_spec
  exact (Set.mem_iInter.mp h n)

end
end NT0110GlobalCyclotomicAutomorphismCompatible

namespace NT0110GlobalCyclotomicAutomorphismCompatible

open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation

/-- The global action on an arbitrary finite level is the chosen finite
cyclotomic automorphism after inclusion into the algebraic closure. -/
theorem globalCyclotomicAut_level (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : level p n) :
    globalCyclotomicAut p (x : PadicAlgCl p) =
      ((finiteCyclotomicAut p n x : level p n) : PadicAlgCl p) := by
  have hr := globalCyclotomicAut_restrict p n
  have h := congrArg (fun f : level p n ≃ₐ[ℚ_[p]] level p n => f x) hr
  have hh := congrArg (fun z : level p n => (z : PadicAlgCl p)) h
  exact (AlgEquiv.restrictNormalHom_apply (level p n) (globalCyclotomicAut p) x).symm.trans hh

/-- The global automorphism acts on every chosen algebraic cyclotomic root
by the same integer unit exponent. -/
theorem globalCyclotomicAut_root (p : ℕ) [Fact p.Prime] (n : ℕ) :
    globalCyclotomicAut p (algebraicCyclotomicRoot p (n + 1)) =
      algebraicCyclotomicRoot p (n + 1) ^ exponent p := by
  let ζ : level p n :=
    ⟨algebraicCyclotomicRoot p (n + 1),
      IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)⟩
  have h := globalCyclotomicAut_level p n ζ
  rw [finiteCyclotomicAut_root] at h
  exact h

end NT0110GlobalCyclotomicAutomorphismCompatible

namespace NT0110GlobalCyclotomicAutomorphismCompatible

/-- The same actual algebraic automorphism extends isometrically to the
completed algebraic closure, as required by the analytic trace argument. -/
noncomputable def completedGlobalCyclotomicAut (p : ℕ) [Fact p.Prime] :
    ℂ_[p] ≃+* ℂ_[p] :=
  LeanNTBench.PAdicHodge.completedGaloisAut p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
    ((globalCyclotomicAut p).restrictScalars
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))

theorem completedGlobalCyclotomicAut_isometry (p : ℕ) [Fact p.Prime] :
    Isometry (completedGlobalCyclotomicAut p) :=
  LeanNTBench.PAdicHodge.completedGaloisAut_isometry p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) _

end NT0110GlobalCyclotomicAutomorphismCompatible
/- END NT0110GlobalCyclotomicAutomorphismCompatible -/

/- BEGIN NT0110GlobalPowerRelativeGeneratorArithmetic (.workspace/tmp/NT0110GlobalPowerRelativeGeneratorArithmetic.lean) -/

namespace NT0110GlobalPowerRelativeGeneratorArithmetic

open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110GlobalCyclotomicAutomorphismCompatible


private theorem NT0110GlobalPowerRelativeGeneratorArithmetic_relativeGenerator_upperRoot_power (p : ℕ) [Fact p.Prime] (n : ℕ) :
    relativeGenerator p n (upperRoot p n) =
      (upperRoot p n) ^ (1 + p ^ (n + 1)) := by
  rw [relativeGenerator_upperRoot]
  change algebraMap (level p n) (level p (n + 1)) (relativePrimitiveRoot p n) *
    upperRoot p n = _
  rw [relativePrimitiveRoot, map_pow, ← upperRoot_pow]
  rw [← pow_mul]
  conv_rhs => rw [show 1 + p ^ (n + 1) = p * p ^ n + 1 by rw [pow_succ, mul_comm]; omega]
  rw [pow_add, pow_one]

theorem relativeGenerator_upperRoot_algebraic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((relativeGenerator p n (upperRoot p n) : level p (n + 1)) : PadicAlgCl p) =
      (algebraicCyclotomicRoot p (n + 2)) ^ (1 + p ^ (n + 1)) := by
  exact congrArg Subtype.val (NT0110GlobalPowerRelativeGeneratorArithmetic_relativeGenerator_upperRoot_power p n)

theorem globalCyclotomicAut_pow_root (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((globalCyclotomicAut p) ^ k) (algebraicCyclotomicRoot p (n + 1)) =
      algebraicCyclotomicRoot p (n + 1) ^ ((exponent p) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, AlgEquiv.mul_apply]
      rw [globalCyclotomicAut_root, map_pow, ih]
      rw [← pow_mul, pow_succ, mul_comm]

theorem odd_prime_global_exponent_valuation (p : ℕ) [Fact p.Prime]
    (hpodd : Odd p) (n : ℕ) :
    padicValNat p ((p + 1) ^ (p ^ n) - 1) = n + 1 := by
  have h := padicValNat.pow_sub_pow hpodd
    (x := p + 1) (y := 1) (by have := (Fact.out : p.Prime).pos; omega)
    (by simp) (by simp [Nat.Prime.not_dvd_one (Fact.out : p.Prime)])
    (n := p ^ n) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  simpa [padicValNat.prime_pow, Nat.add_comm] using h

theorem odd_prime_global_exponent_not_identity_next (p : ℕ) [Fact p.Prime]
    (hpodd : Odd p) (n : ℕ) :
    ¬ p ^ (n + 2) ∣ (p + 1) ^ (p ^ n) - 1 := by
  intro hdvd
  have hval := odd_prime_global_exponent_valuation p hpodd n
  have hne : (p + 1) ^ (p ^ n) - 1 ≠ 0 := by
    have hp : 1 < p + 1 := by have := (Fact.out : p.Prime).pos; omega
    exact Nat.sub_ne_zero_of_lt (by simpa using (one_lt_pow₀ hp (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))
  have hle := (padicValNat_dvd_iff_le hne).mp hdvd
  rw [hval] at hle
  omega

theorem odd_prime_global_power_lowerRoot_fixed (p : ℕ) [Fact p.Prime]
    (hpodd : Odd p) (n : ℕ) :
    ((globalCyclotomicAut p) ^ (p ^ n))
      (algebraicCyclotomicRoot p (n + 1)) =
        algebraicCyclotomicRoot p (n + 1) := by
  rw [globalCyclotomicAut_pow_root]
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (by norm_num : ¬ Odd 2) hpodd
  simp only [exponent, if_neg hp2]
  have hdvd : p ^ (n + 1) ∣ (p + 1) ^ (p ^ n) - 1 := by
    apply (padicValNat_dvd_iff_le ?_).mpr
    · rw [odd_prime_global_exponent_valuation p hpodd n]
    · have hp : 1 < p + 1 := by have := (Fact.out : p.Prime).pos; omega
      exact Nat.sub_ne_zero_of_lt (by simpa using
        (one_lt_pow₀ hp (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))
  have hmod : Nat.ModEq (p ^ (n + 1)) ((p + 1) ^ (p ^ n)) 1 := by
    exact ((Nat.modEq_iff_dvd' (by
      have hp : 1 < p + 1 := by have := (Fact.out : p.Prime).pos; omega
      exact one_le_pow₀ hp.le)).mpr hdvd).symm
  simpa using pow_eq_pow_of_modEq hmod
    (algebraicCyclotomicRoot_primitive p (n + 1)).pow_eq_one

theorem odd_prime_global_power_upperRoot_nontrivial (p : ℕ) [Fact p.Prime]
    (hpodd : Odd p) (n : ℕ) :
    ((globalCyclotomicAut p) ^ (p ^ n))
      (algebraicCyclotomicRoot p (n + 2)) ≠
        algebraicCyclotomicRoot p (n + 2) := by
  rw [globalCyclotomicAut_pow_root]
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (by norm_num : ¬ Odd 2) hpodd
  simp only [exponent, if_neg hp2]
  intro h
  have hpow : algebraicCyclotomicRoot p (n + 2) ^ ((p + 1) ^ (p ^ n)) =
      algebraicCyclotomicRoot p (n + 2) ^ 1 := by
    simpa [show n + 1 + 1 = n + 2 by omega] using h
  have hmod : Nat.ModEq (p ^ (n + 2)) ((p + 1) ^ (p ^ n)) 1 := by
    have hz := (algebraicCyclotomicRoot_primitive p (n + 2)).eq_orderOf
    let u : rootsOfUnity (p ^ (n + 2)) (PadicAlgCl p) :=
      rootsOfUnity.mkOfPowEq _ (algebraicCyclotomicRoot_primitive p (n + 2)).pow_eq_one
    have huPow : u ^ ((p + 1) ^ (p ^ n)) = u ^ 1 := by
      apply Subtype.ext
      exact Units.ext hpow
    have huOrder : orderOf u = p ^ (n + 2) := by
      have huOrdUnits : orderOf u = orderOf (u : (PadicAlgCl p)ˣ) :=
        orderOf_injective (rootsOfUnity (p ^ (n + 2)) (PadicAlgCl p)).subtype
          Subtype.coe_injective u |>.symm
      rw [huOrdUnits, ← orderOf_units]
      exact (algebraicCyclotomicRoot_primitive p (n + 2)).eq_orderOf.symm
    simpa only [huOrder] using (pow_eq_pow_iff_modEq.mp huPow)
  have hdvd : p ^ (n + 2) ∣ (p + 1) ^ (p ^ n) - 1 := by
    exact (Nat.modEq_iff_dvd' (by
      have hp : 1 < p + 1 := by have := (Fact.out : p.Prime).pos; omega
      exact one_le_pow₀ hp.le)).mp hmod.symm
  exact odd_prime_global_exponent_not_identity_next p hpodd n hdvd

end NT0110GlobalPowerRelativeGeneratorArithmetic
/- END NT0110GlobalPowerRelativeGeneratorArithmetic -/

/- BEGIN NT0110TwoPowerArithmetic (.workspace/tmp/NT0110TwoPowerArithmetic.lean) -/

namespace NT0110TwoPowerArithmetic

open NT0110CyclotomicFixedField
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110GlobalPowerRelativeGeneratorArithmetic


theorem five_pow_two_pow_valuation (n : ℕ) :
    padicValNat 2 (5 ^ (2 ^ n) - 1) = n + 2 := by
  have h := Int.two_pow_two_pow_sub_pow_two_pow (x := 5) (y := 1) n
    (by norm_num) (by norm_num)
  norm_num at h
  have hne : 5 ^ (2 ^ n) - 1 ≠ 0 := by
    have hh : 1 < 5 ^ (2 ^ n) := one_lt_pow₀ (by norm_num) (by positivity)
    omega
  have hh : (padicValNat 2 (5 ^ (2 ^ n) - 1) : ℕ∞) = (n + 2 : ℕ) := by
    rw [padicValNat_eq_emultiplicity hne]
    rw [← Int.natCast_emultiplicity]
    have hle : 1 ≤ 5 ^ (2 ^ n) := by exact one_le_pow₀ (by norm_num)
    have h4 : emultiplicity (2 : ℤ) 4 = 2 := by
      convert emultiplicity_pow_self (p := (2 : ℤ)) (by norm_num)
        (by exact Int.prime_two.not_unit) 2 using 1 <;> norm_num
    rw [h4] at h
    convert h using 1
    · congr 1
      simpa using (Int.ofNat_sub hle)
    · push_cast
      exact add_comm _ _
  exact Nat.cast_injective hh

end NT0110TwoPowerArithmetic

namespace NT0110TwoPowerArithmetic

theorem five_power_lower_divides (n : ℕ) :
    2 ^ (n + 2) ∣ 5 ^ (2 ^ n) - 1 := by
  have hv := five_pow_two_pow_valuation n
  have hne : 5 ^ (2 ^ n) - 1 ≠ 0 := by
    have hh : 1 < 5 ^ (2 ^ n) := one_lt_pow₀ (by norm_num) (by positivity)
    omega
  exact (padicValNat_dvd_iff_le hne).mpr (by rw [hv])

theorem five_power_upper_not_divides (n : ℕ) :
    ¬ 2 ^ (n + 3) ∣ 5 ^ (2 ^ n) - 1 := by
  intro hdvd
  have hne : 5 ^ (2 ^ n) - 1 ≠ 0 := by
    have hh : 1 < 5 ^ (2 ^ n) := one_lt_pow₀ (by norm_num) (by positivity)
    omega
  have hle := (padicValNat_dvd_iff_le hne).mp hdvd
  rw [five_pow_two_pow_valuation] at hle
  omega

end NT0110TwoPowerArithmetic

namespace NT0110TwoPowerArithmetic

open NT0110CyclotomicFixedField
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110GlobalPowerRelativeGeneratorArithmetic

theorem two_global_power_lowerRoot_fixed (n : ℕ) :
    ((globalCyclotomicAut 2) ^ (2 ^ n))
      (algebraicCyclotomicRoot 2 (n + 2)) =
        algebraicCyclotomicRoot 2 (n + 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [globalCyclotomicAut_pow_root]
  simp only [exponent, ↓reduceIte]
  have hmod : Nat.ModEq (2 ^ (n + 2)) (5 ^ (2 ^ n)) 1 := by
    exact ((Nat.modEq_iff_dvd' (by
      exact one_le_pow₀ (by norm_num))).mpr (five_power_lower_divides n)).symm
  simpa using pow_eq_pow_of_modEq hmod
    (algebraicCyclotomicRoot_primitive 2 (n + 2)).pow_eq_one

end NT0110TwoPowerArithmetic

namespace NT0110TwoPowerArithmetic

open NT0110CyclotomicFixedField NT0110GlobalCyclotomicAutomorphismCompatible
  NT0110GlobalPowerRelativeGeneratorArithmetic

theorem two_global_power_upperRoot_nontrivial (n : ℕ) :
    ((globalCyclotomicAut 2) ^ (2 ^ n))
      (algebraicCyclotomicRoot 2 (n + 3)) ≠
        algebraicCyclotomicRoot 2 (n + 3) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [globalCyclotomicAut_pow_root]
  simp only [exponent, ↓reduceIte]
  intro h
  have hpow : algebraicCyclotomicRoot 2 (n + 3) ^ (5 ^ (2 ^ n)) =
      algebraicCyclotomicRoot 2 (n + 3) ^ 1 := by
    simpa using h
  let u : rootsOfUnity (2 ^ (n + 3)) (PadicAlgCl 2) :=
    rootsOfUnity.mkOfPowEq _ (algebraicCyclotomicRoot_primitive 2 (n + 3)).pow_eq_one
  have huPow : u ^ (5 ^ (2 ^ n)) = u ^ 1 := by
    apply Subtype.ext
    exact Units.ext hpow
  have huOrder : orderOf u = 2 ^ (n + 3) := by
    have huOrdUnits : orderOf u = orderOf (u : (PadicAlgCl 2)ˣ) :=
      orderOf_injective (rootsOfUnity (2 ^ (n + 3)) (PadicAlgCl 2)).subtype
        Subtype.coe_injective u |>.symm
    rw [huOrdUnits, ← orderOf_units]
    exact (algebraicCyclotomicRoot_primitive 2 (n + 3)).eq_orderOf.symm
  have hmod : Nat.ModEq (2 ^ (n + 3)) (5 ^ (2 ^ n)) 1 := by
    simpa only [huOrder] using (pow_eq_pow_iff_modEq.mp huPow)
  have hdvd : 2 ^ (n + 3) ∣ 5 ^ (2 ^ n) - 1 := by
    exact (Nat.modEq_iff_dvd' (by exact one_le_pow₀ (by norm_num))).mp hmod.symm
  exact five_power_upper_not_divides n hdvd

end NT0110TwoPowerArithmetic

#print axioms NT0110TwoPowerArithmetic.five_pow_two_pow_valuation
#print axioms NT0110TwoPowerArithmetic.two_global_power_lowerRoot_fixed
#print axioms NT0110TwoPowerArithmetic.two_global_power_upperRoot_nontrivial
/- END NT0110TwoPowerArithmetic -/

/- BEGIN NT0110CompletedTraceZeroDifferenceBound (.workspace/tmp/NT0110CompletedTraceZeroDifferenceBound.lean) -/

namespace NT0110CompletedTraceZeroDifferenceBound


/-- In an ultrametric normed group, displacement by any iterate of an
isometric additive automorphism is bounded by displacement by one step. -/
theorem iterate_displacement_le
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (γ : E ≃+ E) (hγ : Isometry γ) (k : ℕ) (x : E) :
    ‖(γ ^ k) x - x‖ ≤ ‖γ x - x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have heq : (γ ^ (k + 1)) x - x =
          γ ((γ ^ k) x - x) + (γ x - x) := by
        rw [pow_succ' ]
        change γ ((γ ^ k) x) - x = γ ((γ ^ k) x - x) + (γ x - x)
        simp only [map_sub]
        abel
      rw [heq]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      have hnorm : ‖γ ((γ ^ k) x - x)‖ = ‖(γ ^ k) x - x‖ := by
        simpa only [← dist_zero_right, map_zero] using hγ.dist_eq ((γ ^ k) x - x) 0
      rw [hnorm]
      exact max_le ih le_rfl

end NT0110CompletedTraceZeroDifferenceBound

#print axioms NT0110CompletedTraceZeroDifferenceBound.iterate_displacement_le

namespace NT0110CompletedTraceZeroDifferenceBound

/-- A finite trace gap for a power of the global action implies the same
bound for the global action. This isolates the arithmetic action identity. -/
theorem step_gap_of_power_action
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (γ : E ≃+ E) (hγ : Isometry γ)
    (P : E →+ E) (A : ℝ) (k : ℕ)
    (hstep : ∀ x, ‖x - P x‖ ≤ A * ‖(γ ^ k) x - x‖)
    (hA : 0 ≤ A) (x : E) :
    ‖x - P x‖ ≤ A * ‖γ x - x‖ := by
  exact (hstep x).trans (mul_le_mul_of_nonneg_left
    (iterate_displacement_le γ hγ k x) hA)

end NT0110CompletedTraceZeroDifferenceBound

#print axioms NT0110CompletedTraceZeroDifferenceBound.step_gap_of_power_action

namespace NT0110CompletedTraceZeroDifferenceBound

open NT0110CyclotomicFixedField
open NT0110GlobalCyclotomicAutomorphismCompatible

/-- The chosen `5`-power action at `p=2` fixes the first nontrivial
quadratic cyclotomic layer's root. -/
theorem two_global_fixes_fourth_root :
    globalCyclotomicAut 2 (algebraicCyclotomicRoot 2 2) =
      algebraicCyclotomicRoot 2 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [globalCyclotomicAut_root]
  change algebraicCyclotomicRoot 2 2 ^ 5 = algebraicCyclotomicRoot 2 2
  calc
    algebraicCyclotomicRoot 2 2 ^ 5 =
        algebraicCyclotomicRoot 2 2 ^ 4 * algebraicCyclotomicRoot 2 2 := by ring
    _ = algebraicCyclotomicRoot 2 2 := by
      have h := (algebraicCyclotomicRoot_primitive 2 2).pow_eq_one
      norm_num at h
      rw [h, one_mul]

end NT0110CompletedTraceZeroDifferenceBound

#print axioms NT0110CompletedTraceZeroDifferenceBound.two_global_fixes_fourth_root
/- END NT0110CompletedTraceZeroDifferenceBound -/

/- BEGIN NT0110RestrictedPowerTraceGap (.workspace/tmp/NT0110RestrictedPowerTraceGap.lean) -/

namespace NT0110RestrictedPowerTraceGap

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual


/-- A nontrivial automorphism of a prime-degree relative Galois group
controls the same normalized-trace error as the chosen generator. -/
theorem step_gap_of_nontrivial_relative_power
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : level p (n + 1) ≃ₐ[level p n] level p (n + 1))
    (hσ : σ ≠ 1) (x : level p (n + 1)) :
    ‖x - stepProjector p n x‖ ≤
      ‖(p : level p (n + 1))‖⁻¹ * ‖σ x - x‖ := by
  letI : IsUltrametricDist (level p (n + 1)) :=
    NT0110QpCyclotomicArithmetic.LocalStructure.levelUltrametric p (n + 1)
  letI : IsGalois (level p n) (level p (n + 1)) := by
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact isGalois_of_isSplittingField_X_pow_sub_C
      (L := level p (n + 1))
      ⟨relativePrimitiveRoot p n,
        (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr
          (relativePrimitiveRoot_primitive p n)⟩
      (relative_kummer_irreducible p n)
  have hcard : Nat.card (level p (n + 1) ≃ₐ[level p n] level p (n + 1)) = p := by
    rw [IsGalois.card_aut_eq_finrank]
    exact NT0110QpCyclotomicArithmetic.finrank_cyclotomic_step p n
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card hcard hσ
    (g' := relativeGenerator p n)
  have hγ : Isometry σ := by
    refine Isometry.of_dist_eq fun y z => ?_
    change ‖σ y - σ z‖ = ‖y - z‖
    rw [← map_sub]
    change ‖(σ (y - z) : level p (n + 1))‖ = ‖y - z‖
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
    exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) (y - z)).symm
  have hdisplacement :
      ‖relativeGenerator p n x - x‖ ≤ ‖σ x - x‖ := by
    rw [show relativeGenerator p n = σ ^ k from hk.symm]
    have hpow (j : ℕ) : (σ.toAddEquiv ^ j) x = (σ ^ j) x := by
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [pow_succ', pow_succ']
          change σ ((σ.toAddEquiv ^ j) x) = σ ((σ ^ j) x)
          exact congrArg σ ih
    rw [← hpow k]
    exact
      (@NT0110CompletedTraceZeroDifferenceBound.iterate_displacement_le
      (level p (n + 1)) inferInstance
      (NT0110QpCyclotomicArithmetic.LocalStructure.levelUltrametric p (n + 1))
      σ.toAddEquiv hγ k x)
  exact (NT0110ActualTateSenGapEstimate.actual_step_gap p n x).trans
    (mul_le_mul_of_nonneg_left hdisplacement (inv_nonneg.mpr (norm_nonneg _)))

end NT0110RestrictedPowerTraceGap

#print axioms NT0110RestrictedPowerTraceGap.step_gap_of_nontrivial_relative_power

namespace NT0110RestrictedPowerTraceGap

open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110GlobalPowerRelativeGeneratorArithmetic
open NT0110TwoPowerArithmetic


noncomputable def globalPowerRelativeAut (p : ℕ) [Fact p.Prime]
    (n k : ℕ)
    (hfix : ∀ x : level p n,
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) = x) :
    level p (n + 1) ≃ₐ[level p n] level p (n + 1) := by
  let σ : level p (n + 1) ≃ₐ[ℚ_[p]] level p (n + 1) :=
    AlgEquiv.restrictNormal ((globalCyclotomicAut p) ^ k) (level p (n + 1))
  exact AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (by
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes
      ((globalCyclotomicAut p) ^ k) (level p (n + 1))
      ((algebraMap (level p n) (level p (n + 1))) x)).trans
      (by simpa using hfix x))

end NT0110RestrictedPowerTraceGap

namespace NT0110RestrictedPowerTraceGap

open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110GlobalPowerRelativeGeneratorArithmetic
open NT0110TwoPowerArithmetic


private theorem NT0110RestrictedPowerTraceGap_global_power_fixes_level_of_root (p : ℕ) [Fact p.Prime]
    (n k : ℕ)
    (hroot : ((globalCyclotomicAut p) ^ k)
      (algebraicCyclotomicRoot p (n + 1)) =
        algebraicCyclotomicRoot p (n + 1))
    (x : level p n) :
    ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) = x := by
  let ζ : PadicAlgCl p := algebraicCyclotomicRoot p (n + 1)
  have hfix : ∀ (y : PadicAlgCl p),
      y ∈ IntermediateField.adjoin ℚ_[p] {ζ} →
        ((globalCyclotomicAut p) ^ k) y = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
        rcases hz with rfl
        exact hroot
    | algebraMap z => simp
    | add a b _ _ ha hb => simpa only [map_add, ha, hb]
    | inv a _ ha => simpa only [map_inv₀, ha]
    | mul a b _ _ ha hb => simpa only [map_mul, ha, hb]
  exact hfix x x.property

private theorem NT0110RestrictedPowerTraceGap_globalPowerRelativeAut_apply (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (hfix : ∀ x : level p n,
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) = x)
    (x : level p (n + 1)) :
    ((globalPowerRelativeAut p n k hfix x : level p (n + 1)) : PadicAlgCl p) =
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) := by
  exact AlgEquiv.restrictNormal_commutes
    ((globalCyclotomicAut p) ^ k) (level p (n + 1)) x

private theorem NT0110RestrictedPowerTraceGap_globalPowerRelativeAut_ne_one (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (hfix : ∀ x : level p n,
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) = x)
    (hmove : ((globalCyclotomicAut p) ^ k)
      (algebraicCyclotomicRoot p (n + 2)) ≠
        algebraicCyclotomicRoot p (n + 2)) :
    globalPowerRelativeAut p n k hfix ≠ 1 := by
  intro h
  apply hmove
  have hr := NT0110RestrictedPowerTraceGap_globalPowerRelativeAut_apply p n k hfix
    (NT0110ActualTraceInstantiation.upperRoot p n)
  rw [h] at hr
  simpa using hr.symm

end NT0110RestrictedPowerTraceGap

namespace NT0110RestrictedPowerTraceGap

open NT0110CyclotomicFixedField
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110GlobalPowerRelativeGeneratorArithmetic
open NT0110TwoPowerArithmetic
open NT0110TraceProjectorsActual


theorem odd_prime_global_power_step_gap (p : ℕ) [Fact p.Prime]
    (hpodd : Odd p) (n : ℕ) (x : level p (n + 1)) :
    ‖x - stepProjector p n x‖ ≤
      ‖(p : level p (n + 1))‖⁻¹ *
        ‖(globalPowerRelativeAut p n (p ^ n)
          (NT0110RestrictedPowerTraceGap_global_power_fixes_level_of_root p n (p ^ n)
            (odd_prime_global_power_lowerRoot_fixed p hpodd n))) x - x‖ := by
  let hf := NT0110RestrictedPowerTraceGap_global_power_fixes_level_of_root p n (p ^ n)
    (odd_prime_global_power_lowerRoot_fixed p hpodd n)
  have hne : globalPowerRelativeAut p n (p ^ n) hf ≠ 1 :=
    NT0110RestrictedPowerTraceGap_globalPowerRelativeAut_ne_one p n (p ^ n) hf
      (odd_prime_global_power_upperRoot_nontrivial p hpodd n)
  exact step_gap_of_nontrivial_relative_power p n _ hne x

theorem two_rebased_global_power_step_gap (n : ℕ)
    (x : level 2 (n + 2)) :
    ‖x - stepProjector 2 (n + 1) x‖ ≤
      ‖(2 : level 2 (n + 2))‖⁻¹ *
        ‖(globalPowerRelativeAut 2 (n + 1) (2 ^ n)
          (NT0110RestrictedPowerTraceGap_global_power_fixes_level_of_root 2 (n + 1) (2 ^ n)
            (two_global_power_lowerRoot_fixed n))) x - x‖ := by
  let hf := NT0110RestrictedPowerTraceGap_global_power_fixes_level_of_root 2 (n + 1) (2 ^ n)
    (two_global_power_lowerRoot_fixed n)
  have hne : globalPowerRelativeAut 2 (n + 1) (2 ^ n) hf ≠ 1 :=
    NT0110RestrictedPowerTraceGap_globalPowerRelativeAut_ne_one 2 (n + 1) (2 ^ n) hf
      (two_global_power_upperRoot_nontrivial n)
  exact step_gap_of_nontrivial_relative_power 2 (n + 1) _ hne x

end NT0110RestrictedPowerTraceGap

#print axioms NT0110RestrictedPowerTraceGap.odd_prime_global_power_step_gap
#print axioms NT0110RestrictedPowerTraceGap.two_rebased_global_power_step_gap
/- END NT0110RestrictedPowerTraceGap -/

/- BEGIN NT0110ActualTowerBound (.workspace/tmp/NT0110ActualTowerBound.lean) -/

namespace NT0110ActualTowerBound


/-- The reciprocal cyclotomic uniformizer norms provide the geometric
majorant required by the finite Tate--Sen induction. -/
theorem rounding_factor_le_exponential
    (p : ℕ) (B : ℕ → ℝ)
    (hdecay : ∀ n, B (n + 1) - 1 ≤ (B n - 1) / p)
    (n : ℕ) :
    B n ≤ Real.exp ((B 0 - 1) * ((p : ℝ)⁻¹) ^ n) := by
  let q : ℝ := (p : ℝ)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hbound : ∀ n, B n - 1 ≤ (B 0 - 1) * q ^ n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          B (m + 1) - 1 ≤ (B m - 1) / p := hdecay m
          _ = (B m - 1) * q := by rw [div_eq_mul_inv]
          _ ≤ ((B 0 - 1) * q ^ m) * q :=
            mul_le_mul_of_nonneg_right ih hq0
          _ = (B 0 - 1) * q ^ (m + 1) := by rw [pow_succ]; ring
  have hsmall : B n ≤ 1 + (B 0 - 1) * q ^ n := by
    linarith [hbound n]
  exact hsmall.trans (by simpa only [q, inv_pow, add_comm] using
    (Real.add_one_le_exp ((B 0 - 1) * q ^ n)))

/-- A tower whose normalized trace steps have a fixed gap estimate and whose
displacement increases by the cyclotomic rounding factors has a uniform gap.
The factor `B m` is the reciprocal norm of the lower-layer uniformizer in the
concrete application. -/
theorem tower_gap_of_cyclotomic_rounding
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (p : ℕ) (hp : 1 < p)
    (B : ℕ → ℝ) (hA : 0 ≤ A)
    (hB : ∀ m, 1 ≤ B m)
    (hdecay : ∀ m, B (m + 1) - 1 ≤ (B m - 1) / p)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hcomm : ∀ m x, γ (P m x) = P m (γ x))
    (hprojection : ∀ m x, ‖P m x‖ ≤ B m * ‖x‖) :
    ∀ m ≥ n, ∀ x ∈ level m,
      ‖x - R x‖ ≤
        (A * Real.exp ((B 0 - 1) * ((p : ℝ)⁻¹) ^ n *
          (1 - (p : ℝ)⁻¹)⁻¹)) * ‖γ x - x‖ := by
  have hq0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.trans_le' (Nat.zero_le 1))
  have hq1 : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have hb : 0 ≤ B 0 - 1 := sub_nonneg.mpr (hB 0)
  apply LeanNTBench.PAdicHodge.tateSen_finite_tower_uniform
    level R P γ n A (B 0 - 1) (p : ℝ)⁻¹ hA hb hq0 hq1
    hbase hdown hcompat hstep
  intro m x hx
  rw [hcomm, ← map_sub]
  exact (hprojection m (γ x - x)).trans
    (mul_le_mul_of_nonneg_right
      (rounding_factor_le_exponential p B hdecay m)
      (norm_nonneg _))

end NT0110ActualTowerBound


namespace NT0110ActualTowerBound

/-- The uniform gap estimate with the numerical factor supplied by actual
cyclotomic roots in the completed algebraic closure. -/
theorem concrete_cyclotomic_tower_gap
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (level : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ x ∈ level n, R x = x)
    (hdown : ∀ m, ∀ x ∈ level (m + 1), P m x ∈ level m)
    (hcompat : ∀ m, ∀ x ∈ level (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ level (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hcomm : ∀ m x, γ (P m x) = P m (γ x))
    (hprojection : ∀ m x,
      ‖P m x‖ ≤
        ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (m + 1) - 1‖⁻¹ * ‖x‖) :
    ∀ m ≥ n, ∀ x ∈ level m,
      ‖x - R x‖ ≤
        (A * Real.exp
          ((‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p 1 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) * ‖γ x - x‖ := by
  let r : ℕ → ℝ := fun m =>
    ‖LeanNTBench.PAdicHodge.GeneralBase.generalCyclotomicRoot K p (m + 1) - 1‖
  let B : ℕ → ℝ := fun m => (r m)⁻¹
  have hs (m : ℕ) : 0 < r m ∧ r m < 1 ∧ r m = (r (m + 1)) ^ p :=
    NT0110CyclotomicRounding.concrete_cyclotomic_uniformizer_scale K p m
  have hB (m : ℕ) : 1 ≤ B m :=
    (one_le_inv₀ (hs m).1).mpr (hs m).2.1.le
  have hd (m : ℕ) : B (m + 1) - 1 ≤ (B m - 1) / p :=
    NT0110CyclotomicRounding.reciprocal_excess_decay
      p (Fact.out : p.Prime).pos r
      (fun j => (hs j).1) (fun j => (hs j).2.1.le)
      (fun j => (hs j).2.2) m
  exact tower_gap_of_cyclotomic_rounding level R P γ n A p
    (Fact.out : p.Prime).one_lt B hA hB hd
    hbase hdown hcompat hstep hcomm hprojection

end NT0110ActualTowerBound

#print axioms NT0110ActualTowerBound.concrete_cyclotomic_tower_gap
/- END NT0110ActualTowerBound -/

/- BEGIN NT0110SharpStepProjector (.workspace/tmp/NT0110SharpStepProjector.lean) -/

namespace NT0110SharpStepProjector

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual


noncomputable section

private theorem NT0110SharpStepProjector_norm_level_inclusion (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : level p n) :
    ‖NT0110CoherentTowerTraceH0.levelInclusionOfLE p (Nat.le_succ n) a‖ = ‖a‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact congrArg spectralValue
    (minpoly.algHom_eq
      (NT0110CoherentTowerTraceH0.levelInclusionOfLE p (Nat.le_succ n))
      (NT0110CoherentTowerTraceH0.levelInclusionOfLE p (Nat.le_succ n)).injective a)

private theorem NT0110SharpStepProjector_norm_level_ambient (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : level p n) : ‖(a : PadicAlgCl p)‖ = ‖a‖ := by
  rw [← PadicAlgCl.spectralNorm_eq,
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact congrArg spectralValue
    (minpoly.algHom_eq (IntermediateField.val (level p n))
      Subtype.val_injective a)

theorem root_norm_scale (p : ℕ) [Fact p.Prime] (n : ℕ) :
    0 < ‖lowerRoot p n - 1‖ ∧
    ‖lowerRoot p n - 1‖ < 1 ∧
    ‖lowerRoot p n - 1‖ = ‖lowerRoot p (n + 1) - 1‖ ^ p := by
  let z : ℕ → PadicAlgCl p :=
    NT0110CyclotomicFixedField.algebraicCyclotomicRoot p
  have hpnorm : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,
      PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hrec := LeanNTBench.PAdicHodge.cyclotomic_root_norm_recursion
    (PadicAlgCl p) p Fact.out hpnorm z
    (fun m => NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (m + 1))
    (fun m => NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (m + 1))
  have hrpos : 0 < ‖z (n + 1) - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr
      ((NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1)).ne_one
        (by exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n))))
  have hrbase : ‖z 1 - 1‖ < 1 := by
    have hb := LeanNTBench.PAdicHodge.primitive_prime_root_sub_one_norm_pow
      (PadicAlgCl p) p Fact.out (z 1)
      (by simpa [z] using
        NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p 1)
    by_contra hn
    have hge : 1 ≤ ‖z 1 - 1‖ ^ (p - 1) :=
      one_le_pow₀ (le_of_not_gt hn)
    exact (not_le_of_gt (hb.trans_lt hpnorm)) hge
  have hrltAll (m : ℕ) : ‖z (m + 1) - 1‖ < 1 := by
    induction m with
    | zero => exact hrbase
    | succ m ih =>
        have h := (hrec m).2
        by_contra hn
        have hge : 1 ≤ ‖z (m + 2) - 1‖ ^ p :=
          one_le_pow₀ (le_of_not_gt hn)
        exact (not_le_of_gt (h ▸ ih)) hge
  have hrlt := hrltAll n
  have hnorm (m : ℕ) : ‖lowerRoot p m - 1‖ = ‖z (m + 1) - 1‖ := by
    rw [← NT0110SharpStepProjector_norm_level_ambient p m (lowerRoot p m - 1)]
    rfl
  rw [hnorm n, hnorm (n + 1)]
  exact ⟨hrpos, hrlt, (hrec n).2⟩

theorem stepProjector_norm_le_root_inv (p : ℕ) [Fact p.Prime]
    (n : ℕ) (x : level p (n + 1))
    (hpos : 0 < ‖lowerRoot p n - 1‖)
    (hlt : ‖lowerRoot p n - 1‖ < 1) :
    ‖stepProjector p n x‖ ≤ ‖lowerRoot p n - 1‖⁻¹ * ‖x‖ := by
  let ϖ : level p n := lowerRoot p n - 1
  letI : NontriviallyNormedField (level p n) :=
    NontriviallyNormedField.ofNormNeOne
      ⟨ϖ, norm_ne_zero_iff.mp hpos.ne', ne_of_lt hlt⟩
  letI : Algebra (level p n) (level p (n + 1)) :=
    (NT0110CoherentTowerTraceH0.levelInclusionOfLE p (Nat.le_succ n)).toAlgebra
  letI : NormedAlgebra (level p n) (level p (n + 1)) := {
    toAlgebra := inferInstance
    norm_smul_le := by
      intro a z
      change ‖NT0110CoherentTowerTraceH0.levelInclusionOfLE p (Nat.le_succ n) a * z‖ ≤
        ‖a‖ * ‖z‖
      rw [norm_mul, NT0110SharpStepProjector_norm_level_inclusion p n a]
  }
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, ha, hxa, hax⟩ :=
    NT0110ValuationWitness.uniformizer_power_rounding ϖ hpos hlt x hx
  have haNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hscaled : ‖a⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖a‖⁻¹ * ‖x‖ ≤ ‖a‖⁻¹ * ‖a‖ :=
        mul_le_mul_of_nonneg_left hxa (inv_nonneg.mpr haNorm.le)
      _ = 1 := inv_mul_cancel₀ haNorm.ne'
  have hP := stepProjector_norm_le_one p n (a⁻¹ • x) hscaled
  have hlin : stepProjector p n (a⁻¹ • x) = a⁻¹ • stepProjector p n x :=
    map_smul (stepProjector p n) a⁻¹ x
  rw [hlin, norm_smul, norm_inv] at hP
  calc
    ‖stepProjector p n x‖ = ‖a‖ * (‖a‖⁻¹ * ‖stepProjector p n x‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ haNorm.ne', one_mul]
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hP haNorm.le
    _ = ‖a‖ := mul_one _
    _ ≤ ‖lowerRoot p n - 1‖⁻¹ * ‖x‖ := hax

theorem actual_stepProjector_norm_le (p : ℕ) [Fact p.Prime]
    (n : ℕ) (x : level p (n + 1)) :
    ‖stepProjector p n x‖ ≤ ‖lowerRoot p n - 1‖⁻¹ * ‖x‖ := by
  exact stepProjector_norm_le_root_inv p n x
    (root_norm_scale p n).1 (root_norm_scale p n).2.1

theorem root_reciprocal_excess_decay (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖lowerRoot p (n + 1) - 1‖⁻¹ - 1 ≤
      (‖lowerRoot p n - 1‖⁻¹ - 1) / p := by
  exact NT0110CyclotomicRounding.reciprocal_excess_decay p
    (Fact.out : p.Prime).pos
    (fun m => ‖lowerRoot p m - 1‖)
    (fun m => (root_norm_scale p m).1)
    (fun m => (root_norm_scale p m).2.1.le)
    (fun m => (root_norm_scale p m).2.2) n

end
end NT0110SharpStepProjector

#print axioms NT0110SharpStepProjector.stepProjector_norm_le_root_inv
#print axioms NT0110SharpStepProjector.actual_stepProjector_norm_le
#print axioms NT0110SharpStepProjector.root_reciprocal_excess_decay
/- END NT0110SharpStepProjector -/

/- BEGIN NT0110UniformGapBridge (.workspace/tmp/NT0110UniformGapBridge.lean) -/

namespace NT0110UniformGapBridge

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual


/-- The actual cyclotomic uniformizers supply every numerical hypothesis of
the uniform finite-tower estimate. -/
theorem actual_tower_gap_of_step_data
    (p : ℕ) [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (levelSet : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ x ∈ levelSet n, R x = x)
    (hdown : ∀ m, ∀ x ∈ levelSet (m + 1), P m x ∈ levelSet m)
    (hcompat : ∀ m, ∀ x ∈ levelSet (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ levelSet (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hcomm : ∀ m x, γ (P m x) = P m (γ x))
    (hprojection : ∀ m x,
      ‖P m x‖ ≤ ‖lowerRoot p m - 1‖⁻¹ * ‖x‖) :
    ∀ m ≥ n, ∀ x ∈ levelSet m,
      ‖x - R x‖ ≤
        (A * Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) * ‖γ x - x‖ := by
  let B : ℕ → ℝ := fun m => ‖lowerRoot p m - 1‖⁻¹
  have hB (m : ℕ) : 1 ≤ B m :=
    (one_le_inv₀ (NT0110SharpStepProjector.root_norm_scale p m).1).mpr
      (NT0110SharpStepProjector.root_norm_scale p m).2.1.le
  exact NT0110ActualTowerBound.tower_gap_of_cyclotomic_rounding
    levelSet R P γ n A p (Fact.out : p.Prime).one_lt B hA hB
    (NT0110SharpStepProjector.root_reciprocal_excess_decay p)
    hbase hdown hcompat hstep hcomm hprojection

/-- Finite-layer form: only the values used in the induction need the sharp
projection bound and trace equivariance. -/
theorem actual_tower_gap_of_local_data
    (p : ℕ) [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (levelSet : ℕ → Set E) (R : E →+ E) (P : ℕ → E →+ E)
    (γ : E →+ E) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ x ∈ levelSet n, R x = x)
    (hdown : ∀ m, ∀ x ∈ levelSet (m + 1), P m x ∈ levelSet m)
    (hcompat : ∀ m, ∀ x ∈ levelSet (m + 1), R (P m x) = R x)
    (hstep : ∀ m, ∀ x ∈ levelSet (m + 1),
      ‖x - P m x‖ ≤ A * ‖γ x - x‖)
    (hcomm : ∀ m, ∀ x ∈ levelSet (m + 1), γ (P m x) = P m (γ x))
    (hdiff : ∀ m, ∀ x ∈ levelSet (m + 1), γ x - x ∈ levelSet (m + 1))
    (hprojection : ∀ m, ∀ x ∈ levelSet (m + 1),
      ‖P m x‖ ≤ ‖lowerRoot p m - 1‖⁻¹ * ‖x‖) :
    ∀ m ≥ n, ∀ x ∈ levelSet m,
      ‖x - R x‖ ≤
        (A * Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) * ‖γ x - x‖ := by
  let B : ℕ → ℝ := fun m => ‖lowerRoot p m - 1‖⁻¹
  have hB (m : ℕ) : 1 ≤ B m :=
    (one_le_inv₀ (NT0110SharpStepProjector.root_norm_scale p m).1).mpr
      (NT0110SharpStepProjector.root_norm_scale p m).2.1.le
  have hb : 0 ≤ B 0 - 1 := sub_nonneg.mpr (hB 0)
  have hq0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hq1 : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  apply LeanNTBench.PAdicHodge.tateSen_finite_tower_uniform
    levelSet R P γ n A (B 0 - 1) (p : ℝ)⁻¹ hA hb hq0 hq1
    hbase hdown hcompat hstep
  intro m x hx
  rw [hcomm m x hx, ← map_sub]
  have hd := NT0110SharpStepProjector.root_reciprocal_excess_decay p
  have hround := NT0110ActualTowerBound.rounding_factor_le_exponential p B hd m
  exact (hprojection m (γ x - x) (hdiff m x hx)).trans
    (mul_le_mul_of_nonneg_right hround (norm_nonneg _))

end NT0110UniformGapBridge

#print axioms NT0110UniformGapBridge.actual_tower_gap_of_step_data
/- END NT0110UniformGapBridge -/

/- BEGIN NT0110CompletedTraceProjectorExtension (.workspace/tmp/NT0110CompletedTraceProjectorExtension.lean) -/

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110BuildActualCyclotomicTrace
open NT0110CoherentTowerTraceH0


noncomputable section

variable (p : ℕ) [Fact p.Prime]

private theorem NT0110CompletedTraceProjectorExtension_root_mem_level (r : ℕ) :
    NT0110CyclotomicFixedField.algebraicCyclotomicRoot p r ∈ level p r := by
  cases r with
  | zero => exact (level p 0).one_mem
  | succ r =>
      rw [← NT0110CyclotomicFixedField.algebraicCyclotomicRoot_compatible p (r + 1)]
      exact pow_mem (IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton _)) p

/-- Every element of the algebraic cyclotomic union occurs in an actual finite level. -/
theorem mem_union_exists_level {x : PadicAlgCl p}
    (hx : x ∈ NT0110CyclotomicFixedField.cyclotomicUnion p) :
    ∃ r : ℕ, x ∈ level p r := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r, NT0110CompletedTraceProjectorExtension_root_mem_level p r⟩
  | algebraMap x =>
      exact ⟨0, by exact (show (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ level p 0 from bot_le) x.property⟩
  | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨max r s, (level p (max r s)).add_mem ?_ ?_⟩
      exact level_mono p (Nat.le_max_left _ _) hr
      exact level_mono p (Nat.le_max_right _ _) hs
  | inv x _ hx =>
      obtain ⟨r, hr⟩ := hx
      exact ⟨r, (level p r).inv_mem hr⟩
  | mul x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨max r s, (level p (max r s)).mul_mem ?_ ?_⟩
      exact level_mono p (Nat.le_max_left _ _) hr
      exact level_mono p (Nat.le_max_right _ _) hs

/-- The finite-level normalized trace, with both source and target realized in the
common algebraic closure. -/
noncomputable def finiteProjector (n k : ℕ) (x : level p (n + k)) : level p n := by
  letI : Algebra (level p n) (level p (n + k)) :=
    (levelInclusionOfLE p (Nat.le_add_right n k)).toAlgebra
  exact Algebra.normalizedTrace (level p n) (level p (n + k)) x

private theorem NT0110CompletedTraceProjectorExtension_finiteProjector_compatible_of_le (n i j : ℕ) (hij : i ≤ j)
    (x : PadicAlgCl p) (hi : x ∈ level p (n + i)) (hj : x ∈ level p (n + j)) :
    finiteProjector p n i ⟨x, hi⟩ = finiteProjector p n j ⟨x, hj⟩ := by
  have hij' : n + i ≤ n + j := Nat.add_le_add_left hij n
  letI : Algebra (level p n) (level p (n + i)) :=
    (levelInclusionOfLE p (Nat.le_add_right n i)).toAlgebra
  letI : Algebra (level p (n + i)) (level p (n + j)) :=
    (levelInclusionOfLE p hij').toAlgebra
  letI : Algebra (level p n) (level p (n + j)) :=
    (levelInclusionOfLE p (Nat.le_add_right n j)).toAlgebra
  let z : level p (n + j) := ⟨x, hj⟩
  have htrans := normalizedTrace_coherent p (Nat.le_add_right n i) hij' z
  have hdown : Algebra.normalizedTrace (level p (n + i)) (level p (n + j)) z =
      (⟨x, hi⟩ : level p (n + i)) := by
    have hfix := LinearMap.congr_fun (Algebra.normalizedTrace_algebraMap (level p (n + i))
      (level p (n + i)) (level p (n + j))) (⟨x, hi⟩ : level p (n + i))
    simpa only [LinearMap.comp_apply, Algebra.normalizedTrace_self] using hfix
  dsimp [finiteProjector] at *
  rw [hdown] at htrans
  exact htrans

private theorem NT0110CompletedTraceProjectorExtension_finiteProjector_compatible (n i j : ℕ) (x : PadicAlgCl p)
    (hi : x ∈ level p (n + i)) (hj : x ∈ level p (n + j)) :
    finiteProjector p n i ⟨x, hi⟩ = finiteProjector p n j ⟨x, hj⟩ := by
  rcases le_total i j with hij | hji
  · exact NT0110CompletedTraceProjectorExtension_finiteProjector_compatible_of_le p n i j hij x hi hj
  · exact (NT0110CompletedTraceProjectorExtension_finiteProjector_compatible_of_le p n j i hji x hj hi).symm

/-- The increasing union of the actual finite cyclotomic layers. -/
def towerUnion : IntermediateField ℚ_[p] (PadicAlgCl p) := ⨆ r : ℕ, level p r

private theorem NT0110CompletedTraceProjectorExtension_level_le_towerUnion (r : ℕ) : level p r ≤ towerUnion p :=
  le_iSup (fun r : ℕ => level p r) r

theorem mem_towerUnion_exists_level {x : PadicAlgCl p} (hx : x ∈ towerUnion p) :
    ∃ r : ℕ, x ∈ level p r := by
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hx
  let r := s.sup id
  refine ⟨r, ?_⟩
  apply SetLike.le_def.mp (iSup_le fun i => iSup_le fun hi => ?_) hs
  exact level_mono p (Finset.le_sup (f := id) hi)

/-- The union has exactly the same underlying algebraic elements as the
fixed field of the cyclotomic character kernel. -/
theorem towerUnion_eq_cyclotomicUnion :
    (towerUnion p : Set (PadicAlgCl p)) =
      (NT0110CyclotomicFixedField.cyclotomicUnion p : Set (PadicAlgCl p)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p hx
    have hroot : NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (r + 1) ∈
        NT0110CyclotomicFixedField.cyclotomicUnion p :=
      IntermediateField.subset_adjoin _ _ ⟨r + 1, rfl⟩
    have hbase : ∀ z : ℚ_[p], (algebraMap ℚ_[p] (PadicAlgCl p)) z ∈
        NT0110CyclotomicFixedField.cyclotomicUnion p := by
      intro z
      exact (NT0110CyclotomicFixedField.cyclotomicUnion p).algebraMap_mem
        ⟨(algebraMap ℚ_[p] (PadicAlgCl p)) z,
          IntermediateField.algebraMap_mem _ z⟩
    have hlevel : ∀ z : PadicAlgCl p, z ∈ level p r →
        z ∈ NT0110CyclotomicFixedField.cyclotomicUnion p := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem z hz =>
          have : z = NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (r + 1) := hz
          exact this ▸ hroot
      | algebraMap z => exact hbase z
      | add x y _ _ hx hy => exact (NT0110CyclotomicFixedField.cyclotomicUnion p).add_mem hx hy
      | inv x _ hx => exact (NT0110CyclotomicFixedField.cyclotomicUnion p).inv_mem hx
      | mul x y _ _ hx hy => exact (NT0110CyclotomicFixedField.cyclotomicUnion p).mul_mem hx hy
    exact hlevel x hr
  · intro hx
    obtain ⟨r, hr⟩ := mem_union_exists_level p hx
    exact NT0110CompletedTraceProjectorExtension_level_le_towerUnion p r hr

/-- The finite trace projected into the chosen lower level, evaluated on a
common algebraic element. -/
noncomputable def unionProjector (n : ℕ) (x : towerUnion p) : level p n := by
  let h := mem_towerUnion_exists_level p x.property
  let r := h.choose
  let hr := h.choose_spec
  let k := r + n
  let y : level p (n + k) :=
    ⟨x, level_mono p (by omega : r ≤ n + k) hr⟩
  exact finiteProjector p n k y

end
end NT0110CompletedTraceProjectorExtension

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110CoherentTowerTraceH0


noncomputable section
variable (p : ℕ) [Fact p.Prime]

private theorem NT0110CompletedTraceProjectorExtension_unionProjector_of_mem (n k : ℕ) (x : PadicAlgCl p)
    (hx : x ∈ level p (n + k)) :
    unionProjector p n ⟨x, NT0110CompletedTraceProjectorExtension_level_le_towerUnion p (n + k) hx⟩ =
      finiteProjector p n k ⟨x, hx⟩ := by
  unfold unionProjector
  exact NT0110CompletedTraceProjectorExtension_finiteProjector_compatible p n _ k x _ hx

private theorem NT0110CompletedTraceProjectorExtension_unionProjector_add (n : ℕ) (x y : towerUnion p) :
    unionProjector p n (x + y) = unionProjector p n x + unionProjector p n y := by
  obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p x.property
  obtain ⟨s, hs⟩ := mem_towerUnion_exists_level p y.property
  let k := max r s
  have hx : (x : PadicAlgCl p) ∈ level p (n + k) :=
    level_mono p (by omega : r ≤ n + k) hr
  have hy : (y : PadicAlgCl p) ∈ level p (n + k) :=
    level_mono p (by omega : s ≤ n + k) hs
  have hxy : ((x + y : towerUnion p) : PadicAlgCl p) ∈ level p (n + k) :=
    (level p (n + k)).add_mem hx hy
  rw [NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hxy,
    NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hx,
    NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hy]
  letI : Algebra (level p n) (level p (n + k)) :=
    (levelInclusionOfLE p (Nat.le_add_right n k)).toAlgebra
  dsimp [finiteProjector]
  exact map_add (Algebra.normalizedTrace (level p n) (level p (n + k)))
    (⟨x, hx⟩ : level p (n + k)) (⟨y, hy⟩ : level p (n + k))

private theorem NT0110CompletedTraceProjectorExtension_unionProjector_smul (n : ℕ) (c : ℚ_[p]) (x : towerUnion p) :
    unionProjector p n (c • x) = c • unionProjector p n x := by
  obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p x.property
  let k := r
  have hx : (x : PadicAlgCl p) ∈ level p (n + k) :=
    level_mono p (by omega : r ≤ n + k) hr
  have hcx : ((c • x : towerUnion p) : PadicAlgCl p) ∈ level p (n + k) := by
    simpa only [Algebra.smul_def] using
      (level p (n + k)).mul_mem (IntermediateField.algebraMap_mem _ c) hx
  rw [NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hcx, NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hx]
  dsimp [finiteProjector]
  letI : Algebra (level p n) (level p (n + k)) :=
    (levelInclusionOfLE p (Nat.le_add_right n k)).toAlgebra
  have htower : IsScalarTower ℚ_[p] (level p n) (level p (n + k)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply Subtype.ext
    rfl
  exact (Algebra.normalizedTrace (level p n) (level p (n + k))).map_smul_of_tower c
    (⟨x, hx⟩ : level p (n + k))

/-- Linear normalized trace from the increasing cyclotomic union to the
chosen finite layer. -/
noncomputable def unionProjectorLinear (n : ℕ) : towerUnion p →ₗ[ℚ_[p]] level p n where
  toFun := unionProjector p n
  map_add' := NT0110CompletedTraceProjectorExtension_unionProjector_add p n
  map_smul' := NT0110CompletedTraceProjectorExtension_unionProjector_smul p n

end
end NT0110CompletedTraceProjectorExtension

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110CoherentTowerTraceH0
open NT0110BuildActualCyclotomicTrace


noncomputable section
variable (p : ℕ) [Fact p.Prime]

private theorem NT0110CompletedTraceProjectorExtension_norm_level_inclusion {r s : ℕ} (h : r ≤ s) (x : level p r) :
    ‖levelInclusionOfLE p h x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact congrArg spectralValue
    (minpoly.algHom_eq (levelInclusionOfLE p h) (levelInclusionOfLE p h).injective x)

instance towerUnionIsAlgebraic : Algebra.IsAlgebraic ℚ_[p] (towerUnion p) :=
  IntermediateField.isAlgebraic_iSup fun r =>
    (inferInstance : Algebra.IsAlgebraic ℚ_[p] (level p r))

private theorem NT0110CompletedTraceProjectorExtension_norm_union_level (r : ℕ) (x : level p r) :
    ‖(⟨x, NT0110CompletedTraceProjectorExtension_level_le_towerUnion p r x.property⟩ : towerUnion p)‖ = ‖x‖ := by
  haveI : Algebra.IsAlgebraic ℚ_[p] (towerUnion p) :=
    IntermediateField.isAlgebraic_iSup fun r =>
      (inferInstance : Algebra.IsAlgebraic ℚ_[p] (level p r))
  rw [@NormedAlgebra.norm_eq_spectralNorm ℚ_[p] _ _ (towerUnion p) _ _
      (inferInstance : Algebra.IsAlgebraic ℚ_[p] (towerUnion p)) _
      (⟨x, NT0110CompletedTraceProjectorExtension_level_le_towerUnion p r x.property⟩ : towerUnion p),
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x]
  exact congrArg spectralValue
    (minpoly.algHom_eq (IntermediateField.inclusion (NT0110CompletedTraceProjectorExtension_level_le_towerUnion p r))
      (IntermediateField.inclusion (NT0110CompletedTraceProjectorExtension_level_le_towerUnion p r)).injective x)

private theorem NT0110CompletedTraceProjectorExtension_finiteProjector_norm_le_one (n k : ℕ) (x : level p (n + k))
    (hx : ‖x‖ ≤ 1) : ‖finiteProjector p n k x‖ ≤ 1 := by
  induction k with
  | zero =>
      change ‖Algebra.normalizedTrace (level p n) (level p n) x‖ ≤ 1
      rw [Algebra.normalizedTrace_self]
      exact hx
  | succ k ih =>
      have hstep : ‖Algebra.normalizedTrace (level p (n + k))
        (level p (n + (k + 1))) x‖ ≤ 1 := by
        have h := NT0110CompleteTraceH0Integration.actual_normalizedTrace_norm_le_one
          p (n + k) x (by simpa only [Nat.add_succ] using hx)
        simpa only [Nat.add_succ] using h
      have hcoh := normalizedTrace_coherent p
        (Nat.le_add_right n k) (by omega : n + k ≤ n + (k + 1)) x
      dsimp [finiteProjector] at *
      rw [← hcoh]
      exact ih _ hstep

private theorem NT0110CompletedTraceProjectorExtension_finiteProjector_norm_le (n k : ℕ) (x : level p (n + k)) :
    ‖finiteProjector p n k x‖ ≤ ‖(p : ℚ_[p])‖⁻¹ * ‖x‖ := by
  have hp : 0 < ‖(p : ℚ_[p])‖ := by
    rw [Padic.norm_p]
    exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  by_cases hx : x = 0
  · simp [hx, finiteProjector]
  obtain ⟨a, ha, hxa, hax⟩ :=
    NT0110ValuationWitness.uniformizer_power_rounding
      (F := ℚ_[p]) (E := level p (n + k)) (p : ℚ_[p]) hp hp1 x hx
  have haNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hscaled : ‖a⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖a‖⁻¹ * ‖x‖ ≤ ‖a‖⁻¹ * ‖a‖ :=
        mul_le_mul_of_nonneg_left hxa (inv_nonneg.mpr haNorm.le)
      _ = 1 := inv_mul_cancel₀ haNorm.ne'
  have hP := NT0110CompletedTraceProjectorExtension_finiteProjector_norm_le_one p n k (a⁻¹ • x) hscaled
  letI : Algebra (level p n) (level p (n + k)) :=
    (levelInclusionOfLE p (Nat.le_add_right n k)).toAlgebra
  haveI : IsScalarTower ℚ_[p] (level p n) (level p (n + k)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    apply Subtype.ext
    rfl
  have hlin : finiteProjector p n k (a⁻¹ • x) =
      a⁻¹ • finiteProjector p n k x := by
    exact (Algebra.normalizedTrace (level p n) (level p (n + k))).map_smul_of_tower a⁻¹ x
  rw [hlin, norm_smul, norm_inv] at hP
  calc
    ‖finiteProjector p n k x‖ = ‖a‖ * (‖a‖⁻¹ * ‖finiteProjector p n k x‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ haNorm.ne', one_mul]
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hP haNorm.le
    _ = ‖a‖ := mul_one _
    _ ≤ ‖(p : ℚ_[p])‖⁻¹ * ‖x‖ := hax

end
end NT0110CompletedTraceProjectorExtension

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110CoherentTowerTraceH0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The algebraic-union trace is uniformly bounded, independently of the
height of the chosen finite cyclotomic realization. -/
theorem unionProjector_norm_le (n : ℕ) (x : towerUnion p) :
    ‖unionProjector p n x‖ ≤ ‖(p : ℚ_[p])‖⁻¹ * ‖x‖ := by
  obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p x.property
  let k := r
  have hx : (x : PadicAlgCl p) ∈ level p (n + k) :=
    level_mono p (by omega : r ≤ n + k) hr
  rw [NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k _ hx]
  have h := NT0110CompletedTraceProjectorExtension_finiteProjector_norm_le p n k (⟨x, hx⟩ : level p (n + k))
  simpa only [NT0110CompletedTraceProjectorExtension_norm_union_level p (n + k)] using h

/-- A continuous `ℚ_p`-linear trace projector on the algebraic cyclotomic
union, with one bound independent of the finite level. -/
noncomputable def unionProjectorContinuous (n : ℕ) : towerUnion p →L[ℚ_[p]] level p n :=
  (unionProjectorLinear p n).mkContinuous ‖(p : ℚ_[p])‖⁻¹
    (unionProjector_norm_le p n)

end
end NT0110CompletedTraceProjectorExtension

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110CoherentTowerTraceH0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The `ℚ_p`-linear inclusion of the algebraic closure in its completion. -/
noncomputable def algebraicToCompletion : PadicAlgCl p →ₗ[ℚ_[p]] ℂ_[p] where
  toFun x := (x : ℂ_[p])
  map_add' x y := UniformSpace.Completion.coe_add x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def, UniformSpace.Completion.coe_mul]
    rfl

/-- The image of the algebraic union inside `C_p`, as a `ℚ_p`-submodule. -/
def algebraicUnionInCompletion : Submodule ℚ_[p] ℂ_[p] :=
  ((towerUnion p).toSubalgebra.toSubmodule).map (algebraicToCompletion p)

/-- The completed algebraic cyclotomic union as a closed submodule. -/
def completedUnion : Submodule ℚ_[p] ℂ_[p] :=
  (algebraicUnionInCompletion p).topologicalClosure

private theorem NT0110CompletedTraceProjectorExtension_completedUnion_closed : IsClosed (completedUnion p : Set ℂ_[p]) := by
  exact (algebraicUnionInCompletion p).isClosed_topologicalClosure

/-- The natural inclusion of the algebraic union in its completion. -/
noncomputable def unionEmbedding : towerUnion p →ₗ[ℚ_[p]] completedUnion p := by
  let f : towerUnion p →ₗ[ℚ_[p]] ℂ_[p] :=
    (algebraicToCompletion p).comp
      ((towerUnion p).toSubalgebra.toSubmodule).subtype
  exact f.codRestrict (completedUnion p) (by
    intro x
    apply subset_closure
    exact ⟨x, x.property, rfl⟩)

private theorem NT0110CompletedTraceProjectorExtension_norm_unionEmbedding (x : towerUnion p) :
    ‖unionEmbedding p x‖ = ‖x‖ := by
  change ‖((x : PadicAlgCl p) : ℂ_[p])‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe]
  rfl

private theorem NT0110CompletedTraceProjectorExtension_dense_unionEmbedding : DenseRange (unionEmbedding p) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rw [closure_subtype]
  have hcoe : ((Subtype.val : completedUnion p → ℂ_[p]) ''
      Set.range (unionEmbedding p)) =
      (algebraicUnionInCompletion p : Set ℂ_[p]) := by
    ext z
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨unionEmbedding p ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hcoe]
  exact x.property

/-- Continuous extension of the concrete normalized trace to the completed
cyclotomic fixed field. -/
noncomputable def completedProjector (n : ℕ) : completedUnion p →L[ℚ_[p]] level p n := by
  letI : IsUniformAddGroup (level p n) := IsUniformAddGroup.comap (IntermediateField.val (level p n))
  letI : CompleteSpace (level p n) := complete_of_proper
  exact @LinearMap.extendOfNorm ℚ_[p] ℚ_[p] (towerUnion p)
    (completedUnion p) (level p n) _ _ (RingHom.id ℚ_[p]) _ _ _ _ _ _ _ _
    (complete_of_proper : CompleteSpace (level p n))
    (unionProjectorLinear p n) (unionEmbedding p)

@[simp] theorem completedProjector_union (n : ℕ) (x : towerUnion p) :
    completedProjector p n (unionEmbedding p x) = unionProjector p n x := by
  letI : IsUniformAddGroup (level p n) := IsUniformAddGroup.comap (IntermediateField.val (level p n))
  letI : CompleteSpace (level p n) := complete_of_proper
  change (@LinearMap.extendOfNorm ℚ_[p] ℚ_[p] (towerUnion p)
    (completedUnion p) (level p n) _ _ (RingHom.id ℚ_[p]) _ _ _ _ _ _ _ _
    (complete_of_proper : CompleteSpace (level p n))
    (unionProjectorLinear p n) (unionEmbedding p))
    (unionEmbedding p x) = unionProjector p n x
  exact @LinearMap.extendOfNorm_eq ℚ_[p] ℚ_[p] (towerUnion p)
    (completedUnion p) (level p n) _ _ (RingHom.id ℚ_[p]) _ _ _ _ _ _ _ _
    (complete_of_proper : CompleteSpace (level p n))
    (unionProjectorLinear p n) (unionEmbedding p)
    (NT0110CompletedTraceProjectorExtension_dense_unionEmbedding p) ⟨‖(p : ℚ_[p])‖⁻¹, by
      intro y
      simpa only [NT0110CompletedTraceProjectorExtension_norm_unionEmbedding p y] using unionProjector_norm_le p n y⟩ x

end
end NT0110CompletedTraceProjectorExtension

namespace NT0110CompletedTraceProjectorExtension

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110CoherentTowerTraceH0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The completed trace satisfies the same uniform bound as all finite
cyclotomic levels. -/
theorem completedProjector_norm_le (n : ℕ) (x : completedUnion p) :
    ‖completedProjector p n x‖ ≤ ‖(p : ℚ_[p])‖⁻¹ * ‖x‖ := by
  letI : IsUniformAddGroup (level p n) := IsUniformAddGroup.comap (IntermediateField.val (level p n))
  letI : CompleteSpace (level p n) := complete_of_proper
  change ‖(@LinearMap.extendOfNorm ℚ_[p] ℚ_[p] (towerUnion p)
    (completedUnion p) (level p n) _ _ (RingHom.id ℚ_[p]) _ _ _ _ _ _ _ _
    (complete_of_proper : CompleteSpace (level p n))
    (unionProjectorLinear p n) (unionEmbedding p)) x‖ ≤ _
  exact @LinearMap.norm_extendOfNorm_apply_le ℚ_[p] ℚ_[p] (towerUnion p)
    (completedUnion p) (level p n) _ _ (RingHom.id ℚ_[p]) _ _ _ _ _ _ _ _
    (complete_of_proper : CompleteSpace (level p n))
    (unionProjectorLinear p n) (unionEmbedding p)
    (NT0110CompletedTraceProjectorExtension_dense_unionEmbedding p) ‖(p : ℚ_[p])‖⁻¹
    (by intro y; simpa only [NT0110CompletedTraceProjectorExtension_norm_unionEmbedding p y] using unionProjector_norm_le p n y) x

/-- Evaluation of the completed trace on an actual finite cyclotomic level. -/
theorem completedProjector_of_level (n k : ℕ) (x : level p (n + k)) :
    completedProjector p n
      (unionEmbedding p ⟨x, NT0110CompletedTraceProjectorExtension_level_le_towerUnion p (n + k) x.property⟩) =
        finiteProjector p n k x := by
  rw [completedProjector_union]
  exact NT0110CompletedTraceProjectorExtension_unionProjector_of_mem p n k x x.property

/-- The completed domain is exactly the fixed space of the cyclotomic
character kernel, via the fixed field density theorem. -/
theorem completedUnion_eq_fixed :
    (completedUnion p : Set ℂ_[p]) =
      {x : ℂ_[p] | ∀ g ∈
        (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
          (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).ker,
        g • x = x} := by
  rw [NT0110CyclotomicFixedField.cyclotomicUnion_dense_in_completed_fixed]
  rw [← towerUnion_eq_cyclotomicUnion p]
  change closure (algebraicUnionInCompletion p : Set ℂ_[p]) = _
  rfl

end
end NT0110CompletedTraceProjectorExtension

#print axioms NT0110CompletedTraceProjectorExtension.completedProjector_union
#print axioms NT0110CompletedTraceProjectorExtension.completedProjector_norm_le
#print axioms NT0110CompletedTraceProjectorExtension.completedUnion_eq_fixed
/- END NT0110CompletedTraceProjectorExtension -/

/- BEGIN NT0133TraceAlgebraicEquivarianceActual (.workspace/tmp/nt0133/NT0133TraceAlgebraicEquivarianceActual.lean) -/

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

/-- Transport of the algebraic normalized trace under an absolute Galois
    automorphism, with the intermediate field transported as well. -/
theorem normalizedTrace_galois_map
    (F : IntermediateField K (Algebraic K))
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    Algebra.normalizedTrace (F.map σ.toAlgHom) (Algebraic K) (σ x) =
      (IntermediateField.intermediateFieldMap σ F)
        (Algebra.normalizedTrace F (Algebraic K) x) := by
  let e := IntermediateField.intermediateFieldMap σ F
  let m := minpoly F x
  have hc : (algebraMap (F.map σ.toAlgHom) (Algebraic K)).comp e.toRingEquiv =
      (σ.toRingEquiv : Algebraic K →+* Algebraic K).comp
        (algebraMap F (Algebraic K)) := by
    ext a
    rfl
  have hm : m.map e.toRingEquiv =
      minpoly (F.map σ.toAlgHom) (σ x) := by
    exact minpoly.map_eq_of_equiv_equiv hc x
  rw [Algebra.normalizedTrace_minpoly,
    Algebra.normalizedTrace_minpoly, ← hm]
  simp only [Polynomial.natDegree_map, Polynomial.nextCoeff_map_eq, smul_eq_mul, map_neg, map_mul]
  change ((m.natDegree : F.map σ.toAlgHom)⁻¹) *
      -(e m.nextCoeff) = e ((m.natDegree : F)⁻¹) * -(e m.nextCoeff)
  congr 1
  calc
    (↑m.natDegree : F.map σ.toAlgHom)⁻¹ =
        (e (↑m.natDegree : F))⁻¹ := by simp only [map_natCast]
    _ = e ((↑m.natDegree : F)⁻¹) := by
      exact (map_inv₀ e.toRingHom _).symm

end
end LeanNTBench.PAdicHodge.GeneralBase

#print axioms LeanNTBench.PAdicHodge.GeneralBase.normalizedTrace_galois_map

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

/-- Every absolute Galois automorphism stabilizes the actual field generated by
    a primitive root of unity in the algebraic closure. -/
theorem cyclotomicField_galois_stable
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (n : ℕ) [NeZero n] (ζ : Algebraic K) (hζ : IsPrimitiveRoot ζ n)
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    (IntermediateField.adjoin K {ζ}).map σ.toAlgHom =
      IntermediateField.adjoin K {ζ} := by
  rw [IntermediateField.adjoin_map]
  simp only [Set.image_singleton]
  let F := IntermediateField.adjoin K {ζ}
  have hσ : σ ζ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hσ
  have hle : IntermediateField.adjoin K {σ ζ} ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    rw [← hi, ← zpow_natCast]
    exact F.pow_mem (IntermediateField.subset_adjoin K {ζ} (Set.mem_singleton _)) (i : ℤ)
  have hback : σ.symm ζ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hback
  have hζ' : ζ ∈ IntermediateField.adjoin K {σ ζ} := by
    have hmem : σ (σ.symm ζ) ∈ IntermediateField.adjoin K {σ ζ} := by
      rw [← hj, map_pow, ← zpow_natCast]
      exact (IntermediateField.adjoin K {σ ζ}).pow_mem
        (IntermediateField.subset_adjoin K {σ ζ} (Set.mem_singleton _)) (j : ℤ)
    simpa using hmem
  have hge : F ≤ IntermediateField.adjoin K {σ ζ} := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simpa only [Set.mem_singleton_iff] using hx ▸ hζ'
  exact le_antisymm hle hge

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

/-- Algebraic normalized trace commutes with every absolute Galois action
    when the intermediate field is stable. -/
theorem normalizedTrace_galois_stable
    (F : IntermediateField K (Algebraic K))
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (hF : F.map σ.toAlgHom = F) (x : Algebraic K) :
    (Algebra.normalizedTrace F (Algebraic K) (σ x) : Algebraic K) =
      σ (Algebra.normalizedTrace F (Algebraic K) x : Algebraic K) := by
  have h := normalizedTrace_galois_map K F σ x
  have hval := congrArg (fun y : F.map σ.toAlgHom => (y : Algebraic K)) h
  have hco : (Algebra.normalizedTrace (F.map σ.toAlgHom) (Algebraic K)
      (σ x) : Algebraic K) =
      (Algebra.normalizedTrace F (Algebraic K) (σ x) : Algebraic K) := by
    exact congrArg (fun H : IntermediateField K (Algebraic K) =>
      (Algebra.normalizedTrace H (Algebraic K) (σ x) : Algebraic K)) hF
  change (Algebra.normalizedTrace (F.map σ.toAlgHom) (Algebraic K)
      (σ x) : Algebraic K) =
    ((IntermediateField.intermediateFieldMap σ F)
      (Algebra.normalizedTrace F (Algebraic K) x) : Algebraic K) at hval
  rw [hco] at hval
  exact hval

/-- The actual normalized-trace projector onto a cyclotomic field commutes
    with every absolute Galois automorphism. -/
theorem cyclotomicTrace_galois_equivariant
    (n : ℕ) [NeZero n] (ζ : Algebraic K) (hζ : IsPrimitiveRoot ζ n)
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    (Algebra.normalizedTrace (IntermediateField.adjoin K {ζ}) (Algebraic K)
        (σ x) : Algebraic K) =
      σ (Algebra.normalizedTrace (IntermediateField.adjoin K {ζ})
        (Algebraic K) x : Algebraic K) := by
  exact normalizedTrace_galois_stable K _ σ
    (cyclotomicField_galois_stable K n ζ hζ σ) x

end
end LeanNTBench.PAdicHodge.GeneralBase

#print axioms LeanNTBench.PAdicHodge.GeneralBase.cyclotomicField_galois_stable

#print axioms LeanNTBench.PAdicHodge.GeneralBase.normalizedTrace_galois_stable
#print axioms LeanNTBench.PAdicHodge.GeneralBase.cyclotomicTrace_galois_equivariant

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

/-- An increasing union of actual cyclotomic fields remains stable under the
    absolute Galois action. -/
theorem cyclotomicTower_galois_stable
    (ζ : ℕ → Algebraic K) (n : ℕ → ℕ)
    (hn : ∀ i, NeZero (n i))
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    (⨆ i, IntermediateField.adjoin K {ζ i}).map σ.toAlgHom =
      (⨆ i, IntermediateField.adjoin K {ζ i}) := by
  rw [IntermediateField.map_iSup]
  congr 1
  funext i
  letI := hn i
  exact cyclotomicField_galois_stable K (n i) (ζ i) (hζ i) σ

/-- Coherent normalized trace on the algebraic union of cyclotomic levels is
    equivariant under the absolute Galois group. -/
theorem cyclotomicTowerTrace_galois_equivariant
    (ζ : ℕ → Algebraic K) (n : ℕ → ℕ)
    (hn : ∀ i, NeZero (n i))
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    (Algebra.normalizedTrace ((⨆ i, IntermediateField.adjoin K {ζ i}) :
      IntermediateField K (Algebraic K)) (Algebraic K) (σ x) : Algebraic K) =
      σ (Algebra.normalizedTrace ((⨆ i, IntermediateField.adjoin K {ζ i}) :
        IntermediateField K (Algebraic K)) (Algebraic K) x : Algebraic K) := by
  exact normalizedTrace_galois_stable K _ σ
    (cyclotomicTower_galois_stable K ζ n hn hζ σ) x

end
end LeanNTBench.PAdicHodge.GeneralBase

#print axioms LeanNTBench.PAdicHodge.GeneralBase.cyclotomicTower_galois_stable
#print axioms LeanNTBench.PAdicHodge.GeneralBase.cyclotomicTowerTrace_galois_equivariant

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

/-- A continuous extension of the actual cyclotomic normalized trace commutes
    with the completed absolute Galois action. -/
theorem completed_cyclotomicTrace_galois_equivariant
    (n : ℕ) [NeZero n] (ζ : Algebraic K) (hζ : IsPrimitiveRoot ζ n)
    (R : Completed K →L[K] Completed K)
    (hR : ∀ a : Algebraic K,
      R (a : Completed K) =
        ((Algebra.normalizedTrace (IntermediateField.adjoin K {ζ})
          (Algebraic K) a : Algebraic K) : Completed K))
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Completed K) :
    R (completedGaloisAut K σ x) = completedGaloisAut K σ (R x) := by
  apply UniformSpace.Completion.ext' (R.continuous.comp (completedGaloisAut_isometry K σ).continuous)
    ((completedGaloisAut_isometry K σ).continuous.comp R.continuous)
  intro a
  change R (completedGaloisAut K σ (a : Completed K)) =
    completedGaloisAut K σ (R (a : Completed K))
  rw [completedGaloisAut_coe, hR, hR, completedGaloisAut_coe]
  exact congrArg (fun z : Algebraic K => (z : Completed K))
    (cyclotomicTrace_galois_equivariant K n ζ hζ σ a)

end
end LeanNTBench.PAdicHodge.GeneralBase

#print axioms LeanNTBench.PAdicHodge.GeneralBase.completed_cyclotomicTrace_galois_equivariant

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K]

/-- The continuous projector onto a cyclotomic tower is equivariant when it
    extends the normalized trace on the algebraic closure. -/
theorem completed_cyclotomicTowerTrace_galois_equivariant
    (ζ : ℕ → Algebraic K) (n : ℕ → ℕ)
    (hn : ∀ i, NeZero (n i))
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (R : Completed K →L[K] Completed K)
    (hR : ∀ a : Algebraic K,
      R (a : Completed K) =
        ((Algebra.normalizedTrace
          ((⨆ i, IntermediateField.adjoin K {ζ i}) :
            IntermediateField K (Algebraic K))
          (Algebraic K) a : Algebraic K) : Completed K))
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Completed K) :
    R (completedGaloisAut K σ x) = completedGaloisAut K σ (R x) := by
  apply UniformSpace.Completion.ext'
    (R.continuous.comp (completedGaloisAut_isometry K σ).continuous)
    ((completedGaloisAut_isometry K σ).continuous.comp R.continuous)
  intro a
  change R (completedGaloisAut K σ (a : Completed K)) =
    completedGaloisAut K σ (R (a : Completed K))
  rw [completedGaloisAut_coe, hR, hR, completedGaloisAut_coe]
  exact congrArg (fun z : Algebraic K => (z : Completed K))
    (cyclotomicTowerTrace_galois_equivariant K ζ n hn hζ σ a)

end
end LeanNTBench.PAdicHodge.GeneralBase

#print axioms LeanNTBench.PAdicHodge.GeneralBase.completed_cyclotomicTowerTrace_galois_equivariant
/- END NT0133TraceAlgebraicEquivarianceActual -/

/- BEGIN NT0110ConcreteUniformGap (.workspace/tmp/NT0110ConcreteUniformGap.lean) -/

namespace NT0110ConcreteUniformGap

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual
open NT0110CoherentTowerTraceH0
open NT0110CompletedTraceProjectorExtension
open NT0110GlobalCyclotomicAutomorphismCompatible


noncomputable section

variable (p : ℕ) [Fact p.Prime]

noncomputable def algebraicProjector (n : ℕ) : PadicAlgCl p →+ PadicAlgCl p :=
  ((Algebra.linearMap (level p n) (PadicAlgCl p)).comp
    (Algebra.normalizedTrace (level p n) (PadicAlgCl p))).toAddMonoidHom

private theorem NT0110ConcreteUniformGap_norm_level_ambient (n : ℕ) (a : level p n) :
    ‖(a : PadicAlgCl p)‖ = ‖a‖ := by
  rw [← PadicAlgCl.spectralNorm_eq,
    NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact congrArg spectralValue
    (minpoly.algHom_eq (IntermediateField.val (level p n))
      Subtype.val_injective a)

theorem algebraicProjector_of_level (n k : ℕ) (x : level p (n + k)) :
    algebraicProjector p n (x : PadicAlgCl p) =
      (NT0110CompletedTraceProjectorExtension.finiteProjector p n k x : PadicAlgCl p) := by
  letI : Algebra (level p n) (level p (n + k)) :=
    (levelInclusionOfLE p (Nat.le_add_right n k)).toAlgebra
  letI : IsScalarTower (level p n) (level p (n + k)) (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rfl
  have h := Algebra.normalizedTrace_algebraMap
    (level p n) (level p (n + k)) (PadicAlgCl p)
  have hx := LinearMap.congr_fun h x
  exact congrArg Subtype.val hx

private theorem NT0110ConcreteUniformGap_algebraicProjector_step (m : ℕ) (x : level p (m + 1)) :
    algebraicProjector p m (x : PadicAlgCl p) =
      (stepProjector p m x : PadicAlgCl p) := by
  rw [algebraicProjector_of_level p m 1 x]
  rfl

theorem algebraicProjector_step_norm_le (m : ℕ) (x : level p (m + 1)) :
    ‖algebraicProjector p m (x : PadicAlgCl p)‖ ≤
      ‖lowerRoot p m - 1‖⁻¹ * ‖(x : PadicAlgCl p)‖ := by
  rw [NT0110ConcreteUniformGap_algebraicProjector_step, NT0110ConcreteUniformGap_norm_level_ambient p (m + 1) x,
    NT0110ConcreteUniformGap_norm_level_ambient p (m + 1) (stepProjector p m x)]
  exact NT0110SharpStepProjector.actual_stepProjector_norm_le p m x

theorem algebraicProjector_galois_comm (m : ℕ)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    algebraicProjector p m (σ x) = σ (algebraicProjector p m x) := by
  exact LeanNTBench.PAdicHodge.GeneralBase.normalizedTrace_galois_stable
    ℚ_[p] (level p m) σ
    (LeanNTBench.PAdicHodge.GeneralBase.cyclotomicField_galois_stable
      ℚ_[p] (p ^ (m + 1))
      (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (m + 1))
      (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (m + 1)) σ)
    x

private theorem NT0110ConcreteUniformGap_global_isometry :
    Isometry (globalCyclotomicAut p) := by
  refine Isometry.of_dist_eq fun x y => ?_
  change ‖globalCyclotomicAut p x - globalCyclotomicAut p y‖ = ‖x - y‖
  rw [← map_sub, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (globalCyclotomicAut p) (x - y)).symm

private theorem NT0110ConcreteUniformGap_relative_global_power_apply (m k : ℕ)
    (hfix : ∀ x : level p m,
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) = x)
    (x : level p (m + 1)) :
    ((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut p m k hfix x :
        level p (m + 1)) : PadicAlgCl p) =
      ((globalCyclotomicAut p) ^ k) (x : PadicAlgCl p) := by
  exact AlgEquiv.restrictNormal_commutes
    ((globalCyclotomicAut p) ^ k) (level p (m + 1)) x

private theorem NT0110ConcreteUniformGap_norm_global_power_displacement_le (k : ℕ) (x : PadicAlgCl p) :
    ‖((globalCyclotomicAut p) ^ k) x - x‖ ≤
      ‖globalCyclotomicAut p x - x‖ := by
  letI : IsUltrametricDist (PadicAlgCl p) :=
    IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have h := NT0110CompletedTraceZeroDifferenceBound.iterate_displacement_le
    (globalCyclotomicAut p).toAddEquiv (NT0110ConcreteUniformGap_global_isometry p) k x
  have hpow (j : ℕ) : ((globalCyclotomicAut p).toAddEquiv ^ j) x =
      ((globalCyclotomicAut p) ^ j) x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change globalCyclotomicAut p (((globalCyclotomicAut p).toAddEquiv ^ j) x) =
        globalCyclotomicAut p (((globalCyclotomicAut p) ^ j) x)
      exact congrArg (globalCyclotomicAut p) ih
  rw [hpow k] at h
  simpa using h

theorem odd_global_step_gap_exact_power (hpodd : Odd p) (m : ℕ)
    (x : level p (m + 1)) :
    ‖(x : PadicAlgCl p) - algebraicProjector p m x‖ ≤
      ‖(p : ℚ_[p])‖⁻¹ *
        ‖((globalCyclotomicAut p) ^ (p ^ m)) (x : PadicAlgCl p) - x‖ := by
  have h := NT0110RestrictedPowerTraceGap.odd_prime_global_power_step_gap
    p hpodd m x
  rw [← NT0110ConcreteUniformGap_norm_level_ambient p (m + 1) (x - stepProjector p m x)] at h
  rw [← NT0110ConcreteUniformGap_norm_level_ambient p (m + 1) (p : level p (m + 1))] at h
  have hpNorm : ‖((p : level p (m + 1)) : PadicAlgCl p)‖ =
      ‖(p : ℚ_[p])‖ := by
    rw [show ((p : level p (m + 1)) : PadicAlgCl p) =
      algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) by norm_cast]
    rw [PadicAlgCl.norm_extends]
  rw [hpNorm] at h
  have hf : ∀ z : level p m,
      ((globalCyclotomicAut p) ^ (p ^ m)) (z : PadicAlgCl p) = z := by
    intro z
    let ζ : PadicAlgCl p :=
      NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (m + 1)
    have hζ := NT0110GlobalPowerRelativeGeneratorArithmetic.odd_prime_global_power_lowerRoot_fixed
      p hpodd m
    have hfix : ∀ y : PadicAlgCl p,
        y ∈ IntermediateField.adjoin ℚ_[p] {ζ} →
          ((globalCyclotomicAut p) ^ (p ^ m)) y = y := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
          rcases hy with rfl
          exact hζ
      | algebraMap y => simp
      | add a b _ _ ha hb => simpa only [map_add, ha, hb]
      | inv a _ ha => simpa only [map_inv₀, ha]
      | mul a b _ _ ha hb => simpa only [map_mul, ha, hb]
    exact hfix z z.property
  have hright :
      (((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut p m (p ^ m) hf) x - x :
        level p (m + 1)) : PadicAlgCl p) =
      ((globalCyclotomicAut p) ^ (p ^ m)) (x : PadicAlgCl p) - x := by
    change (((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut p m (p ^ m) hf) x :
      level p (m + 1)) : PadicAlgCl p) - x = _
    rw [NT0110ConcreteUniformGap_relative_global_power_apply p m (p ^ m) hf x]
  rw [← NT0110ConcreteUniformGap_norm_level_ambient p (m + 1)
    ((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut p m (p ^ m) hf) x - x)] at h
  rw [hright] at h
  have hleft :
      ((x - stepProjector p m x : level p (m + 1)) : PadicAlgCl p) =
        (x : PadicAlgCl p) - algebraicProjector p m x := by
    change (x : PadicAlgCl p) - (stepProjector p m x : PadicAlgCl p) = _
    rw [NT0110ConcreteUniformGap_algebraicProjector_step p m x]
  rw [hleft] at h
  exact h

theorem odd_global_step_gap (hpodd : Odd p) (m : ℕ)
    (x : level p (m + 1)) :
    ‖(x : PadicAlgCl p) - algebraicProjector p m x‖ ≤
      ‖(p : ℚ_[p])‖⁻¹ *
        ‖globalCyclotomicAut p (x : PadicAlgCl p) - x‖ := by
  have h := odd_global_step_gap_exact_power p hpodd m x
  exact h.trans (mul_le_mul_of_nonneg_left
    (NT0110ConcreteUniformGap_norm_global_power_displacement_le p (p ^ m) x)
    (inv_nonneg.mpr (norm_nonneg _)))

theorem algebraicProjector_retract (n : ℕ) (x : level p n) :
    algebraicProjector p n (x : PadicAlgCl p) = x := by
  have h := algebraicProjector_of_level p n 0 x
  have ht : NT0110CompletedTraceProjectorExtension.finiteProjector p n 0 x = x := by
    change Algebra.normalizedTrace (level p n) (level p n) x = x
    simp
  simpa [ht] using h

theorem algebraicProjector_compat (n m : ℕ) (hnm : n ≤ m)
    (x : PadicAlgCl p) :
    algebraicProjector p n (algebraicProjector p m x) =
      algebraicProjector p n x := by
  letI : Algebra (level p n) (level p m) :=
    (levelInclusionOfLE p hnm).toAlgebra
  letI : IsScalarTower (level p n) (level p m) (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rfl
  have h := Algebra.normalizedTrace_trans_apply
    (level p n) (level p m) (PadicAlgCl p) x
  have ht : Algebra.normalizedTrace (level p n) (PadicAlgCl p)
      ((Algebra.normalizedTrace (level p m) (PadicAlgCl p) x : level p m) :
        PadicAlgCl p) =
      Algebra.normalizedTrace (level p n) (level p m)
        (Algebra.normalizedTrace (level p m) (PadicAlgCl p) x) := by
    have hh := LinearMap.congr_fun
      (Algebra.normalizedTrace_algebraMap (level p n) (level p m) (PadicAlgCl p))
      (Algebra.normalizedTrace (level p m) (PadicAlgCl p) x)
    simpa only [LinearMap.comp_apply] using hh
  change (((Algebra.normalizedTrace (level p n) (PadicAlgCl p)
      ((Algebra.normalizedTrace (level p m) (PadicAlgCl p) x : level p m) :
        PadicAlgCl p) : level p n) : PadicAlgCl p)) =
    ((Algebra.normalizedTrace (level p n) (PadicAlgCl p) x : level p n) :
      PadicAlgCl p)
  rw [ht, h]

theorem algebraic_uniform_gap_of_step (n m : ℕ) (hnm : n ≤ m)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hstepActual : ∀ j ≥ n, ∀ x : level p (j + 1),
      ‖(x : PadicAlgCl p) - algebraicProjector p j x‖ ≤
        ‖(p : ℚ_[p])‖⁻¹ *
          ‖σ (x : PadicAlgCl p) - x‖)
    (x : level p m) :
    ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤
      (‖(p : ℚ_[p])‖⁻¹ *
        Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
        ‖σ (x : PadicAlgCl p) - x‖ := by
  letI : IsUltrametricDist (PadicAlgCl p) :=
    IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let S : ℕ → Set (PadicAlgCl p) := fun j => level p (max n j)
  let R : PadicAlgCl p →+ PadicAlgCl p := algebraicProjector p n
  let P : ℕ → PadicAlgCl p →+ PadicAlgCl p :=
    fun j => if n ≤ j then algebraicProjector p j else AddMonoidHom.id _
  let γ : PadicAlgCl p →+ PadicAlgCl p := σ.toAddMonoidHom
  have hbase : ∀ z ∈ S n, R z = z := by
    intro z hz
    exact algebraicProjector_retract p n ⟨z, by simpa [S] using hz⟩
  have hdown : ∀ j, ∀ z ∈ S (j + 1), P j z ∈ S j := by
    intro j z hz
    by_cases hj : n ≤ j
    · simp only [P, hj, ↓reduceIte]
      change algebraicProjector p j z ∈ level p (max n j)
      rw [max_eq_right hj]
      exact (Algebra.normalizedTrace (level p j) (PadicAlgCl p) z).property
    · simp only [P, hj, ↓reduceIte, AddMonoidHom.id_apply]
      change z ∈ level p (max n j)
      have hje : j + 1 ≤ n := by omega
      have hjn : j ≤ n := by omega
      simpa only [S, max_eq_left hje, max_eq_left hjn] using hz
  have hcompat : ∀ j, ∀ z ∈ S (j + 1), R (P j z) = R z := by
    intro j z hz
    by_cases hj : n ≤ j
    · simp only [P, hj, ↓reduceIte]
      exact algebraicProjector_compat p n j hj z
    · simp [P, hj]
  have hstep : ∀ j, ∀ z ∈ S (j + 1),
      ‖z - P j z‖ ≤ ‖(p : ℚ_[p])‖⁻¹ * ‖γ z - z‖ := by
    intro j z hz
    by_cases hj : n ≤ j
    · simpa only [P, hj, ↓reduceIte] using
        hstepActual j hj
          ⟨z, by simpa [S, max_eq_right hj, max_eq_right (Nat.le_succ_of_le hj)] using hz⟩
    · simp only [P, hj, ↓reduceIte, AddMonoidHom.id_apply, sub_self, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  have hcomm : ∀ j, ∀ z ∈ S (j + 1), γ (P j z) = P j (γ z) := by
    intro j z hz
    by_cases hj : n ≤ j
    · simpa only [P, hj, ↓reduceIte] using
        (algebraicProjector_galois_comm p j σ z).symm
    · simp [P, hj]
  have hdiff : ∀ j, ∀ z ∈ S (j + 1), γ z - z ∈ S (j + 1) := by
    intro j z hz
    let r := max n (j + 1)
    change γ z - z ∈ level p r
    exact (level p r).sub_mem
      (by
        have hh := AlgEquiv.restrictNormal_commutes σ (level p r) ⟨z, hz⟩
        change ((AlgEquiv.restrictNormal σ (level p r) ⟨z, hz⟩ : level p r) :
          PadicAlgCl p) = σ z at hh
        change σ z ∈ level p r
        rw [← hh]
        exact (AlgEquiv.restrictNormal σ (level p r) ⟨z, hz⟩).property) hz
  have hproj : ∀ j, ∀ z ∈ S (j + 1),
      ‖P j z‖ ≤ ‖lowerRoot p j - 1‖⁻¹ * ‖z‖ := by
    intro j z hz
    by_cases hj : n ≤ j
    · simpa only [P, hj, ↓reduceIte] using
        algebraicProjector_step_norm_le p j
          ⟨z, by simpa [S, max_eq_right (Nat.le_succ_of_le hj)] using hz⟩
    · simp only [P, hj, ↓reduceIte, AddMonoidHom.id_apply]
      have hB : 1 ≤ ‖lowerRoot p j - 1‖⁻¹ :=
        (one_le_inv₀ (NT0110SharpStepProjector.root_norm_scale p j).1).mpr
          (NT0110SharpStepProjector.root_norm_scale p j).2.1.le
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hB (norm_nonneg z)
  exact NT0110UniformGapBridge.actual_tower_gap_of_local_data
    p S R P γ n ‖(p : ℚ_[p])‖⁻¹
    (inv_nonneg.mpr (norm_nonneg _)) hbase hdown hcompat hstep hcomm hdiff hproj
    m hnm x (by simpa [S, max_eq_right hnm] using x.property)

theorem odd_algebraic_uniform_gap (hpodd : Odd p) (n m : ℕ) (hnm : n ≤ m)
    (x : level p m) :
    ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤
      (‖(p : ℚ_[p])‖⁻¹ *
        Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
        ‖globalCyclotomicAut p (x : PadicAlgCl p) - x‖ := by
  exact algebraic_uniform_gap_of_step p n m hnm (globalCyclotomicAut p)
    (fun j _ y => odd_global_step_gap p hpodd j y) x

theorem two_global_step_gap_exact_power (j : ℕ) (hj : 1 ≤ j)
    (x : level 2 (j + 1)) :
    ‖(x : PadicAlgCl 2) - algebraicProjector 2 j x‖ ≤
      ‖(2 : ℚ_[2])‖⁻¹ *
        ‖((globalCyclotomicAut 2) ^ (2 ^ (j - 1))) (x : PadicAlgCl 2) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := NT0110RestrictedPowerTraceGap.two_rebased_global_power_step_gap k x
  rw [← NT0110ConcreteUniformGap_norm_level_ambient 2 (k + 2) (x - stepProjector 2 (k + 1) x)] at h
  rw [← NT0110ConcreteUniformGap_norm_level_ambient 2 (k + 2) (2 : level 2 (k + 2))] at h
  have hpNorm : ‖((2 : level 2 (k + 2)) : PadicAlgCl 2)‖ =
      ‖(2 : ℚ_[2])‖ := by
    rw [show ((2 : level 2 (k + 2)) : PadicAlgCl 2) =
      algebraMap ℚ_[2] (PadicAlgCl 2) (2 : ℚ_[2]) by norm_cast]
    rw [PadicAlgCl.norm_extends]
  rw [hpNorm] at h
  have hf : ∀ z : level 2 (k + 1),
      ((globalCyclotomicAut 2) ^ (2 ^ k)) (z : PadicAlgCl 2) = z := by
    intro z
    let ζ : PadicAlgCl 2 :=
      NT0110CyclotomicFixedField.algebraicCyclotomicRoot 2 (k + 2)
    have hζ := NT0110TwoPowerArithmetic.two_global_power_lowerRoot_fixed k
    have hfix : ∀ y : PadicAlgCl 2,
        y ∈ IntermediateField.adjoin ℚ_[2] {ζ} →
          ((globalCyclotomicAut 2) ^ (2 ^ k)) y = y := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
          rcases hy with rfl
          exact hζ
      | algebraMap y => simp
      | add a b _ _ ha hb => simpa only [map_add, ha, hb]
      | inv a _ ha => simpa only [map_inv₀, ha]
      | mul a b _ _ ha hb => simpa only [map_mul, ha, hb]
    exact hfix z z.property
  have hright :
      (((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut 2 (k + 1) (2 ^ k) hf) x - x :
        level 2 (k + 2)) : PadicAlgCl 2) =
      ((globalCyclotomicAut 2) ^ (2 ^ k)) (x : PadicAlgCl 2) - x := by
    change (((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut 2 (k + 1) (2 ^ k) hf) x :
      level 2 (k + 2)) : PadicAlgCl 2) - x = _
    rw [NT0110ConcreteUniformGap_relative_global_power_apply 2 (k + 1) (2 ^ k) hf x]
  rw [← NT0110ConcreteUniformGap_norm_level_ambient 2 (k + 2)
    ((NT0110RestrictedPowerTraceGap.globalPowerRelativeAut 2 (k + 1) (2 ^ k) hf) x - x)] at h
  rw [hright] at h
  have hleft :
      ((x - stepProjector 2 (k + 1) x : level 2 (k + 2)) : PadicAlgCl 2) =
        (x : PadicAlgCl 2) - algebraicProjector 2 (k + 1) x := by
    change (x : PadicAlgCl 2) - (stepProjector 2 (k + 1) x : PadicAlgCl 2) = _
    rw [NT0110ConcreteUniformGap_algebraicProjector_step 2 (k + 1) x]
  rw [hleft] at h
  simpa only [Nat.add_sub_cancel] using h

theorem two_global_step_gap (j : ℕ) (hj : 1 ≤ j)
    (x : level 2 (j + 1)) :
    ‖(x : PadicAlgCl 2) - algebraicProjector 2 j x‖ ≤
      ‖(2 : ℚ_[2])‖⁻¹ *
        ‖globalCyclotomicAut 2 (x : PadicAlgCl 2) - x‖ := by
  have h := two_global_step_gap_exact_power j hj x
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using
    h.trans (mul_le_mul_of_nonneg_left
      (NT0110ConcreteUniformGap_norm_global_power_displacement_le 2 (2 ^ k) x)
      (inv_nonneg.mpr (norm_nonneg _)))

theorem two_algebraic_uniform_gap (m : ℕ) (hm : 1 ≤ m)
    (x : level 2 m) :
    ‖(x : PadicAlgCl 2) - algebraicProjector 2 1 x‖ ≤
      (‖(2 : ℚ_[2])‖⁻¹ *
        Real.exp ((‖lowerRoot 2 0 - 1‖⁻¹ - 1) *
          ((2 : ℝ)⁻¹) ^ 1 * (1 - (2 : ℝ)⁻¹)⁻¹)) *
        ‖globalCyclotomicAut 2 (x : PadicAlgCl 2) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact algebraic_uniform_gap_of_step 2 1 m hm (globalCyclotomicAut 2)
    (fun j hj y => two_global_step_gap j hj y) x

theorem algebraic_uniform_gap_on_union_aut (n : ℕ)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hgap : ∀ m ≥ n, ∀ x : level p m,
      ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖σ (x : PadicAlgCl p) - x‖)
    (x : towerUnion p) :
    ‖(x : PadicAlgCl p) -
      ((unionProjector p n x : level p n) : PadicAlgCl p)‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖σ (x : PadicAlgCl p) - x‖ := by
  obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p x.property
  let m := max n r
  have hnm : n ≤ m := Nat.le_max_left n r
  have hm : (x : PadicAlgCl p) ∈ level p m :=
    level_mono p (Nat.le_max_right n r) hr
  let y : level p m := ⟨x, hm⟩
  have hh := hgap m hnm y
  have hR : algebraicProjector p n (x : PadicAlgCl p) =
      ((unionProjector p n x : level p n) : PadicAlgCl p) := by
    let k := m - n
    have heq : n + k = m := by omega
    let z : level p (n + k) :=
      ⟨x, level_mono p (by omega : m ≤ n + k) hm⟩
    have hP := algebraicProjector_of_level p n k z
    have hC := completedProjector_of_level p n k z
    have hU := completedProjector_union p n x
    have hEmb : unionEmbedding p
        ⟨z, (le_iSup (fun t : ℕ => level p t) (n + k)) z.property⟩ =
        unionEmbedding p x := by
      congr 1
    rw [hEmb, hU] at hC
    rw [← hC] at hP
    exact hP
  change ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤ _ at hh
  rwa [hR] at hh

theorem completed_uniform_gap_aut (n : ℕ)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (σC : ℂ_[p] ≃+* ℂ_[p]) (hσC : Isometry σC)
    (hcoe : ∀ z : PadicAlgCl p, σC (z : ℂ_[p]) = (σ z : ℂ_[p]))
    (hgap : ∀ m ≥ n, ∀ x : level p m,
      ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖σ (x : PadicAlgCl p) - x‖)
    (x : completedUnion p) :
    ‖(x : ℂ_[p]) -
      ((completedProjector p n x : level p n) : ℂ_[p])‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖σC (x : ℂ_[p]) - x‖ := by
  let A : ℝ := ‖(p : ℚ_[p])‖⁻¹ *
    Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
      ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)
  have hclosed : IsClosed {z : completedUnion p |
      ‖(z : ℂ_[p]) - ((completedProjector p n z : level p n) : ℂ_[p])‖ ≤
        A * ‖σC (z : ℂ_[p]) - z‖} := by
    have hL : Continuous fun z : completedUnion p =>
        ‖(z : ℂ_[p]) - ((completedProjector p n z : level p n) : ℂ_[p])‖ := by
      have hval : Continuous fun z : completedUnion p => (z : ℂ_[p]) :=
        continuous_subtype_val
      have hproj : Continuous fun z : completedUnion p =>
          ((completedProjector p n z : level p n) : ℂ_[p]) := by
        have ha : Continuous fun z : level p n => (z : PadicAlgCl p) :=
          continuous_subtype_val
        have hc : Continuous fun z : PadicAlgCl p => (z : ℂ_[p]) :=
          UniformSpace.Completion.continuous_coe (PadicAlgCl p)
        exact hc.comp (ha.comp (completedProjector p n).continuous)
      exact (hval.sub hproj).norm
    have hR : Continuous fun z : completedUnion p =>
        A * ‖σC (z : ℂ_[p]) - z‖ := by
      have hval : Continuous fun z : completedUnion p => (z : ℂ_[p]) :=
        continuous_subtype_val
      exact continuous_const.mul
        ((hσC.continuous.comp hval).sub hval).norm
    exact isClosed_le hL hR
  have hdense : DenseRange (unionEmbedding p) := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_iff_forall.mpr
    intro z
    rw [closure_subtype]
    have hcoe : ((Subtype.val : completedUnion p → ℂ_[p]) ''
        Set.range (unionEmbedding p)) =
        (algebraicUnionInCompletion p : Set ℂ_[p]) := by
      ext w
      constructor
      · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, a.property, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨unionEmbedding p ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    rw [hcoe]
    exact z.property
  refine hdense.induction_on x hclosed ?_
  intro y
  have h := algebraic_uniform_gap_on_union_aut p n σ hgap y
  rw [completedProjector_union]
  change ‖((y : PadicAlgCl p) : ℂ_[p]) -
      ((unionProjector p n y : level p n) : ℂ_[p])‖ ≤
    A * ‖σC ((y : PadicAlgCl p) : ℂ_[p]) -
      ((y : PadicAlgCl p) : ℂ_[p])‖
  rw [hcoe]
  rw [← UniformSpace.Completion.coe_sub, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact h

theorem completed_uniform_gap (n : ℕ)
    (hgap : ∀ m ≥ n, ∀ x : level p m,
      ‖(x : PadicAlgCl p) - algebraicProjector p n x‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖globalCyclotomicAut p (x : PadicAlgCl p) - x‖)
    (x : completedUnion p) :
    ‖(x : ℂ_[p]) -
      ((completedProjector p n x : level p n) : ℂ_[p])‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖completedGlobalCyclotomicAut p (x : ℂ_[p]) - x‖ := by
  exact completed_uniform_gap_aut p n (globalCyclotomicAut p)
    (completedGlobalCyclotomicAut p) (completedGlobalCyclotomicAut_isometry p)
    (fun z => LeanNTBench.PAdicHodge.completedGaloisAut_coe p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) _ z) hgap x

theorem odd_completed_uniform_gap (hpodd : Odd p) (n : ℕ)
    (x : completedUnion p) :
    ‖(x : ℂ_[p]) -
      ((completedProjector p n x : level p n) : ℂ_[p])‖ ≤
        (‖(p : ℚ_[p])‖⁻¹ *
          Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
            ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)) *
          ‖completedGlobalCyclotomicAut p (x : ℂ_[p]) - x‖ := by
  exact completed_uniform_gap p n
    (fun m hm y => odd_algebraic_uniform_gap p hpodd n m hm y) x

theorem two_completed_uniform_gap (x : completedUnion 2) :
    ‖(x : ℂ_[2]) -
      ((completedProjector 2 1 x : level 2 1) : ℂ_[2])‖ ≤
        (‖(2 : ℚ_[2])‖⁻¹ *
          Real.exp ((‖lowerRoot 2 0 - 1‖⁻¹ - 1) *
            ((2 : ℝ)⁻¹) ^ 1 * (1 - (2 : ℝ)⁻¹)⁻¹)) *
          ‖completedGlobalCyclotomicAut 2 (x : ℂ_[2]) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact completed_uniform_gap 2 1
    (fun m hm y => two_algebraic_uniform_gap m hm y) x

theorem odd_fixed_descends (hpodd : Odd p) (n : ℕ)
    (x : completedUnion p)
    (hx : completedGlobalCyclotomicAut p (x : ℂ_[p]) = x) :
    (x : ℂ_[p]) =
      ((completedProjector p n x : level p n) : ℂ_[p]) := by
  have h := odd_completed_uniform_gap p hpodd n x
  rw [hx, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem two_fixed_descends (x : completedUnion 2)
    (hx : completedGlobalCyclotomicAut 2 (x : ℂ_[2]) = x) :
    (x : ℂ_[2]) =
      ((completedProjector 2 1 x : level 2 1) : ℂ_[2]) := by
  have h := two_completed_uniform_gap x
  rw [hx, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

#print axioms odd_completed_uniform_gap
#print axioms two_completed_uniform_gap
#print axioms odd_fixed_descends
#print axioms two_fixed_descends

end
end NT0110ConcreteUniformGap
/- END NT0110ConcreteUniformGap -/

/- BEGIN NT0110PoweredUniformGap (.workspace/tmp/NT0110PoweredUniformGap.lean) -/

namespace NT0110PoweredUniformGap

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110ActualTraceInstantiation
open NT0110TraceProjectorsActual
open NT0110ConcreteUniformGap


noncomputable section

variable (p : ℕ) [Fact p.Prime]

private theorem NT0110PoweredUniformGap_algAut_isometry (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Isometry σ := by
  refine Isometry.of_dist_eq fun x y => ?_
  change ‖σ x - σ y‖ = ‖x - y‖
  rw [← map_sub, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ (x - y)).symm

private theorem NT0110PoweredUniformGap_iterate_displacement (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (k : ℕ) (x : PadicAlgCl p) :
    ‖(σ ^ k) x - x‖ ≤ ‖σ x - x‖ := by
  letI : IsUltrametricDist (PadicAlgCl p) :=
    IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have h := NT0110CompletedTraceZeroDifferenceBound.iterate_displacement_le
    σ.toAddEquiv (NT0110PoweredUniformGap_algAut_isometry p σ) k x
  have hpow (j : ℕ) : (σ.toAddEquiv ^ j) x = (σ ^ j) x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change σ ((σ.toAddEquiv ^ j) x) = σ ((σ ^ j) x)
      exact congrArg σ ih
  rw [hpow k] at h
  simpa using h

theorem global_power_displacement (b m : ℕ) (hbm : b ≤ m)
    (x : PadicAlgCl p) :
    ‖((globalCyclotomicAut p) ^ (p ^ m)) x - x‖ ≤
      ‖((globalCyclotomicAut p) ^ (p ^ b)) x - x‖ := by
  have hpow : ((globalCyclotomicAut p) ^ (p ^ b)) ^ (p ^ (m - b)) =
      (globalCyclotomicAut p) ^ (p ^ m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hbm]
  rw [← hpow]
  exact NT0110PoweredUniformGap_iterate_displacement p _ _ x

theorem odd_power_step_gap (hpodd : Odd p) (b m : ℕ) (hbm : b ≤ m)
    (x : level p (m + 1)) :
    ‖(x : PadicAlgCl p) - algebraicProjector p m x‖ ≤
      ‖(p : ℚ_[p])‖⁻¹ *
        ‖((globalCyclotomicAut p) ^ (p ^ b)) (x : PadicAlgCl p) - x‖ := by
  exact (odd_global_step_gap_exact_power p hpodd m x).trans
    (mul_le_mul_of_nonneg_left (global_power_displacement p b m hbm x)
      (inv_nonneg.mpr (norm_nonneg _)))

theorem two_power_step_gap (b m : ℕ) (hbm : b + 1 ≤ m)
    (x : level 2 (m + 1)) :
    ‖(x : PadicAlgCl 2) - algebraicProjector 2 m x‖ ≤
      ‖(2 : ℚ_[2])‖⁻¹ *
        ‖((globalCyclotomicAut 2) ^ (2 ^ b)) (x : PadicAlgCl 2) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : b ≤ m - 1 := by omega
  exact (two_global_step_gap_exact_power m (by omega) x).trans
    (mul_le_mul_of_nonneg_left (global_power_displacement 2 b (m - 1) hm x)
      (inv_nonneg.mpr (norm_nonneg _)))

theorem odd_power_algebraic_uniform_gap (hpodd : Odd p)
    (b m : ℕ) (hbm : b ≤ m) (x : level p m) :
    ‖(x : PadicAlgCl p) - algebraicProjector p b x‖ ≤
      (‖(p : ℚ_[p])‖⁻¹ *
        Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ b * (1 - (p : ℝ)⁻¹)⁻¹)) *
        ‖((globalCyclotomicAut p) ^ (p ^ b)) (x : PadicAlgCl p) - x‖ := by
  exact algebraic_uniform_gap_of_step p b m hbm
    ((globalCyclotomicAut p) ^ (p ^ b))
    (fun j hj y => odd_power_step_gap p hpodd b j hj y) x

theorem two_power_algebraic_uniform_gap (b m : ℕ) (hbm : b + 1 ≤ m)
    (x : level 2 m) :
    ‖(x : PadicAlgCl 2) - algebraicProjector 2 (b + 1) x‖ ≤
      (‖(2 : ℚ_[2])‖⁻¹ *
        Real.exp ((‖lowerRoot 2 0 - 1‖⁻¹ - 1) *
          ((2 : ℝ)⁻¹) ^ (b + 1) * (1 - (2 : ℝ)⁻¹)⁻¹)) *
        ‖((globalCyclotomicAut 2) ^ (2 ^ b)) (x : PadicAlgCl 2) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact algebraic_uniform_gap_of_step 2 (b + 1) m hbm
    ((globalCyclotomicAut 2) ^ (2 ^ b))
    (fun j hj y => two_power_step_gap b j hj y) x

noncomputable def completedGlobalPower (b : ℕ) : ℂ_[p] ≃+* ℂ_[p] :=
  LeanNTBench.PAdicHodge.completedGaloisAut p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
    (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))

theorem completedGlobalPower_isometry (b : ℕ) :
    Isometry (completedGlobalPower p b) :=
  LeanNTBench.PAdicHodge.completedGaloisAut_isometry p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) _

theorem odd_power_completed_uniform_gap (hpodd : Odd p) (b : ℕ)
    (x : NT0110CompletedTraceProjectorExtension.completedUnion p) :
    ‖(x : ℂ_[p]) -
      ((NT0110CompletedTraceProjectorExtension.completedProjector p b x : level p b) :
        ℂ_[p])‖ ≤
      (‖(p : ℚ_[p])‖⁻¹ *
        Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
          ((p : ℝ)⁻¹) ^ b * (1 - (p : ℝ)⁻¹)⁻¹)) *
        ‖completedGlobalPower p b (x : ℂ_[p]) - x‖ := by
  exact completed_uniform_gap_aut p b ((globalCyclotomicAut p) ^ (p ^ b))
    (completedGlobalPower p b) (completedGlobalPower_isometry p b)
    (fun z => LeanNTBench.PAdicHodge.completedGaloisAut_coe p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) _ z)
    (fun m hm y => odd_power_algebraic_uniform_gap p hpodd b m hm y) x

theorem two_power_completed_uniform_gap (b : ℕ)
    (x : NT0110CompletedTraceProjectorExtension.completedUnion 2) :
    ‖(x : ℂ_[2]) -
      ((NT0110CompletedTraceProjectorExtension.completedProjector 2 (b + 1) x :
        level 2 (b + 1)) : ℂ_[2])‖ ≤
      (‖(2 : ℚ_[2])‖⁻¹ *
        Real.exp ((‖lowerRoot 2 0 - 1‖⁻¹ - 1) *
          ((2 : ℝ)⁻¹) ^ (b + 1) * (1 - (2 : ℝ)⁻¹)⁻¹)) *
        ‖completedGlobalPower 2 b (x : ℂ_[2]) - x‖ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact completed_uniform_gap_aut 2 (b + 1)
    ((globalCyclotomicAut 2) ^ (2 ^ b))
    (completedGlobalPower 2 b) (completedGlobalPower_isometry 2 b)
    (fun z => LeanNTBench.PAdicHodge.completedGaloisAut_coe 2
      (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) _ z)
    (fun m hm y => two_power_algebraic_uniform_gap b m hm y) x

#print axioms odd_power_completed_uniform_gap
#print axioms two_power_completed_uniform_gap

end
end NT0110PoweredUniformGap

#print axioms NT0110PoweredUniformGap.global_power_displacement
/- END NT0110PoweredUniformGap -/

/- BEGIN NT0133TwistTransferScratch (.workspace/tmp/nt0133/NT0133TwistTransferScratch.lean) -/

namespace LeanNTBench.PAdicHodge

variable {G E : Type*} [Group G] [Field E] [MulSemiringAction G E]
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]

private noncomputable def NT0133TwistTransferScratch_cosetTwistNorm (x : E) : E :=
  ∏ q : G ⧸ H, (Quotient.out q : G) • x

omit [H.Normal] in private theorem cosetTwistNorm_ne_zero {x : E} (hx : x ≠ 0) :
    NT0133TwistTransferScratch_cosetTwistNorm H x ≠ 0 := by
  classical
  unfold NT0133TwistTransferScratch_cosetTwistNorm
  apply Finset.prod_ne_zero_iff.mpr
  intro q _ hz
  have h := congrArg (fun y : E => (Quotient.out q : G)⁻¹ • y) hz
  simpa using hx (by simpa using h)

omit [MulSemiringAction G E] in private theorem coset_character_product
    (χ : G →* Eˣ) (g : G) :
    (∏ q : G ⧸ H,
      χ ((Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q))⁻¹ * g *
        Quotient.out q)) = χ g ^ Nat.card (G ⧸ H) := by
  classical
  let f : G ⧸ H → Eˣ := fun q => χ (Quotient.out q)
  let T : G ⧸ H ≃ G ⧸ H := Equiv.mulLeft (QuotientGroup.mk g : G ⧸ H)
  have hperm : (∏ q : G ⧸ H, f (T q)) = ∏ q : G ⧸ H, f q := by
    exact Equiv.prod_comp T f
  simp_rw [map_mul, map_inv]
  change (∏ q : G ⧸ H, (f (T q))⁻¹ * χ g * f q) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [Finset.prod_inv_distrib, hperm]
  calc
    (∏ q, f q)⁻¹ * χ g ^ Nat.card (G ⧸ H) * ∏ q, f q =
        χ g ^ Nat.card (G ⧸ H) * ((∏ q, f q)⁻¹ * ∏ q, f q) := by ac_rfl
    _ = χ g ^ Nat.card (G ⧸ H) := by simp

omit [Fintype (G ⧸ H)] in private theorem coset_transition_mem
    (g : G) (q : G ⧸ H) :
    (Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q))⁻¹ * g *
        Quotient.out q ∈ H := by
  apply (QuotientGroup.eq_one_iff _).mp
  change ((QuotientGroup.mk' H)
    ((Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q))⁻¹ * g *
      Quotient.out q)) = 1
  rw [map_mul, map_mul, map_inv]
  simp only [QuotientGroup.mk'_apply, Quotient.out_eq']
  group

omit [Fintype (G ⧸ H)] in private theorem coset_action_factor
    (χ : G →* Eˣ)
    (hfix : ∀ a b : G, a • (χ b : E) = (χ b : E))
    (x : E) (htwist : ∀ h : G, h ∈ H → h • x = (χ h : E) * x)
    (g : G) (q : G ⧸ H) :
    g • ((Quotient.out q : G) • x) =
      (χ ((Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q))⁻¹ * g *
        Quotient.out q) : E) *
      ((Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q) : G) • x) := by
  let r : G := Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q)
  let h : G := r⁻¹ * g * Quotient.out q
  have hh : h ∈ H := coset_transition_mem H g q
  have hdecomp : g * Quotient.out q = r * h := by dsimp [h]; group
  calc
    g • ((Quotient.out q : G) • x) = (g * Quotient.out q) • x := (mul_smul ..).symm
    _ = (r * h) • x := by rw [hdecomp]
    _ = r • (h • x) := mul_smul ..
    _ = r • ((χ h : E) * x) := by rw [htwist h hh]
    _ = (χ h : E) * (r • x) := by rw [smul_mul', hfix]

/-- Multiplicative transfer of a twisted invariant from a normal finite-index
subgroup. The witness remains nonzero because every group element acts by an
automorphism of the field. -/
theorem twisted_invariant_transfer
    (χ : G →* Eˣ)
    (hfix : ∀ a b : G, a • (χ b : E) = (χ b : E))
    (x : E) (hx : x ≠ 0)
    (htwist : ∀ h : G, h ∈ H → h • x = (χ h : E) * x) :
    ∃ y : E, y ≠ 0 ∧
      ∀ g : G, g • y = (χ g : E) ^ Nat.card (G ⧸ H) * y := by
  refine ⟨NT0133TwistTransferScratch_cosetTwistNorm H x, cosetTwistNorm_ne_zero H hx, ?_⟩
  intro g
  let T : G ⧸ H ≃ G ⧸ H := Equiv.mulLeft (QuotientGroup.mk g : G ⧸ H)
  unfold NT0133TwistTransferScratch_cosetTwistNorm
  rw [Finset.smul_prod']
  simp_rw [coset_action_factor H χ hfix x htwist g]
  rw [Finset.prod_mul_distrib]
  have hχ := congrArg (fun u : Eˣ => (u : E)) (coset_character_product H χ g)
  have hχ' : (∏ q : G ⧸ H,
      (χ ((Quotient.out ((QuotientGroup.mk g : G ⧸ H) * q))⁻¹ * g *
        Quotient.out q) : E)) = (χ g : E) ^ Nat.card (G ⧸ H) := by
    simpa using hχ
  rw [hχ']
  congr 1
  exact Equiv.prod_comp T (fun q => (Quotient.out q : G) • x)

/-- Finite-index transfer without a normality assumption on the subgroup. -/
theorem twisted_invariant_transfer_finiteIndex
    (H : Subgroup G) [H.FiniteIndex]
    (χ : G →* Eˣ)
    (hfix : ∀ a b : G, a • (χ b : E) = (χ b : E))
    (x : E) (hx : x ≠ 0)
    (htwist : ∀ h : G, h ∈ H → h • x = (χ h : E) * x) :
    ∃ y : E, y ≠ 0 ∧
      ∀ g : G, g • y =
        (χ g : E) ^ Nat.card (G ⧸ H.normalCore) * y := by
  letI : H.normalCore.Normal := H.normalCore_normal
  letI : Fintype (G ⧸ H.normalCore) := Fintype.ofFinite _
  apply twisted_invariant_transfer H.normalCore χ hfix x hx
  intro h hh
  exact htwist h (H.normalCore_le hh)

/-- Vanishing descends from the ambient group to every finite-index subgroup:
a nonzero eigenvector for the restricted character would produce, by multiplicative
transfer, a nonzero eigenvector for a positive power of the ambient character. -/
theorem no_twisted_invariant_finiteIndex
    (H : Subgroup G) [H.FiniteIndex]
    (χ : G →* Eˣ)
    (hfix : ∀ a b : G, a • (χ b : E) = (χ b : E))
    (hvanish : ∀ (m : ℕ), 0 < m → ∀ y : E,
      (∀ g : G, g • y = (χ g : E) ^ m * y) → y = 0)
    (x : E)
    (htwist : ∀ h : G, h ∈ H → h • x = (χ h : E) * x) :
    x = 0 := by
  by_contra hx
  obtain ⟨y, hy, hyeigen⟩ :=
    twisted_invariant_transfer_finiteIndex H χ hfix x hx htwist
  have hcard : 0 < Nat.card (G ⧸ H.normalCore) := by
    exact Nat.card_pos
  exact hy (hvanish _ hcard y hyeigen)

end LeanNTBench.PAdicHodge

#print axioms LeanNTBench.PAdicHodge.twisted_invariant_transfer
#print axioms LeanNTBench.PAdicHodge.twisted_invariant_transfer_finiteIndex
#print axioms LeanNTBench.PAdicHodge.no_twisted_invariant_finiteIndex
/- END NT0133TwistTransferScratch -/

/- BEGIN NT0110TwistedH0 (.workspace/tmp/NT0110TwistedH0.lean) -/

namespace NT0110TwistedH0

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

private abbrev NT0110TwistedH0_G₀ := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

/-- Passing from a finite p-adic base to Q_p gives a finite-index subgroup
of the absolute Galois group, with index equal to the field degree. -/
theorem finiteIndex_fixingSubgroup :
    (K.fixingSubgroup : Subgroup (NT0110TwistedH0_G₀ p)).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact (Module.finrank_pos : 0 < Module.finrank ℚ_[p] K).ne'

variable [hact : MulSemiringAction (NT0110TwistedH0_G₀ p) (ℂ_[p])]

local instance : SMul (NT0110TwistedH0_G₀ p) (ℂ_[p]) := hact.toSMul

/-- A scalar eigenvector for the cyclotomic character over `K` transfers to
a scalar eigenvector for a positive character power over `ℚ_p`. -/
theorem zero_of_base_vanishing
    (χ₀ : NT0110TwistedH0_G₀ p →* (ℂ_[p])ˣ)
    (hfix : ∀ a b : NT0110TwistedH0_G₀ p, a • (χ₀ b : ℂ_[p]) = (χ₀ b : ℂ_[p]))
    (hbase : ∀ (m : ℕ), 0 < m → ∀ y : ℂ_[p],
      (∀ g : NT0110TwistedH0_G₀ p, g • y = (χ₀ g : ℂ_[p]) ^ m * y) → y = 0)
    (x : ℂ_[p])
    (hx : ∀ g : NT0110TwistedH0_G₀ p, g ∈ K.fixingSubgroup →
      g • x = (χ₀ g : ℂ_[p]) * x) : x = 0 := by
  letI : K.fixingSubgroup.FiniteIndex := finiteIndex_fixingSubgroup p K
  exact LeanNTBench.PAdicHodge.no_twisted_invariant_finiteIndex
    K.fixingSubgroup χ₀ hfix hbase x hx

end NT0110TwistedH0

namespace NT0110TwistedH0

/-! The binomial estimate is adapted from the NT-0133 contributors'
`NT0133CyclotomicRootNormScratch` calculation. -/

private theorem NT0110TwistedH0_norm_natCast_le_one {C : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C] (n : ℕ) :
    ‖(n : C)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private theorem NT0110TwistedH0_norm_sum_le_one {C ι : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [DecidableEq ι] (s : Finset ι) (f : ι → C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private theorem NT0110TwistedH0_norm_prime_pow_sub_one_le_max
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (x : C) (hx : ‖x‖ ≤ 1) :
    ‖(1 + x) ^ p - 1‖ ≤ max (‖x‖ ^ p) (‖(p : C)‖ * ‖x‖) := by
  let R : C := ∑ k ∈ Finset.Ioo 0 p,
    x ^ (p - k - 1) * ((p.choose k / p : ℕ) : C)
  have hR : ‖R‖ ≤ 1 := by
    apply NT0110TwistedH0_norm_sum_le_one _ _
    intro k hk
    rw [norm_mul, norm_pow]
    exact (mul_le_mul
      (pow_le_one₀ (norm_nonneg _) hx)
      (NT0110TwistedH0_norm_natCast_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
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
      exact max_le_max le_rfl (by
        calc
          ‖(p : C)‖ * ‖x‖ * ‖R‖ ≤ ‖(p : C)‖ * ‖x‖ * 1 :=
            mul_le_mul_of_nonneg_left hR
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := mul_one _)

/-- Explicit contraction of a principal unit under successive `p`-th powers.
The bound makes the powering step of Tate's resolvent argument quantitative. -/
theorem norm_principalUnit_primePower_sub_one_le
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (hpNorm : ‖(p : C)‖ < 1)
    (t : C) (ht : ‖t‖ < 1) (m : ℕ) :
    ‖(1 + t) ^ (p ^ m) - 1‖ ≤
      (max ‖(p : C)‖ ‖t‖) ^ m * ‖t‖ := by
  let q : ℝ := max ‖(p : C)‖ ‖t‖
  have hq0 : 0 ≤ q := le_max_of_le_left (norm_nonneg _)
  have hq1 : q < 1 := max_lt hpNorm ht
  have hqpow (n : ℕ) : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
  change ‖(1 + t) ^ (p ^ m) - 1‖ ≤ q ^ m * ‖t‖
  induction m with
  | zero => simp
  | succ m ih =>
    let x : C := (1 + t) ^ (p ^ m) - 1
    have hx : ‖x‖ ≤ ‖t‖ := by
      calc
        ‖x‖ ≤ q ^ m * ‖t‖ := ih
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (hqpow m) (norm_nonneg _)
        _ = ‖t‖ := one_mul _
    have hxp : ‖x‖ ^ p ≤ ‖t‖ * ‖x‖ := by
      have hsq : ‖x‖ ^ p ≤ ‖x‖ ^ 2 :=
        pow_le_pow_of_le_one (norm_nonneg _) (hx.trans ht.le)
          (by have := hp.two_le; omega)
      calc
        ‖x‖ ^ p ≤ ‖x‖ ^ 2 := hsq
        _ = ‖x‖ * ‖x‖ := pow_two _
        _ ≤ ‖t‖ * ‖x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hstep : ‖(1 + x) ^ p - 1‖ ≤ q * ‖x‖ := by
      calc
        ‖(1 + x) ^ p - 1‖ ≤
            max (‖x‖ ^ p) (‖(p : C)‖ * ‖x‖) :=
          NT0110TwistedH0_norm_prime_pow_sub_one_le_max p hp x (hx.trans ht.le)
        _ ≤ q * ‖x‖ := max_le
          (hxp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hrec : (1 + t) ^ (p ^ (m + 1)) - 1 = (1 + x) ^ p - 1 := by
      simp only [pow_succ, pow_mul]
      congr 1
      simp [x]
    rw [hrec]
    calc
      ‖(1 + x) ^ p - 1‖ ≤ q * ‖x‖ := hstep
      _ ≤ q * (q ^ m * ‖t‖) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (m + 1) * ‖t‖ := by rw [pow_succ]; ring

theorem principalUnit_primePower_tendsto_one
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (hpNorm : ‖(p : C)‖ < 1)
    (t : C) (ht : ‖t‖ < 1) :
    Filter.Tendsto (fun m : ℕ => (1 + t) ^ (p ^ m)) Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq : 0 ≤ max ‖(p : C)‖ ‖t‖ ∧ max ‖(p : C)‖ ‖t‖ < 1 :=
    ⟨le_max_of_le_left (norm_nonneg _), max_lt hpNorm ht⟩
  have hlim : Filter.Tendsto
      (fun m : ℕ => (max ‖(p : C)‖ ‖t‖) ^ m * ‖t‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const ‖t‖
  exact squeeze_zero (fun _ => norm_nonneg _)
    (norm_principalUnit_primePower_sub_one_le p hp hpNorm t ht) hlim

/-- Any fixed trace-gap constant eventually dominates the cyclotomic
character displacement after taking `p`-power iterates. -/
theorem principalUnit_eventually_small_for_gap
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : ℕ) (hp : p.Prime) (hpNorm : ‖(p : C)‖ < 1)
    (t : C) (ht : ‖t‖ < 1) (A : ℝ) :
    ∃ m : ℕ, A * ‖(1 + t) ^ (p ^ m) - 1‖ < 1 := by
  have hnorm : Filter.Tendsto
      (fun m : ℕ => ‖(1 + t) ^ (p ^ m) - 1‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
      (principalUnit_primePower_tendsto_one p hp hpNorm t ht))
  have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
      A * ‖(1 + t) ^ (p ^ m) - 1‖ < 1 := by
    have hprod : Filter.Tendsto
        (fun m : ℕ => A * ‖(1 + t) ^ (p ^ m) - 1‖)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using Filter.Tendsto.const_mul A hnorm
    exact hprod.eventually_lt_const (by norm_num)
  exact hsmall.exists

/-- The final norm argument in Tate's vanishing proof.  A trace-zero
eigenvector for an eigenvalue sufficiently close to one vanishes as soon as
the trace-zero complement has a uniform `γ - 1` gap. -/
theorem eigenvector_zero_of_trace_gap
    {C : Type*} [NontriviallyNormedField C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace C E]
    (R : E →+ E) (γ : E →+ E) (A : ℝ) (μ : C) (x : E)
    (hzero : R x = 0)
    (hgap : ∀ y : E, R y = 0 → ‖y‖ ≤ A * ‖γ y - y‖)
    (heigen : γ x = μ • x)
    (hsmall : A * ‖μ - 1‖ < 1) : x = 0 := by
  have hxbound : ‖x‖ ≤ (A * ‖μ - 1‖) * ‖x‖ := by
    have hsub : μ • x - x = (μ - 1) • x := by
      rw [sub_smul, one_smul]
    calc
      ‖x‖ ≤ A * ‖γ x - x‖ := hgap x hzero
      _ = (A * ‖μ - 1‖) * ‖x‖ := by
        rw [heigen, hsub, norm_smul]
        ring
  by_contra hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoef : 1 ≤ A * ‖μ - 1‖ := by
    exact (le_mul_iff_one_le_left hxpos).mp (by simpa [one_mul] using hxbound)
  exact (not_le_of_gt hsmall) hcoef

/-- If a commuting trace projector lands in the fixed space, every
nontrivial eigenvector automatically lies in its trace-zero complement. -/
theorem eigenvector_zero_of_commuting_trace_gap
    {C : Type*} [NontriviallyNormedField C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace C E]
    (R : E →ₗ[C] E) (γ : E →ₗ[C] E) (A : ℝ) (μ : C) (x : E)
    (hcomm : γ (R x) = R (γ x))
    (hfixed : γ (R x) = R x)
    (hgap : ∀ y : E, R y = 0 → ‖y‖ ≤ A * ‖γ y - y‖)
    (heigen : γ x = μ • x) (hμ : μ ≠ 1)
    (hsmall : A * ‖μ - 1‖ < 1) : x = 0 := by
  have hzero : R x = 0 := by
    have heq : μ • R x = R x := by
      calc
        μ • R x = R (μ • x) := (R.map_smul μ x).symm
        _ = R (γ x) := by rw [heigen]
        _ = γ (R x) := hcomm.symm
        _ = R x := hfixed
    have hz : (μ - 1) • R x = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hμ)
  exact eigenvector_zero_of_trace_gap R γ A μ x hzero hgap heigen hsmall

end NT0110TwistedH0
/- END NT0110TwistedH0 -/

/- BEGIN NT0110CharacterPower (.workspace/tmp/NT0110CharacterPower.lean) -/

namespace NT0110CharacterPower

open NT0110CyclotomicFixedField
open NT0110GlobalCyclotomicAutomorphismCompatible


noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- The global cyclotomic automorphism really has the intended integer
cyclotomic-character value, even though the Fontaine root tower is chosen
independently from the algebraic one. -/
theorem global_character_value :
    ((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      ((globalCyclotomicAut p).restrictScalars
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) : ℤ_[p]ˣ) : ℤ_[p]) =
      (exponent p : ℤ_[p]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) :=
        ZMod.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
  | succ n =>
      let ζ : ℂ_[p] :=
        ((algebraicCyclotomicRoot p (n + 1) : PadicAlgCl p) : ℂ_[p])
      have hζ : IsPrimitiveRoot ζ (p ^ (n + 1)) :=
        (algebraicCyclotomicRoot_primitive p (n + 1)).map_of_injective
          (f := UniformSpace.Completion.coeRingHom)
          (UniformSpace.Completion.coe_injective (PadicAlgCl p))
      have hspec := cyclotomicCharacter.spec p
        (completedGlobalCyclotomicAut p) ζ hζ.pow_eq_one
      have hact : completedGlobalCyclotomicAut p ζ = ζ ^ exponent p := by
        calc
          completedGlobalCyclotomicAut p ζ =
              ((globalCyclotomicAut p
                (algebraicCyclotomicRoot p (n + 1))) : ℂ_[p]) := by
            exact LeanNTBench.PAdicHodge.completedGaloisAut_coe p
              (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) _ _
          _ = ((algebraicCyclotomicRoot p (n + 1) ^ exponent p :
              PadicAlgCl p) : ℂ_[p]) := by
            exact congrArg (fun z : PadicAlgCl p => (z : ℂ_[p]))
              (globalCyclotomicAut_root p n)
          _ = ζ ^ exponent p := by
            exact map_pow (UniformSpace.Completion.coeRingHom) _ _
      have hpowe : ζ ^
          ((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
            (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
            ((globalCyclotomicAut p).restrictScalars
              (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) : ℤ_[p]ˣ).val.toZModPow
                (n + 1)).val = ζ ^ exponent p := by
        exact hspec.symm.trans hact
      have hmod :
          (((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
            (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
            ((globalCyclotomicAut p).restrictScalars
              (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) : ℤ_[p]ˣ).val.toZModPow
                (n + 1)).val : ZMod (p ^ (n + 1))) =
          (exponent p : ZMod (p ^ (n + 1))) := by
        have hpowmod : ζ ^ exponent p =
            ζ ^ (exponent p % (p ^ (n + 1))) := by
          exact pow_mod_orderOf ζ (exponent p) ▸ by simp [hζ.eq_orderOf]
        have hab := hζ.pow_inj (ZMod.val_lt _)
          (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _))
          (hpowe.trans hpowmod)
        apply ZMod.val_injective
        simpa only [ZMod.val_natCast,
          Nat.mod_eq_of_lt (ZMod.val_lt _)] using hab
      simpa only [ZMod.natCast_val, map_natCast, ZMod.cast_id] using hmod

private theorem NT0110CharacterPower_norm_prime_complex_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  have hco : (p : ℂ_[p]) = ((p : PadicAlgCl p) : ℂ_[p]) := by norm_cast
  rw [hco, UniformSpace.Completion.norm_coe]
  have halg : (p : PadicAlgCl p) =
      algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by norm_cast
  rw [halg, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem global_character_power_tendsto_one :
    Filter.Tendsto (fun b : ℕ =>
      ((exponent p : ℂ_[p]) ^ (p ^ b)))
      Filter.atTop (nhds 1) := by
  letI : IsUltrametricDist (ℂ_[p]) :=
    IsUltrametricDist.of_normedAlgebra ℚ_[p]
  by_cases hp2 : p = 2
  · subst p
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h4 : ‖(4 : ℂ_[2])‖ < 1 := by
      have h2 := NT0110CharacterPower_norm_prime_complex_lt_one 2
      have heq : ‖(4 : ℂ_[2])‖ = ‖(2 : ℂ_[2])‖ ^ 2 := by
        rw [show (4 : ℂ_[2]) = (2 : ℂ_[2]) ^ 2 by norm_num, norm_pow]
      rw [heq]
      exact pow_lt_one₀ (norm_nonneg _) h2 (by norm_num)
    have h := NT0110TwistedH0.principalUnit_primePower_tendsto_one
      2 Nat.prime_two (NT0110CharacterPower_norm_prime_complex_lt_one 2) (4 : ℂ_[2]) h4
    simpa [exponent, show (5 : ℂ_[2]) = 1 + 4 by norm_num] using h
  · have ht : ‖(p : ℂ_[p])‖ < 1 := NT0110CharacterPower_norm_prime_complex_lt_one p
    have h := NT0110TwistedH0.principalUnit_primePower_tendsto_one
      p Fact.out ht (p : ℂ_[p]) ht
    simpa [exponent, hp2, Nat.cast_add, add_comm] using h

end
end NT0110CharacterPower

#print axioms NT0110CharacterPower.global_character_value
#print axioms NT0110CharacterPower.global_character_power_tendsto_one
/- END NT0110CharacterPower -/

/- BEGIN NT0110CompletedPowerEquivariance (.workspace/tmp/NT0110CompletedPowerEquivariance.lean) -/

namespace NT0110CompletedPowerEquivariance

open NT0110CompletedTraceProjectorExtension
open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110ConcreteUniformGap
open NT0110PoweredUniformGap
open NT0110CoherentTowerTraceH0

noncomputable section

variable (p : ℕ) [Fact p.Prime]

private theorem NT0110CompletedPowerEquivariance_algebraic_power_mem_level (b n : ℕ) (x : level p n) :
    ((globalCyclotomicAut p) ^ (p ^ b)) (x : PadicAlgCl p) ∈ level p n := by
  have hstable := LeanNTBench.PAdicHodge.GeneralBase.cyclotomicField_galois_stable
    ℚ_[p] (p ^ (n + 1))
    (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1))
    (NT0110CyclotomicFixedField.algebraicCyclotomicRoot_primitive p (n + 1))
    ((globalCyclotomicAut p) ^ (p ^ b))
  have hmem : ((globalCyclotomicAut p) ^ (p ^ b)) (x : PadicAlgCl p) ∈
      (level p n).map ((globalCyclotomicAut p) ^ (p ^ b)).toAlgHom :=
    ⟨x, x.property, rfl⟩
  change (level p n).map (((globalCyclotomicAut p) ^ (p ^ b)).toAlgHom) =
    level p n at hstable
  simpa only [hstable] using hmem

theorem completed_power_mem_union (b : ℕ) (x : completedUnion p) :
    completedGlobalPower p b (x : ℂ_[p]) ∈ completedUnion p := by
  have hmaps : Set.MapsTo (completedGlobalPower p b)
      (algebraicUnionInCompletion p : Set ℂ_[p])
      (algebraicUnionInCompletion p : Set ℂ_[p]) := by
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := mem_towerUnion_exists_level p ha
    refine ⟨((globalCyclotomicAut p) ^ (p ^ b)) a, ?_, ?_⟩
    · exact (le_iSup (fun n => level p n) n)
        (NT0110CompletedPowerEquivariance_algebraic_power_mem_level p b n ⟨a, hn⟩)
    · change (((globalCyclotomicAut p) ^ (p ^ b)) a : ℂ_[p]) =
        completedGlobalPower p b (a : ℂ_[p])
      exact (LeanNTBench.PAdicHodge.completedGaloisAut_coe p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
        (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
          (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) a).symm
  exact ((completedGlobalPower_isometry p b).continuous.continuousWithinAt).mem_closure
    x.property hmaps

noncomputable def completedPowerLinear (b : ℕ) :
    completedUnion p →ₗ[ℚ_[p]] completedUnion p where
  toFun x := ⟨completedGlobalPower p b x, completed_power_mem_union p b x⟩
  map_add' x y := by
    apply Subtype.ext
    change completedGlobalPower p b ((x : ℂ_[p]) + y) =
      completedGlobalPower p b x + completedGlobalPower p b y
    exact map_add (completedGlobalPower p b) (x : ℂ_[p]) (y : ℂ_[p])
  map_smul' c x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [map_mul]
    congr 1
    change completedGlobalPower p b
      ((algebraMap ℚ_[p] (PadicAlgCl p) c : PadicAlgCl p) : ℂ_[p]) =
      ((algebraMap ℚ_[p] (PadicAlgCl p) c : PadicAlgCl p) : ℂ_[p])
    rw [completedGlobalPower, LeanNTBench.PAdicHodge.completedGaloisAut_coe]
    exact congrArg (fun a : PadicAlgCl p => (a : ℂ_[p]))
      (((globalCyclotomicAut p) ^ (p ^ b)).commutes c)

private theorem NT0110CompletedPowerEquivariance_completedPowerLinear_isometry (b : ℕ) :
    Isometry (completedPowerLinear p b) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (completedGlobalPower p b (x : ℂ_[p]))
    (completedGlobalPower p b (y : ℂ_[p])) = dist (x : ℂ_[p]) y
  exact (completedGlobalPower_isometry p b).dist_eq x y

private theorem NT0110CompletedPowerEquivariance_dense_unionEmbedding_local : DenseRange (unionEmbedding p) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rw [closure_subtype]
  have hcoe : ((Subtype.val : completedUnion p → ℂ_[p]) ''
      Set.range (unionEmbedding p)) =
      (algebraicUnionInCompletion p : Set ℂ_[p]) := by
    ext z
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨unionEmbedding p ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hcoe]
  exact x.property

private theorem NT0110CompletedPowerEquivariance_completedProjector_union_algebraic (n : ℕ) (x : towerUnion p) :
    (completedProjector p n (unionEmbedding p x) : PadicAlgCl p) =
      algebraicProjector p n x := by
  obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p x.property
  let k := r + n
  let y : level p (n + k) :=
    ⟨x, level_mono p (by omega : r ≤ n + k) hr⟩
  have htr := completedProjector_of_level p n k y
  have halg := algebraicProjector_of_level p n k y
  exact congrArg (fun z : level p n => (z : PadicAlgCl p)) htr |>.trans halg.symm

theorem completedProjector_power_comm (b n : ℕ) (x : completedUnion p) :
    (completedProjector p n (completedPowerLinear p b x) : ℂ_[p]) =
      completedGlobalPower p b (completedProjector p n x : ℂ_[p]) := by
  have hcont_power : Continuous (completedPowerLinear p b) :=
    (NT0110CompletedPowerEquivariance_completedPowerLinear_isometry p b).continuous
  have hlevel : Continuous (fun z : level p n => (z : ℂ_[p])) := by
    exact (UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp
      continuous_subtype_val
  have hf : Continuous (fun y : completedUnion p =>
      (completedProjector p n (completedPowerLinear p b y) : ℂ_[p])) := by
    exact hlevel.comp ((completedProjector p n).continuous.comp hcont_power)
  have hg : Continuous (fun y : completedUnion p =>
      completedGlobalPower p b (completedProjector p n y : ℂ_[p])) := by
    exact (completedGlobalPower_isometry p b).continuous.comp
      (hlevel.comp (completedProjector p n).continuous)
  have heq := (NT0110CompletedPowerEquivariance_dense_unionEmbedding_local p).equalizer hf hg (by
    funext y
    let σ := (globalCyclotomicAut p) ^ (p ^ b)
    have hy : σ (y : PadicAlgCl p) ∈ towerUnion p := by
      obtain ⟨r, hr⟩ := mem_towerUnion_exists_level p y.property
      exact (le_iSup (fun n => level p n) r)
        (NT0110CompletedPowerEquivariance_algebraic_power_mem_level p b r ⟨y, hr⟩)
    have hact : completedPowerLinear p b (unionEmbedding p y) =
        unionEmbedding p ⟨σ y, hy⟩ := by
      apply Subtype.ext
      change completedGlobalPower p b ((y : PadicAlgCl p) : ℂ_[p]) =
        ((σ (y : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p])
      exact LeanNTBench.PAdicHodge.completedGaloisAut_coe p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
        (σ.restrictScalars (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) y
    change (completedProjector p n (completedPowerLinear p b
      (unionEmbedding p y)) : ℂ_[p]) =
        completedGlobalPower p b (completedProjector p n
          (unionEmbedding p y) : ℂ_[p])
    rw [hact]
    have hleft := NT0110CompletedPowerEquivariance_completedProjector_union_algebraic p n ⟨σ y, hy⟩
    have hright := NT0110CompletedPowerEquivariance_completedProjector_union_algebraic p n y
    change ((completedProjector p n (unionEmbedding p ⟨σ y, hy⟩) :
      PadicAlgCl p) : ℂ_[p]) =
        completedGlobalPower p b
          ((completedProjector p n (unionEmbedding p y) : PadicAlgCl p) : ℂ_[p])
    rw [hleft, hright]
    change ((algebraicProjector p n (σ (y : PadicAlgCl p))) : ℂ_[p]) =
      LeanNTBench.PAdicHodge.completedGaloisAut p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
        (σ.restrictScalars (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))
        ((algebraicProjector p n (y : PadicAlgCl p)) : ℂ_[p])
    rw [LeanNTBench.PAdicHodge.completedGaloisAut_coe]
    exact congrArg (fun a : PadicAlgCl p => (a : ℂ_[p]))
      (algebraicProjector_galois_comm p n σ y))
  exact congrFun heq x

private theorem NT0110CompletedPowerEquivariance_algebraic_power_fixes_level_of_root (b n : ℕ)
    (hroot : ((globalCyclotomicAut p) ^ (p ^ b))
      (NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)) =
        NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1))
    (x : level p n) :
    ((globalCyclotomicAut p) ^ (p ^ b)) (x : PadicAlgCl p) = x := by
  let ζ := NT0110CyclotomicFixedField.algebraicCyclotomicRoot p (n + 1)
  have hfix : ∀ (y : PadicAlgCl p),
      y ∈ IntermediateField.adjoin ℚ_[p] {ζ} →
        ((globalCyclotomicAut p) ^ (p ^ b)) y = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
        rcases hy with rfl
        exact hroot
    | algebraMap y => simp
    | add a c _ _ ha hc => simpa only [map_add, ha, hc]
    | inv a _ ha => simpa only [map_inv₀, ha]
    | mul a c _ _ ha hc => simpa only [map_mul, ha, hc]
  exact hfix x x.property

theorem odd_power_fixes_level (hpodd : Odd p) (b : ℕ) (x : level p b) :
    completedGlobalPower p b (x : ℂ_[p]) = x := by
  rw [completedGlobalPower, LeanNTBench.PAdicHodge.completedGaloisAut_coe]
  exact congrArg (fun a : PadicAlgCl p => (a : ℂ_[p]))
    (NT0110CompletedPowerEquivariance_algebraic_power_fixes_level_of_root p b b
      (NT0110GlobalPowerRelativeGeneratorArithmetic.odd_prime_global_power_lowerRoot_fixed
        p hpodd b) x)

theorem two_power_fixes_level (b : ℕ) (x : level 2 (b + 1)) :
    completedGlobalPower 2 b (x : ℂ_[2]) = x := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [completedGlobalPower, LeanNTBench.PAdicHodge.completedGaloisAut_coe]
  exact congrArg (fun a : PadicAlgCl 2 => (a : ℂ_[2]))
    (NT0110CompletedPowerEquivariance_algebraic_power_fixes_level_of_root 2 b (b + 1)
      (NT0110TwoPowerArithmetic.two_global_power_lowerRoot_fixed b) x)

end
end NT0110CompletedPowerEquivariance
/- END NT0110CompletedPowerEquivariance -/

/- BEGIN NT0110TwistedEigenZero (.workspace/tmp/NT0110TwistedEigenZero.lean) -/

namespace NT0110TwistedEigenZero

open NT0110CompletedTraceProjectorExtension
open NT0110CompletedPowerEquivariance
open NT0110PoweredUniformGap
open NT0110QpCyclotomicArithmetic.LocalStructure

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem projector_zero_of_power_eigen (b n : ℕ)
    (hfix : ∀ z : level p n, completedGlobalPower p b (z : ℂ_[p]) = z)
    (μ : ℚ_[p]) (hμ : μ ≠ 1) (x : completedUnion p)
    (heigen : completedPowerLinear p b x = μ • x) :
    completedProjector p n x = 0 := by
  let R := completedProjector p n
  have heq : μ • R x = R x := by
    apply Subtype.ext
    apply UniformSpace.Completion.coe_injective
    calc
      (((μ • R x : level p n) : PadicAlgCl p) : ℂ_[p]) =
          ((R (μ • x) : level p n) : ℂ_[p]) := by rw [map_smul]
      _ = ((R (completedPowerLinear p b x) : level p n) : ℂ_[p]) := by
        rw [heigen]
      _ = completedGlobalPower p b (R x : ℂ_[p]) := by
        exact completedProjector_power_comm p b n x
      _ = (R x : ℂ_[p]) := hfix (R x)
  have hz : (μ - 1) • R x = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hμ)

theorem eigenvector_zero_of_completed_gap (b n : ℕ) (A : ℝ)
    (hfix : ∀ z : level p n, completedGlobalPower p b (z : ℂ_[p]) = z)
    (hgap : ∀ y : completedUnion p,
      ‖(y : ℂ_[p]) - (completedProjector p n y : ℂ_[p])‖ ≤
        A * ‖completedGlobalPower p b (y : ℂ_[p]) - y‖)
    (μ : ℚ_[p]) (hμ : μ ≠ 1)
    (hsmall : A * ‖(algebraMap ℚ_[p] ℂ_[p] μ) - 1‖ < 1)
    (x : completedUnion p)
    (heigen : completedPowerLinear p b x = μ • x) : x = 0 := by
  have hzero := projector_zero_of_power_eigen p b n hfix μ hμ x heigen
  have heigenC : completedGlobalPower p b (x : ℂ_[p]) =
      (algebraMap ℚ_[p] ℂ_[p] μ) * x := by
    have h := congrArg (fun z : completedUnion p => (z : ℂ_[p])) heigen
    simpa only [completedPowerLinear, Submodule.coe_smul, Algebra.smul_def] using h
  have hbound : ‖(x : ℂ_[p])‖ ≤
      (A * ‖(algebraMap ℚ_[p] ℂ_[p] μ) - 1‖) * ‖(x : ℂ_[p])‖ := by
    have hsub : (algebraMap ℚ_[p] ℂ_[p] μ) * (x : ℂ_[p]) - x =
        ((algebraMap ℚ_[p] ℂ_[p] μ) - 1) * x := by ring
    calc
      ‖(x : ℂ_[p])‖ ≤
          A * ‖completedGlobalPower p b (x : ℂ_[p]) - x‖ := by
        simpa [hzero] using hgap x
      _ = (A * ‖(algebraMap ℚ_[p] ℂ_[p] μ) - 1‖) * ‖(x : ℂ_[p])‖ := by
        rw [heigenC, hsub, norm_mul]
        ring
  by_contra hx
  have hxpos : 0 < ‖(x : ℂ_[p])‖ := norm_pos_iff.mpr (by
    intro h
    apply hx
    apply Subtype.ext
    exact h)
  have hcoef : 1 ≤ A * ‖(algebraMap ℚ_[p] ℂ_[p] μ) - 1‖ := by
    exact (le_mul_iff_one_le_left hxpos).mp (by simpa [one_mul] using hbound)
  exact (not_le_of_gt hsmall) hcoef

end
end NT0110TwistedEigenZero
/- END NT0110TwistedEigenZero -/

/- BEGIN NT0110CharacterPowerValue (.workspace/tmp/NT0110CharacterPowerValue.lean) -/

namespace NT0110CharacterPowerValue

open NT0110GlobalCyclotomicAutomorphismCompatible

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem powered_global_character_value (b : ℕ) :
    ((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) : ℤ_[p]ˣ) : ℤ_[p]) =
      (exponent p : ℤ_[p]) ^ (p ^ b) := by
  have h := NT0110CharacterPower.global_character_value p
  have hrestrict :
      (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) =
      ((globalCyclotomicAut p).restrictScalars
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) ^ (p ^ b) := by
    apply AlgEquiv.ext
    intro x
    simp only [AlgEquiv.restrictScalars_apply, AlgEquiv.coe_pow]
    congr 1
  rw [hrestrict, map_pow, Units.val_pow_eq_pow_val]
  exact congrArg (fun z : ℤ_[p] => z ^ (p ^ b)) h

private theorem NT0110CharacterPowerValue_exponent_gt_one : 1 < exponent p := by
  by_cases hp2 : p = 2
  · simp [exponent, hp2]
  · have hp : 0 < p := (Fact.out : p.Prime).pos
    simp [exponent, hp2, hp]

theorem positive_character_power_ne_one (b m : ℕ) (hm : 0 < m) :
    ((exponent p : ℚ_[p]) ^ (p ^ b)) ^ m ≠ 1 := by
  have hN : (exponent p) ^ (p ^ b * m) ≠ 1 := by
    have he : 1 < exponent p := NT0110CharacterPowerValue_exponent_gt_one p
    have hepm : 0 < p ^ b * m :=
      mul_pos (pow_pos (Fact.out : p.Prime).pos _) hm
    exact (one_lt_pow₀ he hepm.ne').ne'
  rw [← pow_mul]
  exact_mod_cast hN

end
end NT0110CharacterPowerValue
/- END NT0110CharacterPowerValue -/

/- BEGIN NT0110CharacterSmallness (.workspace/tmp/NT0110CharacterSmallness.lean) -/

namespace NT0110CharacterSmallness

open NT0110QpCyclotomicArithmetic.LocalStructure
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110ActualTraceInstantiation

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def gapConstant (n : ℕ) : ℝ :=
  ‖(p : ℚ_[p])‖⁻¹ *
    Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
      ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹)

private def NT0110CharacterSmallness_gapCeiling : ℝ :=
  ‖(p : ℚ_[p])‖⁻¹ *
    Real.exp ((‖lowerRoot p 0 - 1‖⁻¹ - 1) *
      (1 - (p : ℝ)⁻¹)⁻¹)

private theorem NT0110CharacterSmallness_gapConstant_le_ceiling (n : ℕ) :
    gapConstant p n ≤ NT0110CharacterSmallness_gapCeiling p := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hr1 : (p : ℝ)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr hp.le
  have hpow : ((p : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hroot := NT0110SharpStepProjector.root_norm_scale p 0
  have hB : 0 ≤ ‖lowerRoot p 0 - 1‖⁻¹ - 1 :=
    sub_nonneg.mpr ((one_le_inv₀ hroot.1).mpr hroot.2.1.le)
  have hden : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr hr1)
  have harg : (‖lowerRoot p 0 - 1‖⁻¹ - 1) *
      ((p : ℝ)⁻¹) ^ n * (1 - (p : ℝ)⁻¹)⁻¹ ≤
      (‖lowerRoot p 0 - 1‖⁻¹ - 1) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc
      _ ≤ (‖lowerRoot p 0 - 1‖⁻¹ - 1) * 1 *
          (1 - (p : ℝ)⁻¹)⁻¹ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hB) hden
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (inv_nonneg.mpr (norm_nonneg _))

theorem eventually_character_power_small_shift (m offset : ℕ) :
    ∀ᶠ b in Filter.atTop,
      gapConstant p (b + offset) *
        ‖((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m - 1‖ < 1 := by
  have hlim : Filter.Tendsto (fun b : ℕ =>
      ((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m)
      Filter.atTop (nhds 1) := by
    simpa using (NT0110CharacterPower.global_character_power_tendsto_one p).pow m
  have hnorm : Filter.Tendsto (fun b : ℕ =>
      ‖((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m - 1‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (hlim.sub_const 1).norm
  have hM : Filter.Tendsto (fun b : ℕ =>
      NT0110CharacterSmallness_gapCeiling p * ‖((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m - 1‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hnorm.const_mul (NT0110CharacterSmallness_gapCeiling p)
  filter_upwards [hM.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with b hb
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (NT0110CharacterSmallness_gapConstant_le_ceiling p (b + offset)) (norm_nonneg _)) hb

theorem eventually_character_power_small (m : ℕ) :
    ∀ᶠ b in Filter.atTop,
      gapConstant p b *
        ‖((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m - 1‖ < 1 := by
  simpa only [Nat.add_zero] using
    eventually_character_power_small_shift p m 0

end
end NT0110CharacterSmallness
/- END NT0110CharacterSmallness -/

/- BEGIN NT0133TwistedIndependence (.workspace/tmp/nt0133/NT0133TwistedIndependence.lean) -/

namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section

variable {K B M G ι : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
  [Group G] [Fintype ι] [DecidableEq ι]

private theorem NT0133TwistedIndependence_degree_independent_of_fibers (deg : ι → ℤ) (v : ι → M)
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
  · exact PeriodComparison.NT0133TwistedIndependence_degree_independent_of_fibers deg v hfiber

end
end LeanNTBench.PAdicHodge.PeriodComparison

#print axioms LeanNTBench.PAdicHodge.PeriodComparison.independent_weighted_vectors
#print axioms LeanNTBench.PAdicHodge.PeriodComparison.independent_twist_powers

namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal TensorProduct

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

local instance : Algebra ℚ_[p] (Completed K) :=
  ((algebraMap K (Completed K)).comp (padicToBase K p)).toAlgebra
local instance : IsScalarTower ℚ_[p] K (Completed K) :=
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

private theorem NT0133TwistedIndependence_completed_diagonal_smul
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
    (fun σ b x => @NT0133TwistedIndependence_completed_diagonal_smul K _ _ _ _ _ p _ _ _ _ V _ _ _ ρ σ b x)
    hfixedB
    deg w hw0 hweq hH0 v hweight
    (PeriodComparison.NT0133TwistedIndependence_degree_independent_of_fibers deg v hfiber)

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

#print axioms LeanNTBench.PAdicHodge.GeneralBase.nt0133_weighted_leading_independent
#print axioms LeanNTBench.PAdicHodge.GeneralBase.nt0133_weighted_leading_no_cancellation
/- END NT0133TwistedIndependence -/

/- BEGIN NT0110Injection (.workspace/tmp/NT0110-injection.lean) -/

namespace NT0110Injection

open scoped TensorProduct DirectSum
noncomputable section

variable {K B W G : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower K B W]
  [Group G]
variable (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
variable (emb : ∀ q, D q →ₗ[K] W)
variable (ξ : (⨁ q : ℤ, B ⊗[K] D q) →ₗ[B] W)

private theorem NT0110Injection_injective_of_basis_independent
    (hξ : ∀ q c d, ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
      (c ⊗ₜ[K] d)) = c • emb q d)
    (hLI : LinearIndependent B (fun i : Σ q : ℤ,
      Module.Free.ChooseBasisIndex K (D q) => emb i.1
        (Module.Free.chooseBasis K (D i.1) i.2))) : Function.Injective ξ := by
  classical
  let βD (q : ℤ) := Module.Free.chooseBasis K (D q)
  let βB (q : ℤ) := (βD q).baseChange B
  let β : Module.Basis (Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)) B
      (⨁ q : ℤ, B ⊗[K] D q) := DFinsupp.basis βB
  have hβ (i : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)) :
      ξ (β i) = emb i.1 (βD i.1 i.2) := by
    rcases i with ⟨q, j⟩
    have hval : β ⟨q, j⟩ =
        DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (βB q j) := by
      apply β.repr.injective
      rw [β.repr_self]
      change Finsupp.single ⟨q, j⟩ (1 : B) =
        (sigmaFinsuppLequivDFinsupp B).symm
          ((DFinsupp.mapRange.linearEquiv fun r => (βB r).repr)
            (DirectSum.lof B ℤ (fun r => B ⊗[K] D r) q (βB q j)))
      apply (sigmaFinsuppLequivDFinsupp B).injective
      simp only [LinearEquiv.apply_symm_apply]
      have hsigma : (sigmaFinsuppLequivDFinsupp B)
          (Finsupp.single (⟨q, j⟩ : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q))
            (1 : B)) = DFinsupp.single q (Finsupp.single j (1 : B)) := by
        exact sigmaFinsuppEquivDFinsupp_single
          (⟨q, j⟩ : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)) (1 : B)
      rw [hsigma]
      change DFinsupp.single q (Finsupp.single j (1 : B)) =
        DFinsupp.mapRange (fun r => (βB r).repr) (fun r => map_zero _)
          (DFinsupp.single q (βB q j))
      rw [DFinsupp.mapRange_single, (βB q).repr_self]
    rw [hval]
    simpa [βB, βD] using hξ q 1 (βD q j)
  have hLI' : LinearIndependent B (fun i => ξ (β i)) := by
    simpa only [hβ] using hLI
  intro x y hxy
  have hz : ξ (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have hr : Finsupp.linearCombination B (fun i => ξ (β i)) (β.repr (x-y)) = 0 := by
    change (Finsupp.linearCombination B (ξ ∘ β)) (β.repr (x-y)) = 0
    rw [Finsupp.linearCombination_linear_comp]
    simpa only [LinearMap.comp_apply, β.linearCombination_repr] using hz
  have hc : β.repr (x-y) = 0 := hLI'.finsuppLinearCombination_injective
    (by simpa using hr)
  exact sub_eq_zero.mp (β.repr.injective (by simpa using hc))

private def NT0110Injection_weightFiberEquiv (j : ℤ) :
    {i : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q) // -i.1 = j} ≃
      Module.Free.ChooseBasisIndex K (D (-j)) where
  toFun i := by
    have hi : -i.1.1 = j := i.2
    have hq : i.1.1 = -j := by omega
    exact hq ▸ i.1.2
  invFun k := ⟨⟨-j, k⟩, by simp⟩
  left_inv i := by
    rcases i with ⟨⟨q, k⟩, hq⟩
    change -q = j at hq
    have hq' : q = -j := by omega
    subst q
    rfl
  right_inv k := by rfl

private theorem NT0110Injection_weight_fiber_independent
    (hemb : ∀ q, Function.Injective (emb q)) (j : ℤ) :
    LinearIndependent K (fun i : {i : Σ q : ℤ,
      Module.Free.ChooseBasisIndex K (D q) // -i.1 = j} =>
      emb i.1.1 (Module.Free.chooseBasis K (D i.1.1) i.1.2)) := by
  let e := NT0110Injection_weightFiberEquiv (K := K) D j
  let β := Module.Free.chooseBasis K (D (-j))
  have hbase : LinearIndependent K (fun k => emb (-j) (β k)) :=
    β.linearIndependent.map' (emb (-j)) (LinearMap.ker_eq_bot.mpr (hemb (-j)))
  have hcomp := hbase.comp e e.injective
  convert hcomp using 1
  ext i
  rcases i with ⟨⟨q, k⟩, hq⟩
  change -q = j at hq
  have hq' : q = -j := by omega
  subst q
  rfl

theorem injective_of_twisted_H0
    (actB : G →* (B ≃ₐ[K] B)) (actW : G → W →+ W)
    (hsemi : ∀ g b x, actW g (b • x) = actB g b • actW g x)
    (hfixedB : ∀ b : B, (∀ g, actB g b = b) →
      ∃ k : K, algebraMap K B k = b)
    (u : G → Bˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * (((u g)^n : Bˣ) : B)) → c = 0)
    (hemb : ∀ q, Function.Injective (emb q))
    (hweight : ∀ q d g, actW g (emb q d) =
      (((u g)^(-q) : Bˣ) : B) • emb q d)
    (hξ : ∀ q c d, ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
      (c ⊗ₜ[K] d)) = c • emb q d) : Function.Injective ξ := by
  classical
  let I := Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)
  let v : I → W := fun i => emb i.1 (Module.Free.chooseBasis K (D i.1) i.2)
  have hLI : LinearIndependent B v :=
    linearIndependent_iff_finset_linearIndependent.mpr (fun s => by
      let deg : s → ℤ := fun i => -i.1.1
      have hfiber (j : ℤ) :
          LinearIndependent K (fun i : {i : s // deg i = j} => v i.1.1) := by
        let f : {i : s // deg i = j} → {i : I // -i.1 = j} :=
          fun i => ⟨i.1.1, i.2⟩
        have hf : Function.Injective f := by
          intro i k h
          apply Subtype.ext
          apply Subtype.ext
          simpa [f] using congrArg Subtype.val h
        have h := (NT0110Injection_weight_fiber_independent D emb hemb j).comp f hf
        exact h
      exact LeanNTBench.PAdicHodge.PeriodComparison.independent_twist_powers
        actB actW hsemi hfixedB deg u hH0 (fun i : s => v i.1)
        (by
          intro g i
          simpa [v, deg] using hweight (i.1.1)
            (Module.Free.chooseBasis K (D i.1.1) i.1.2) g)
        hfiber)
  exact NT0110Injection_injective_of_basis_independent D emb ξ hξ hLI

end
end NT0110Injection

#print axioms NT0110Injection.injective_of_twisted_H0
/- END NT0110Injection -/

/- BEGIN NT0110Dimension (.workspace/tmp/NT0110-dimension.lean) -/

namespace NT0110Dimension

open scoped TensorProduct
open scoped DirectSum

variable {K B W : Type*} [Field K] [Field B] [Algebra K B]
  [AddCommGroup W] [Module B W] [Module.Finite B W]
variable (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
variable (ξ : (⨁ (q : ℤ), B ⊗[K] D q) →ₗ[B] W)

private theorem NT0110Dimension_finite_nonzero_of_finite_direct_sum
    [Module.Finite B (⨁ (q : ℤ), B ⊗[K] D q)] :
    {q : ℤ | Nontrivial (D q)}.Finite := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B)
    (M := (⨁ (q : ℤ), B ⊗[K] D q))
  let T : Finset ℤ := s.biUnion fun x => (x : ⨁ (q : ℤ), B ⊗[K] D q).support
  apply Set.Finite.subset T.finite_toSet
  intro q hq
  by_contra hnot
  have hqT : q ∉ T := hnot
  have hzero : ∀ x : (⨁ (q : ℤ), B ⊗[K] D q), x q = 0 := by
    intro x
    have hx : x ∈ Submodule.span B (s : Set (⨁ (q : ℤ), B ⊗[K] D q)) := by
      rw [hs]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
        have hnotSupport : q ∉ x.support := by
          intro hmem
          exact hqT (Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩)
        simpa [DFinsupp.mem_support_iff] using hnotSupport
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul b x _ hx => simp only [DirectSum.smul_apply, hx, smul_zero]
  letI : Nontrivial (D q) := hq
  obtain ⟨d, hd⟩ := exists_ne (0 : D q)
  have ht : (1 : B) ⊗ₜ[K] d ≠ 0 := by
    intro he
    have hzero := (Module.FaithfullyFlat.tensorProduct_mk_injective
      (A := K) (B := B) (D q)) (show
        (TensorProduct.mk K B (D q)) 1 d = (TensorProduct.mk K B (D q)) 1 0 by
          simpa using he)
    exact hd hzero
  exact ht (by simpa using hzero (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
    (1 ⊗ₜ[K] d)))

theorem consequences (hinj : Function.Injective ξ) :
    {q : ℤ | Nontrivial (D q)}.Finite ∧
    (∀ q, Module.Finite K (D q)) ∧
    (Function.support fun q : ℤ => Module.finrank K (D q)).Finite ∧
    (∑' q : ℤ, Module.finrank K (D q)) ≤ Module.finrank B W ∧
    ((∑' q : ℤ, Module.finrank K (D q)) = Module.finrank B W ↔
      Function.Bijective ξ) := by
  classical
  haveI : Module.Finite B (⨁ (q : ℤ), B ⊗[K] D q) :=
    Module.Finite.of_injective ξ hinj
  have hfinite := NT0110Dimension_finite_nonzero_of_finite_direct_sum (K := K) (B := B) D
  have hDfinite (q : ℤ) : Module.Finite K (D q) := by
    letI : Module.Finite B (B ⊗[K] D q) := by
      exact Module.Finite.of_injective (ξ.comp (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q))
        (hinj.comp (by simpa only [DirectSum.lof_eq_of] using
          (DirectSum.of_injective (β := fun q => B ⊗[K] D q) q)))
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  have hsupp : (Function.support fun q : ℤ => Module.finrank K (D q)).Finite := by
    apply hfinite.subset
    intro q hq
    haveI : Module.Finite K (D q) := hDfinite q
    exact (Module.finrank_pos_iff (R := K) (M := D q)).mp
      (Nat.pos_of_ne_zero hq)
  have hsum : (∑' q : ℤ, Module.finrank K (D q)) =
      Module.finrank B (⨁ (q : ℤ), B ⊗[K] D q) := by
    let S : Set ℤ := {q | Nontrivial (D q)}
    letI : Fintype S := hfinite.fintype
    let f : (⨁ q : S, B ⊗[K] D q) →ₗ[B] (⨁ q : ℤ, B ⊗[K] D q) :=
      DirectSum.toModule B S (⨁ q : ℤ, B ⊗[K] D q)
        (fun q => DirectSum.lof B ℤ (fun q : ℤ => B ⊗[K] D q) q)
    have eval_f (x : ⨁ q : S, B ⊗[K] D q) (q : S) : f x q = x q := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i v =>
          change (DirectSum.toModule B S (⨁ r : ℤ, B ⊗[K] D r)
            (fun r => DirectSum.lof B ℤ (fun j : ℤ => B ⊗[K] D j) r))
            ((DirectSum.of (fun r : S => B ⊗[K] D r) i) v) q =
            ((DirectSum.of (fun r : S => B ⊗[K] D r) i) v) q
          rw [← DirectSum.lof_eq_of B S (fun r : S => B ⊗[K] D r) i v]
          rw [DirectSum.toModule_lof]
          by_cases hiq : i = q
          · subst q
            simp [DirectSum.lof_eq_of]
          · have hval : (i : ℤ) ≠ q := fun h => hiq (Subtype.ext h)
            simp [DirectSum.of_apply, DirectSum.lof_eq_of, hiq, hval]
      | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        apply DirectSum.ext_component B
        intro q
        have hq := congrArg (fun z : (⨁ q : ℤ, B ⊗[K] D q) => z q) h
        simpa [eval_f] using hq
      · intro x
        induction x using DirectSum.induction_on with
        | zero => exact ⟨0, by simp⟩
        | of q v =>
            by_cases hq : q ∈ S
            · refine ⟨DirectSum.lof B S (fun q : S => B ⊗[K] D q) ⟨q,hq⟩ v, ?_⟩
              change (DirectSum.toModule B S _ _) ((DirectSum.lof B S
                (fun r : S => B ⊗[K] D r) ⟨q,hq⟩) v) = _
              simp only [DirectSum.toModule_lof]
              exact DirectSum.lof_eq_of B ℤ (fun r : ℤ => B ⊗[K] D r) q v
            · haveI : Subsingleton (D q) :=
                not_nontrivial_iff_subsingleton.mp hq
              haveI : Subsingleton (B ⊗[K] D q) := inferInstance
              have hv : v = 0 := Subsingleton.elim _ _
              subst v
              exact ⟨0, by simp⟩
        | add x y hx hy =>
            obtain ⟨a, rfl⟩ := hx
            obtain ⟨b, rfl⟩ := hy
            exact ⟨a+b, by simp⟩
    have hdim := (LinearEquiv.ofBijective f hf).finrank_eq
    rw [← hdim, Module.finrank_directSum]
    letI : Fintype {q : ℤ // Nontrivial (D q)} := hfinite.fintype
    simp only [Module.finrank_baseChange]
    change (∑' q : ℤ, Module.finrank K (D q)) =
      ∑ q : {q : ℤ // Nontrivial (D q)}, Module.finrank K (D q)
    rw [tsum_eq_sum (s := hfinite.toFinset)]
    · exact Finset.sum_subtype hfinite.toFinset (by simp) _
    · intro q hq
      haveI : Subsingleton (D q) :=
        not_nontrivial_iff_subsingleton.mp (by simpa using hq)
      simp
  have hle : (∑' q : ℤ, Module.finrank K (D q)) ≤ Module.finrank B W := by
    rw [hsum]
    exact ξ.finrank_le_finrank_of_injective hinj
  have heq : (∑' q : ℤ, Module.finrank K (D q)) = Module.finrank B W ↔
      Function.Bijective ξ := by
    rw [hsum]
    constructor
    · intro h
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hinj⟩
    · intro h
      exact (LinearEquiv.ofBijective ξ h).finrank_eq
  exact ⟨hfinite, hDfinite, hsupp, hle, heq⟩

end NT0110Dimension
/- END NT0110Dimension -/

/- BEGIN NT0110FixedScalar (.workspace/tmp/NT0110FixedScalar.lean) -/

namespace NT0110FixedScalar


open BrinonConrad_Prop_2_1_2.PAdicHodge.Section02
open BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

/-- The fixed scalars of the completed algebraic closure are exactly the base field. -/
theorem fixed_scalar (c : CK p) (hc : ∀ g : GK p K, g • c = c) :
    ∃ k : K, algebraMap K (CK p) k = c := by
  let H : Subgroup (GK p K) := ⊤
  have hclosed : IsClosed (H : Set (GK p K)) := by
    change IsClosed (Set.univ : Set (GK p K))
    exact isClosed_univ
  have hopen : IsOpen (H : Set (GK p K)) := by
    change IsOpen (Set.univ : Set (GK p K))
    exact isOpen_univ
  have hmain := (prop_2_1_2 p K H hclosed).2 hopen
  have hc' : c ∈ ({x : CK p | ∀ g ∈ H, g • x = x} : Set (CK p)) := by
    intro g _
    exact hc g
  have hL : c ∈ {x : CK p | x ∈ Set.range ((↑) : PadicAlgCl p → CK p) ∧
      ∀ g ∈ H, g • x = x} := hmain.1 ▸ hc'
  rcases hL.1 with ⟨a, rfl⟩
  have ha : ∀ g : GK p K, g a = a := by
    intro g
    apply UniformSpace.Completion.coe_injective
    simpa only [smul_coe, AlgEquiv.smul_def] using hL.2 g (by simp [H])
  obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr ha
  refine ⟨k, ?_⟩
  rw [← hk]
  rfl

end NT0110FixedScalar

namespace NT0110FixedScalar

open BrinonConrad_Prop_2_1_2.PAdicHodge.Section02
open BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField
open scoped TensorProduct DirectSum

noncomputable def zpEmbed (p : ℕ) [Fact p.Prime] (CK : Type*)
    [Field CK] [Algebra ℚ_[p] CK] : ℤ_[p] →+* CK :=
  (algebraMap ℚ_[p] CK).comp PadicInt.Coe.ringHom

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

private noncomputable def NT0110FixedScalar_cycloUnits (χ : GK p K →* ℤ_[p]ˣ) : GK p K →* (CK p)ˣ :=
  (Units.map (zpEmbed p (CK p)).toMonoidHom).comp χ

theorem candidate_of_twisted_H0
    (χ : GK p K →* ℤ_[p]ˣ)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : CK p,
      (∀ g : GK p K, g • c = c * (((NT0110FixedScalar_cycloUnits p K χ g)^n : (CK p)ˣ) : CK p)) → c = 0)
    (W : Type*) [AddCommGroup W] [Module (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    (ρW : GK p K → W →+ W)
    (hρW_semilin : ∀ (g : GK p K) (c : CK p) (w : W),
      ρW g (c • w) = (g • c) • ρW g w)
    (Dq : ℤ → Type*) [∀ q, AddCommGroup (Dq q)] [∀ q, Module K (Dq q)]
    (emb : ∀ q, Dq q →ₗ[K] W)
    (hemb_inj : ∀ q, Function.Injective (emb q))
    (hemb_eigen : ∀ q (d : Dq q) g,
      ρW g (emb q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • emb q d)
    (ξ : (⨁ q : ℤ, CK p ⊗[K] Dq q) →ₗ[CK p] W)
    (hξ : ∀ q c d, ξ (DirectSum.lof (CK p) ℤ
      (fun q => CK p ⊗[K] Dq q) q (c ⊗ₜ[K] d)) = c • emb q d) :
    Function.Injective ξ ∧
    {q : ℤ | Nontrivial (Dq q)}.Finite ∧
    (∀ q, Module.Finite K (Dq q)) ∧
    (Function.support fun q : ℤ => Module.finrank K (Dq q)).Finite ∧
    (∑' q : ℤ, Module.finrank K (Dq q)) ≤ Module.finrank (CK p) W ∧
    ((∑' q : ℤ, Module.finrank K (Dq q)) = Module.finrank (CK p) W ↔
      Function.Bijective ξ) := by
  letI : MulSemiringAction (GK p K) (CK p) := mulSemiringActionGK p K
  have hbase (g : GK p K) (k : K) :
      g • (algebraMap K (CK p) k) = algebraMap K (CK p) k := by
    change g • ((k : PadicAlgCl p) : CK p) = ((k : PadicAlgCl p) : CK p)
    rw [smul_coe, AlgEquiv.smul_def]
    exact congrArg (fun a : PadicAlgCl p => (a : CK p)) (g.commutes k)
  letI : SMulCommClass (GK p K) K (CK p) := ⟨by
    intro g k c
    simp only [Algebra.smul_def, smul_mul', hbase]⟩
  let actB : GK p K →* (CK p ≃ₐ[K] CK p) :=
    MulSemiringAction.toAlgAut (GK p K) K (CK p)
  have hfixed : ∀ c : CK p, (∀ g, actB g c = c) →
      ∃ k : K, algebraMap K (CK p) k = c := by
    intro c hc
    apply fixed_scalar p K c
    intro g
    exact hc g
  have hweight : ∀ q (d : Dq q) g,
      ρW g (emb q d) =
      (((NT0110FixedScalar_cycloUnits p K χ g)^(-q) : (CK p)ˣ) : CK p) • emb q d := by
    intro q d g
    simpa [NT0110FixedScalar_cycloUnits, Units.val_zpow_eq_zpow_val] using hemb_eigen q d g
  have hinj : Function.Injective ξ :=
    NT0110Injection.injective_of_twisted_H0 Dq emb ξ actB ρW
      (by intro g c w; exact hρW_semilin g c w)
      hfixed (NT0110FixedScalar_cycloUnits p K χ) hH0 hemb_inj hweight hξ
  exact ⟨hinj, NT0110Dimension.consequences Dq ξ hinj⟩

end NT0110FixedScalar
/- END NT0110FixedScalar -/

/- BEGIN NT0110BaseH0 (.workspace/tmp/NT0110BaseH0.lean) -/

namespace NT0110BaseH0

open BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField
open NT0110CompletedTraceProjectorExtension
open NT0110CompletedPowerEquivariance
open NT0110PoweredUniformGap
open NT0110GlobalCyclotomicAutomorphismCompatible
open NT0110TwistedEigenZero
open NT0110CharacterPowerValue
open NT0110CharacterSmallness
open scoped TensorProduct DirectSum

noncomputable section

variable (p : ℕ) [Fact p.Prime]

private example (b : ℕ) (y : ℂ_[p]) :
    (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) • y =
      completedGlobalPower p b y := by
  rfl

private abbrev χ (p : ℕ) [Fact p.Prime] :=
  LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))

private example (g : GK p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) :
    PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  g.restrictScalars ℚ_[p]

private example (g : GK p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))
    (y : ℂ_[p]) :
    (g.restrictScalars ℚ_[p]) • y = g • y := by
  rfl

private def NT0110BaseH0_bottomRestriction :
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →*
      GK p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) where
  toFun g := g.restrictScalars
    (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
  map_one' := by
    apply AlgEquiv.ext
    intro x
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    rfl

def baseCharacter :
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (ℂ_[p])ˣ :=
  (Units.map (NT0110FixedScalar.zpEmbed p (ℂ_[p])).toMonoidHom).comp
    ((χ p).comp (NT0110BaseH0_bottomRestriction p))

private theorem NT0110BaseH0_baseCharacter_val
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (baseCharacter p g : ℂ_[p]) =
      (((χ p (NT0110BaseH0_bottomRestriction p g) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  rfl

theorem baseCharacter_fixed
    (a b : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    a • (baseCharacter p b : ℂ_[p]) = (baseCharacter p b : ℂ_[p]) := by
  rw [NT0110BaseH0_baseCharacter_val]
  change a • (algebraMap ℚ_[p] ℂ_[p]
    ((χ p (NT0110BaseH0_bottomRestriction p b) : ℤ_[p]) : ℚ_[p])) = _
  exact LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut_algebraMap
    ℚ_[p] a _

private theorem NT0110BaseH0_character_kernel_mem_completedUnion (m : ℕ) (y : ℂ_[p])
    (hy : ∀ g : GK p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)),
      g • y = (((χ p g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ m * y) :
    y ∈ completedUnion p := by
  change y ∈ (completedUnion p : Set ℂ_[p])
  rw [completedUnion_eq_fixed]
  intro g hg
  have hχ : χ p g = 1 := hg
  have h := hy g
  rw [hχ] at h
  have h1 : (((1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) = 1 := by norm_num
  simpa only [Units.val_one, h1, one_pow, one_mul] using h

theorem positive_twisted_H0 (m : ℕ) (hm : 0 < m) (y : ℂ_[p])
    (hy : ∀ g : GK p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)),
      g • y = (((χ p g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ m * y) : y = 0 := by
  let x : completedUnion p :=
    ⟨y, NT0110BaseH0_character_kernel_mem_completedUnion p m y hy⟩
  obtain ⟨b, hb⟩ := (Filter.eventually_atTop.1
    (eventually_character_power_small_shift p m
      (if p = 2 then 1 else 0)))
  have hsmall := hb b (le_refl b)
  have heigenc : completedGlobalPower p b y =
      (((exponent p : ℂ_[p]) ^ (p ^ b)) ^ m) * y := by
    have h := hy (((globalCyclotomicAut p) ^ (p ^ b)).restrictScalars
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))
    change completedGlobalPower p b y = _
    rw [powered_global_character_value p b] at h
    change completedGlobalPower p b y = _ at h
    convert h using 1 <;> norm_cast
    simp only [Nat.cast_pow]
  let μ : ℚ_[p] := ((exponent p : ℚ_[p]) ^ (p ^ b)) ^ m
  have hμ : μ ≠ 1 := positive_character_power_ne_one p b m hm
  have heigen : completedPowerLinear p b x = μ • x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [Algebra.smul_def]
    change completedGlobalPower p b y =
      (algebraMap ℚ_[p] ℂ_[p] μ) * y
    rw [heigenc]
    congr 1
    simp only [μ, map_pow, map_natCast]
  by_cases hp2 : p = 2
  · subst p
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hs : gapConstant 2 (b + 1) *
        ‖(algebraMap ℚ_[2] ℂ_[2] μ) - 1‖ < 1 := by
      simpa only [if_pos rfl, Nat.add_comm, μ, map_pow, map_natCast]
        using hsmall
    have hgap := NT0110PoweredUniformGap.two_power_completed_uniform_gap b
    have hx := eigenvector_zero_of_completed_gap 2 b (b + 1)
      (gapConstant 2 (b + 1))
      (two_power_fixes_level b) (by
        intro z
        exact hgap z) μ hμ hs x heigen
    exact congrArg (fun z : completedUnion 2 => (z : ℂ_[2])) hx
  · have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hs : gapConstant p b *
        ‖(algebraMap ℚ_[p] ℂ_[p] μ) - 1‖ < 1 := by
      simpa only [if_neg hp2, Nat.add_zero, μ, map_pow, map_natCast]
        using hsmall
    have hgap := NT0110PoweredUniformGap.odd_power_completed_uniform_gap p hpodd b
    have hx := eigenvector_zero_of_completed_gap p b b
      (gapConstant p b)
      (odd_power_fixes_level p hpodd b) (by
        intro z
        exact hgap z) μ hμ hs x heigen
    exact congrArg (fun z : completedUnion p => (z : ℂ_[p])) hx

theorem baseCharacter_positive_H0 (m : ℕ) (hm : 0 < m) (y : ℂ_[p])
    (hy : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      g • y = (baseCharacter p g : ℂ_[p]) ^ m * y) : y = 0 := by
  apply positive_twisted_H0 p m hm y
  intro g
  have hres : NT0110BaseH0_bottomRestriction p (g.restrictScalars ℚ_[p]) = g := by
    apply AlgEquiv.ext
    intro z
    rfl
  have h := hy (g.restrictScalars ℚ_[p])
  change g • y = _ at h
  rw [NT0110BaseH0_baseCharacter_val, hres] at h
  exact h

theorem periodCharacter_restrict_K
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [IsScalarTower (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) K (PadicAlgCl p)]
    (g : GK p K) :
    χ p (g.restrictScalars
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) =
      LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g := by
  rfl

private def NT0110BaseH0_liftedFixingAut
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hg : g ∈ K.fixingSubgroup) : GK p K :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (by
    intro k
    exact (IntermediateField.mem_fixingSubgroup_iff (K := K) g).mp hg k k.property)

private theorem NT0110BaseH0_liftedFixingAut_restrict
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hg : g ∈ K.fixingSubgroup) :
    (NT0110BaseH0_liftedFixingAut p K g hg).restrictScalars ℚ_[p] = g := by
  apply AlgEquiv.ext
  intro x
  rfl

theorem baseCharacter_power_fixed (m : ℕ)
    (a b : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    a • (((((baseCharacter p) ^ m) b : (ℂ_[p])ˣ)) : ℂ_[p]) =
      (((((baseCharacter p) ^ m) b : (ℂ_[p])ˣ)) : ℂ_[p]) := by
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  change LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut ℚ_[p] a
    ((baseCharacter p b : ℂ_[p]) ^ m) = (baseCharacter p b : ℂ_[p]) ^ m
  have hf := baseCharacter_fixed p a b
  change LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut ℚ_[p] a
    (baseCharacter p b : ℂ_[p]) = (baseCharacter p b : ℂ_[p]) at hf
  exact (map_pow (LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut ℚ_[p] a)
    (baseCharacter p b : ℂ_[p]) m).trans (congrArg (fun z : ℂ_[p] => z ^ m) hf)

theorem baseCharacter_power_positive_H0 (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (y : ℂ_[p])
    (hy : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      g • y = ((((baseCharacter p) ^ m) g : (ℂ_[p])ˣ) : ℂ_[p]) ^ k * y) :
    y = 0 := by
  apply baseCharacter_positive_H0 p (m * k) (mul_pos hm hk) y
  intro g
  simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, pow_mul]
    using hy g

private def NT0110BaseH0_baseAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (ℂ_[p]) where
  smul g y := LeanNTBench.PAdicHodge.GeneralBase.completedGaloisAut ℚ_[p] g y
  one_smul y := by
    change (LeanNTBench.PAdicHodge.GeneralBase.completedGaloisHom ℚ_[p] 1) y = y
    rw [map_one]
    rfl
  mul_smul g h y := by
    change (LeanNTBench.PAdicHodge.GeneralBase.completedGaloisHom ℚ_[p] (g * h)) y =
      (LeanNTBench.PAdicHodge.GeneralBase.completedGaloisHom ℚ_[p] g)
        ((LeanNTBench.PAdicHodge.GeneralBase.completedGaloisHom ℚ_[p] h) y)
    have hm := (LeanNTBench.PAdicHodge.GeneralBase.completedGaloisHom ℚ_[p]).map_mul g h
    exact congrArg (fun f : ℂ_[p] ≃+* ℂ_[p] => f y) hm
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y
  smul_one g := map_one _
  smul_mul g x y := map_mul _ x y

theorem K_positive_H0
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K]
    (m : ℕ) (hm : 0 < m)
    (y : ℂ_[p])
    (hy : ∀ g : GK p K,
      g • y =
        (((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g :
          ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ m * y) : y = 0 := by
  letI : IsScalarTower
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) K (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq (by intro z; rfl)
  letI : MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (ℂ_[p]) :=
    NT0110BaseH0_baseAction p
  have hindex : (K.fixingSubgroup :
      Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).FiniteIndex :=
    NT0110TwistedH0.finiteIndex_fixingSubgroup p K
  apply LeanNTBench.PAdicHodge.no_twisted_invariant_finiteIndex
    K.fixingSubgroup ((baseCharacter p) ^ m)
    (baseCharacter_power_fixed p m)
    (baseCharacter_power_positive_H0 p m · hm) y
  intro g hg
  let gK := NT0110BaseH0_liftedFixingAut p K g hg
  have h := hy gK
  change g • y = _ at h
  rw [← periodCharacter_restrict_K p K gK] at h
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rw [NT0110BaseH0_baseCharacter_val]
  convert h using 1

theorem K_negative_H0
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K]
    (m : ℕ) (hm : 0 < m)
    (y : ℂ_[p])
    (hy : ∀ g : GK p K,
      g • y =
        (((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g :
          ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ (-(m : ℤ)) * y) : y = 0 := by
  by_contra hy0
  have hpos : y⁻¹ = 0 := K_positive_H0 p K m hm y⁻¹ (by
    intro g
    have h := hy g
    change (LeanNTBench.PAdicHodge.completedGaloisAut p K g) y = _ at h
    change (LeanNTBench.PAdicHodge.completedGaloisAut p K g) y⁻¹ = _
    rw [map_inv₀, h, mul_inv_rev]
    simp only [zpow_neg, inv_inv, zpow_natCast]
    ring)
  exact hy0 (inv_eq_zero.mp hpos)

theorem K_nonzero_H0
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K]
    (n : ℤ) (hn : n ≠ 0)
    (y : ℂ_[p])
    (hy : ∀ g : GK p K,
      g • y =
        (((LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g :
          ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ n * y) : y = 0 := by
  rcases n with m | m
  · have hm : 0 < m := Nat.pos_of_ne_zero (by
      intro h
      exact hn (by simp [h]))
    apply K_positive_H0 p K m hm y
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hy
  · apply K_negative_H0 p K (m + 1) (by omega) y
    simpa only [Int.negSucc_eq] using hy

theorem K_nonzero_H0_units
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K]
    (n : ℤ) (hn : n ≠ 0)
    (y : ℂ_[p])
    (hy : ∀ g : GK p K,
      g • y = y *
        (((((Units.map (NT0110FixedScalar.zpEmbed p (ℂ_[p])).toMonoidHom)
          (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g)) ^ n :
          (ℂ_[p])ˣ) : ℂ_[p]))) : y = 0 := by
  apply K_nonzero_H0 p K n hn y
  intro g
  have h := hy g
  rw [Units.val_zpow_eq_zpow_val] at h
  change g • y = y *
    (NT0110FixedScalar.zpEmbed p (ℂ_[p])
      (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g :
        ℤ_[p])) ^ n at h
  simpa only [NT0110FixedScalar.zpEmbed, RingHom.comp_apply, mul_comm] using h

theorem candidate_from_actual_H0
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K]
    (χK : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : GK p K) (k : ℕ),
        ((χK g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
          g • ζ = ζ ^ k)
    (W : Type*) [AddCommGroup W] [Module (ℂ_[p]) W] [Module.Finite (ℂ_[p]) W]
    [Module K W] [IsScalarTower K (ℂ_[p]) W]
    (ρW : GK p K → W →+ W)
    (hρW_semilin : ∀ (g : GK p K) (c : ℂ_[p]) (w : W),
      ρW g (c • w) = (g • c) • ρW g w)
    (Dq : ℤ → Type*) [∀ q, AddCommGroup (Dq q)] [∀ q, Module K (Dq q)]
    (emb : ∀ q, Dq q →ₗ[K] W)
    (hemb_inj : ∀ q, Function.Injective (emb q))
    (hemb_eigen : ∀ q (d : Dq q) g,
      ρW g (emb q d) =
        NT0110FixedScalar.zpEmbed p (ℂ_[p]) (χK g : ℤ_[p]) ^ (-q) • emb q d)
    (ξ : (⨁ q : ℤ, ℂ_[p] ⊗[K] Dq q) →ₗ[ℂ_[p]] W)
    (hξ : ∀ q c d, ξ (DirectSum.lof (ℂ_[p]) ℤ
      (fun q => ℂ_[p] ⊗[K] Dq q) q (c ⊗ₜ[K] d)) = c • emb q d) :
    Function.Injective ξ ∧
    {q : ℤ | Nontrivial (Dq q)}.Finite ∧
    (∀ q, Module.Finite K (Dq q)) ∧
    (Function.support fun q : ℤ => Module.finrank K (Dq q)).Finite ∧
    (∑' q : ℤ, Module.finrank K (Dq q)) ≤ Module.finrank (ℂ_[p]) W ∧
    ((∑' q : ℤ, Module.finrank K (Dq q)) = Module.finrank (ℂ_[p]) W ↔
      Function.Bijective ξ) := by
  have hχ := NT0110CyclotomicFixedField.character_eq_periodCyclotomicCharacter
    p K χK hχ_cyclo
  subst χK
  apply NT0110FixedScalar.candidate_of_twisted_H0 p K
    (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K)
  · intro n hn y hy
    exact K_nonzero_H0_units p K n hn y hy
  · exact hρW_semilin
  · exact hemb_inj
  · exact hemb_eigen
  · exact hξ

end
end NT0110BaseH0
/- END NT0110BaseH0 -/




/- Proof auxiliary material consolidated from .workspace/tmp/NT0117Coordinate.lean. -/

theorem weight_coordinate_zero
    (B G V : Type*) [Field B] [Group G] [AddCommGroup V] [Module B V]
    (u : G → Bˣ) (actB : G → B → B) (rho : G → V → V)
    (coord : V →ₗ[B] B) (v : V) (weight r : ℤ)
    (hcoord : ∀ g v,
      coord (rho g v) = actB g (coord v) * ((u g)^(-weight) : Bˣ))
    (heig : ∀ g, rho g v = ((u g)^(-r) : Bˣ) • v)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * ((u g)^n : Bˣ)) → c = 0)
    (hwr : weight ≠ r) : coord v = 0 := by
  apply hH0 (weight - r) (sub_ne_zero.mpr hwr) (coord v)
  intro g
  have h : actB g (coord v) * ((u g)^(-weight) : Bˣ) =
      ((u g)^(-r) : Bˣ) * coord v := by
    rw [← hcoord, heig]
    simp [Units.smul_def, Units.val_zpow_eq_zpow_val]
  apply (mul_right_cancel₀ (Units.ne_zero ((u g)^(-weight))))
  calc
    actB g (coord v) * ((u g)^(-weight) : Bˣ) =
        ((u g)^(-r) : Bˣ) * coord v := h
    _ = (coord v * ((u g)^(weight-r) : Bˣ)) *
        ((u g)^(-weight) : Bˣ) := by
      calc
        ((u g)^(-r) : Bˣ) * coord v =
            coord v * ((u g)^(-r) : Bˣ) := mul_comm _ _
        _ = coord v * (((u g)^(weight-r) : Bˣ) * ((u g)^(-weight) : Bˣ)) := by
          congr 1
          rw [← Units.val_mul, ← zpow_add]
          have hexp : weight - r + -weight = -r := by omega
          rw [hexp]
        _ = _ := by rw [mul_assoc]

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117ActionCoordinate.lean. -/

open scoped TensorProduct DirectSum

theorem directSum_action_component
    (K B G : Type*) [Field K] [Field B] [Algebra K B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (ρ : G → (⨁ q : ℤ, B ⊗[K] D q) →+ (⨁ q : ℤ, B ⊗[K] D q))
    (u : G → Bˣ)
    (hρ : ∀ g q (c : B) (d : D q),
      ρ g (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d)) =
        DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
          (((((u g)^(-q) : Bˣ) : B) * g • c) ⊗ₜ[K] d))
    (g : G) (q : ℤ) (v : ⨁ q : ℤ, B ⊗[K] D q) :
    (ρ g v) q = (((u g)^(-q) : Bˣ) : B) •
      (TensorProduct.map (MulSemiringAction.toAlgAut G K B g).toLinearMap
        (LinearMap.id (R := K) (M := D q)) (v q)) := by
  classical
  let f : (⨁ q : ℤ, B ⊗[K] D q) →+
      (B ⊗[K] D q) :=
    (DirectSum.component B ℤ (fun q => B ⊗[K] D q) q).toAddMonoidHom.comp (ρ g)
  let e := MulSemiringAction.toAlgAut G K B g
  let t : (B ⊗[K] D q) →ₗ[K] (B ⊗[K] D q) :=
    TensorProduct.map e.toLinearMap (LinearMap.id (R := K) (M := D q))
  let f' : (⨁ q : ℤ, B ⊗[K] D q) →+ (B ⊗[K] D q) :=
    (((((u g)^(-q) : Bˣ) : B) • t) :
      (B ⊗[K] D q) →ₗ[K] (B ⊗[K] D q)).toAddMonoidHom.comp
      (DirectSum.component B ℤ (fun q => B ⊗[K] D q) q).toAddMonoidHom
  have heq : f = f' := by
    apply DirectSum.addHom_ext'
    intro j
    ext x
    induction x with
    | zero => simp
    | tmul c d =>
      by_cases hj : j = q
      · subst j
        change (ρ g (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
          (c ⊗ₜ[K] d))) q = _
        rw [hρ]
        change _ = (((((u g)^(-q) : Bˣ) : B) •
          TensorProduct.map e.toLinearMap (LinearMap.id (R := K) (M := D q)))
            ((DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d)) q))
        simp [e, TensorProduct.smul_tmul', MulSemiringAction.toAlgAut_apply]
      · change (ρ g (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) j
          (c ⊗ₜ[K] d))) q = _
        rw [hρ]
        have hj' : q ≠ j := Ne.symm hj
        have hzero : (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) j
          (c ⊗ₜ[K] d)) q = 0 := by
            exact DirectSum.of_eq_of_ne j q _ hj'
        have hzero' : (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) j
          (((((u g)^(-j) : Bˣ) : B) * g • c) ⊗ₜ[K] d)) q = 0 := by
            exact DirectSum.of_eq_of_ne j q _ hj'
        rw [hzero']
        dsimp [f']
        have hc : (DirectSum.component B ℤ (fun q => B ⊗[K] D q) q)
            (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) j (c ⊗ₜ[K] d)) = 0 := by
          rw [DirectSum.component.of]
          simp [hj]
        have hc' : (DirectSum.component B ℤ (fun q => B ⊗[K] D q) q)
            (DirectSum.of (fun i => B ⊗[K] D i) j (c ⊗ₜ[K] d)) = 0 := by
          simpa only [DirectSum.lof_eq_of] using hc
        rw [hc']
        simp
    | add x y hx hy => simp [map_add, hx, hy]
  exact congrArg (fun f : (⨁ q : ℤ, B ⊗[K] D q) →+ (B ⊗[K] D q) => f v) heq

theorem basis_coordinate_action
    (K B G D : Type*) [Field K] [Field B] [Algebra K B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
    [AddCommGroup D] [Module K D]
    (g : G) (x : B ⊗[K] D)
    (i : Module.Free.ChooseBasisIndex K D) :
    ((Module.Free.chooseBasis K D).baseChange B).repr
      (TensorProduct.map (MulSemiringAction.toAlgAut G K B g).toLinearMap
        (LinearMap.id (R := K) (M := D)) x) i =
      g • (((Module.Free.chooseBasis K D).baseChange B).repr x i) := by
  induction x with
  | zero => simp
  | tmul c d =>
    simp [TensorProduct.map_tmul, Module.Basis.baseChange_repr_tmul,
      MulSemiringAction.toAlgAut_apply]
    simpa using (SMulCommClass.smul_comm g
      (((Module.Free.chooseBasis K D).repr d) i) c).symm
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, smul_add]
    rw [hx, hy]

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117FixedCoordinates.lean. -/

open scoped TensorProduct

theorem one_tmul_of_fixed_coordinates
    (K F D : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (x : F ⊗[K] D)
    (h : ∀ i : Module.Free.ChooseBasisIndex K D,
      ∃ k : K, algebraMap K F k =
        ((Module.Free.chooseBasis K D).baseChange F).repr x i) :
    ∃ d : D, x = (1 : F) ⊗ₜ[K] d := by
  classical
  let b := Module.Free.chooseBasis K D
  let β := b.baseChange F
  choose k hk using h
  let d : D := ∑ i : Module.Free.ChooseBasisIndex K D, k i • b i
  refine ⟨d, ?_⟩
  apply β.repr.injective
  ext i
  change (β.repr x) i = _
  have hi := hk i
  change algebraMap K F (k i) = (β.repr x) i at hi
  rw [← hi]
  simp [d, β, b]
  simp [Finsupp.single_apply]
  simp [Algebra.smul_def]

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117SemilinearBasis.lean. -/

open scoped TensorProduct

theorem semilinear_basis_coordinate
    (B G V I : Type*) [Field B] [Group G]
    [MulSemiringAction G B] [AddCommGroup V] [Module B V]
    (ρ : G → V →+ V)
    (hsemi : ∀ (g : G) (c : B) (v : V), ρ g (c • v) = (g • c) • ρ g v)
    (b : Module.Basis I B V) (w : I → G → B)
    (hw : ∀ i g, ρ g (b i) = w i g • b i)
    (g : G) (v : V) (i : I) :
    b.repr (ρ g v) i = (g • b.repr v i) * w i g := by
  classical
  let a := b.repr v
  have hv : v = a.sum (fun j c => c • b j) := by
    simpa [a, Finsupp.linearCombination_apply] using (b.linearCombination_repr v).symm
  rw [hv]
  rw [Finsupp.sum, map_sum]
  simp_rw [hsemi, hw, smul_smul]
  simp only [map_sum, Finsupp.sum]
  simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117UnitSurj.lean. -/

open scoped TensorProduct DirectSum

private theorem zero_components_except
    (K B D : Type*) [Field K] [Field B] [Algebra K B]
    [AddCommGroup D] [Module K D]
    (x : B ⊗[K] D)
    (h : ∀ i : Module.Free.ChooseBasisIndex K D,
      ((Module.Free.chooseBasis K D).baseChange B).repr x i = 0) : x = 0 := by
  apply ((Module.Free.chooseBasis K D).baseChange B).repr.injective
  ext i
  simpa using h i

theorem graded_unit_surjective_generic
    (K B G : Type*) [Field K] [Field B] [Algebra K B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    [∀ q, Module.Finite K (D q)]
    (ρ : G → (⨁ q : ℤ, B ⊗[K] D q) →+ (⨁ q : ℤ, B ⊗[K] D q))
    (u : G → Bˣ)
    (hρ : ∀ g q (c : B) (d : D q),
      ρ g (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d)) =
        DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
          (((((u g)^(-q) : Bˣ) : B) * g • c) ⊗ₜ[K] d))
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, g • c = c * ((u g)^n : Bˣ)) → c = 0)
    (hfixed : ∀ c : B, (∀ g : G, g • c = c) →
      ∃ k : K, algebraMap K B k = c)
    (r : ℤ) (v : ⨁ q : ℤ, B ⊗[K] D q)
    (heig : ∀ g, ρ g v = (((u g)^(-r) : Bˣ) : B) • v) :
    ∃ d : D r, v = DirectSum.lof B ℤ (fun q => B ⊗[K] D q) r
      ((1 : B) ⊗ₜ[K] d) := by
  classical
  let F := (⨁ q : ℤ, B ⊗[K] D q)
  let coord (q : ℤ) (i : Module.Free.ChooseBasisIndex K (D q)) : F →ₗ[B] B :=
    Finsupp.lapply i ∘ₗ ((Module.Free.chooseBasis K (D q)).baseChange B).repr.toLinearMap ∘ₗ
      DirectSum.component B ℤ (fun q => B ⊗[K] D q) q
  have hcoord (q : ℤ) (i : Module.Free.ChooseBasisIndex K (D q))
      (g : G) (x : F) :
      coord q i (ρ g x) =
        g • (coord q i x) * (((u g)^(-q) : Bˣ) : B) := by
    have hcomp := directSum_action_component K B G D ρ u hρ g q x
    simp only [coord, LinearMap.comp_apply] at *
    change ((Module.Free.chooseBasis K (D q)).baseChange B).repr ((ρ g x) q) i = _
    rw [hcomp]
    rw [map_smul, Finsupp.smul_apply]
    rw [basis_coordinate_action K B G (D q) g (x q) i]
    change _ = g • (((Module.Free.chooseBasis K (D q)).baseChange B).repr (x q) i) * _
    simp [smul_eq_mul]
    ring
  have hoff (q : ℤ) (hq : q ≠ r) : v q = 0 := by
    apply zero_components_except K B (D q)
    intro i
    exact weight_coordinate_zero B G F u (fun g c => g • c) (fun g x => ρ g x)
      (coord q i) v q r (hcoord q i) heig hH0 hq
  have hfix (i : Module.Free.ChooseBasisIndex K (D r)) :
      ∃ k : K, algebraMap K B k =
        ((Module.Free.chooseBasis K (D r)).baseChange B).repr (v r) i := by
    apply hfixed
    intro g
    have h := hcoord r i g v
    rw [heig] at h
    simp only [coord, LinearMap.comp_apply] at h
    simp only [map_smul] at h
    change (((u g)^(-r) : Bˣ) : B) •
      ((Module.Free.chooseBasis K (D r)).baseChange B).repr (v r) i =
      (g • ((Module.Free.chooseBasis K (D r)).baseChange B).repr (v r) i) *
        (((u g)^(-r) : Bˣ) : B) at h
    apply mul_right_cancel₀ (Units.ne_zero ((u g)^(-r)))
    simpa [smul_eq_mul, mul_comm] using h.symm
  obtain ⟨d, hd⟩ := one_tmul_of_fixed_coordinates K B (D r) (v r) hfix
  refine ⟨d, ?_⟩
  apply DirectSum.ext
  intro q
  by_cases hq : q = r
  · subst q
    simpa using hd
  · rw [hoff q hq]
    change (0 : B ⊗[K] D q) =
      (DirectSum.of (fun q => B ⊗[K] D q) r ((1 : B) ⊗ₜ[K] d)) q
    exact (DirectSum.of_eq_of_ne (β := fun q => B ⊗[K] D q)
      r q ((1 : B) ⊗ₜ[K] d) hq).symm

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117TensorBasis.lean. -/

open scoped TensorProduct DirectSum
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

noncomputable section

variable (K B W W' : Type*) [Field K] [Field B] [Algebra K B]
  [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower K B W]
  [AddCommGroup W'] [Module B W'] [Module K W'] [IsScalarTower K B W']
variable (D E : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
  [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable (embD : ∀ q, D q →ₗ[K] W) (embE : ∀ q, E q →ₗ[K] W')
variable (ξD : (⨁ q : ℤ, B ⊗[K] D q) →ₗ[B] W)
  (ξE : (⨁ q : ℤ, B ⊗[K] E q) →ₗ[B] W')
  (hξD : ∀ q (c : B) (d : D q),
    ξD (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d)) = c • embD q d)
  (hξE : ∀ q (c : B) (d : E q),
    ξE (DirectSum.lof B ℤ (fun q => B ⊗[K] E q) q (c ⊗ₜ[K] d)) = c • embE q d)
  (hbijD : Function.Bijective ξD) (hbijE : Function.Bijective ξE)

def bW : Module.Basis
    (Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)) B W :=
  (DFinsupp.basis (fun q => (Module.Free.chooseBasis K (D q)).baseChange B)).map
    (LinearEquiv.ofBijective ξD hbijD)

private def bE : Module.Basis
    (Σ q : ℤ, Module.Free.ChooseBasisIndex K (E q)) B W' :=
  (DFinsupp.basis (fun q => (Module.Free.chooseBasis K (E q)).baseChange B)).map
    (LinearEquiv.ofBijective ξE hbijE)

include hξD in
theorem bW_apply (q : ℤ) (i : Module.Free.ChooseBasisIndex K (D q)) :
    bW K B W D ξD hbijD (Sigma.mk q i) =
      embD q (Module.Free.chooseBasis K (D q) i) := by
  let βB (q : ℤ) := (Module.Free.chooseBasis K (D q)).baseChange B
  let β := DFinsupp.basis βB
  have hval : β ⟨q, i⟩ =
      DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (βB q i) := by
    apply β.repr.injective
    rw [β.repr_self]
    change Finsupp.single ⟨q, i⟩ (1 : B) =
      (sigmaFinsuppLequivDFinsupp B).symm
        ((DFinsupp.mapRange.linearEquiv fun r => (βB r).repr)
          (DirectSum.lof B ℤ (fun r => B ⊗[K] D r) q (βB q i)))
    apply (sigmaFinsuppLequivDFinsupp B).injective
    simp only [LinearEquiv.apply_symm_apply]
    have hsigma : (sigmaFinsuppLequivDFinsupp B)
        (Finsupp.single (⟨q, i⟩ : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q))
          (1 : B)) = DFinsupp.single q (Finsupp.single i (1 : B)) := by
      exact sigmaFinsuppEquivDFinsupp_single
        (⟨q, i⟩ : Σ q : ℤ, Module.Free.ChooseBasisIndex K (D q)) (1 : B)
    rw [hsigma]
    change DFinsupp.single q (Finsupp.single i (1 : B)) =
      DFinsupp.mapRange (fun r => (βB r).repr) (fun r => map_zero _)
        (DFinsupp.single q (βB q i))
    rw [DFinsupp.mapRange_single, (βB q).repr_self]
  change ξD (β ⟨q, i⟩) = _
  rw [hval]
  simpa [βB] using hξD q 1 (Module.Free.chooseBasis K (D q) i)

include ξD ξE hξD hξE hbijD hbijE in
theorem tensorMap_injective (r : ℤ)
    (μ : (⨁ i : ℤ, D i ⊗[K] E (r - i)) →ₗ[K] W ⊗[B] W')
    (hμ : ∀ i (d : D i) (e : E (r - i)),
      μ (DirectSum.lof K ℤ (fun i => D i ⊗[K] E (r - i)) i
        (d ⊗ₜ[K] e)) = embD i d ⊗ₜ[B] embE (r - i) e) :
    Function.Injective μ := by
  classical
  let βS : Module.Basis
      (Σ i : ℤ, Module.Free.ChooseBasisIndex K (D i) ×
        Module.Free.ChooseBasisIndex K (E (r - i))) K
      (⨁ i : ℤ, D i ⊗[K] E (r - i)) :=
    DFinsupp.basis (fun i =>
      (Module.Free.chooseBasis K (D i)).tensorProduct
        (Module.Free.chooseBasis K (E (r - i))))
  let βT := (bW K B W D ξD hbijD).tensorProduct (bW K B W' E ξE hbijE)
  let idx : (Σ i : ℤ, Module.Free.ChooseBasisIndex K (D i) ×
        Module.Free.ChooseBasisIndex K (E (r - i))) →
      (Σ i : ℤ, Module.Free.ChooseBasisIndex K (D i)) ×
        (Σ j : ℤ, Module.Free.ChooseBasisIndex K (E j)) :=
    fun a => (⟨a.1, a.2.1⟩, ⟨r - a.1, a.2.2⟩)
  have hidx : Function.Injective idx := by
    intro a b h
    have hL := congrArg Prod.fst h
    have hR := congrArg Prod.snd h
    cases a with
    | mk i ai =>
      cases b with
      | mk j bj =>
        have hij : i = j := congrArg Sigma.fst hL
        subst j
        have hai : ai.1 = bj.1 := by
          have hh : (⟨i, ai.1⟩ :
            Σ i : ℤ, Module.Free.ChooseBasisIndex K (D i)) = ⟨i, bj.1⟩ := hL
          exact eq_of_heq (Sigma.mk.inj hh).2
        have hbi : ai.2 = bj.2 := by
          have hh : (⟨r-i, ai.2⟩ :
            Σ j : ℤ, Module.Free.ChooseBasisIndex K (E j)) = ⟨r-i, bj.2⟩ := hR
          exact eq_of_heq (Sigma.mk.inj hh).2
        exact congrArg (Sigma.mk i) (Prod.ext hai hbi)
  have hβ (a : Σ i : ℤ, Module.Free.ChooseBasisIndex K (D i) ×
        Module.Free.ChooseBasisIndex K (E (r - i))) :
      μ (βS a) = βT (idx a) := by
    rcases a with ⟨i, j, k⟩
    have hsource : βS ⟨i, (j, k)⟩ =
        DirectSum.lof K ℤ (fun i => D i ⊗[K] E (r - i)) i
          (Module.Free.chooseBasis K (D i) j ⊗ₜ[K]
            Module.Free.chooseBasis K (E (r - i)) k) := by
      let βi (i : ℤ) := (Module.Free.chooseBasis K (D i)).tensorProduct
        (Module.Free.chooseBasis K (E (r-i)))
      let β := DFinsupp.basis βi
      apply β.repr.injective
      change β.repr (β ⟨i, (j,k)⟩) = _
      rw [β.repr_self]
      rw [← Module.Basis.tensorProduct_apply]
      change Finsupp.single ⟨i, (j, k)⟩ (1 : K) =
        (sigmaFinsuppLequivDFinsupp K).symm
          ((DFinsupp.mapRange.linearEquiv fun t => (βi t).repr)
            (DirectSum.lof K ℤ (fun t => D t ⊗[K] E (r-t)) i (βi i (j,k))))
      apply (sigmaFinsuppLequivDFinsupp K).injective
      simp only [LinearEquiv.apply_symm_apply]
      have hsigma : (sigmaFinsuppLequivDFinsupp K)
          (Finsupp.single (⟨i, (j,k)⟩ : Σ i : ℤ,
            Module.Free.ChooseBasisIndex K (D i) ×
              Module.Free.ChooseBasisIndex K (E (r-i))) (1 : K)) =
          DFinsupp.single i (Finsupp.single (j,k) (1 : K)) := by
        exact sigmaFinsuppEquivDFinsupp_single
          (⟨i, (j,k)⟩ : Σ i : ℤ,
            Module.Free.ChooseBasisIndex K (D i) ×
              Module.Free.ChooseBasisIndex K (E (r-i))) (1 : K)
      rw [hsigma]
      change DFinsupp.single i (Finsupp.single (j,k) (1 : K)) =
        DFinsupp.mapRange (fun t => (βi t).repr) (fun t => map_zero _)
          (DFinsupp.single i (βi i (j,k)))
      rw [DFinsupp.mapRange_single, (βi i).repr_self]
    dsimp [idx, βT]
    rw [Module.Basis.tensorProduct_apply]
    rw [bW_apply K B W D embD ξD hξD hbijD i j]
    rw [bW_apply K B W' E embE ξE hξE hbijE (r - i) k]
    rw [hsource]
    exact hμ i (Module.Free.chooseBasis K (D i) j)
      (Module.Free.chooseBasis K (E (r - i)) k)
  have hLI : LinearIndependent K (fun a => μ (βS a)) := by
    have hB : LinearIndependent B (fun a => βT (idx a)) :=
      βT.linearIndependent.comp idx hidx
    simpa only [hβ] using (LinearIndependent.restrict_scalars' K hB)
  intro x y hxy
  have hz : μ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hr : Finsupp.linearCombination K (fun a => μ (βS a))
      (βS.repr (x-y)) = 0 := by
    change (Finsupp.linearCombination K (μ ∘ βS)) (βS.repr (x-y)) = 0
    rw [Finsupp.linearCombination_linear_comp]
    simpa only [LinearMap.comp_apply, βS.linearCombination_repr] using hz
  have hc : βS.repr (x-y) = 0 := hLI.finsuppLinearCombination_injective
    (by simpa using hr)
  exact sub_eq_zero.mp (βS.repr.injective (by simpa using hc))


/- Proof auxiliary material consolidated from .workspace/tmp/NT0117TensorAction.lean. -/

open scoped TensorProduct

theorem tensor_action_semilinear
    (B G W W' : Type*) [Field B] [Group G] [MulSemiringAction G B]
    [AddCommGroup W] [Module B W] [AddCommGroup W'] [Module B W']
    (ρW : G → W →+ W) (ρW' : G → W' →+ W')
    (hW : ∀ g (c : B) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    (hW' : ∀ g (c : B) (w : W'), ρW' g (c • w) = (g • c) • ρW' g w)
    (ρT : G → W ⊗[B] W' →+ W ⊗[B] W')
    (hT : ∀ g w w', ρT g (w ⊗ₜ[B] w') = ρW g w ⊗ₜ[B] ρW' g w')
    (g : G) (c : B) (t : W ⊗[B] W') :
    ρT g (c • t) = (g • c) • ρT g t := by
  induction t with
  | zero => simp
  | tmul w w' =>
    rw [TensorProduct.smul_tmul', hT, hW, hT, TensorProduct.smul_tmul']
  | add t s ht hs => simp [smul_add, map_add, ht, hs]

theorem tensor_eigen_weight
    (B G W W' : Type*) [Field B] [Group G]
    [AddCommGroup W] [Module B W] [AddCommGroup W'] [Module B W']
    (ρW : G → W →+ W) (ρW' : G → W' →+ W')
    (ρT : G → W ⊗[B] W' →+ W ⊗[B] W')
    (hT : ∀ g w w', ρT g (w ⊗ₜ[B] w') = ρW g w ⊗ₜ[B] ρW' g w')
    (u : G → Bˣ) (i j : ℤ) (w : W) (w' : W')
    (hw : ∀ g, ρW g w = (((u g)^(-i) : Bˣ) : B) • w)
    (hw' : ∀ g, ρW' g w' = (((u g)^(-j) : Bˣ) : B) • w')
    (g : G) :
    ρT g (w ⊗ₜ[B] w') = (((u g)^(-(i+j)) : Bˣ) : B) • (w ⊗ₜ[B] w') := by
  rw [hT, hw, hw', TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [TensorProduct.smul_tmul', smul_smul]
  have hexp : -j + -i = -(i+j) := by omega
  rw [← Units.val_mul, ← zpow_add, hexp]

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117WeightedRange.lean. -/

open scoped TensorProduct

theorem weighted_eigen_mem_range
    (K B G V X I : Type*) [Field K] [Field B] [Algebra K B]
    [Group G] [MulSemiringAction G B]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower K B V]
    [AddCommGroup X] [Module K X]
    (ρ : G → V →+ V)
    (hsemi : ∀ (g : G) (c : B) (v : V), ρ g (c • v) = (g • c) • ρ g v)
    (b : Module.Basis I B V) (deg : I → ℤ) (u : G → Bˣ)
    (hw : ∀ a g, ρ g (b a) = (((u g)^(-deg a) : Bˣ) : B) • b a)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, g • c = c * ((u g)^n : Bˣ)) → c = 0)
    (hfixed : ∀ c : B, (∀ g : G, g • c = c) →
      ∃ k : K, algebraMap K B k = c)
    (r : ℤ) (v : V)
    (heig : ∀ g, ρ g v = (((u g)^(-r) : Bˣ) : B) • v)
    (μ : X →ₗ[K] V)
    (himage : ∀ a, deg a = r → b a ∈ LinearMap.range μ) :
    v ∈ LinearMap.range μ := by
  classical
  have hcoord (a : I) (g : G) (x : V) :
      b.repr (ρ g x) a =
        (g • b.repr x a) * (((u g)^(-deg a) : Bˣ) : B) :=
    semilinear_basis_coordinate B G V I ρ hsemi b
      (fun a g => (((u g)^(-deg a) : Bˣ) : B)) hw g x a
  have hoff (a : I) (ha : deg a ≠ r) : b.repr v a = 0 := by
    exact weight_coordinate_zero B G V u (fun g c => g • c) (fun g x => ρ g x)
      (Finsupp.lapply a ∘ₗ b.repr.toLinearMap) v (deg a) r
      (by intro g x; exact hcoord a g x)
      heig hH0 ha
  have hfix (a : I) (ha : deg a = r) :
      ∃ k : K, algebraMap K B k = b.repr v a := by
    apply hfixed
    intro g
    have h := hcoord a g v
    rw [heig] at h
    simp only [map_smul, Finsupp.smul_apply] at h
    rw [ha] at h
    apply mul_right_cancel₀ (Units.ne_zero ((u g)^(-r)))
    simpa [smul_eq_mul, mul_comm] using h.symm
  rw [← b.linearCombination_repr v]
  change (b.repr v).sum (fun a c => c • b a) ∈ LinearMap.range μ
  apply Submodule.sum_mem
  intro a ha
  by_cases hdeg : deg a = r
  · obtain ⟨k, hk⟩ := hfix a hdeg
    rw [← hk]
    change (algebraMap K B k) • b a ∈ LinearMap.range μ
    rw [algebraMap_smul]
    exact (LinearMap.range μ).smul_mem k (himage a hdeg)
  · rw [hoff a hdeg]
    simp

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117DualLift.lean. -/

open scoped TensorProduct DirectSum

noncomputable section

theorem dualLift_exists
    (K B G W : Type*) [Field K] [Field B] [Algebra K B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
    [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower K B W]
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (ρW : G → W →+ W)
    (hone : ρW 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρW (g*h) = (ρW g).comp (ρW h))
    (ρD : G → Module.Dual B W →+ Module.Dual B W)
    (hdual : ∀ g (ell : Module.Dual B W) (w : W),
      ρD g ell w = g • ell (ρW g⁻¹ w))
    (u : G → Bˣ)
    (huone : u 1 = 1)
    (hu : ∀ g h, u (g*h) = u g * u h)
    (hufixed : ∀ (g h : G), g • (u h : B) = (u h : B))
    (ξ : (⨁ q : ℤ, B ⊗[K] D q) →ₗ[B] W)
    (hξ : Function.Bijective ξ)
    (hρ : ∀ g q (c : B) (d : D q),
      ρW g (ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d))) =
        ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
          (((((u g)^(-q) : Bˣ) : B) * g • c) ⊗ₜ[K] d)))
    (q : ℤ) (f : Module.Dual K (D q)) :
    ∃ ell : Module.Dual B W,
      (∀ g, ρD g ell = (((u g)^q : Bˣ) : B) • ell) ∧
      (∀ d : D q, ell (ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q
        ((1 : B) ⊗ₜ[K] d))) = algebraMap K B (f d)) := by
  let e : (⨁ q : ℤ, B ⊗[K] D q) ≃ₗ[B] W := LinearEquiv.ofBijective ξ hξ
  let φ : B ⊗[K] D q →ₗ[B] B :=
    Module.Dual.baseChange B f
  let ell : Module.Dual B W :=
    φ ∘ₗ DirectSum.component B ℤ (fun q => B ⊗[K] D q) q ∘ₗ e.symm.toLinearMap
  refine ⟨ell, ?_, ?_⟩
  · intro g
    ext w
    have hinv : ρW g (ρW g⁻¹ w) = w := by
      rw [← AddMonoidHom.comp_apply, ← hmul, mul_inv_cancel, hone]
      rfl
    have hw : ∀ (j : ℤ) (c : B) (d : D j),
        ρD g ell (ξ (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j
          (c ⊗ₜ[K] d))) =
        (((u g)^q : Bˣ) : B) • ell
          (ξ (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j (c ⊗ₜ[K] d))) := by
      intro j c d
      have heq : ρW g⁻¹
          (ξ (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j (c ⊗ₜ[K] d))) =
          ξ (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j
            (((((u g⁻¹)^(-j) : Bˣ) : B) * g⁻¹ • c) ⊗ₜ[K] d)) :=
        hρ g⁻¹ j c d
      rw [hdual, heq]
      by_cases hj : j = q
      · subst j
        simp [ell, φ, e]
        have hinvu : u g⁻¹ = (u g)⁻¹ := by
          have h := hu g g⁻¹
          rw [mul_inv_cancel, huone] at h
          exact eq_inv_of_mul_eq_one_right h.symm
        rw [hinvu]
        have hz : ((↑(u g)⁻¹ ^ q)⁻¹ : B) = (u g : B) ^ q := by
          simp
        rw [hz]
        have hfixf : g • (algebraMap K B (f d)) = algebraMap K B (f d) := by
          simp
        have hfixpow : g • ((u g : B)^q) = (u g : B)^q := by
          simp [hufixed g g]
        have hginv : g • (g⁻¹ • c) = c := by simp
        have hfactor : g • (f d • ((u g : B)^q * g⁻¹ • c)) =
            (f d • ((u g : B)^q * c)) := by
          simp [Algebra.smul_def, smul_mul', hfixf, hfixpow, hginv]
        simpa [mul_assoc, Algebra.smul_def] using hfactor
      · have hj' : q ≠ j := Ne.symm hj
        have hz₁ : (DirectSum.component B ℤ (fun j => B ⊗[K] D j) q)
            (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j (c ⊗ₜ[K] d)) = 0 := by
          rw [DirectSum.component.of]
          simp [hj]
        have hz₂ : (DirectSum.component B ℤ (fun j => B ⊗[K] D j) q)
            (DirectSum.lof B ℤ (fun j => B ⊗[K] D j) j
              (((((u g⁻¹)^(-j) : Bˣ) : B) * g⁻¹ • c) ⊗ₜ[K] d)) = 0 := by
          rw [DirectSum.component.of]
          simp [hj]
        simp [ell, e, DirectSum.component.of, hj]
    have hmap : ((ρD g ell).comp ξ) =
        ((((u g)^q : Bˣ) : B) • ell).comp ξ := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        simpa using hw j c d
      | add x y hx hy =>
        dsimp at hx hy
        simp only [map_add]
        exact congrArg₂ (· + ·) hx hy
    have h := LinearMap.congr_fun hmap (e.symm w)
    simpa [e] using h
  · intro d
    simp [ell, φ, e, Algebra.smul_def]

theorem dual_zero_of_generators_zero
    (K B W : Type*) [Field K] [Field B] [Algebra K B]
    [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower K B W]
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (ξ : (⨁ q : ℤ, B ⊗[K] D q) →ₗ[B] W)
    (hξ : Function.Surjective ξ)
    (emb : ∀ q, D q →ₗ[K] W)
    (hξemb : ∀ q (c : B) (d : D q),
      ξ (DirectSum.lof B ℤ (fun q => B ⊗[K] D q) q (c ⊗ₜ[K] d)) =
        c • emb q d)
    (ell : Module.Dual B W)
    (he : ∀ q (d : D q), ell (emb q d) = 0) :
    ell = 0 := by
  apply LinearMap.ext
  intro w
  obtain ⟨x, rfl⟩ := hξ w
  have hm : ell.comp ξ = 0 := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp [hξemb, he]
    | add x y hx hy =>
      simpa only [map_add, add_zero] using congrArg₂ (· + ·) hx hy
  exact LinearMap.congr_fun hm x

/- Proof auxiliary material consolidated from .workspace/tmp/NT0117DualOrthogonal.lean. -/

theorem dual_eval_other_weight_zero
    (B G W : Type*) [Field B] [Group G] [MulSemiringAction G B]
    [AddCommGroup W] [Module B W]
    (ρW : G → W →+ W)
    (hone : ρW 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρW (g*h) = (ρW g).comp (ρW h))
    (ρD : G → Module.Dual B W →+ Module.Dual B W)
    (hdual : ∀ g (ell : Module.Dual B W) (w : W),
      ρD g ell w = g • ell (ρW g⁻¹ w))
    (u : G → Bˣ)
    (hfixedu : ∀ (g h : G), g • (u h : B) = (u h : B))
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, g • c = c * ((u g)^n : Bˣ)) → c = 0)
    (i q : ℤ) (hi : i ≠ q)
    (w : W) (ell : Module.Dual B W)
    (hw : ∀ g, ρW g w = (((u g)^(-i) : Bˣ) : B) • w)
    (hell : ∀ g, ρD g ell = (((u g)^q : Bˣ) : B) • ell) :
    ell w = 0 := by
  have hinv (g : G) : ρW g⁻¹ (ρW g w) = w := by
    rw [← AddMonoidHom.comp_apply, ← hmul, inv_mul_cancel, hone]
    rfl
  have hscalar (g : G) :
      g • (ell w) = (ell w) * (((u g)^(q-i) : Bˣ) : B) := by
    have h := congrArg (fun f : Module.Dual B W => f (ρW g w)) (hell g)
    change ρD g ell (ρW g w) = _ at h
    rw [hdual, hinv] at h
    rw [hw] at h
    change g • ell w = (((u g)^q : Bˣ) : B) *
      ell (((((u g)^(-i) : Bˣ) : B) • w)) at h
    rw [map_smul] at h
    simp only [smul_eq_mul] at h
    calc
      g • ell w = ((((u g)^q : Bˣ) : B) *
          ((((u g)^(-i) : Bˣ) : B) * ell w)) := h
      _ = ell w * (((u g)^(q-i) : Bˣ) : B) := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
        have hexp : q + -i = q-i := by omega
        rw [hexp]
        ring
  exact hH0 (q-i) (sub_ne_zero.mpr (Ne.symm hi)) (ell w) hscalar

namespace BrinonConrad_Thm_2_4_11


namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-- The canonical ring embedding `ℤ_p →+* C_K` (through `ℚ_p`), used to interpret values
of the `p`-adic cyclotomic character (and its integer powers) as scalars of `C_K`. -/
noncomputable def zpEmbed (p : ℕ) [Fact p.Prime] (CK : Type*) [Field CK] [Algebra ℚ_[p] CK] :
    ℤ_[p] →+* CK :=
  (algebraMap ℚ_[p] CK).comp PadicInt.Coe.ringHom

section BrinonConrad_2_2_7

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

open scoped NNReal

/-! ## Foundation: `C_K` and its Galois action `MulSemiringAction G_K C_K`.
(Generalizes `Mathlib/NumberTheory/Padics/Complex.lean`; sorry-free, axiom-clean.) -/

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
section BrinonConrad_2_4_11
open PadicField
open scoped DirectSum
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

private theorem unit_injective_generic
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (E : ℤ → Type*) [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
    (emb : ∀ q, E q →ₗ[K] (⨁ q : ℤ, F ⊗[K] D q))
    (u : ∀ q, D q →ₗ[K] E q)
    (hu : ∀ q (d : D q), emb q (u q d) =
      DirectSum.lof F ℤ (fun q => F ⊗[K] D q) q (1 ⊗ₜ[K] d)) :
    ∀ q, Function.Injective (u q) := by
  intro q d e hde
  apply sub_eq_zero.mp
  have hz : u q (d - e) = 0 := by simpa using congrArg (fun x : E q => x - u q e) hde
  have ht : (1 : F) ⊗ₜ[K] (d - e) = 0 := by
    have hh := congrArg (DirectSum.component F ℤ (fun q => F ⊗[K] D q) q)
      (congrArg (emb q) hz)
    simpa [hu, TensorProduct.tmul_sub] using hh
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff K (D q) (d - e)).mp ht

private theorem pairing_bijective_of_injective
    (K M N : Type*) [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N]
    (pair : M →ₗ[K] N →ₗ[K] K)
    (hleft : Function.Injective pair)
    (hright : Function.Injective pair.flip) :
    Function.Bijective pair ∧ Function.Bijective pair.flip := by
  letI : pair.IsPerfPair := LinearMap.IsPerfPair.of_injective hleft hright
  exact ⟨LinearMap.IsPerfPair.bijective_left pair,
    LinearMap.IsPerfPair.bijective_right pair⟩

private theorem weight_coordinate_zero
    (B G V : Type*) [Field B] [Group G] [AddCommGroup V] [Module B V]
    (u : G → Bˣ) (actB : G → B → B) (rho : G → V → V)
    (coord : V →ₗ[B] B) (v : V) (weight r : ℤ)
    (hcoord : ∀ g v,
      coord (rho g v) = actB g (coord v) * ((u g)^(-weight) : Bˣ))
    (heig : ∀ g, rho g v = ((u g)^(-r) : Bˣ) • v)
    (hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : B,
      (∀ g, actB g c = c * ((u g)^n : Bˣ)) → c = 0)
    (hwr : weight ≠ r) : coord v = 0 := by
  apply hH0 (weight - r) (sub_ne_zero.mpr hwr) (coord v)
  intro g
  have h : actB g (coord v) * ((u g)^(-weight) : Bˣ) =
      ((u g)^(-r) : Bˣ) * coord v := by
    rw [← hcoord, heig]
    simp [Units.smul_def, Units.val_zpow_eq_zpow_val]
  apply (mul_right_cancel₀ (Units.ne_zero ((u g)^(-weight))))
  calc
    actB g (coord v) * ((u g)^(-weight) : Bˣ) =
        ((u g)^(-r) : Bˣ) * coord v := h
    _ = (coord v * ((u g)^(weight-r) : Bˣ)) *
        ((u g)^(-weight) : Bˣ) := by
      calc
        ((u g)^(-r) : Bˣ) * coord v =
            coord v * ((u g)^(-r) : Bˣ) := mul_comm _ _
        _ = coord v * (((u g)^(weight-r) : Bˣ) * ((u g)^(-weight) : Bˣ)) := by
          congr 1
          rw [← Units.val_mul, ← zpow_add]
          have hexp : weight - r + -weight = -r := by omega
          rw [hexp]
        _ = _ := by rw [mul_assoc]

private theorem one_tmul_of_fixed_coordinates
    (K F D : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (x : F ⊗[K] D)
    (h : ∀ i : Module.Free.ChooseBasisIndex K D,
      ∃ k : K, algebraMap K F k =
        ((Module.Free.chooseBasis K D).baseChange F).repr x i) :
    ∃ d : D, x = (1 : F) ⊗ₜ[K] d := by
  classical
  let b := Module.Free.chooseBasis K D
  let β := b.baseChange F
  choose k hk using h
  let d : D := ∑ i : Module.Free.ChooseBasisIndex K D, k i • b i
  refine ⟨d, ?_⟩
  apply β.repr.injective
  ext i
  change (β.repr x) i = _
  have hi := hk i
  change algebraMap K F (k i) = (β.repr x) i at hi
  rw [← hi]
  simp [d, β, b]
  simp [Finsupp.single_apply]
  simp [Algebra.smul_def]

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
-- Preserve the proof-valued helper generated by the frozen standalone statement.
-- Earlier inlined foundations otherwise cause elaboration to reuse their helper.
theorem PadicField.GK._proof_1 (p : ℕ) [Fact p.Prime] :
    SubsemiringClass (IntermediateField ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p) :=
  IntermediateField.instSubfieldClass.toSubsemiringClass

/-- [thm:2.4.11] The covariant functors `D` and `V` between Hodge-Tate objects of
`Rep_{C_K}(G_K)` and finite objects of `Gr_K` are quasi-inverse equivalences. Moreover
for Hodge-Tate `W, W'` the natural map `D(W) ⊗ D(W') → D(W ⊗ W')` in `Gr_K` is an
isomorphism, and `D(W){q} ⊗ D(W^∨){-q} → K` is a perfect duality for all `q`, so
`D(W^∨) → D(W)^∨` is an isomorphism in `Gr_{K,f}`.

Pinning and scoping (see module docstring): the constructed `p`-adic carriers
`CK p = \widehat{\overline K}` and `G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` of
the `PadicField` foundation, and the cyclotomic `χ`.
* **Hodge-Tate is a hypothesis**: `hHT_W`, `hHT_W'` assert bijectivity of the pinned
  Serre-Tate maps `ξW`, `ξW'` of `W`, `W'`. By Lemma 2.4.10 the **counit**
  `V(D(W)) ≃ W` *is* the map `ξW`, so its bijectivity is literally this hypothesis and
  is not restated as a conclusion.
* **Unit**: for an arbitrary object `Dgr` of `Gr_{K,f}` (finitely many nonzero graded
  pieces, each finite-dimensional over `K`), `V(Dgr) = ⊕_q C_K(-q) ⊗_K Dgr q` is the
  direct sum with the `G_K`-action `ρV` pinned on elementary tensors (`hρV`);
  `DVD r = D(V(Dgr))_r` is its full `χ^{-r}`-eigenspace (injective embedding +
  eigenspace + fullness); the unit `Dgr r → D(V(Dgr))_r` is pinned by `d ↦ 1 ⊗ d`
  (`hunit`). The conclusion `Bijective (unit r)` for all `r` is the genuine equivalence
  content `D ∘ V ≅ id` (degreewise).
* **Tensor**: `W ⊗_{C_K} W'` carries the diagonal action `ρWW'` pinned on elementary
  tensors; `DWW' r = D(W ⊗ W')_r` is its full eigenspace; `μ r` is the natural map
  `⊕_{i+j=r} D(W)_i ⊗_K D(W')_j → D(W ⊗ W')_r` (the `j = r - i` indexing), pinned
  through the injective `embWW' r` by `μ(d ⊗ d') = embW i d ⊗ embW' (r-i) d'` (`hμ`).
* **Duality**: `W^∨ = Module.Dual C_K W` carries the genuine dual action `ρWd` pinned
  pointwise by `(g·ℓ)(w) = g(ℓ(g⁻¹ w))` (`hρWd`); `Wd q = D(W^∨)_q` is its full
  eigenspace; the pairing `pair q : D(W)_q → (D(W^∨)_{-q} →ₗ K)` is pinned through
  `algebraMap K (CK p)` by genuine evaluation (`hpair` — the evaluation lands in `K`
  for the genuine objects). Perfectness is `Bijective (pair q)` together with
  `Bijective (pair q).flip`; bijectivity of `(pair q).flip` is literally the assertion
  that `D(W^∨)_{-q} → (D(W)_q)^∨` is an isomorphism. -/
theorem thm_2_4_11
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g) (k : ℕ), ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k)
    -- `W, W' ∈ Rep_{C_K}(G_K)`:
    (W : Type*) [AddCommGroup W] [Module (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    (W' : Type*) [AddCommGroup W'] [Module (CK p) W'] [Module.Finite (CK p) W']
    [Module K W'] [IsScalarTower K (CK p) W']
    (ρW : GK p K → (W →+ W))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    (ρW' : GK p K → (W' →+ W'))
    (hρW'_one : ρW' 1 = AddMonoidHom.id W')
    (hρW'_mul : ∀ g h, ρW' (g * h) = (ρW' g).comp (ρW' h))
    (hρW'_semilin : ∀ (g) (c : CK p) (w : W'), ρW' g (c • w) = (g • c) • ρW' g w)
    -- `DW q = D(W)_q` and `DW' q = D(W')_q`: full eigenspaces:
    (DW : ℤ → Type*) [∀ q, AddCommGroup (DW q)] [∀ q, Module K (DW q)]
    (embW : ∀ q, DW q →ₗ[K] W)
    (hembW_inj : ∀ q, Function.Injective (embW q))
    (hembW_eigen : ∀ (q) (d : DW q) (g),
      ρW g (embW q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embW q d)
    (hembW_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (embW q))
    (DW' : ℤ → Type*) [∀ q, AddCommGroup (DW' q)] [∀ q, Module K (DW' q)]
    (embW' : ∀ q, DW' q →ₗ[K] W')
    (hembW'_inj : ∀ q, Function.Injective (embW' q))
    (hembW'_eigen : ∀ (q) (d : DW' q) (g),
      ρW' g (embW' q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embW' q d)
    (hembW'_full : ∀ (q) (w : W'),
      (∀ g, ρW' g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embW' q))
    -- the Hodge-Tate hypotheses: the pinned Serre-Tate maps are bijective:
    (ξW : (DirectSum ℤ fun q => CK p ⊗[K] DW q) →ₗ[CK p] W)
    (hξW : ∀ (q) (c : CK p) (d : DW q),
      ξW (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW q) q (c ⊗ₜ[K] d)) = c • embW q d)
    (hHT_W : Function.Bijective ξW)
    (ξW' : (DirectSum ℤ fun q => CK p ⊗[K] DW' q) →ₗ[CK p] W')
    (hξW' : ∀ (q) (c : CK p) (d : DW' q),
      ξW' (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW' q) q (c ⊗ₜ[K] d)) = c • embW' q d)
    (hHT_W' : Function.Bijective ξW')
    -- unit data: `Dgr ∈ Gr_{K,f}`, `V(Dgr)` with its pinned action, and the full
    -- eigenspaces `DVD r = D(V(Dgr))_r`:
    (Dgr : ℤ → Type*) [∀ r, AddCommGroup (Dgr r)] [∀ r, Module K (Dgr r)]
    [∀ r, Module.Finite K (Dgr r)]
    (hDgr_fin : { r : ℤ | Nontrivial (Dgr r) }.Finite)
    (ρV : GK p K →
      ((DirectSum ℤ fun q => CK p ⊗[K] Dgr q) →+ (DirectSum ℤ fun q => CK p ⊗[K] Dgr q)))
    (hρV : ∀ (g) (q) (c : CK p) (d : Dgr q),
      ρV g (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q (c ⊗ₜ[K] d)) =
        DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q
          ((zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) * g • c) ⊗ₜ[K] d))
    (DVD : ℤ → Type*) [∀ r, AddCommGroup (DVD r)] [∀ r, Module K (DVD r)]
    (embDVD : ∀ r, DVD r →ₗ[K] (DirectSum ℤ fun q => CK p ⊗[K] Dgr q))
    (hembDVD_inj : ∀ r, Function.Injective (embDVD r))
    (hembDVD_eigen : ∀ (r) (x : DVD r) (g),
      ρV g (embDVD r x) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • embDVD r x)
    (hembDVD_full : ∀ (r) (v : DirectSum ℤ fun q => CK p ⊗[K] Dgr q),
      (∀ g, ρV g v = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • v) → v ∈ Set.range (embDVD r))
    -- the unit `Dgr r → D(V(Dgr))_r`, pinned by `d ↦ 1 ⊗ d`:
    (unit : ∀ r, Dgr r →ₗ[K] DVD r)
    (hunit : ∀ (r) (d : Dgr r),
      embDVD r (unit r d) =
        DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) r ((1 : CK p) ⊗ₜ[K] d))
    -- tensor data: the diagonal action on `W ⊗_{C_K} W'`, its full eigenspaces, and
    -- the natural map `μ`:
    (ρWW' : GK p K → ((W ⊗[CK p] W') →+ (W ⊗[CK p] W')))
    (hρWW' : ∀ (g) (w : W) (w' : W'),
      ρWW' g (w ⊗ₜ[CK p] w') = ρW g w ⊗ₜ[CK p] ρW' g w')
    (DWW' : ℤ → Type*) [∀ r, AddCommGroup (DWW' r)] [∀ r, Module K (DWW' r)]
    (embWW' : ∀ r, DWW' r →ₗ[K] (W ⊗[CK p] W'))
    (hembWW'_inj : ∀ r, Function.Injective (embWW' r))
    (hembWW'_eigen : ∀ (r) (x : DWW' r) (g),
      ρWW' g (embWW' r x) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • embWW' r x)
    (hembWW'_full : ∀ (r) (t : W ⊗[CK p] W'),
      (∀ g, ρWW' g t = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • t) →
        t ∈ Set.range (embWW' r))
    (μ : ∀ r, (DirectSum ℤ fun i => DW i ⊗[K] DW' (r - i)) →ₗ[K] DWW' r)
    (hμ : ∀ (r) (i) (d : DW i) (d' : DW' (r - i)),
      embWW' r (μ r (DirectSum.lof K ℤ (fun i => DW i ⊗[K] DW' (r - i)) i
          (d ⊗ₜ[K] d'))) = embW i d ⊗ₜ[CK p] embW' (r - i) d')
    -- duality data: the dual action on `W^∨`, its full eigenspaces, and the pinned
    -- evaluation pairing:
    (ρWd : GK p K → (Module.Dual (CK p) W →+ Module.Dual (CK p) W))
    (hρWd : ∀ (g) (ℓ : Module.Dual (CK p) W) (w : W),
      ρWd g ℓ w = g • (ℓ (ρW g⁻¹ w)))
    (Wd : ℤ → Type*) [∀ q, AddCommGroup (Wd q)] [∀ q, Module K (Wd q)]
    (embWd : ∀ q, Wd q →ₗ[K] Module.Dual (CK p) W)
    (hembWd_inj : ∀ q, Function.Injective (embWd q))
    (hembWd_eigen : ∀ (q) (e : Wd q) (g),
      ρWd g (embWd q e) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embWd q e)
    (hembWd_full : ∀ (q) (ℓ : Module.Dual (CK p) W),
      (∀ g, ρWd g ℓ = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • ℓ) →
        ℓ ∈ Set.range (embWd q))
    (pair : ∀ q, DW q →ₗ[K] (Wd (-q) →ₗ[K] K))
    (hpair : ∀ (q) (d : DW q) (e : Wd (-q)),
      algebraMap K (CK p) (pair q d e) = embWd (-q) e (embW q d)) :
    -- unit of the equivalence is an isomorphism (degreewise); the counit is `ξW`,
    -- whose bijectivity is the Hodge-Tate hypothesis `hHT_W`:
    (∀ r, Function.Bijective (unit r)) ∧
    -- `D(W) ⊗ D(W') → D(W ⊗ W')` is an isomorphism (degreewise):
    (∀ r, Function.Bijective (μ r)) ∧
    -- the duality pairing is perfect; bijectivity of `(pair q).flip` is the
    -- isomorphism `D(W^∨)_{-q} ≃ (D(W)_q)^∨`:
    (∀ q, Function.Bijective (pair q)) ∧
    (∀ q, Function.Bijective (pair q).flip) := by
  have hunit_inj : ∀ r, Function.Injective (unit r) :=
    unit_injective_generic K (CK p) Dgr DVD embDVD unit hunit
  letI : MulSemiringAction (GK p K) (CK p) := mulSemiringActionGK p K
  let u : GK p K → (CK p)ˣ := fun g =>
    (Units.map (zpEmbed p (CK p)).toMonoidHom) (χ g)
  have hχeq : χ = LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K :=
    NT0110CyclotomicFixedField.character_eq_periodCyclotomicCharacter p K χ hχ_cyclo
  have hH0 : ∀ n : ℤ, n ≠ 0 → ∀ c : CK p,
      (∀ g : GK p K, g • c = c * (((u g)^n : (CK p)ˣ) : CK p)) → c = 0 := by
    intro n hn c hc
    apply NT0110BaseH0.K_nonzero_H0_units p K n hn c
    simpa only [u, hχeq] using hc
  have hfixed : ∀ c : CK p, (∀ g : GK p K, g • c = c) →
      ∃ k : K, algebraMap K (CK p) k = c := by
    intro c hc
    exact NT0110FixedScalar.fixed_scalar p K c hc
  have hbase (g : GK p K) (k : K) :
      g • (algebraMap K (CK p) k) = algebraMap K (CK p) k := by
    change g • ((k : PadicAlgCl p) : CK p) = ((k : PadicAlgCl p) : CK p)
    rw [PadicField.smul_coe, AlgEquiv.smul_def]
    exact congrArg (fun a : PadicAlgCl p => (a : CK p)) (g.commutes k)
  letI : SMulCommClass (GK p K) K (CK p) := ⟨by
    intro g k c
    simp only [Algebra.smul_def, smul_mul', hbase]⟩
  have hufixed : ∀ (g h : GK p K), g • (u h : CK p) = (u h : CK p) := by
    intro g h
    have huval : (u h : CK p) =
        algebraMap ℚ_[p] (CK p) (χ h : ℤ_[p]) := by
      simp [u, zpEmbed]
    rw [huval]
    exact hbase g ((algebraMap ℚ_[p] K) (χ h : ℤ_[p]))
  have huone : u 1 = 1 := by
    simp [u]
  have humul : ∀ (g h : GK p K), u (g*h) = u g * u h := by
    intro g h
    simp [u, map_mul]
  have hρW_lift : ∀ (g : GK p K) (q : ℤ) (c : CK p) (d : DW q),
      ρW g (ξW (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW q) q
        (c ⊗ₜ[K] d))) =
      ξW (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW q) q
        (((((u g)^(-q) : (CK p)ˣ) : CK p) * g • c) ⊗ₜ[K] d)) := by
    intro g q c d
    rw [hξW, hξW, hρW_semilin]
    rw [hembW_eigen]
    simp [u, Units.val_zpow_eq_zpow_val, zpEmbed, mul_smul, mul_comm, mul_left_comm,
      mul_assoc]
  have hρWd_lift : ∀ (g : GK p K) (ell : Module.Dual (CK p) W) (w : W),
      ρWd g ell w = g • ell (ρW g⁻¹ w) := hρWd
  have hDWfinite : ∀ q, Module.Finite K (DW q) := by
    have h := NT0110BaseH0.candidate_from_actual_H0 p K χ hχ_cyclo
      W ρW hρW_semilin DW embW hembW_inj hembW_eigen ξW hξW
    exact h.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨hunit_inj r, ?_⟩
    intro x
    have hρ : ∀ (g : GK p K) (q : ℤ) (c : CK p) (d : Dgr q),
        ρV g (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q
          (c ⊗ₜ[K] d)) =
          DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q
            (((((u g)^(-q) : (CK p)ˣ) : CK p) * g • c) ⊗ₜ[K] d) := by
      intro g q c d
      simpa only [u, Units.val_zpow_eq_zpow_val] using hρV g q c d
    have heig : ∀ g : GK p K,
        ρV g (embDVD r x) = (((u g)^(-r) : (CK p)ˣ) : CK p) • embDVD r x := by
      intro g
      simpa only [u, Units.val_zpow_eq_zpow_val] using
        hembDVD_eigen r x g
    obtain ⟨d, hd⟩ := graded_unit_surjective_generic K (CK p) (GK p K)
      Dgr ρV u hρ hH0 hfixed r (embDVD r x) heig
    refine ⟨d, ?_⟩
    apply hembDVD_inj r
    simpa only [hunit] using hd.symm
  · intro r
    have hμ_inj : Function.Injective (μ r) := by
      have hcomp : Function.Injective ((embWW' r).comp (μ r)) := by
        apply tensorMap_injective K (CK p) W W' DW DW' embW embW'
          ξW ξW' hξW hξW' hHT_W hHT_W' r
        intro i d e
        exact hμ r i d e
      intro x y h
      apply hcomp
      exact congrArg (embWW' r) h
    refine ⟨hμ_inj, ?_⟩
    intro x
    let βW := bW K (CK p) W DW ξW hHT_W
    let βW' := bW K (CK p) W' DW' ξW' hHT_W'
    let βT := βW.tensorProduct βW'
    let deg : (Σ i : ℤ, Module.Free.ChooseBasisIndex K (DW i)) ×
        (Σ j : ℤ, Module.Free.ChooseBasisIndex K (DW' j)) → ℤ :=
      fun a => a.1.1 + a.2.1
    have hsemi : ∀ (g : GK p K) (c : CK p) (t : W ⊗[CK p] W'),
        ρWW' g (c • t) = (g • c) • ρWW' g t := by
      exact tensor_action_semilinear (CK p) (GK p K) W W'
        ρW ρW' hρW_semilin hρW'_semilin ρWW' hρWW'
    have hweight : ∀ a g,
        ρWW' g (βT a) = (((u g)^(-deg a) : (CK p)ˣ) : CK p) • βT a := by
      intro a g
      rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
      simp only [βT, Module.Basis.tensorProduct_apply]
      rw [bW_apply K (CK p) W DW embW ξW hξW hHT_W i j]
      rw [bW_apply K (CK p) W' DW' embW' ξW' hξW' hHT_W' k l]
      apply tensor_eigen_weight (CK p) (GK p K) W W' ρW ρW' ρWW' hρWW' u i k
      · intro g
        simpa only [u, Units.val_zpow_eq_zpow_val] using hembW_eigen i
          (Module.Free.chooseBasis K (DW i) j) g
      · intro g
        simpa only [u, Units.val_zpow_eq_zpow_val] using hembW'_eigen k
          (Module.Free.chooseBasis K (DW' k) l) g
    have hmem := weighted_eigen_mem_range K (CK p) (GK p K)
      (W ⊗[CK p] W') (DirectSum ℤ fun i => DW i ⊗[K] DW' (r-i))
      _ ρWW' hsemi βT deg u hweight hH0 hfixed r (embWW' r x)
      (by intro g; simpa only [u, Units.val_zpow_eq_zpow_val] using
        hembWW'_eigen r x g) ((embWW' r).comp (μ r))
      (by
        intro a ha
        rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
        dsimp [deg] at ha
        have hk : k = r - i := by omega
        subst k
        change βT (⟨i,j⟩,⟨r-i,l⟩) ∈ LinearMap.range ((embWW' r).comp (μ r))
        simp only [βT, Module.Basis.tensorProduct_apply]
        rw [bW_apply K (CK p) W DW embW ξW hξW hHT_W i j]
        rw [bW_apply K (CK p) W' DW' embW' ξW' hξW' hHT_W' (r-i) l]
        refine ⟨DirectSum.lof K ℤ (fun i => DW i ⊗[K] DW' (r-i)) i
          (Module.Free.chooseBasis K (DW i) j ⊗ₜ[K]
            Module.Free.chooseBasis K (DW' (r-i)) l), ?_⟩
        exact hμ r i (Module.Free.chooseBasis K (DW i) j)
          (Module.Free.chooseBasis K (DW' (r-i)) l))
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    apply hembWW'_inj r
    exact hy
  · intro q
    letI : Module.Finite K (DW q) := hDWfinite q
    have hpair_inj : Function.Injective (pair q) := by
      intro d d' hdd
      have hd : pair q (d - d') = 0 := by
        rw [map_sub, hdd, sub_self]
      apply sub_eq_zero.mp
      have hd0 : ∀ f : Module.Dual K (DW q), f (d - d') = 0 := by
        intro f
        obtain ⟨ell, hell, hev⟩ := dualLift_exists K (CK p) (GK p K) W
          DW ρW hρW_one hρW_mul ρWd hρWd_lift u huone humul
          hufixed ξW hHT_W hρW_lift q f
        obtain ⟨e, he⟩ := hembWd_full (-q) ell (by
          intro g
          simpa only [neg_neg, u, Units.val_zpow_eq_zpow_val] using hell g)
        have h := hpair q (d - d') e
        have hh : ell (embW q (d - d')) =
            algebraMap K (CK p) (f (d - d')) := by
          simpa only [hξW, one_smul] using hev (d - d')
        rw [he, hh] at h
        have hz : pair q (d - d') e = 0 := by
          exact LinearMap.congr_fun hd e
        rw [hz, map_zero] at h
        exact (FaithfulSMul.algebraMap_injective K (CK p)) h.symm
      exact (Module.forall_dual_apply_eq_zero_iff K (d - d')).mp hd0
    have hflip_inj : Function.Injective (pair q).flip := by
      intro e e' hee
      have he : (pair q).flip (e - e') = 0 := by
        rw [map_sub, hee, sub_self]
      apply sub_eq_zero.mp
      apply hembWd_inj (-q)
      rw [map_zero]
      apply dual_zero_of_generators_zero K (CK p) W DW ξW hHT_W.2
        embW hξW (embWd (-q) (e - e'))
      intro i d
      by_cases hi : i = q
      · subst i
        have hz : pair q d (e - e') = 0 := by
          have := LinearMap.congr_fun he d
          simpa using this
        rw [← hpair, hz, map_zero]
      · apply dual_eval_other_weight_zero (CK p) (GK p K) W
          ρW hρW_one hρW_mul ρWd hρWd_lift u hufixed hH0
          i q hi (embW i d) (embWd (-q) (e - e'))
        · intro g
          simpa only [u, Units.val_zpow_eq_zpow_val] using hembW_eigen i d g
        · intro g
          simpa only [neg_neg, u, Units.val_zpow_eq_zpow_val] using
            hembWd_eigen (-q) (e - e') g
    exact (pairing_bijective_of_injective K (DW q) (Wd (-q))
      (pair q) hpair_inj hflip_inj).1
  · intro q
    letI : Module.Finite K (DW q) := hDWfinite q
    have hpair_inj : Function.Injective (pair q) := by
      intro d d' hdd
      have hd : pair q (d - d') = 0 := by
        rw [map_sub, hdd, sub_self]
      apply sub_eq_zero.mp
      have hd0 : ∀ f : Module.Dual K (DW q), f (d - d') = 0 := by
        intro f
        obtain ⟨ell, hell, hev⟩ := dualLift_exists K (CK p) (GK p K) W
          DW ρW hρW_one hρW_mul ρWd hρWd_lift u huone humul
          hufixed ξW hHT_W hρW_lift q f
        obtain ⟨e, he⟩ := hembWd_full (-q) ell (by
          intro g
          simpa only [neg_neg, u, Units.val_zpow_eq_zpow_val] using hell g)
        have h := hpair q (d - d') e
        have hh : ell (embW q (d - d')) =
            algebraMap K (CK p) (f (d - d')) := by
          simpa only [hξW, one_smul] using hev (d - d')
        rw [he, hh] at h
        have hz : pair q (d - d') e = 0 :=
          LinearMap.congr_fun hd e
        rw [hz, map_zero] at h
        exact (FaithfulSMul.algebraMap_injective K (CK p)) h.symm
      exact (Module.forall_dual_apply_eq_zero_iff K (d - d')).mp hd0
    have hflip_inj : Function.Injective (pair q).flip := by
      intro e e' hee
      have he : (pair q).flip (e - e') = 0 := by
        rw [map_sub, hee, sub_self]
      apply sub_eq_zero.mp
      apply hembWd_inj (-q)
      rw [map_zero]
      apply dual_zero_of_generators_zero K (CK p) W DW ξW hHT_W.2
        embW hξW (embWd (-q) (e - e'))
      intro i d
      by_cases hi : i = q
      · subst i
        have hz : pair q d (e - e') = 0 := by
          have := LinearMap.congr_fun he d
          simpa using this
        rw [← hpair, hz, map_zero]
      · apply dual_eval_other_weight_zero (CK p) (GK p K) W
          ρW hρW_one hρW_mul ρWd hρWd_lift u hufixed hH0
          i q hi (embW i d) (embWd (-q) (e - e'))
        · intro g
          simpa only [u, Units.val_zpow_eq_zpow_val] using hembW_eigen i d g
        · intro g
          simpa only [neg_neg, u, Units.val_zpow_eq_zpow_val] using
            hembWd_eigen (-q) (e - e') g
    exact (pairing_bijective_of_injective K (DW q) (Wd (-q))
      (pair q) hpair_inj hflip_inj).2

end BrinonConrad_2_4_11

end PAdicHodge.Section02

end BrinonConrad_Thm_2_4_11
