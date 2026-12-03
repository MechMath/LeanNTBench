/- @problem
id:          NT-0351
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 5.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_5_Ex4.lean
status:      in-review
targets:     exercise_5_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/360
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.LubinTateTower
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
/- Coefficient recursion adapted from Naganori Yamaguchi's Apache-2.0
   ClassFieldTheory.LubinTate.FormalModule.{Reduction,CoefficientEquation}.
   This file specializes the arguments to the actual GroupData.e. -/

set_option maxHeartbeats 1000000

namespace NT0351ScalarRecursion
open LeanNTBench.LocalField.LubinTate
noncomputable section

variable {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] {π : R}

private def defect (L : GroupData R π) (H : PowerSeries R) : PowerSeries R :=
  PowerSeries.subst H L.e - PowerSeries.subst L.e H

private theorem residue_powerSeries_frobenius
    (f : PowerSeries (IsLocalRing.ResidueField R)) :
    PowerSeries.subst
        (PowerSeries.X ^ Nat.card (IsLocalRing.ResidueField R)) f =
      f ^ Nat.card (IsLocalRing.ResidueField R) := by
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField R)
  rcases FiniteField.card (IsLocalRing.ResidueField R) p with
    ⟨⟨n, npos⟩, ⟨hpprime, hn⟩⟩
  letI : Fact p.Prime := ⟨hpprime⟩
  have hncard : Fintype.card (IsLocalRing.ResidueField R) = p ^ n := by
    simpa using hn
  have hn' : Nat.card (IsLocalRing.ResidueField R) = p ^ n := by
    simpa only [Nat.card_eq_fintype_card] using hncard
  have hpow := (MvPowerSeries.map_iterateFrobenius_expand
    (R := IsLocalRing.ResidueField R) (p := p)
    (f := (f : MvPowerSeries Unit (IsLocalRing.ResidueField R)))
    (hp := hpprime.ne_zero) n)
  rw [iterateFrobenius_eq_pow,
    FiniteField.frobenius_pow hncard, RingHom.one_def,
    MvPowerSeries.map_id] at hpow
  simp only [RingHom.id_apply] at hpow
  change MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow
    (pow_ne_zero n hpprime.ne_zero)) f = f ^ (p ^ n) at hpow
  rw [MvPowerSeries.substAlgHom_apply] at hpow
  change PowerSeries.subst (PowerSeries.X ^ (p ^ n)) f = f ^ (p ^ n) at hpow
  simpa only [hn'] using hpow

private theorem map_defect_eq_zero
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0) :
    PowerSeries.map (IsLocalRing.residue R) (defect L H) = 0 := by
  have hHasH : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hHasE : PowerSeries.HasSubst L.e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
  have hHasBar : PowerSeries.HasSubst
      (PowerSeries.map (IsLocalRing.residue R) H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hH]
      simp)
  have hleft : PowerSeries.map (IsLocalRing.residue R)
      (PowerSeries.subst H L.e) =
      PowerSeries.subst (PowerSeries.map (IsLocalRing.residue R) H)
        ((PowerSeries.X : PowerSeries (IsLocalRing.ResidueField R)) ^
          Nat.card (IsLocalRing.ResidueField R)) := by
    change MvPowerSeries.map (IsLocalRing.residue R)
      (PowerSeries.subst H L.e) = _
    rw [PowerSeries.map_subst (a := H) hHasH (h := IsLocalRing.residue R) L.e,
      L.residue]
    rfl
  have hright : PowerSeries.map (IsLocalRing.residue R)
      (PowerSeries.subst L.e H) =
      PowerSeries.subst
        ((PowerSeries.X : PowerSeries (IsLocalRing.ResidueField R)) ^
          Nat.card (IsLocalRing.ResidueField R))
        (PowerSeries.map (IsLocalRing.residue R) H) := by
    change MvPowerSeries.map (IsLocalRing.residue R)
      (PowerSeries.subst L.e H) = _
    rw [PowerSeries.map_subst (a := L.e) hHasE (h := IsLocalRing.residue R) H]
    change PowerSeries.subst (PowerSeries.map (IsLocalRing.residue R) L.e)
      (PowerSeries.map (IsLocalRing.residue R) H) = _
    rw [L.residue]
  change PowerSeries.map (IsLocalRing.residue R)
    (PowerSeries.subst H L.e - PowerSeries.subst L.e H) = 0
  rw [map_sub, hleft, hright,
    PowerSeries.subst_pow hHasBar, PowerSeries.subst_X hHasBar,
    residue_powerSeries_frobenius, sub_self]

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem isUnit_one_sub_pi_pow [IsDomain R]
    (hπ : Irreducible π) {r : ℕ} (hr : r ≠ 0) :
    IsUnit (1 - π ^ r) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  intro hunit
  have hpunit : IsUnit π := (isUnit_pow_iff hr).mp hunit
  exact hπ.not_isUnit hpunit

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem existsUnique_correction [IsDomain R]
    (hπ : Irreducible π) {r : ℕ} (hr : r ≠ 0) (b : R) :
    ∃! c : R, (1 - π ^ r) * c = b := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_pi_pow hπ (r := r) hr
  rw [← hu]
  refine ⟨(u⁻¹ : Rˣ) * b, ?_, ?_⟩
  · simp
  · intro c hc
    calc
      c = (u⁻¹ : Rˣ) * (u * c) := by simp
      _ = (u⁻¹ : Rˣ) * b := by rw [hc]

private theorem pi_dvd_defect_coeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0) (n : ℕ) :
    π ∣ PowerSeries.coeff n (defect L H) := by
  have hm := map_defect_eq_zero L H hH
  have hc := congrArg (PowerSeries.coeff n) hm
  have hres : IsLocalRing.residue R (PowerSeries.coeff n (defect L H)) = 0 := by
    simpa using hc
  have hmem : PowerSeries.coeff n (defect L H) ∈ IsLocalRing.maximalIdeal R := by
    exact (IsLocalRing.residue_eq_zero_iff _).mp hres
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton] at hmem
  exact hmem

private noncomputable def normalizedDefectCoeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0) (n : ℕ) : R :=
  Classical.choose (pi_dvd_defect_coeff hπ L H hH n)

private theorem pi_mul_normalizedDefectCoeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0) (n : ℕ) :
    π * normalizedDefectCoeff hπ L H hH n =
      PowerSeries.coeff n (defect L H) := by
  exact (Classical.choose_spec (pi_dvd_defect_coeff hπ L H hH n)).symm

private noncomputable def correctionCoeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) : R :=
  Classical.choose (existsUnique_correction hπ (by omega : n - 1 ≠ 0)
    (-normalizedDefectCoeff hπ L H hH n))

private theorem correctionCoeff_spec [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) :
    (1 - π ^ (n - 1)) * correctionCoeff hπ L H hH n hn =
      -normalizedDefectCoeff hπ L H hH n := by
  exact (Classical.choose_spec (existsUnique_correction hπ
    (by omega : n - 1 ≠ 0) (-normalizedDefectCoeff hπ L H hH n))).1

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem defect_constantCoeff (L : GroupData R π)
    (H : PowerSeries R) (hH : PowerSeries.constantCoeff H = 0) :
    PowerSeries.constantCoeff (defect L H) = 0 := by
  have hHasH : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hHasE : PowerSeries.HasSubst L.e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
  unfold defect
  rw [map_sub]
  change MvPowerSeries.constantCoeff (PowerSeries.subst H L.e) -
    MvPowerSeries.constantCoeff (PowerSeries.subst L.e H) = 0
  rw [PowerSeries.constantCoeff_subst_eq_zero hH L.e L.constant_zero]
  rw [PowerSeries.constantCoeff_subst_eq_zero L.constant_zero H hH]
  exact sub_self _

omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_one_subst_zero_const
    (g f : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0)
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst g f) =
      PowerSeries.coeff 1 g * PowerSeries.coeff 1 f := by
  have hHas : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hHas f 1]
  rw [finsum_eq_single _ 1]
  · simp [smul_eq_mul, mul_comm]
  · intro d hd
    by_cases hd0 : d = 0
    · subst d
      simp [hf]
    · have hd2 : 2 ≤ d := by omega
      rw [PowerSeries.coeff_one_pow, hg]
      have hpos : d - 1 ≠ 0 := by omega
      simp [hpos]

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem defect_coeff_one (L : GroupData R π)
    (H : PowerSeries R) (hH : PowerSeries.constantCoeff H = 0) :
    PowerSeries.coeff 1 (defect L H) = 0 := by
  unfold defect
  rw [map_sub,
    coeff_one_subst_zero_const H L.e hH L.constant_zero,
    coeff_one_subst_zero_const L.e H L.constant_zero hH,
    L.linear]
  ring

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem defect_coeff_zero_one (L : GroupData R π)
    (H : PowerSeries R) (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : n < 2) :
    PowerSeries.coeff n (defect L H) = 0 := by
  interval_cases n
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      defect_constantCoeff L H hH
  · exact defect_coeff_one L H hH

private theorem correctionCoeff_cancels [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (defect L H) +
      π * ((1 - π ^ (n - 1)) * correctionCoeff hπ L H hH n hn) = 0 := by
  rw [← pi_mul_normalizedDefectCoeff hπ L H hH n,
    correctionCoeff_spec hπ L H hH n hn]
  ring

private noncomputable def correctedSeries [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) : PowerSeries R :=
  H + PowerSeries.monomial n (correctionCoeff hπ L H hH n hn)

private theorem correctedSeries_constantCoeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.constantCoeff (correctedSeries hπ L H hH n hn) = 0 := by
  unfold correctedSeries
  rw [map_add]
  rw [hH, zero_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_monomial]
  have hn0 : 0 ≠ n := by omega
  simp [hn0]

private theorem correctedSeries_coeff_lt [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : q < n) :
    PowerSeries.coeff q (correctedSeries hπ L H hH n hn) =
      PowerSeries.coeff q H := by
  unfold correctedSeries
  simp [PowerSeries.coeff_monomial, ne_of_lt hq]

private theorem correctedSeries_coeff_one [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff 1 (correctedSeries hπ L H hH n hn) =
      PowerSeries.coeff 1 H := by
  exact correctedSeries_coeff_lt hπ L H hH n hn 1 (by omega)

private noncomputable def approximation [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) : ℕ →
      {H : PowerSeries R // PowerSeries.constantCoeff H = 0} :=
  fun k => Nat.recOn k
    (⟨PowerSeries.monomial 1 a, by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_monomial]
      simp⟩)
    (fun n H => ⟨correctedSeries hπ L H.1 H.2 (n + 2) (by omega),
      correctedSeries_constantCoeff hπ L H.1 H.2 (n + 2) (by omega)⟩)

private theorem approximation_succ [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (k : ℕ) :
    (approximation hπ L a (k + 1)).1 =
      correctedSeries hπ L (approximation hπ L a k).1
        (approximation hπ L a k).2 (k + 2) (by omega) := by
  rfl

private theorem approximation_coeff_stable [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (q m n : ℕ)
    (hmn : m ≤ n) (hq : q < m + 2) :
    PowerSeries.coeff q (approximation hπ L a n).1 =
      PowerSeries.coeff q (approximation hπ L a m).1 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [approximation_succ,
        correctedSeries_coeff_lt hπ L _ _ (n + 2) (by omega) q (by omega)]
      exact ih

private noncomputable def recursiveScalar [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) : PowerSeries R :=
  PowerSeries.mk fun q => PowerSeries.coeff q
    (approximation hπ L a (q - 1)).1

private theorem coeff_recursiveScalar [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (q : ℕ) :
    PowerSeries.coeff q (recursiveScalar hπ L a) =
      PowerSeries.coeff q (approximation hπ L a (q - 1)).1 := by
  simp only [recursiveScalar, PowerSeries.coeff_mk]

private theorem coeff_recursiveScalar_eq_approximation [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (n q : ℕ) (hq : q ≤ n + 1) :
    PowerSeries.coeff q (recursiveScalar hπ L a) =
      PowerSeries.coeff q (approximation hπ L a n).1 := by
  rw [coeff_recursiveScalar]
  symm
  exact approximation_coeff_stable hπ L a q (q - 1) n (by omega) (by omega)

private theorem recursiveScalar_constantCoeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) :
    PowerSeries.constantCoeff (recursiveScalar hπ L a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_recursiveScalar_eq_approximation hπ L a 0 0 (by omega)]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (approximation hπ L a 0).2

private theorem recursiveScalar_linear [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) :
    PowerSeries.coeff 1 (recursiveScalar hπ L a) = a := by
  rw [coeff_recursiveScalar_eq_approximation hπ L a 0 1 (by omega)]
  simp [approximation]

omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_pow_eq_of_coeff_eq_le
    (H H' : PowerSeries R) (m q n : ℕ) (hq : q ≤ m)
    (hcoeff : ∀ i ≤ m, PowerSeries.coeff i H = PowerSeries.coeff i H') :
    PowerSeries.coeff q (H ^ n) = PowerSeries.coeff q (H' ^ n) := by
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.prod_congr rfl
  intro i hi
  apply hcoeff
  have hsum : ∑ j ∈ Finset.range n, l j = q := by
    simpa using (Finset.mem_finsuppAntidiag.mp hl).1
  have hle : l i ≤ q := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j hj => Nat.zero_le (l j)) hi
  omega

omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_subst_inner_eq_of_coeff_eq_le
    (f : PowerSeries R) {H H' : PowerSeries R}
    (hH : PowerSeries.constantCoeff H = 0)
    (hH' : PowerSeries.constantCoeff H' = 0)
    (m d : ℕ) (hd : d ≤ m)
    (hcoeff : ∀ q ≤ m, PowerSeries.coeff q H = PowerSeries.coeff q H') :
    PowerSeries.coeff d (PowerSeries.subst H f) =
      PowerSeries.coeff d (PowerSeries.subst H' f) := by
  let hHasH : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  let hHasH' : PowerSeries.HasSubst H' :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH'
  rw [PowerSeries.coeff_subst' hHasH f d,
    PowerSeries.coeff_subst' hHasH' f d]
  apply finsum_congr
  intro n
  rw [coeff_pow_eq_of_coeff_eq_le H H' m d n hd hcoeff]

omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_subst_outer_eq_of_coeff_eq_le
    (g : PowerSeries R) (hg : PowerSeries.constantCoeff g = 0)
    {H H' : PowerSeries R}
    (m d : ℕ) (hd : d ≤ m)
    (hcoeff : ∀ q ≤ m, PowerSeries.coeff q H = PowerSeries.coeff q H') :
    PowerSeries.coeff d (PowerSeries.subst g H) =
      PowerSeries.coeff d (PowerSeries.subst g H') := by
  let hHas : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hHas H d,
    PowerSeries.coeff_subst' hHas H' d]
  apply finsum_congr
  intro n
  by_cases hn : n ≤ m
  · rw [hcoeff n hn]
  · have hdn : d < n := by omega
    have hzero : PowerSeries.coeff d (g ^ n) = 0 := by
      have horder : (n : ℕ∞) ≤ (g ^ n).order :=
        PowerSeries.le_order_pow_of_constantCoeff_eq_zero n hg
      have hdn' : (d : ℕ∞) < (n : ℕ∞) := by exact_mod_cast hdn
      exact PowerSeries.coeff_of_lt_order d (hdn'.trans_le horder)
    simp [hzero]

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_defect_eq_of_coeff_eq_le
    (L : GroupData R π) {H H' : PowerSeries R}
    (hH : PowerSeries.constantCoeff H = 0)
    (hH' : PowerSeries.constantCoeff H' = 0)
    (m d : ℕ) (hd : d ≤ m)
    (hcoeff : ∀ q ≤ m, PowerSeries.coeff q H = PowerSeries.coeff q H') :
    PowerSeries.coeff d (defect L H) =
      PowerSeries.coeff d (defect L H') := by
  unfold defect
  rw [map_sub, map_sub]
  rw [coeff_subst_inner_eq_of_coeff_eq_le L.e hH hH' m d hd hcoeff,
    coeff_subst_outer_eq_of_coeff_eq_le L.e L.constant_zero m d hd hcoeff]



/- Monomial correction lemmas adapted from Naganori Yamaguchi, Apache-2.0;
   port by the NT0351 interpolation worker. -/
private theorem coeff_pow_add_monomial_sub_pow
    {R : Type*} [CommRing R]
    {H : PowerSeries R} (hH : PowerSeries.constantCoeff H = 0)
    (d : ℕ) (hd : 2 ≤ d) (c : R) (n : ℕ) :
    PowerSeries.coeff d
      ((H + PowerSeries.monomial d c) ^ n - H ^ n) =
    if n = 1 then c else 0 := by
  classical
  by_cases hn : n = 1
  · subst n
    simp [PowerSeries.coeff_monomial_same]
  · rcases n with _ | n
    · simp
    · have hn0 : n ≠ 0 := by
        intro h
        apply hn
        omega
      let M := PowerSeries.monomial d c
      let A := H + M
      have hMconstant : PowerSeries.constantCoeff M = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        rw [PowerSeries.coeff_monomial]
        simp [show (0 : ℕ) ≠ d by omega]
      have hAconstant : PowerSeries.constantCoeff A = 0 := by
        simp [A, hH, hMconstant]
      have hHorder : (1 : ℕ∞) ≤ H.order :=
        PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hH
      have hAorder : (1 : ℕ∞) ≤ A.order :=
        PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hAconstant
      have hMorder : (d : ℕ∞) ≤ M.order := by
        by_cases hc : c = 0
        · simp [M, hc]
        · dsimp [M]
          rw [PowerSeries.order_monomial_of_ne_zero d c hc]
      let q : PowerSeries R :=
        ∑ i ∈ Finset.range (n + 1), A ^ i * H ^ (n - i)
      have hq : (n : ℕ∞) ≤ q.order := by
        unfold q
        apply PowerSeries.le_order
        intro k hk
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        have hAi : (i : ℕ∞) ≤ (A ^ i).order :=
          PowerSeries.le_order_pow_of_constantCoeff_eq_zero i hAconstant
        have hHn : ((n - i : ℕ) : ℕ∞) ≤ (H ^ (n - i)).order :=
          PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n - i) hH
        have hprod : (n : ℕ∞) ≤ (A ^ i * H ^ (n - i)).order := by
          calc
            (n : ℕ∞) = (i : ℕ∞) + ((n - i : ℕ) : ℕ∞) := by
              norm_cast
              omega
            _ ≤ (A ^ i).order + (H ^ (n - i)).order :=
              add_le_add hAi hHn
            _ ≤ (A ^ i * H ^ (n - i)).order :=
              PowerSeries.le_order_mul _ _
        exact PowerSeries.coeff_of_lt_order k (lt_of_lt_of_le hk hprod)
      have hfactor : (A - H) * q = A ^ (n + 1) - H ^ (n + 1) := by
        exact (Commute.all A H).mul_geom_sum₂ (n + 1)
      have horder : ((d + 1 : ℕ) : ℕ∞) ≤
          (A ^ (n + 1) - H ^ (n + 1)).order := by
        calc
          ((d + 1 : ℕ) : ℕ∞) = (d : ℕ∞) + 1 := by norm_cast
          _ ≤ M.order + (n : ℕ∞) := by
            exact add_le_add hMorder (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
          _ ≤ (A - H).order + q.order := by
            have hAH : A - H = M := by
              dsimp [A]
              ring
            rw [hAH]
            exact add_le_add (le_refl M.order) hq
          _ ≤ ((A - H) * q).order := PowerSeries.le_order_mul _ _
          _ = (A ^ (n + 1) - H ^ (n + 1)).order := congrArg _ hfactor
      have hlt : (d : ℕ∞) < (A ^ (n + 1) - H ^ (n + 1)).order := by
        have hdlt : (d : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.lt_succ_self d
        exact hdlt.trans_le horder
      have hzero := PowerSeries.coeff_of_lt_order d hlt
      simpa [A, M, hn0] using hzero

private theorem coeff_pow_add_monomial
    {R : Type*} [CommRing R]
    {H : PowerSeries R} (hH : PowerSeries.constantCoeff H = 0)
    (d : ℕ) (hd : 2 ≤ d) (c : R) (n : ℕ) :
    PowerSeries.coeff d ((H + PowerSeries.monomial d c) ^ n) =
      PowerSeries.coeff d (H ^ n) + if n = 1 then c else 0 := by
  have h := coeff_pow_add_monomial_sub_pow hH d hd c n
  rw [map_sub, sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

private theorem coeff_subst_linear_monomial
    {R : Type*} [CommRing R] (π : R) (d : ℕ) (c : R) :
    PowerSeries.coeff d
      (PowerSeries.subst (π • PowerSeries.X)
        (PowerSeries.monomial d c)) = π ^ d * c := by
  rw [← PowerSeries.rescale_eq_subst]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_monomial_same]

private theorem coeff_subst_monomial_eq_linear
    {R : Type*} [CommRing R] (e : PowerSeries R)
    (he0 : PowerSeries.constantCoeff e = 0)
    (π : R) (he1 : PowerSeries.coeff 1 e = π)
    (d : ℕ) (hd : 2 ≤ d) (c : R) :
    PowerSeries.coeff d
      (PowerSeries.subst e (PowerSeries.monomial d c)) = π ^ d * c := by
  have hlin : (2 : ℕ∞) ≤ (e - π • PowerSeries.X).order := by
    apply PowerSeries.le_order
    intro k hk
    have hk0 : k = 0 ∨ k = 1 := by
      have : k < 2 := by exact_mod_cast hk
      omega
    rcases hk0 with rfl | rfl
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using he0
    · simp [he1]
  have heOrder : (1 : ℕ∞) ≤ e.order :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr he0
  have hlinear0 : PowerSeries.constantCoeff (π • (PowerSeries.X : PowerSeries R)) = 0 := by simp
  have hlinearOrder : (1 : ℕ∞) ≤ (π • (PowerSeries.X : PowerSeries R)).order :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hlinear0
  have hpowdiff : ((d + 1 : ℕ) : ℕ∞) ≤
      (e ^ d - (π • PowerSeries.X) ^ d).order := by
    let q : PowerSeries R :=
      ∑ i ∈ Finset.range d, e ^ i * (π • PowerSeries.X) ^ (d - 1 - i)
    have hq : ((d - 1 : ℕ) : ℕ∞) ≤ q.order := by
      unfold q
      apply PowerSeries.le_order
      intro k hk
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < d := Finset.mem_range.mp hi
      have hiorder : (i : ℕ∞) ≤ (e ^ i).order := by
        calc
          (i : ℕ∞) = i • (1 : ℕ∞) := by simp
          _ ≤ i • e.order := nsmul_le_nsmul_right heOrder i
          _ ≤ (e ^ i).order := PowerSeries.le_order_pow e i
      have hother : ((d - 1 - i : ℕ) : ℕ∞) ≤
          ((π • (PowerSeries.X : PowerSeries R)) ^ (d - 1 - i)).order := by
        calc
          ((d - 1 - i : ℕ) : ℕ∞) = (d - 1 - i) • (1 : ℕ∞) := by simp
          _ ≤ (d - 1 - i) • (π • (PowerSeries.X : PowerSeries R)).order :=
            nsmul_le_nsmul_right hlinearOrder _
          _ ≤ ((π • PowerSeries.X) ^ (d - 1 - i)).order :=
            PowerSeries.le_order_pow _ _
      have hprod : ((d - 1 : ℕ) : ℕ∞) ≤
          (e ^ i * (π • PowerSeries.X) ^ (d - 1 - i)).order := by
        calc
          ((d - 1 : ℕ) : ℕ∞) =
              (i : ℕ∞) + ((d - 1 - i : ℕ) : ℕ∞) := by
                norm_cast
                omega
          _ ≤ (e ^ i).order + ((π • PowerSeries.X) ^ (d - 1 - i)).order :=
            add_le_add hiorder hother
          _ ≤ (e ^ i * (π • (PowerSeries.X : PowerSeries R)) ^ (d - 1 - i)).order := by
            exact PowerSeries.le_order_mul _ _
      exact PowerSeries.coeff_of_lt_order k (lt_of_lt_of_le hk hprod)
    have hfactor : (e - π • PowerSeries.X) * q =
        e ^ d - (π • PowerSeries.X) ^ d :=
      (Commute.all e (π • PowerSeries.X)).mul_geom_sum₂ d
    have hbound : ((d + 1 : ℕ) : ℕ∞) ≤
        ((e - π • (PowerSeries.X : PowerSeries R)) * q).order := by
      calc
        ((d + 1 : ℕ) : ℕ∞) = (2 : ℕ∞) + ((d - 1 : ℕ) : ℕ∞) := by
          norm_cast
          omega
        _ ≤ (e - π • PowerSeries.X).order + q.order :=
          add_le_add hlin hq
        _ ≤ ((e - π • (PowerSeries.X : PowerSeries R)) * q).order := by
          exact PowerSeries.le_order_mul _ _
    rw [hfactor] at hbound
    exact hbound
  have hcoeff : PowerSeries.coeff d (e ^ d) =
      PowerSeries.coeff d ((π • PowerSeries.X) ^ d) := by
    have hdlt : (d : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self d
    have hzero := PowerSeries.coeff_of_lt_order d (hdlt.trans_le hpowdiff)
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hsubst : PowerSeries.subst e (PowerSeries.monomial d c) =
      PowerSeries.C c * e ^ d := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow]
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' he0)]
    rw [PowerSeries.subst_C]
    rw [PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' he0)]
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' he0)]
    rfl
  rw [hsubst, PowerSeries.coeff_C_mul, hcoeff]
  have hlinear : PowerSeries.subst (π • PowerSeries.X)
      (PowerSeries.monomial d c) = PowerSeries.C c * (π • PowerSeries.X) ^ d := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow]
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hlinear0)]
    rw [PowerSeries.subst_C]
    rw [PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hlinear0)]
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hlinear0)]
    rfl
  have hlinearCoeff := congrArg (PowerSeries.coeff d) hlinear
  rw [PowerSeries.coeff_C_mul] at hlinearCoeff
  rw [← hlinearCoeff]
  exact coeff_subst_linear_monomial π d c

private theorem coeff_subst_add_monomial
    {R : Type*} [CommRing R]
    (π : R) (e H : PowerSeries R)
    (he1 : PowerSeries.coeff 1 e = π)
    (hH : PowerSeries.constantCoeff H = 0)
    (d : ℕ) (hd : 2 ≤ d) (c : R) :
    PowerSeries.coeff d
      (PowerSeries.subst (H + PowerSeries.monomial d c) e) =
      PowerSeries.coeff d (PowerSeries.subst H e) + π * c := by
  let A := H + PowerSeries.monomial d c
  have hA0 : PowerSeries.constantCoeff A = 0 := by
    have hM0 : PowerSeries.constantCoeff (PowerSeries.monomial d c) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_monomial]
      simp [show (0 : ℕ) ≠ d by omega]
    simp [A, hH, hM0]
  have hAHas : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  have hHHas : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  let oldTerm : ℕ → R := fun n => PowerSeries.coeff n e * PowerSeries.coeff d (H ^ n)
  let deltaTerm : ℕ → R := fun n => PowerSeries.coeff n e * (if n = 1 then c else 0)
  have hold : Function.HasFiniteSupport oldTerm := by
    simpa [oldTerm, smul_eq_mul] using PowerSeries.coeff_subst_finite' hHHas e d
  have hdelta : Function.HasFiniteSupport deltaTerm := by
    rw [Function.HasFiniteSupport]
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hn
    simp [deltaTerm, hne]
  rw [PowerSeries.coeff_subst' hAHas e d,
    PowerSeries.coeff_subst' hHHas e d]
  calc
    ∑ᶠ n : ℕ, PowerSeries.coeff n e •
        PowerSeries.coeff d (A ^ n) =
      ∑ᶠ n : ℕ, (oldTerm n + deltaTerm n) := by
        apply finsum_congr
        intro n
        dsimp [A, oldTerm, deltaTerm]
        rw [coeff_pow_add_monomial hH d hd c n, mul_add]
    _ = (∑ᶠ n : ℕ, oldTerm n) + ∑ᶠ n : ℕ, deltaTerm n :=
      finsum_add_distrib hold hdelta
    _ = (∑ᶠ n : ℕ, oldTerm n) + PowerSeries.coeff 1 e * c := by
      congr 1
      rw [finsum_eq_single _ 1]
      · simp [deltaTerm]
      · intro n hn
        simp [deltaTerm, hn]
    _ = (∑ᶠ n : ℕ, oldTerm n) + π * c := by rw [he1]

private theorem coeff_defect_add_monomial
    {R : Type*} [CommRing R] [IsLocalRing R]
    {π : R} (L : GroupData R π)
    (H : PowerSeries R) (hH : PowerSeries.constantCoeff H = 0)
    (d : ℕ) (hd : 2 ≤ d) (c : R) :
    PowerSeries.coeff d
      (PowerSeries.subst (H + PowerSeries.monomial d c) L.e -
        PowerSeries.subst L.e (H + PowerSeries.monomial d c)) =
      PowerSeries.coeff d
        (PowerSeries.subst H L.e - PowerSeries.subst L.e H) +
        π * ((1 - π ^ (d - 1)) * c) := by
  have hdpos : d = (d - 1) + 1 := by omega
  have hpow : π ^ d = π * π ^ (d - 1) := by
    calc
      π ^ d = π ^ ((d - 1) + 1) := congrArg _ hdpos
      _ = π ^ (d - 1) * π := by rw [pow_succ]
      _ = π * π ^ (d - 1) := by ring
  have hHasE : PowerSeries.HasSubst L.e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
  have hsecond : PowerSeries.coeff d
      (PowerSeries.subst L.e (H + PowerSeries.monomial d c)) =
      PowerSeries.coeff d (PowerSeries.subst L.e H) + π ^ d * c := by
    rw [PowerSeries.subst_add hHasE, map_add,
      coeff_subst_monomial_eq_linear L.e L.constant_zero π L.linear d hd c]
  rw [map_sub, map_sub,
    coeff_subst_add_monomial π L.e H L.linear hH d hd c,
    hsecond, hpow]
  ring

private theorem correctedSeries_defect_coeff_self [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (H : PowerSeries R)
    (hH : PowerSeries.constantCoeff H = 0)
    (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (defect L (correctedSeries hπ L H hH n hn)) = 0 := by
  unfold correctedSeries defect
  rw [coeff_defect_add_monomial L H hH n hn]
  exact correctionCoeff_cancels hπ L H hH n hn

private theorem approximation_defect_coeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (q n : ℕ)
    (hq : q ≤ n + 1) :
    PowerSeries.coeff q (defect L (approximation hπ L a n).1) = 0 := by
  by_cases hqsmall : q < 2
  · exact defect_coeff_zero_one L _ (approximation hπ L a n).2 q hqsmall
  · have hqbig : 2 ≤ q := by omega
    let k := q - 2
    have hkq : k + 2 = q := by dsimp [k]; omega
    have hstage : PowerSeries.coeff q
        (defect L (approximation hπ L a (k + 1)).1) = 0 := by
      rw [approximation_succ]
      simpa only [hkq] using correctedSeries_defect_coeff_self hπ L
        (approximation hπ L a k).1 (approximation hπ L a k).2
        (k + 2) (by omega)
    have hkn : k + 1 ≤ n := by dsimp [k]; omega
    have hcoeff : ∀ i ≤ q,
        PowerSeries.coeff i (approximation hπ L a n).1 =
          PowerSeries.coeff i (approximation hπ L a (k + 1)).1 := by
      intro i hi
      exact approximation_coeff_stable hπ L a i (k + 1) n hkn (by omega)
    rw [coeff_defect_eq_of_coeff_eq_le L
      (approximation hπ L a n).2
      (approximation hπ L a (k + 1)).2 q q (le_refl _) hcoeff]
    exact hstage

private theorem recursiveScalar_defect_coeff [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) (q : ℕ) :
    PowerSeries.coeff q (defect L (recursiveScalar hπ L a)) = 0 := by
  let n := q
  have hcoeff : ∀ i ≤ q,
      PowerSeries.coeff i (recursiveScalar hπ L a) =
        PowerSeries.coeff i (approximation hπ L a n).1 := by
    intro i hi
    exact coeff_recursiveScalar_eq_approximation hπ L a n i (by omega)
  rw [coeff_defect_eq_of_coeff_eq_le L
    (recursiveScalar_constantCoeff hπ L a)
    (approximation hπ L a n).2 q q (le_refl _) hcoeff]
  exact approximation_defect_coeff hπ L a q n (by dsimp [n]; omega)

private theorem recursiveScalar_intertwines [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a : R) :
    PowerSeries.subst (recursiveScalar hπ L a) L.e =
      PowerSeries.subst L.e (recursiveScalar hπ L a) := by
  apply sub_eq_zero.mp
  change defect L (recursiveScalar hπ L a) = 0
  apply PowerSeries.ext
  intro q
  exact recursiveScalar_defect_coeff hπ L a q

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem commuting_series_unique [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π)
    {H H' : PowerSeries R}
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH'0 : PowerSeries.constantCoeff H' = 0)
    (hlinear : PowerSeries.coeff 1 H = PowerSeries.coeff 1 H')
    (hI : PowerSeries.subst H L.e = PowerSeries.subst L.e H)
    (hI' : PowerSeries.subst H' L.e = PowerSeries.subst L.e H') :
    H = H' := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hH0, hH'0]
    by_cases hn1 : n = 1
    · subst n
      exact hlinear
    have hn2 : 2 ≤ n := by omega
    let c := PowerSeries.coeff n H' - PowerSeries.coeff n H
    let Hc := H + PowerSeries.monomial n c
    have hHc0 : PowerSeries.constantCoeff Hc = 0 := by
      dsimp [Hc]
      rw [map_add, hH0, zero_add,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_monomial]
      have hnzero : 0 ≠ n := by omega
      simp [hnzero]
    have hthrough : ∀ q ≤ n, PowerSeries.coeff q Hc = PowerSeries.coeff q H' := by
      intro q hq
      by_cases hqn : q = n
      · subst q
        simp [Hc, c, PowerSeries.coeff_monomial_same]
      · have hlt : q < n := by omega
        simpa [Hc, PowerSeries.coeff_monomial, ne_of_lt hlt] using (ih q hlt)
    have hdefc : PowerSeries.coeff n (defect L Hc) =
        PowerSeries.coeff n (defect L H') :=
      coeff_defect_eq_of_coeff_eq_le L hHc0 hH'0 n n (le_refl _) hthrough
    have hzH : defect L H = 0 := sub_eq_zero.mpr hI
    have hzH' : defect L H' = 0 := sub_eq_zero.mpr hI'
    have hformula := coeff_defect_add_monomial L H hH0 n hn2 c
    have hproduct : π * ((1 - π ^ (n - 1)) * c) = 0 := by
      change PowerSeries.coeff n (defect L Hc) =
        PowerSeries.coeff n (defect L H) + π * ((1 - π ^ (n - 1)) * c)
        at hformula
      rw [hdefc, hzH', hzH] at hformula
      simpa using hformula.symm
    have hpine : π ≠ 0 := hπ.ne_zero
    have hunit : IsUnit (1 - π ^ (n - 1)) :=
      isUnit_one_sub_pi_pow hπ (by omega)
    have hc : c = 0 := by
      have hrest : (1 - π ^ (n - 1)) * c = 0 :=
        (mul_eq_zero.mp hproduct).resolve_left hpine
      exact (mul_eq_zero.mp hrest).resolve_left hunit.ne_zero
    exact (sub_eq_zero.mp hc).symm

omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
private theorem coeff_one_subst_zero_const' [IsDomain R]
    (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst g f) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  rw [coeff_one_subst_zero_const g f hg hf]
  ring

private theorem recursiveScalar_comp [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a b : R) :
    PowerSeries.subst (recursiveScalar hπ L b)
      (recursiveScalar hπ L a) =
        recursiveScalar hπ L (a * b) := by
  let A := recursiveScalar hπ L a
  let B := recursiveScalar hπ L b
  let H := PowerSeries.subst B A
  have hA0 := recursiveScalar_constantCoeff hπ L a
  have hB0 := recursiveScalar_constantCoeff hπ L b
  have hAHas : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  have hBHas : PowerSeries.HasSubst B :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hB0
  have hEHas : PowerSeries.HasSubst L.e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    dsimp [H]
    exact PowerSeries.constantCoeff_subst_eq_zero hB0 A hA0
  have hH1 : PowerSeries.coeff 1 H = a * b := by
    dsimp [H, A, B]
    rw [coeff_one_subst_zero_const' _ _ hA0 hB0,
      recursiveScalar_linear hπ L a, recursiveScalar_linear hπ L b]
  have hAE := recursiveScalar_intertwines hπ L a
  have hBE := recursiveScalar_intertwines hπ L b
  have hHI : PowerSeries.subst H L.e = PowerSeries.subst L.e H := by
    dsimp [H]
    calc
      PowerSeries.subst (PowerSeries.subst B A) L.e =
          PowerSeries.subst B (PowerSeries.subst A L.e) := by
            exact (PowerSeries.subst_comp_subst_apply hAHas hBHas L.e).symm
      _ = PowerSeries.subst B (PowerSeries.subst L.e A) := by rw [hAE]
      _ = PowerSeries.subst (PowerSeries.subst B L.e) A := by
            rw [PowerSeries.subst_comp_subst_apply hEHas hBHas]
      _ = PowerSeries.subst (PowerSeries.subst L.e B) A := by rw [hBE]
      _ = PowerSeries.subst L.e (PowerSeries.subst B A) := by
            rw [PowerSeries.subst_comp_subst_apply hBHas hEHas]
  exact commuting_series_unique hπ L hH0
    (recursiveScalar_constantCoeff hπ L (a*b))
    (hH1.trans (recursiveScalar_linear hπ L (a*b)).symm)
    hHI (recursiveScalar_intertwines hπ L (a*b))

private theorem recursiveScalar_pi [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) : recursiveScalar hπ L π = L.e := by
  apply commuting_series_unique hπ L
    (recursiveScalar_constantCoeff hπ L π) L.constant_zero
  · rw [recursiveScalar_linear, L.linear]
  · exact recursiveScalar_intertwines hπ L π
  · rfl

private theorem recursiveScalar_one [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) : recursiveScalar hπ L 1 = PowerSeries.X := by
  apply commuting_series_unique hπ L
    (recursiveScalar_constantCoeff hπ L 1) (by
      simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using
        (PowerSeries.coeff_zero_X (R := R)))
  · rw [recursiveScalar_linear, PowerSeries.coeff_one_X]
  · exact recursiveScalar_intertwines hπ L 1
  · rw [PowerSeries.subst_X
      (PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero)]
    simpa using (PowerSeries.map_algebraMap_eq_subst_X (S := R) L.e).symm

private theorem recursiveScalar_zero [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) : recursiveScalar hπ L 0 = 0 := by
  apply commuting_series_unique hπ L
    (recursiveScalar_constantCoeff hπ L 0) (by simp)
  · simpa using recursiveScalar_linear hπ L 0
  · exact recursiveScalar_intertwines hπ L 0
  · change PowerSeries.subst (0 : PowerSeries R) L.e =
      PowerSeries.subst L.e (0 : PowerSeries R)
    have hzleft : PowerSeries.subst (0 : PowerSeries R) L.e = 0 := by
      ext n
      by_cases hn : n = 0
      · subst n
        have hconst := PowerSeries.constantCoeff_subst_eq_zero
          (a := (0 : PowerSeries R)) (by simp) L.e L.constant_zero
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hconst
      · rw [PowerSeries.coeff_subst'
          (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) L.e n]
        apply finsum_eq_zero_of_forall_eq_zero
        intro d
        by_cases hd : d = 0
        · subst d
          simp [hn]
        · simp [hd]
    have hzright : PowerSeries.subst L.e (0 : PowerSeries R) = 0 := by
      have h0 : (0 : PowerSeries R) = PowerSeries.C (0 : R) := by simp
      rw [h0, PowerSeries.subst_C]
      rfl
    rw [hzleft, hzright]

private theorem recursiveScalar_unit_inverse [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (u : Rˣ) :
    PowerSeries.subst (recursiveScalar hπ L ((u⁻¹ : Rˣ) : R))
        (recursiveScalar hπ L (u : R)) = PowerSeries.X := by
  rw [recursiveScalar_comp, Units.mul_inv, recursiveScalar_one]

private theorem recursiveScalar_pi_pow [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (n : ℕ) :
    recursiveScalar hπ L (π ^ n) =
      (PowerSeries.subst L.e)^[n] PowerSeries.X := by
  induction n with
  | zero => simpa using recursiveScalar_one hπ L
  | succ n ih =>
      rw [pow_succ, ← recursiveScalar_comp]
      rw [recursiveScalar_pi, ih]
      simp only [Function.iterate_succ_apply']

private theorem formalGroup_subst_commutes
    (L : GroupData R π) (A B : PowerSeries R)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hB0 : PowerSeries.constantCoeff B = 0)
    (hAE : PowerSeries.subst A L.e = PowerSeries.subst L.e A)
    (hBE : PowerSeries.subst B L.e = PowerSeries.subst L.e B) :
    PowerSeries.subst (MvPowerSeries.subst ![A, B] L.formalGroup.series) L.e =
      PowerSeries.subst L.e (MvPowerSeries.subst ![A, B] L.formalGroup.series) := by
  let f : Fin 2 → PowerSeries R := ![A, B]
  have hf : MvPowerSeries.HasSubst f :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      fin_cases i
      · exact hA0
      · exact hB0)
  have hF : MvPowerSeries.HasSubst (fun _ : Unit => L.formalGroup.series) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      exact L.formalGroup.zero_constant)
  have hE : PowerSeries.HasSubst L.e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
  have hEvar : MvPowerSeries.HasSubst (![inVariable 0 L.e, inVariable 1 L.e] :
      Fin 2 → MvPowerSeries (Fin 2) R) := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i <;> exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => MvPowerSeries.constantCoeff_X _))
      (fun _ => MvPowerSeries.constantCoeff_X _) L.constant_zero
  have hleft := MvPowerSeries.subst_comp_subst_apply hF hf L.e
  have hright := MvPowerSeries.subst_comp_subst_apply hEvar hf L.formalGroup.series
  have hfe (i : Fin 2) :
      MvPowerSeries.subst f (inVariable i L.e) =
        PowerSeries.subst (f i) L.e := by
    rw [inVariable, MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun _ => MvPowerSeries.constantCoeff_X _)) hf L.e]
    simp only [MvPowerSeries.subst_X hf]
    cases i <;> rfl
  have hthird := MvPowerSeries.subst_comp_subst_apply
    hf (MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun _ : Unit => L.constant_zero)) L.formalGroup.series
  have hrewrite :
      MvPowerSeries.subst (fun _ : Unit => L.e)
        (MvPowerSeries.subst f L.formalGroup.series) =
      MvPowerSeries.subst
        (fun i : Fin 2 => PowerSeries.subst L.e (f i))
        L.formalGroup.series := by
    simpa only [Function.const_apply] using hthird
  have hpoint (i : Fin 2) :
      MvPowerSeries.subst f (![inVariable 0 L.e, inVariable 1 L.e] i) =
        PowerSeries.subst L.e (f i) := by
    fin_cases i
    · exact (hfe 0).trans hAE
    · exact (hfe 1).trans hBE
  have hright' :
      MvPowerSeries.subst f
        (MvPowerSeries.subst ![inVariable 0 L.e, inVariable 1 L.e]
          L.formalGroup.series) =
      MvPowerSeries.subst
        (fun i : Fin 2 => PowerSeries.subst L.e (f i))
        L.formalGroup.series := by
    rw [hright]
    congr 1
    funext i
    exact hpoint i
  have hcombine := congrArg (MvPowerSeries.subst f) L.endomorphism
  rw [hleft, hright'] at hcombine
  exact hcombine.trans hrewrite.symm

private def linearForm {σ : Type*} [Fintype σ] (v : σ → R) :
    MvPowerSeries σ R :=
  ∑ i, MvPowerSeries.C (v i) * MvPowerSeries.X i

private def HasLinearTerm {σ : Type*} [Fintype σ]
    (H : MvPowerSeries σ R) (v : σ → R) : Prop :=
  (2 : ℕ∞) ≤ (H - linearForm v).order

private theorem hasLinearTerm_coeff_single {σ : Type*} [Fintype σ]
    {H : MvPowerSeries σ R} {v : σ → R}
    (h : HasLinearTerm H v) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) H = v i := by
  let d : σ →₀ ℕ := Finsupp.single i 1
  have hd : d.degree < 2 := by simp [d]
  have hh := MvPowerSeries.coeff_of_lt_order
    ((show (d.degree : ℕ∞) < (2 : ℕ∞) by
      exact_mod_cast hd).trans_le h)
  change MvPowerSeries.coeff d (H - linearForm v) = 0 at hh
  rw [map_sub, sub_eq_zero] at hh
  rw [hh]
  classical
  simp [linearForm, d, MvPowerSeries.coeff_index_single_X]

private theorem hasLinearTerm_subst
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    {H : MvPowerSeries σ R} {v : σ → R}
    (hH : HasLinearTerm H v)
    {G : σ → MvPowerSeries τ R} {M : σ → τ → R}
    (hG : ∀ i, HasLinearTerm (G i) (M i)) :
    HasLinearTerm (MvPowerSeries.subst G H)
      (fun j => ∑ i, v i * M i j) := by
  have hGsubst : MvPowerSeries.HasSubst G :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i => by
      have horder : (1 : ℕ∞) ≤ ((G i) - linearForm (M i)).order :=
        (show (1 : ℕ∞) ≤ 2 by norm_num).trans (hG i)
      have hconst := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp horder
      simpa [linearForm] using hconst)
  have hGorder : ∀ i, (1 : ℕ∞) ≤ (G i).order :=
    fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (by have horder : (1 : ℕ∞) ≤ ((G i) - linearForm (M i)).order :=
            (show (1 : ℕ∞) ≤ 2 by norm_num).trans (hG i)
          have hconst := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp horder
          simpa [linearForm] using hconst)
  have hinf : (1 : ℕ∞) ≤ ⨅ i, (G i).order := le_iInf hGorder
  have houter : (2 : ℕ∞) ≤
      (MvPowerSeries.subst G (H - linearForm v)).order := by
    refine (show (2 : ℕ∞) ≤
      (⨅ i, (G i).order) * (H - linearForm v).order by
        calc
          (2 : ℕ∞) = 1 * 2 := by norm_num
          _ ≤ (⨅ i, (G i).order) * (H - linearForm v).order :=
            mul_le_mul hinf hH (by simp) (by simp)).trans
      (MvPowerSeries.le_order_subst hGsubst (H - linearForm v))
  have hsubstLinear :
      MvPowerSeries.subst G (linearForm v) =
        ∑ i, MvPowerSeries.C (v i) * G i := by
    classical
    rw [linearForm, ← MvPowerSeries.substAlgHom_apply hGsubst, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, MvPowerSeries.substAlgHom_X]
    simp
  have hlinearIdentity :
      MvPowerSeries.subst G (linearForm v) -
          linearForm (fun j => ∑ i, v i * M i j) =
        ∑ i, MvPowerSeries.C (v i) *
          (G i - linearForm (M i)) := by
    classical
    have hweighted :
        (∑ i, MvPowerSeries.C (v i) * linearForm (M i)) =
          linearForm (fun j => ∑ i, v i * M i j) := by
      apply MvPowerSeries.ext
      intro d
      simp only [linearForm, map_sum, MvPowerSeries.coeff_C_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsubstLinear, ← hweighted, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlinear : (2 : ℕ∞) ≤
      (MvPowerSeries.subst G (linearForm v) -
        linearForm (fun j => ∑ i, v i * M i j)).order := by
    rw [hlinearIdentity]
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPowerSeries.coeff_C_mul]
    have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by exact_mod_cast hd
    rw [MvPowerSeries.coeff_of_lt_order (hd'.trans_le (hG i)), mul_zero]
  rw [HasLinearTerm]
  have hdecompose :
      MvPowerSeries.subst G H -
          linearForm (fun j => ∑ i, v i * M i j) =
        MvPowerSeries.subst G (H - linearForm v) +
          (MvPowerSeries.subst G (linearForm v) -
            linearForm (fun j => ∑ i, v i * M i j)) := by
    rw [MvPowerSeries.subst_sub hGsubst]
    ring
  rw [hdecompose]
  exact (le_min houter hlinear).trans MvPowerSeries.min_order_le_add

private theorem hasLinearTerm_X {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    HasLinearTerm (MvPowerSeries.X i : MvPowerSeries σ R)
      (fun j => if j = i then (1 : R) else 0) := by
  classical
  have hform : linearForm (R := R)
      (fun j : σ => if j = i then (1 : R) else 0) =
      (MvPowerSeries.X i : MvPowerSeries σ R) := by
    classical
    simp [linearForm]
  rw [HasLinearTerm, hform, sub_self]
  simp

private theorem coeff_subst_X_zero (F : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff 1 (MvPowerSeries.subst
      ![(PowerSeries.X : PowerSeries R), 0] F) =
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) F := by
  classical
  let v : Fin 2 → PowerSeries R := ![PowerSeries.X, 0]
  have hv : MvPowerSeries.HasSubst v :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      fin_cases i
      · exact MvPowerSeries.constantCoeff_X ()
      · simp [v])
  change MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.subst v F) = _
  rw [MvPowerSeries.coeff_subst hv]
  rw [finsum_eq_single _ (Finsupp.single (0 : Fin 2) 1)]
  · simp only [smul_eq_mul]
    have hprod : (Finsupp.single (0 : Fin 2) 1).prod
        (fun s e => v s ^ e) = PowerSeries.X := by
      simp [v]
    rw [hprod]
    change MvPowerSeries.coeff (Finsupp.single 0 1) F *
      PowerSeries.coeff 1 PowerSeries.X = _
    rw [PowerSeries.coeff_one_X, mul_one]
  · intro d hd
    have hformula : d.prod (fun s e => v s ^ e) =
        PowerSeries.X ^ d 0 * (0 : PowerSeries R) ^ d 1 := by
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, v]
    rw [hformula]
    by_cases h1 : d 1 = 0
    · simp only [h1, pow_zero, mul_one]
      have hd0 : d 0 ≠ 1 := by
        intro hzero
        apply hd
        ext i
        fin_cases i <;> simp [hzero, h1]
      change MvPowerSeries.coeff d F * PowerSeries.coeff 1
        (PowerSeries.X ^ d 0) = 0
      rw [PowerSeries.coeff_X_pow]
      rw [if_neg (Ne.symm hd0)]
      simp
    · simp [h1]

private theorem coeff_subst_zero_X (F : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff 1 (MvPowerSeries.subst
      ![(0 : PowerSeries R), PowerSeries.X] F) =
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) F := by
  classical
  let v : Fin 2 → PowerSeries R := ![0, PowerSeries.X]
  have hv : MvPowerSeries.HasSubst v :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      fin_cases i
      · simp [v]
      · exact MvPowerSeries.constantCoeff_X ())
  change MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.subst v F) = _
  rw [MvPowerSeries.coeff_subst hv]
  rw [finsum_eq_single _ (Finsupp.single (1 : Fin 2) 1)]
  · simp only [smul_eq_mul]
    have hprod : (Finsupp.single (1 : Fin 2) 1).prod
        (fun s e => v s ^ e) = PowerSeries.X := by
      simp [v]
    rw [hprod]
    change MvPowerSeries.coeff (Finsupp.single 1 1) F *
      PowerSeries.coeff 1 PowerSeries.X = _
    rw [PowerSeries.coeff_one_X, mul_one]
  · intro d hd
    have hformula : d.prod (fun s e => v s ^ e) =
        (0 : PowerSeries R) ^ d 0 * PowerSeries.X ^ d 1 := by
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, v]
    rw [hformula]
    by_cases h0 : d 0 = 0
    · simp only [h0, pow_zero, one_mul]
      have hd1 : d 1 ≠ 1 := by
        intro hone
        apply hd
        ext i
        fin_cases i <;> simp [hone, h0]
      change MvPowerSeries.coeff d F * PowerSeries.coeff 1
        (PowerSeries.X ^ d 1) = 0
      rw [PowerSeries.coeff_X_pow, if_neg (Ne.symm hd1)]
      simp
    · simp [h0]

private theorem formalGroup_hasLinearTerm (L : GroupData R π) :
    HasLinearTerm L.formalGroup.series (fun _ : Fin 2 => (1 : R)) := by
  classical
  have h0 : MvPowerSeries.constantCoeff L.formalGroup.series = 0 :=
    L.formalGroup.zero_constant
  have h1 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
      L.formalGroup.series = 1 := by
    have hh := congrArg (PowerSeries.coeff 1) L.formalGroup.right_unit
    rw [coeff_subst_X_zero] at hh
    simpa using hh
  have h2 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
      L.formalGroup.series = 1 := by
    have hh := congrArg (PowerSeries.coeff 1) L.formalGroup.left_unit
    rw [coeff_subst_zero_X] at hh
    simpa using hh
  have h0axiom : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ)
      (L.formalGroup.series - linearForm (fun _ : Fin 2 => (1 : R))) = 0 := by
    simp [linearForm, h0]
  have h1axiom : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
      (L.formalGroup.series - linearForm (fun _ : Fin 2 => (1 : R))) = 0 := by
    simp [linearForm, h1, MvPowerSeries.coeff_index_single_X]
  have h2axiom : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
      (L.formalGroup.series - linearForm (fun _ : Fin 2 => (1 : R))) = 0 := by
    simp [linearForm, h2, MvPowerSeries.coeff_index_single_X]
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hd0 : d.degree < 2 := hd
  have hcases : d = 0 ∨ d = Finsupp.single (0 : Fin 2) 1 ∨
      d = Finsupp.single (1 : Fin 2) 1 := by
    have hle : d.degree ≤ 1 := by omega
    by_cases hz : d.degree = 0
    · left
      exact (Finsupp.degree_eq_zero_iff d).mp hz
    · have hone : d.degree = 1 := by omega
      have hrange : d ∈ Set.range (fun i : Fin 2 => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]
        exact hone
      rcases hrange with ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rcases hcases with rfl | rfl | rfl
  · exact h0axiom
  · exact h1axiom
  · exact h2axiom

private theorem hasLinearTerm_univariate
    (H : PowerSeries R)
    (h0 : PowerSeries.constantCoeff H = 0)
    (a : R) (h1 : PowerSeries.coeff 1 H = a) :
    HasLinearTerm H (fun _ : Unit => a) := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hle : d.degree ≤ 1 := by
    have hd' : d.degree < 2 := hd
    omega
  by_cases hz : d.degree = 0
  · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hz
    subst d
    simpa [linearForm, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  · have hone : d.degree = 1 := by omega
    have hrange : d ∈ Set.range (fun i : Unit => Finsupp.single i 1) := by
      rw [Finsupp.range_single_one]
      exact hone
    rcases hrange with ⟨i, rfl⟩
    cases i
    simpa [linearForm, PowerSeries.coeff_one_X, sub_eq_zero] using h1

private theorem hasLinearTerm_constantCoeff_zero
    {σ : Type*} [Fintype σ]
    {H : MvPowerSeries σ R} {v : σ → R}
    (h : HasLinearTerm H v) :
    MvPowerSeries.constantCoeff H = 0 := by
  have horder : (1 : ℕ∞) ≤ (H - linearForm v).order :=
    (by norm_num : (1 : ℕ∞) ≤ 2).trans h
  have hconstant := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp horder
  simpa [linearForm] using hconstant

private theorem recursiveScalar_add [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (L : GroupData R π) (a b : R) :
    recursiveScalar hπ L (a+b) =
      MvPowerSeries.subst
        ![recursiveScalar hπ L a, recursiveScalar hπ L b]
        L.formalGroup.series := by
  let A := recursiveScalar hπ L a
  let B := recursiveScalar hπ L b
  let H := MvPowerSeries.subst ![A,B] L.formalGroup.series
  have hA0 := recursiveScalar_constantCoeff hπ L a
  have hB0 := recursiveScalar_constantCoeff hπ L b
  have hAlinear : HasLinearTerm A (fun _ : Unit => a) :=
    hasLinearTerm_univariate A hA0 a (recursiveScalar_linear hπ L a)
  have hBlinear : HasLinearTerm B (fun _ : Unit => b) :=
    hasLinearTerm_univariate B hB0 b (recursiveScalar_linear hπ L b)
  have hHlinear : HasLinearTerm H (fun _ : Unit => a+b) := by
    have h := hasLinearTerm_subst (formalGroup_hasLinearTerm L)
      (G := ![A,B]) (M := ![fun _ : Unit => a, fun _ : Unit => b])
      (by intro i; fin_cases i <;> assumption)
    simpa [H, Fin.sum_univ_two] using h
  have hH0 : PowerSeries.constantCoeff H = 0 :=
    hasLinearTerm_constantCoeff_zero hHlinear
  have hH1 : PowerSeries.coeff 1 H = a+b :=
    hasLinearTerm_coeff_single hHlinear ()
  have hHI : PowerSeries.subst H L.e = PowerSeries.subst L.e H :=
    formalGroup_subst_commutes L A B hA0 hB0
      (recursiveScalar_intertwines hπ L a)
      (recursiveScalar_intertwines hπ L b)
  exact (commuting_series_unique hπ L
    (recursiveScalar_constantCoeff hπ L (a+b)) hH0
    ((recursiveScalar_linear hπ L (a+b)).trans hH1.symm)
    (recursiveScalar_intertwines hπ L (a+b)) hHI)

private theorem quotient_uniformizer_pow_natCard [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (n : ℕ) :
    Nat.card (R ⧸ Ideal.span {π} ^ n) =
      Nat.card (IsLocalRing.ResidueField R) ^ n := by
  let P : Ideal R := Ideal.span {π}
  have hP : P ≠ ⊥ := by
    dsimp [P]
    rw [Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
  letI : P.IsPrime := by
    rw [show P = IsLocalRing.maximalIdeal R by
      exact hπ.maximalIdeal_eq.symm]
    infer_instance
  have h := cardQuot_pow_of_prime (S := R) (P := P) hP (i := n)
  change Nat.card (R ⧸ P ^ n) = Nat.card (R ⧸ P) ^ n at h
  simpa only [P, ← hπ.maximalIdeal_eq] using h

private theorem quotient_uniformizer_pow_finite [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (n : ℕ) :
    Finite (R ⧸ Ideal.span {π} ^ n) := by
  have hfg : (Ideal.span {π} : Ideal R).FG := by
    exact Submodule.fg_span (Set.finite_singleton π)
  haveI : Finite (R ⧸ Ideal.span {π}) := by
    rw [← hπ.maximalIdeal_eq]
    exact inferInstanceAs (Finite (IsLocalRing.ResidueField R))
  exact Ideal.finite_quotient_pow hfg n

private theorem quotient_unit_natCard [IsDomain R]
    [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (n : ℕ) :
    Nat.card ((R ⧸ Ideal.span {π} ^ (n + 1))ˣ) =
      (Nat.card (IsLocalRing.ResidueField R) - 1) *
        Nat.card (IsLocalRing.ResidueField R) ^ n := by
  let P : Ideal R := Ideal.span {π}
  let Q := R ⧸ P ^ (n + 1)
  letI : Finite Q := quotient_uniformizer_pow_finite hπ (n + 1)
  have hPtop : P ^ (n + 1) ≠ ⊤ := by
    have hP : P ≠ ⊤ := by
      dsimp [P]
      rw [← hπ.maximalIdeal_eq]
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    intro h
    rcases (Ideal.pow_eq_top_iff.mp h) with h | h
    · exact hP h
    · omega
  letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hPtop
  letI : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (P ^ (n + 1)))
      Ideal.Quotient.mk_surjective
  have hcardQ : Nat.card Q = Nat.card (IsLocalRing.ResidueField R) ^ (n + 1) := by
    exact quotient_uniformizer_pow_natCard hπ (n + 1)
  have hle : P ^ (n+1) ≤ IsLocalRing.maximalIdeal R := by
    rw [show IsLocalRing.maximalIdeal R = P from hπ.maximalIdeal_eq]
    exact Ideal.pow_le_self (by omega)
  let f : Q →+* IsLocalRing.ResidueField R := Ideal.Quotient.factor hle
  have hf : Function.Surjective f :=
    Ideal.Quotient.factor_surjective _
  have hker : RingHom.ker f = IsLocalRing.maximalIdeal Q := by
    calc
      RingHom.ker f = (IsLocalRing.maximalIdeal R).map
          (Ideal.Quotient.mk (P^(n+1))) := Ideal.Quotient.factor_ker hle
      _ = IsLocalRing.maximalIdeal Q :=
        IsLocalRing.map_maximalIdeal_of_surjective
          (Ideal.Quotient.mk (P^(n+1))) Ideal.Quotient.mk_surjective
  have hcardKer : Nat.card (RingHom.ker f) *
      Nat.card (IsLocalRing.ResidueField R) = Nat.card Q := by
    have hindex : (RingHom.ker f).toAddSubgroup.index =
        Nat.card (IsLocalRing.ResidueField R) := by
      change (f.toAddMonoidHom.ker).index = _
      exact (AddSubgroup.index_ker f.toAddMonoidHom).trans
        (Nat.card_congr (Equiv.ofBijective
          (fun x : f.toAddMonoidHom.range => (x : IsLocalRing.ResidueField R))
          ⟨Subtype.coe_injective, by
            intro x
            rcases hf x with ⟨y, rfl⟩
            exact ⟨⟨f y, ⟨y, rfl⟩⟩, rfl⟩⟩))
    rw [← hindex]
    exact (RingHom.ker f).toAddSubgroup.card_mul_index
  have hcardUnits : Nat.card Qˣ = Nat.card Q - Nat.card (RingHom.ker f) := by
    classical
    have hequiv : Qˣ ≃ {x : Q // x ∉ RingHom.ker f} := by
      refine {
        toFun := fun u => ⟨(u : Q), by
          rw [hker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact not_not.mpr (Units.isUnit u)⟩
        invFun := fun x => (by
          have hx : IsUnit (x : Q) := by
            simpa [hker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
              using x.property
          exact hx.unit)
        left_inv := ?_
        right_inv := ?_ }
      · intro u
        apply Units.ext
        simp
      · intro x
        apply Subtype.ext
        simp
    have hcard : Nat.card Qˣ = Nat.card {x : Q // x ∉ RingHom.ker f} :=
      Nat.card_congr hequiv
    rw [hcard]
    letI : Fintype Q := Fintype.ofFinite Q
    letI : Fintype {x : Q // x ∈ RingHom.ker f} := Fintype.ofFinite _
    letI : Fintype {x : Q // x ∉ RingHom.ker f} := Fintype.ofFinite _
    simpa only [Nat.card_eq_fintype_card] using
      (Fintype.card_subtype_compl (fun x : Q => x ∈ RingHom.ker f))
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hqpos : 0 < q := Nat.card_pos
  have hkerCard : Nat.card (RingHom.ker f) = q ^ n := by
    have hmul : Nat.card (RingHom.ker f) * q = q ^ n * q := by
      calc
        Nat.card (RingHom.ker f) * q = Nat.card Q := hcardKer
        _ = q ^ (n+1) := hcardQ
        _ = q ^ n * q := by ring
    exact Nat.eq_of_mul_eq_mul_right hqpos hmul
  rw [hcardUnits, hcardQ, hkerCard]
  dsimp [q]
  rw [pow_succ]
  simpa only [mul_one, mul_comm] using
    (Nat.mul_sub_right_distrib
      (Nat.card (IsLocalRing.ResidueField R)) 1
      (Nat.card (IsLocalRing.ResidueField R) ^ n)).symm

#print axioms map_defect_eq_zero
#print axioms existsUnique_correction
#print axioms pi_dvd_defect_coeff
#print axioms correctionCoeff_spec
#print axioms approximation_coeff_stable
#print axioms recursiveScalar_constantCoeff
#print axioms recursiveScalar_linear
#print axioms correctedSeries_defect_coeff_self
#print axioms approximation_defect_coeff
#print axioms recursiveScalar_intertwines
#print axioms commuting_series_unique
#print axioms recursiveScalar_comp
#print axioms recursiveScalar_pi
#print axioms recursiveScalar_one
#print axioms recursiveScalar_zero
#print axioms recursiveScalar_unit_inverse
#print axioms recursiveScalar_pi_pow
#print axioms formalGroup_subst_commutes
#print axioms coeff_subst_X_zero
#print axioms coeff_subst_zero_X
#print axioms formalGroup_hasLinearTerm
#print axioms hasLinearTerm_subst
#print axioms recursiveScalar_add
#print axioms quotient_uniformizer_pow_natCard
#print axioms quotient_unit_natCard
#print axioms quotient_uniformizer_pow_finite
#print axioms Finsupp.degree_eq_zero_iff
#print axioms Finsupp.range_single_one
#print axioms MvPowerSeries.nat_le_order
#print axioms GroupData.formalGroup
#print axioms FormalGroup.right_unit
#print axioms FormalGroup.left_unit

end
end NT0351ScalarRecursion

/- Adic completeness proof adapted inline from
   `solutions/Neukirch_ANT_V_5_Ex1.lean` (NT0350). -/
namespace NT0351InlineAdicComplete
open Topology
open scoped NNReal
noncomputable section
variable {K : Type*} [Field K] [Valued K ℝ≥0]

private theorem mem_principal_pow_iff
    (a x : (Valued.v : Valuation K ℝ≥0).valuationSubring) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      Valued.v (x : K) ≤ Valued.v (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (Valued.v : Valuation K ℝ≥0)
      (Valued.v : Valuation K ℝ≥0).valuationSubring := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

private theorem valuationSubring_isAdic
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdic (Ideal.span {a}) := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : val.restrict ((a : K) ^ n) ≠ 0 := by
      have h : val ((a : K) ^ n) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero n ha0
      exact fun hz => h ((Valuation.restrict_eq_zero_iff val).mp hz)
    have hopen := Valued.isOpen_closedBall K hn
    have hpre := hopen.preimage
      (continuous_subtype_val : Continuous (fun x : val.valuationSubring => (x : K)))
    convert hpre using 1
    ext x
    change x ∈ Ideal.span {a} ^ n ↔ val.restrict (x : K) ≤ val.restrict ((a : K) ^ n)
    rw [Valuation.restrict_le_iff, map_pow]
    exact mem_principal_pow_iff a x n
  · intro s hs
    obtain ⟨t, ht, hts⟩ :=
      (mem_nhds_subtype (val.valuationSubring : Set K) (0 : val.valuationSubring) s).mp hs
    obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero K ℝ≥0).mem_iff.mp ht
    have hγpos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (val : K →*₀ ℝ≥0)) γ.1 := by
      apply pos_iff_ne_zero.mpr
      exact (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff a x n).mp hx) hn

private theorem valuationSubring_isAdicComplete [CompleteSpace K]
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdicComplete (Ideal.span {a})
      (Valued.v : Valuation K ℝ≥0).valuationSubring := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact (valuationSubring_isAdic a ha0 ha1).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩
end
end NT0351InlineAdicComplete

namespace NT0351ScalarRecursion
open LeanNTBench.LocalField.LubinTate
open Polynomial
open Topology
open scoped NormedField
open scoped Topology
noncomputable section

private theorem integers_eq (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] : integers K = Valued.integer K := by
  ext x
  exact (Valued.integer.mem_iff (K := K)).symm

private theorem actual_adic_complete
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    (π : integers K) (hπ : Irreducible π) :
    IsAdicComplete (IsLocalRing.maximalIdeal (integers K)) (integers K) := by
  have h := integers_eq K
  cases h
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact NT0351InlineAdicComplete.valuationSubring_isAdicComplete π
    (by
      change ‖(π : K)‖₊ ≠ 0
      rw [← NNReal.coe_ne_zero]
      exact (Valued.integer.norm_irreducible_pos hπ).ne')
    (by
      change ‖(π : K)‖₊ < 1
      exact_mod_cast Valued.integer.norm_irreducible_lt_one hπ)

variable {R : Type*} [CommRing R] [IsLocalRing R] {π : R}

private theorem exists_linear_factor (L : GroupData R π) :
    ∃ t : PowerSeries R,
      L.e = PowerSeries.X * t ∧ PowerSeries.constantCoeff t = π := by
  obtain ⟨t, ht⟩ := PowerSeries.X_dvd_iff.mpr L.constant_zero
  refine ⟨t, ht, ?_⟩
  have h := congrArg (PowerSeries.coeff 1) ht
  simpa [PowerSeries.coeff_one_mul, L.constant_zero, L.linear] using h.symm

private noncomputable def linearFactor (L : GroupData R π) : PowerSeries R :=
  (exists_linear_factor L).choose

private theorem linearFactor_eq (L : GroupData R π) :
    L.e = PowerSeries.X * linearFactor L :=
  (exists_linear_factor L).choose_spec.1

private theorem linearFactor_constant (L : GroupData R π) :
    PowerSeries.constantCoeff (linearFactor L) = π :=
  (exists_linear_factor L).choose_spec.2

private theorem linearFactor_residue [Finite (IsLocalRing.ResidueField R)]
    (L : GroupData R π) :
    PowerSeries.map (IsLocalRing.residue R) (linearFactor L) =
      PowerSeries.X ^ (Nat.card (IsLocalRing.ResidueField R) - 1) := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := Nat.card_pos
  have h := congrArg (PowerSeries.map (IsLocalRing.residue R)) (linearFactor_eq L)
  rw [L.residue] at h
  simp only [map_mul, PowerSeries.map_X] at h
  have hpow : (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField R)) ^ q =
      PowerSeries.X * PowerSeries.X ^ (q - 1) := by
    nth_rw 1 [show q = (q - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hpow] at h
  exact (mul_left_cancel₀ PowerSeries.X_ne_zero h.symm)

private theorem uniformizerPowerSeries_succ_alt (L : GroupData R π) (m : ℕ) :
    uniformizerPowerSeries L (m + 1) =
      PowerSeries.subst (uniformizerPowerSeries L m) L.e := by
  induction m with
  | zero =>
    simp only [uniformizerPowerSeries]
    rw [PowerSeries.subst_X
      (PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero)]
    simpa using (PowerSeries.map_algebraMap_eq_subst_X (S := R) L.e)
  | succ m ih =>
    have he : PowerSeries.HasSubst L.e :=
      PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
    have hm : PowerSeries.HasSubst (uniformizerPowerSeries L m) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (uniformizerPowerSeries_constantCoeff L m)
    calc
      uniformizerPowerSeries L (m + 1 + 1) =
          PowerSeries.subst L.e (uniformizerPowerSeries L (m + 1)) := rfl
      _ = PowerSeries.subst L.e
          (PowerSeries.subst (uniformizerPowerSeries L m) L.e) := by rw [ih]
      _ = PowerSeries.subst
          (PowerSeries.subst L.e (uniformizerPowerSeries L m)) L.e :=
            PowerSeries.subst_comp_subst_apply hm he L.e
      _ = PowerSeries.subst (uniformizerPowerSeries L (m + 1)) L.e := rfl

private theorem uniformizerPowerSeries_residue
    [Finite (IsLocalRing.ResidueField R)] (L : GroupData R π) (m : ℕ) :
    PowerSeries.map (IsLocalRing.residue R) (uniformizerPowerSeries L m) =
      PowerSeries.X ^ (Nat.card (IsLocalRing.ResidueField R) ^ m) := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  induction m with
  | zero => simp [uniformizerPowerSeries]
  | succ m ih =>
    have hm : PowerSeries.HasSubst (uniformizerPowerSeries L m) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (uniformizerPowerSeries_constantCoeff L m)
    rw [uniformizerPowerSeries_succ_alt]
    have hmap := PowerSeries.map_subst (h := IsLocalRing.residue R) hm L.e
    change PowerSeries.map (IsLocalRing.residue R)
        (PowerSeries.subst (uniformizerPowerSeries L m) L.e) =
      PowerSeries.subst
        (PowerSeries.map (IsLocalRing.residue R) (uniformizerPowerSeries L m))
        (PowerSeries.map (IsLocalRing.residue R) L.e) at hmap
    rw [hmap, ih, L.residue]
    have hX : PowerSeries.HasSubst
        (PowerSeries.X ^ (q ^ m) : PowerSeries (IsLocalRing.ResidueField R)) := by
      exact PowerSeries.HasSubst.of_constantCoeff_zero' (by
        have hq : q ≠ 0 := Nat.ne_of_gt Nat.card_pos
        simp [hq])
    rw [PowerSeries.subst_pow hX, PowerSeries.subst_X hX, ← pow_mul]
    simp [q, pow_succ]

private def primitiveFactor (L : GroupData R π) (m : ℕ) : PowerSeries R :=
  PowerSeries.subst (uniformizerPowerSeries L m) (linearFactor L)

private theorem primitiveFactor_constant (L : GroupData R π) (m : ℕ) :
    PowerSeries.constantCoeff (primitiveFactor L m) = π := by
  have hm : PowerSeries.HasSubst (uniformizerPowerSeries L m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (uniformizerPowerSeries_constantCoeff L m)
  unfold primitiveFactor
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (uniformizerPowerSeries L m) (linearFactor L)) = π
  rw [PowerSeries.constantCoeff_subst hm]
  simp only [smul_eq_mul, map_pow]
  change (∑ᶠ d : ℕ, PowerSeries.coeff d (linearFactor L) *
    PowerSeries.constantCoeff (uniformizerPowerSeries L m) ^ d) = π
  rw [uniformizerPowerSeries_constantCoeff, finsum_eq_single _ 0]
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      linearFactor_constant L
  · intro d hd
    simp [hd]

private theorem primitiveFactor_residue [Finite (IsLocalRing.ResidueField R)]
    (L : GroupData R π) (m : ℕ) :
    PowerSeries.map (IsLocalRing.residue R) (primitiveFactor L m) =
      PowerSeries.X ^ ((Nat.card (IsLocalRing.ResidueField R) - 1) *
        Nat.card (IsLocalRing.ResidueField R) ^ m) := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hm : PowerSeries.HasSubst (uniformizerPowerSeries L m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (uniformizerPowerSeries_constantCoeff L m)
  have hmap := PowerSeries.map_subst (h := IsLocalRing.residue R) hm (linearFactor L)
  change PowerSeries.map (IsLocalRing.residue R) (primitiveFactor L m) =
    PowerSeries.subst
      (PowerSeries.map (IsLocalRing.residue R) (uniformizerPowerSeries L m))
      (PowerSeries.map (IsLocalRing.residue R) (linearFactor L)) at hmap
  rw [hmap, uniformizerPowerSeries_residue, linearFactor_residue]
  have hX : PowerSeries.HasSubst
      (PowerSeries.X ^ (q ^ m) : PowerSeries (IsLocalRing.ResidueField R)) := by
    exact PowerSeries.HasSubst.of_constantCoeff_zero' (by
      have hq : q ≠ 0 := Nat.ne_of_gt Nat.card_pos
      simp [hq])
  rw [PowerSeries.subst_pow hX, PowerSeries.subst_X hX, ← pow_mul]
  simp [q, mul_comm]

private theorem uniformizerPowerSeries_mul_primitiveFactor
    (L : GroupData R π) (m : ℕ) :
    uniformizerPowerSeries L (m + 1) =
      uniformizerPowerSeries L m * primitiveFactor L m := by
  have hm : PowerSeries.HasSubst (uniformizerPowerSeries L m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (uniformizerPowerSeries_constantCoeff L m)
  rw [uniformizerPowerSeries_succ_alt, linearFactor_eq L,
    PowerSeries.subst_mul hm, PowerSeries.subst_X hm]
  rfl

/- The coefficient argument below adapts the level-one Weierstrass/Eisenstein
   proof in `solutions/Neukirch_ANT_V_5_Ex1.lean` to each primitive quotient. -/
private theorem primitive_prepared_constant_irreducible
    [IsDomain R] (hπ : Irreducible π) (L : GroupData R π) (m : ℕ)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : (primitiveFactor L m).IsWeierstrassFactorization P u) :
    Irreducible (P.coeff 0) := by
  have hu : IsUnit (PowerSeries.constantCoeff u) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hprep.isUnit
  have hconstant : π = P.coeff 0 * PowerSeries.constantCoeff u := by
    have h := congrArg PowerSeries.constantCoeff hprep.eq_mul
    simpa [primitiveFactor_constant, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe] using h
  obtain ⟨v, hv⟩ := hu
  rw [← hv] at hconstant
  exact (irreducible_mul_units v).mp (hconstant ▸ hπ)

private theorem primitive_prepared_eisenstein
    [IsDomain R] [IsDiscreteValuationRing R]
    (hπ : Irreducible π) (L : GroupData R π) (m : ℕ)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : (primitiveFactor L m).IsWeierstrassFactorization P u) :
    P.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
  have hqirr : Irreducible (P.coeff 0) :=
    primitive_prepared_constant_irreducible hπ L m hprep
  refine hprep.isDistinguishedAt.monic.isEisensteinAt_of_mem_of_notMem
    (Ideal.IsMaximal.ne_top inferInstance) ?_ ?_
  · intro n hn
    exact hprep.isDistinguishedAt.mem hn
  · rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hqirr,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have hle : (2 : ℕ) ≤ 1 :=
      (pow_dvd_pow_iff hqirr.ne_zero hqirr.not_isUnit).mp (by simpa using h)
    omega

private theorem primitive_prepared_degree [Finite (IsLocalRing.ResidueField R)]
    (L : GroupData R π) (m : ℕ)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : (primitiveFactor L m).IsWeierstrassFactorization P u) :
    P.natDegree = (Nat.card (IsLocalRing.ResidueField R) - 1) *
      Nat.card (IsLocalRing.ResidueField R) ^ m := by
  rw [hprep.natDegree_eq_toNat_order_map, primitiveFactor_residue,
    PowerSeries.order_X_pow]
  simp [ENat.toNat_sub]
  left
  exact_mod_cast rfl

private theorem primitive_prepared_irreducible
    [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    (hπ : Irreducible π) (L : GroupData R π) (m : ℕ)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : (primitiveFactor L m).IsWeierstrassFactorization P u) :
    Irreducible P := by
  have he := primitive_prepared_eisenstein hπ L m hprep
  have hpositive : 0 < P.natDegree := by
    rw [primitive_prepared_degree L m hprep]
    have hcard : 1 < Nat.card (IsLocalRing.ResidueField R) := Finite.one_lt_card
    have hpow : 0 < Nat.card (IsLocalRing.ResidueField R) ^ m :=
      pow_pos (by omega) _
    exact Nat.mul_pos (by omega) hpow
  exact he.irreducible (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime)
    hprep.isDistinguishedAt.monic.isPrimitive hpositive

private theorem primitive_prepared_exists
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) :
    ∃ P : Polynomial (integers K), ∃ u : PowerSeries (integers K),
      (primitiveFactor L m).IsWeierstrassFactorization P u ∧
      P.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)) ∧
      Irreducible P ∧
      P.natDegree = (Nat.card (IsLocalRing.ResidueField (integers K)) - 1) *
        Nat.card (IsLocalRing.ResidueField (integers K)) ^ m := by
  letI := actual_adic_complete π hπ
  have hr : PowerSeries.map (IsLocalRing.residue (integers K))
      (primitiveFactor L m) ≠ 0 := by
    rw [primitiveFactor_residue]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨P, u, hprep⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := primitiveFactor L m) hr
  exact ⟨P, u, hprep, primitive_prepared_eisenstein hπ L m hprep,
    primitive_prepared_irreducible hπ L m hprep,
    primitive_prepared_degree L m hprep⟩

/- Analytic evaluation helpers adapted inline from the NT0350 solution. -/
private theorem evaluate_coe
    {K C : Type*} [NormedField K] [IsUltrametricDist K] [NormedField C]
    (ι : K →+* C) (P : Polynomial (integers K)) (x : C) :
    evaluate ι (P : PowerSeries (integers K)) x = P.eval₂ (coefficientMap ι) x := by
  classical
  unfold evaluate
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  simp only [Polynomial.coeff_coe]
  exact tsum_eq_sum (s := P.support) (by
    intro n hn
    have hzero : P.coeff n = 0 := by simpa [Polynomial.mem_support_iff] using hn
    simp [hzero])

private theorem evaluate_mul
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g h : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (g * h) x = evaluate ι g x * evaluate ι h x := by
  let f := fun a : PowerSeries (integers K) =>
    fun n : ℕ => coefficientMap ι (PowerSeries.coeff n a) * x ^ n
  have hnorm (a : PowerSeries (integers K)) : Summable (fun n => ‖f a n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (norm_nonneg x) hx)
    intro n
    have hc : ‖coefficientMap ι (PowerSeries.coeff n a)‖ ≤ 1 := by
      rw [coefficientMap, RingHom.comp_apply, hι]
      exact (PowerSeries.coeff n a).property
    simpa [f, norm_mul, norm_pow] using
      mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) n)
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hnorm g) (hnorm h)
  unfold evaluate
  change (∑' n, f (g * h) n) = (∑' n, f g n) * ∑' n, f h n
  rw [hm]
  congr 1
  funext n
  simp only [f, PowerSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

private theorem evaluate_unit_ne_zero
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {u : PowerSeries (integers K)} (hu : IsUnit u)
    {x : C} (hx : ‖x‖ < 1) : evaluate ι u x ≠ 0 := by
  have hu0 : IsUnit (PowerSeries.constantCoeff u) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hu
  have hnorm0 : ‖coefficientMap ι (PowerSeries.coeff 0 u)‖ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, coefficientMap,
      RingHom.comp_apply, hι]
    exact LeanNTBench.LocalField.normedIntegers_isUnit_iff _ |>.mp hu0
  let f := fun n : ℕ => coefficientMap ι (PowerSeries.coeff n u) * x ^ n
  have hs : Summable f := evaluation_summable ι hι u hx
  have htail : ‖∑' n, f (n + 1)‖ ≤ ‖x‖ := by
    apply le_of_tendsto' ((summable_nat_add_iff 1).mpr hs).hasSum.norm
    intro s
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
    intro n _
    have hc : ‖coefficientMap ι (PowerSeries.coeff (n + 1) u)‖ ≤ 1 := by
      rw [coefficientMap, RingHom.comp_apply, hι]
      exact (PowerSeries.coeff (n + 1) u).property
    change ‖coefficientMap ι (PowerSeries.coeff (n + 1) u) * x ^ (n + 1)‖ ≤ ‖x‖
    rw [norm_mul, norm_pow]
    calc
      _ ≤ 1 * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)
      _ ≤ ‖x‖ := by
        simp only [one_mul, pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg x)
          (pow_le_one₀ (norm_nonneg x) hx.le)
  intro hzero
  have hsplit := hs.tsum_eq_zero_add
  change evaluate ι u x = f 0 + ∑' n, f (n + 1) at hsplit
  rw [hzero] at hsplit
  have heq : f 0 = -(∑' n, f (n + 1)) := eq_neg_of_add_eq_zero_left hsplit.symm
  have hnorm : ‖f 0‖ = 1 := by simpa [f] using hnorm0
  rw [heq, norm_neg] at hnorm
  linarith

private theorem evaluate_prepared_root
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (f : PowerSeries (integers K)) {P : Polynomial (integers K)}
    {u : PowerSeries (integers K)}
    (hprep : f.IsWeierstrassFactorization P u)
    {x : C} (hx : ‖x‖ < 1) (hroot : evaluate ι f x = 0) :
    (P.map (coefficientMap ι)).eval x = 0 := by
  have h := congrArg (fun a : PowerSeries (integers K) => evaluate ι a x)
    hprep.eq_mul
  change evaluate ι f x = evaluate ι ((P : PowerSeries (integers K)) * u) x at h
  rw [evaluate_mul ι hι _ _ hx, evaluate_coe] at h
  rw [hroot] at h
  rw [Polynomial.eval_map]
  exact (mul_eq_zero.mp h.symm).resolve_right
    (evaluate_unit_ne_zero ι hι hprep.isUnit hx)

private theorem primitive_division_point_polynomial
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (m + 1) ∧
      lam ∉ higherDivisionPoints L m) :
    ∃ P : Polynomial (integers K),
      P.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)) ∧
      Irreducible P ∧
      P.natDegree = (Nat.card (IsLocalRing.ResidueField (integers K)) - 1) *
        Nat.card (IsLocalRing.ResidueField (integers K)) ^ m ∧
      (P.map (coefficientMap (algebraMap K C))).eval lam = 0 := by
  obtain ⟨P, u, hprep, heis, hirr, hdeg⟩ := primitive_prepared_exists π hπ L m
  have hnorm : ‖lam‖ < 1 := hlam.1.1
  have hnonzero : evaluate (algebraMap K C) (uniformizerPowerSeries L m) lam ≠ 0 := by
    intro hz
    exact hlam.2 ⟨hnorm, hz⟩
  have hprod := congrArg (fun f : PowerSeries (integers K) =>
    evaluate (algebraMap K C) f lam)
      (uniformizerPowerSeries_mul_primitiveFactor L m)
  change evaluate (algebraMap K C) (uniformizerPowerSeries L (m + 1)) lam =
    evaluate (algebraMap K C)
      (uniformizerPowerSeries L m * primitiveFactor L m) lam at hprod
  rw [evaluate_mul (algebraMap K C) hι _ _ hnorm] at hprod
  have hroot : evaluate (algebraMap K C) (primitiveFactor L m) lam = 0 := by
    have hz : evaluate (algebraMap K C) (uniformizerPowerSeries L m) lam *
        evaluate (algebraMap K C) (primitiveFactor L m) lam = 0 :=
      hprod.symm.trans hlam.1.2
    exact (mul_eq_zero.mp hz).resolve_left hnonzero
  exact ⟨P, heis, hirr, hdeg,
    evaluate_prepared_root (algebraMap K C) hι (primitiveFactor L m) hprep
      hnorm hroot⟩

#print axioms primitive_division_point_polynomial

/- The topology and substitution bridge are adapted from the complete
   NT0350 proof, with its original attribution preserved above. -/
section AnalyticSubst
variable {C : Type*} [NormedField C] [IsUltrametricDist C]

private noncomputable def normBallIdeal (r : ℝ) : Ideal (integers C) :=
  if hr : 0 < r then
    { carrier := {x | ‖x‖ < r}
      zero_mem' := by simpa using hr
      add_mem' := by
        intro x y hx hy
        change ‖(x : C) + (y : C)‖ < r
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change ‖a * x‖ < r
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) a.property) hx }
  else ⊥

private theorem normBallIdeal_basis :
    (𝓝 (0 : integers C)).HasBasis (0 < ·)
      (fun r : ℝ => ((normBallIdeal (C := C) r : Ideal (integers C)) : Set (integers C))) := by
  refine (Metric.nhds_basis_ball (x := (0 : integers C))).congr
    (fun _ => Iff.rfl) ?_
  intro r hr
  ext x
  simp only [normBallIdeal, dif_pos hr, SetLike.mem_coe,
    Metric.mem_ball]
  change dist (x : C) (0 : C) < r ↔ ‖(x : C)‖ < r
  simp [dist_eq_norm]

private noncomputable instance : IsLinearTopology (integers C) (integers C) :=
  IsLinearTopology.mk_of_hasBasis (integers C)
    (S := Ideal (integers C)) normBallIdeal_basis

private instance : IsUniformAddGroup (integers C) :=
  IsUniformAddGroup.comap (integers C).subtype.toAddMonoidHom

private instance [CompleteSpace C] : CompleteSpace (integers C) := by
  have hc : IsClosed ((integers C : Subring C) : Set C) := by
    change IsClosed {x : C | ‖x‖ ≤ 1}
    exact isClosed_le continuous_norm continuous_const
  exact hc.completeSpace_coe

private theorem coefficient_ring_map_continuous
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    Continuous (LeanNTBench.LocalField.normedIntegersMap ι hι) := by
  have hi : Isometry (LeanNTBench.LocalField.normedIntegersMap ι hι) := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (ι a.1) (ι b.1) = dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hι]
  exact hi.continuous

private theorem hasEval_integer_of_norm_lt_one
    [NontriviallyNormedField C]
    (x : integers C) (hx : ‖(x : C)‖ < 1) : PowerSeries.HasEval x := by
  change Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0)
  rw [tendsto_subtype_rng]
  convert tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx using 1

private theorem evaluate_eq_integer_eval₂
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K)) (x : integers C)
    (hx : ‖(x : C)‖ < 1) :
    evaluate ι g x =
      ((PowerSeries.eval₂
        (LeanNTBench.LocalField.normedIntegersMap ι hι) x g : integers C) : C) := by
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := coefficient_ring_map_continuous ι hι
  have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one x hx) g
  have he' := he.map (integers C).subtype
    (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
  have ht : HasSum
      (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * (x : C) ^ n)
      (((PowerSeries.eval₂ φ x g : integers C) : C)) := by
    convert he' using 1
  unfold evaluate
  exact (evaluation_summable ι hι g hx).hasSum.unique ht

private theorem evaluate_zero_constant_norm_le
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K))
    (hg : PowerSeries.constantCoeff g = 0)
    {x : C} (hx : ‖x‖ < 1) : ‖evaluate ι g x‖ ≤ ‖x‖ := by
  let f := fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * x ^ n
  have hs : Summable f := evaluation_summable ι hι g hx
  have hbound (n : ℕ) : ‖f n‖ ≤ ‖x‖ := by
    cases n with
    | zero => simp [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
    | succ n =>
      have hc : ‖coefficientMap ι (PowerSeries.coeff (n + 1) g)‖ ≤ 1 := by
        rw [coefficientMap, RingHom.comp_apply, hι]
        exact (PowerSeries.coeff (n + 1) g).property
      change ‖coefficientMap ι (PowerSeries.coeff (n + 1) g) * x ^ (n + 1)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)
        _ ≤ ‖x‖ := by
          simp only [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg x)
            (pow_le_one₀ (norm_nonneg x) hx.le)
  exact le_of_tendsto' hs.hasSum.norm (fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
      (fun n _ => hbound n))

private theorem eval_subst
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (f g : PowerSeries (integers K)) (hg : PowerSeries.constantCoeff g = 0)
    (x : integers C) (hx : ‖(x : C)‖ < 1) :
    evaluate ι (PowerSeries.subst g f) x = evaluate ι f (evaluate ι g x) := by
  letI : UniformSpace (integers K) := ⊥
  letI : TopologicalSpace (integers K) := ⊥
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := continuous_of_discreteTopology
  have hφ : Continuous φ := continuous_of_discreteTopology
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hlink (p : PowerSeries (integers K)) (z : integers C)
      (hz : ‖(z : C)‖ < 1) :
      ((PowerSeries.eval₂ φ z p : integers C) : C) = evaluate ι p z := by
    have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one z hz) p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n p) * (z : C) ^ n)
        ((PowerSeries.eval₂ φ z p : integers C) : C) := by
      convert he' using 1
    exact (evaluation_summable ι hι p hz).hasSum.unique ht |>.symm
  have hxnil : PowerSeries.HasEval x := hasEval_integer_of_norm_lt_one x hx
  have hs := MvPowerSeries.eval₂_subst
    (R := integers K) (S := integers K) (T := integers C)
    (a := fun _ : Unit => (g : MvPowerSeries Unit (integers K)))
    hsub.const (PowerSeries.hasEval hxnil) f
  change PowerSeries.eval₂ φ x (PowerSeries.subst g f) =
    PowerSeries.eval₂ φ (PowerSeries.eval₂ φ x g) f at hs
  have hy : ‖((PowerSeries.eval₂ φ x g : integers C) : C)‖ < 1 := by
    rw [hlink g x hx]
    exact (evaluate_zero_constant_norm_le ι hι g hg hx).trans_lt hx
  rw [← hlink (PowerSeries.subst g f) x hx,
    ← hlink g x hx,
    ← hlink f (PowerSeries.eval₂ φ x g) hy]
  exact congrArg (fun a : integers C => (a : C)) hs

/- The two-variable evaluation bridge follows the NT0350 proof of
   `evaluate₂_eq_integer_eval₂`. -/
private theorem evaluate₂_eq_integer_eval₂
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    (x y : integers C) (hx : ‖(x : C)‖ < 1) (hy : ‖(y : C)‖ < 1) :
    evaluate₂ ι F x y =
      ((MvPowerSeries.eval₂
        (LeanNTBench.LocalField.normedIntegersMap ι hι) ![x, y] F : integers C) : C) := by
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := coefficient_ring_map_continuous ι hι
  have ha : MvPowerSeries.HasEval ![x, y] := by
    constructor
    · intro i
      fin_cases i
      · exact hasEval_integer_of_norm_lt_one x hx
      · exact hasEval_integer_of_norm_lt_one y hy
    · simp [Filter.cofinite_eq_bot]
  have he := MvPowerSeries.hasSum_eval₂ hφ ha F
  have he' := he.map (integers C).subtype
    (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
  have ht : HasSum
      (fun ij : ℕ × ℕ => coefficientMap ι
        (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F) *
          (x : C) ^ ij.1 * (y : C) ^ ij.2)
      (((MvPowerSeries.eval₂ φ ![x, y] F : integers C) : C)) := by
    have hs : HasSum
        ((fun d : Fin 2 →₀ ℕ => ((φ (MvPowerSeries.coeff d F) *
          d.prod (fun s e => ![x, y] s ^ e) : integers C) : C)) ∘
          (finTwoArrowEquiv' ℕ).symm)
        (((MvPowerSeries.eval₂ φ ![x, y] F : integers C) : C)) :=
      (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr he'
    convert hs using 1
    ext ij
    simp only [Function.comp_apply]
    rcases ij with ⟨i, j⟩
    have hindex : (finTwoArrowEquiv' ℕ).symm (i, j) =
        Finsupp.single 0 i + Finsupp.single 1 j := by
      ext k
      fin_cases k <;> simp [finTwoArrowEquiv'_symm_apply]
    rw [hindex]
    simp [Finsupp.prod_fintype, Fin.prod_univ_two,
      coefficientMap, φ, LeanNTBench.LocalField.normedIntegersMap, mul_assoc]
  unfold evaluate₂
  exact (evaluation₂_summable ι hι F hx hy).hasSum.unique ht

private theorem evaluate_bivariate_subst
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    (A B : PowerSeries (integers K))
    (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0)
    (x : integers C) (hx : ‖(x : C)‖ < 1) :
    evaluate ι (MvPowerSeries.subst ![A, B] F) x =
      evaluate₂ ι F (evaluate ι A x) (evaluate ι B x) := by
  letI : UniformSpace (integers K) := ⊥
  letI : TopologicalSpace (integers K) := ⊥
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := continuous_of_discreteTopology
  have hlink1 (p : PowerSeries (integers K)) (w : integers C)
      (hw : ‖(w : C)‖ < 1) :
      ((PowerSeries.eval₂ φ w p : integers C) : C) = evaluate ι p w := by
    have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one w hw) p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n p) * (w : C) ^ n)
        ((PowerSeries.eval₂ φ w p : integers C) : C) := by
      convert he' using 1
    exact (evaluation_summable ι hι p hw).hasSum.unique ht |>.symm
  have hlink2 (p : MvPowerSeries (Fin 2) (integers K))
      (w v : integers C) (hw : ‖(w : C)‖ < 1) (hv : ‖(v : C)‖ < 1) :
      ((MvPowerSeries.eval₂ φ ![w, v] p : integers C) : C) = evaluate₂ ι p w v := by
    have ha : MvPowerSeries.HasEval ![w, v] := by
      constructor
      · intro i
        fin_cases i
        · exact hasEval_integer_of_norm_lt_one w hw
        · exact hasEval_integer_of_norm_lt_one v hv
      · simp [Filter.cofinite_eq_bot]
    have he := MvPowerSeries.hasSum_eval₂ hφ ha p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun ij : ℕ × ℕ => coefficientMap ι
          (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) p) *
            (w : C) ^ ij.1 * (v : C) ^ ij.2)
        ((MvPowerSeries.eval₂ φ ![w, v] p : integers C) : C) := by
      have hs : HasSum
          ((fun d : Fin 2 →₀ ℕ => ((φ (MvPowerSeries.coeff d p) *
            d.prod (fun s e => ![w, v] s ^ e) : integers C) : C)) ∘
            (finTwoArrowEquiv' ℕ).symm)
          (((MvPowerSeries.eval₂ φ ![w, v] p : integers C) : C)) :=
        (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr he'
      convert hs using 1
      ext ij
      simp only [Function.comp_apply]
      rcases ij with ⟨i, j⟩
      have hindex : (finTwoArrowEquiv' ℕ).symm (i, j) =
          Finsupp.single 0 i + Finsupp.single 1 j := by
        ext k
        fin_cases k <;> simp [finTwoArrowEquiv'_symm_apply]
      rw [hindex]
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, coefficientMap,
        φ, LeanNTBench.LocalField.normedIntegersMap, mul_assoc]
    exact (evaluation₂_summable ι hι p hw hv).hasSum.unique ht |>.symm
  have hsub : MvPowerSeries.HasSubst (![A, B] : Fin 2 → PowerSeries (integers K)) := by
    constructor
    · intro i
      fin_cases i
      · exact ⟨1, by simpa using hA⟩
      · exact ⟨1, by simpa using hB⟩
    · intro _
      exact Set.toFinite _
  have hargs :
      (fun i : Fin 2 => PowerSeries.eval₂ φ x (![A, B] i)) =
        ![PowerSeries.eval₂ φ x A, PowerSeries.eval₂ φ x B] := by
    funext i
    fin_cases i <;> rfl
  have heval := MvPowerSeries.eval₂_subst hsub
    (PowerSeries.hasEval (hasEval_integer_of_norm_lt_one x hx)) F
  change PowerSeries.eval₂ φ x (MvPowerSeries.subst ![A, B] F) =
    MvPowerSeries.eval₂ φ
      (fun i : Fin 2 => PowerSeries.eval₂ φ x (![A, B] i)) F at heval
  rw [hargs] at heval
  let y : integers C := PowerSeries.eval₂ φ x A
  let z : integers C := PowerSeries.eval₂ φ x B
  have hy : ‖(y : C)‖ < 1 := by
    change ‖((PowerSeries.eval₂ φ x A : integers C) : C)‖ < 1
    rw [hlink1 A x hx]
    exact (evaluate_zero_constant_norm_le ι hι A hA hx).trans_lt hx
  have hz : ‖(z : C)‖ < 1 := by
    change ‖((PowerSeries.eval₂ φ x B : integers C) : C)‖ < 1
    rw [hlink1 B x hx]
    exact (evaluate_zero_constant_norm_le ι hι B hB hx).trans_lt hx
  have hcast := congrArg (fun t : integers C => (t : C)) heval
  change ((PowerSeries.eval₂ φ x (MvPowerSeries.subst ![A, B] F) : integers C) : C) =
    ((MvPowerSeries.eval₂ φ ![y, z] F : integers C) : C) at hcast
  calc
    evaluate ι (MvPowerSeries.subst ![A, B] F) x =
        ((PowerSeries.eval₂ φ x (MvPowerSeries.subst ![A, B] F) : integers C) : C) :=
      (hlink1 _ x hx).symm
    _ = ((MvPowerSeries.eval₂ φ ![y, z] F : integers C) : C) := hcast
    _ = evaluate₂ ι F y z := hlink2 F y z hy hz
    _ = evaluate₂ ι F (evaluate ι A x) (evaluate ι B x) := by
      rw [← hlink1 A x hx, ← hlink1 B x hx]

private theorem evaluate_bivariate_subst_field
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    (A B : PowerSeries (integers K))
    (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0)
    {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (MvPowerSeries.subst ![A, B] F) x =
      evaluate₂ ι F (evaluate ι A x) (evaluate ι B x) := by
  let xi : integers C := ⟨x, hx.le⟩
  exact evaluate_bivariate_subst ι hι F A B hA hB xi hx

end AnalyticSubst

private theorem uniformizerPowerSeries_add
    (L : GroupData R π) (a b : ℕ) :
    uniformizerPowerSeries L (a + b) =
      PowerSeries.subst (uniformizerPowerSeries L b) (uniformizerPowerSeries L a) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, uniformizerPowerSeries]
    simpa using (PowerSeries.map_algebraMap_eq_subst_X
      (S := R) (uniformizerPowerSeries L a))
  | succ b ih =>
    have hb : PowerSeries.HasSubst (uniformizerPowerSeries L b) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (uniformizerPowerSeries_constantCoeff L b)
    have he : PowerSeries.HasSubst L.e :=
      PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero
    calc
      uniformizerPowerSeries L (a + (b + 1)) =
          PowerSeries.subst L.e (uniformizerPowerSeries L (a + b)) := by
            rw [Nat.add_succ]
            rfl
      _ = PowerSeries.subst L.e
          (PowerSeries.subst (uniformizerPowerSeries L b)
            (uniformizerPowerSeries L a)) := by rw [ih]
      _ = PowerSeries.subst
          (PowerSeries.subst L.e (uniformizerPowerSeries L b))
          (uniformizerPowerSeries L a) :=
            PowerSeries.subst_comp_subst_apply hb he _
      _ = PowerSeries.subst (uniformizerPowerSeries L (b + 1))
          (uniformizerPowerSeries L a) := rfl

private theorem evaluate_uniformizerPowerSeries_add
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (a b : ℕ) (x : C) (hx : ‖x‖ < 1) :
    evaluate ι (uniformizerPowerSeries L (a + b)) x =
      evaluate ι (uniformizerPowerSeries L a)
        (evaluate ι (uniformizerPowerSeries L b) x) := by
  let xi : integers C := ⟨x, hx.le⟩
  rw [uniformizerPowerSeries_add]
  exact eval_subst ι hι _ _
    (uniformizerPowerSeries_constantCoeff L b) xi hx

private theorem towerPoint_primitive
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i : ℕ) (hi : i ≤ n) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    towerPoint L n i lam ∈ higherDivisionPoints L (i + 1) ∧
      towerPoint L n i lam ∉ higherDivisionPoints L i := by
  have hl : ‖lam‖ < 1 := hlam.1.1
  have hp : ‖towerPoint L n i lam‖ < 1 :=
    towerPoint_norm_lt_one hι L n i hl
  have hplus : i + 1 + (n - i) = n + 1 := by omega
  have hbase : i + (n - i) = n := by omega
  constructor
  · refine ⟨hp, ?_⟩
    have h := evaluate_uniformizerPowerSeries_add (algebraMap K C) hι L
      (i + 1) (n - i) lam hl
    rw [hplus] at h
    exact h.symm.trans hlam.1.2
  · intro hz
    have h := evaluate_uniformizerPowerSeries_add (algebraMap K C) hι L
      i (n - i) lam hl
    rw [hbase] at h
    exact hlam.2 ⟨hl, h.trans hz.2⟩

private theorem uniformizerPowerSeries_eval_primitive
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (m j : ℕ) (hj : j < m) {lam : C}
    (hlam : lam ∈ higherDivisionPoints L m ∧
      lam ∉ higherDivisionPoints L (m - 1)) :
    evaluate (algebraMap K C) (uniformizerPowerSeries L j) lam ∈
        higherDivisionPoints L (m - j) ∧
      evaluate (algebraMap K C) (uniformizerPowerSeries L j) lam ∉
        higherDivisionPoints L (m - j - 1) := by
  have hm : m - 1 + 1 = m := by omega
  have hi : m - j - 1 ≤ m - 1 := by omega
  have hindex : (m - 1) - (m - j - 1) = j := by omega
  have hlevel : (m - j - 1) + 1 = m - j := by omega
  have h := towerPoint_primitive hι L (m - 1) (m - j - 1) hi lam
    (by simpa only [hm] using hlam)
  simpa only [towerPoint, hindex, hlevel] using h

private theorem primitive_division_point_ne_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (m : ℕ) {x : C}
    (hx : x ∈ higherDivisionPoints L (m + 1) ∧
      x ∉ higherDivisionPoints L m) : x ≠ 0 := by
  intro hzero
  subst x
  apply hx.2
  refine ⟨by simp, ?_⟩
  rw [evaluate, tsum_eq_single 0]
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      uniformizerPowerSeries_constantCoeff L m]
  · intro n hn
    simp [hn]

private theorem towerPoint_eisenstein_polynomial
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (n i : ℕ) (hi : i ≤ n) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    ∃ P : Polynomial (integers K),
      P.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)) ∧
      Irreducible P ∧
      P.natDegree = (Nat.card (IsLocalRing.ResidueField (integers K)) - 1) *
        Nat.card (IsLocalRing.ResidueField (integers K)) ^ i ∧
      (P.map (coefficientMap (algebraMap K C))).eval
        (towerPoint L n i lam) = 0 := by
  exact primitive_division_point_polynomial hι π hπ L i
    (towerPoint L n i lam) (towerPoint_primitive hι L n i hi lam hlam)

private theorem primitive_division_point_minpoly
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (m + 1) ∧
      lam ∉ higherDivisionPoints L m) :
    ∃ P : Polynomial (integers K),
      P.Monic ∧ P.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)) ∧
      P.natDegree = (Nat.card (IsLocalRing.ResidueField (integers K)) - 1) *
        Nat.card (IsLocalRing.ResidueField (integers K)) ^ m ∧
      P.map (algebraMap (integers K) K) = minpoly K lam := by
  letI : IsIntegrallyClosed (integers K) := by
    rw [integers_eq K]
    infer_instance
  letI : IsFractionRing (integers K) K := by
    rw [integers_eq K]
    infer_instance
  obtain ⟨P, u, hprep, heis, hirr, hdeg⟩ := primitive_prepared_exists π hπ L m
  have hnorm : ‖lam‖ < 1 := hlam.1.1
  have hnonzero : evaluate (algebraMap K C) (uniformizerPowerSeries L m) lam ≠ 0 := by
    intro hz
    exact hlam.2 ⟨hnorm, hz⟩
  have hprod := congrArg (fun f : PowerSeries (integers K) =>
    evaluate (algebraMap K C) f lam)
      (uniformizerPowerSeries_mul_primitiveFactor L m)
  change evaluate (algebraMap K C) (uniformizerPowerSeries L (m + 1)) lam =
    evaluate (algebraMap K C)
      (uniformizerPowerSeries L m * primitiveFactor L m) lam at hprod
  rw [evaluate_mul (algebraMap K C) hι _ _ hnorm] at hprod
  have hroot : evaluate (algebraMap K C) (primitiveFactor L m) lam = 0 := by
    have hz : evaluate (algebraMap K C) (uniformizerPowerSeries L m) lam *
        evaluate (algebraMap K C) (primitiveFactor L m) lam = 0 :=
      hprod.symm.trans hlam.1.2
    exact (mul_eq_zero.mp hz).resolve_left hnonzero
  have hrootP := evaluate_prepared_root (algebraMap K C) hι
    (primitiveFactor L m) hprep hnorm hroot
  have hmonic : P.Monic := hprep.isDistinguishedAt.monic
  have hmapirr : Irreducible (P.map (algebraMap (integers K) K)) :=
    (hmonic.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hmaproot : Polynomial.aeval lam (P.map (algebraMap (integers K) K)) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map,
      coefficientMap] using hrootP
  have hmin := minpoly.eq_of_irreducible_of_monic hmapirr hmaproot
    (hmonic.map _)
  exact ⟨P, hmonic, heis, hdeg, hmin⟩

private theorem towerPoint_minpoly_degree
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (n i : ℕ) (hi : i ≤ n) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    (minpoly K (towerPoint L n i lam)).natDegree =
      (Nat.card (IsLocalRing.ResidueField (integers K)) - 1) *
        Nat.card (IsLocalRing.ResidueField (integers K)) ^ i := by
  obtain ⟨P, hmonic, _, hdeg, hmin⟩ :=
    primitive_division_point_minpoly hι π hπ L i
      (towerPoint L n i lam) (towerPoint_primitive hι L n i hi lam hlam)
  rw [← hmin, hmonic.natDegree_map, hdeg]

private theorem uniformizer_prepared_exists
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) :
    ∃ P : Polynomial (integers K), ∃ u : PowerSeries (integers K),
      (uniformizerPowerSeries L m).IsWeierstrassFactorization P u ∧
      P.natDegree = Nat.card (IsLocalRing.ResidueField (integers K)) ^ m := by
  letI := actual_adic_complete π hπ
  have hr : PowerSeries.map (IsLocalRing.residue (integers K))
      (uniformizerPowerSeries L m) ≠ 0 := by
    rw [uniformizerPowerSeries_residue]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨P, u, hprep⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := uniformizerPowerSeries L m) hr
  refine ⟨P, u, hprep, ?_⟩
  rw [hprep.natDegree_eq_toNat_order_map,
    uniformizerPowerSeries_residue, PowerSeries.order_X_pow]
  exact_mod_cast rfl

private theorem higherDivisionPoints_finite
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) :
    (higherDivisionPoints L m : Set C).Finite := by
  classical
  obtain ⟨P, u, hprep, _⟩ := uniformizer_prepared_exists π hπ L m
  let Q := P.map (coefficientMap (algebraMap K C))
  have hQ : Q ≠ 0 := (hprep.isDistinguishedAt.monic.map _).ne_zero
  have hroots : ({x : C | Q.eval x = 0} : Set C).Finite := by
    convert Q.roots.toFinset.finite_toSet using 1
    ext x
    simp [Polynomial.mem_roots hQ]
  apply hroots.subset
  intro x hx
  exact evaluate_prepared_root (algebraMap K C) hι _ hprep hx.1 hx.2

private theorem higherDivisionPoints_ncard_le
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) :
    Set.ncard (higherDivisionPoints (K := K) (C := C) L m) ≤
      Nat.card (IsLocalRing.ResidueField (integers K)) ^ m := by
  classical
  obtain ⟨P, u, hprep, hdeg⟩ := uniformizer_prepared_exists π hπ L m
  let Q := P.map (coefficientMap (algebraMap K C))
  have hQ : Q ≠ 0 := (hprep.isDistinguishedAt.monic.map _).ne_zero
  have hsubset : higherDivisionPoints L m ⊆ {x : C | Q.eval x = 0} := by
    intro x hx
    exact evaluate_prepared_root (algebraMap K C) hι _ hprep hx.1 hx.2
  have hrootfin : ({x : C | Q.eval x = 0} : Set C).Finite := by
    convert Q.roots.toFinset.finite_toSet using 1
    ext x
    simp [Polynomial.mem_roots hQ]
  calc
    Set.ncard (higherDivisionPoints L m) ≤
        Set.ncard ({x : C | Q.eval x = 0} : Set C) :=
      Set.ncard_le_ncard hsubset hrootfin
    _ = Q.roots.toFinset.card := by
      rw [Set.ncard_eq_toFinset_card _ hrootfin]
      congr 1
      ext x
      simp [Polynomial.mem_roots hQ]
    _ ≤ Q.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q)
    _ = Nat.card (IsLocalRing.ResidueField (integers K)) ^ m := by
      rw [show Q.natDegree = P.natDegree from
        (hprep.isDistinguishedAt.monic).natDegree_map _, hdeg]

private theorem higherDivisionPoints_eq_image_of_injective_orbit
    {K C A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    [Finite A]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ)
    (f : A → C) (hf : ∀ a, f a ∈ higherDivisionPoints L m)
    (hinj : Function.Injective f)
    (hcard : Nat.card A = Nat.card (IsLocalRing.ResidueField (integers K)) ^ m) :
    Set.range f = higherDivisionPoints L m := by
  have hsubset : Set.range f ⊆ higherDivisionPoints L m := by
    rintro x ⟨a, rfl⟩
    exact hf a
  have hupper := higherDivisionPoints_ncard_le hι π hπ L m
  have hrange : Set.ncard (Set.range f) = Nat.card A := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj,
      Set.ncard_univ]
  exact Set.eq_of_subset_of_ncard_le hsubset
    (by rw [hrange, hcard]; exact hupper)
    (higherDivisionPoints_finite hι π hπ L m)

private theorem higherDivisionPoint_isIntegral_K
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ)
    (x : C) (hx : x ∈ higherDivisionPoints L m) :
    IsIntegral K x := by
  obtain ⟨P, u, hprep, _⟩ := uniformizer_prepared_exists π hπ L m
  let Q := P.map (algebraMap (integers K) K)
  have hmonic : Q.Monic := hprep.isDistinguishedAt.monic.map _
  have hroot := evaluate_prepared_root (algebraMap K C) hι _ hprep hx.1 hx.2
  have hrootQ : Polynomial.aeval x Q = 0 := by
    simpa [Q, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map,
      coefficientMap] using hroot
  exact ⟨Q, hmonic, hrootQ⟩

private theorem divisionField_finiteDimensional
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) :
    FiniteDimensional K (divisionField (K := K) (C := C) L m) := by
  letI : Finite (higherDivisionPoints (K := K) L m : Set C) :=
    (higherDivisionPoints_finite hι π hπ L m).to_subtype
  change FiniteDimensional K
    (IntermediateField.adjoin K (higherDivisionPoints (K := K) L m : Set C))
  exact IntermediateField.finiteDimensional_adjoin
    (K := K) (L := C) (S := higherDivisionPoints (K := K) L m)
    (fun x hx => higherDivisionPoint_isIntegral_K hι π hπ L m x hx)

/- Adapted inline from `Common/NumberField/SpectralIntegral.lean`. -/
private theorem norm_le_one_isIntegral
    (F E : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField E] [NormedAlgebra F E]
    [hAlg : Algebra.IsAlgebraic F E] [CompleteSpace F]
    (O : Subring F) [Algebra O E] [IsScalarTower O F E]
    (hO : ∀ a : F, a ∈ O ↔ ‖a‖ ≤ 1) (x : E) (hx : ‖x‖ ≤ 1) :
    IsIntegral O x := by
  have hmono : (minpoly F x).Monic :=
    minpoly.monic ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hspec : spectralNorm F E x ≤ 1 := by
    have h : ‖x‖ = spectralNorm F E x :=
      @NormedAlgebra.norm_eq_spectralNorm F _ _ E _ _ hAlg _ x
    exact h ▸ hx
  have hcoeff : ∀ n : ℕ, (minpoly F x).coeff n ∈ O := by
    intro n
    apply (hO _).2
    exact (spectralValue_le_one_iff hmono).1 hspec n
  have hlifts : minpoly F x ∈ lifts (algebraMap O F) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hcoeff n⟩, rfl⟩
  obtain ⟨p, hp, _, hpm⟩ := lifts_and_natDegree_eq_and_monic hlifts hmono
  refine ⟨p, hpm, ?_⟩
  change aeval x p = 0
  have heval : aeval x (p.map (algebraMap O F)) = 0 := by
    rw [hp]
    exact minpoly.aeval F x
  simpa only [aeval_map_algebraMap] using heval

private theorem divisionInteger_isIntegral
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ)
    (x : C) (hx : x ∈ divisionIntegers L m) :
    IsIntegral (integers K)
      (⟨x, hx.1⟩ : divisionField (K := K) (C := C) L m) := by
  letI : NormedAlgebra K C :=
    { norm_smul_le := by
        intro a y
        rw [Algebra.smul_def, norm_mul, hι] }
  let E := divisionField (K := K) (C := C) L m
  letI : FiniteDimensional K E := divisionField_finiteDimensional hι π hπ L m
  letI : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  apply norm_le_one_isIntegral K E (integers K)
    (fun a => Iff.rfl)
  exact hx.2

/- Eisenstein monogeneity argument adapted inline from the coordinator's
   `.workspace/tmp/NT0351IntegralMonogeneityRoot.lean`. -/
private theorem powerBasis_clear_by_uniformizer
    {R K E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K E]
    [Algebra R E] [IsScalarTower R K E]
    (B : PowerBasis K E) {π : R} (hπ : Irreducible π) (x : E) :
    ∃ n : ℕ, π ^ n • x ∈ Algebra.adjoin R ({B.gen} : Set E) := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i : Fin B.dim => B.basis.repr x i)
  have hd0 : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hπ
  have hdx : (d : R) • x ∈ Algebra.adjoin R ({B.gen} : Set E) := by
    rw [← B.basis.sum_repr x, Finset.smul_sum]
    apply Subalgebra.sum_mem
    intro i _
    obtain ⟨a, ha⟩ := hd i
    rw [← smul_assoc, ← ha, IsScalarTower.algebraMap_smul]
    apply Subalgebra.smul_mem
    rw [B.coe_basis]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R B.gen) _
  refine ⟨n, ?_⟩
  have h := Subalgebra.smul_mem (Algebra.adjoin R ({B.gen} : Set E)) hdx
    (↑(u⁻¹) : R)
  simpa only [hu, ← mul_smul, ← mul_assoc, Units.inv_mul, one_mul] using h

private theorem integral_mem_eisenstein_adjoin
    {R K E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K E]
    [Algebra R E] [IsScalarTower R K E]
    (B : PowerBasis K E) {π : R} (hπ : Irreducible π)
    (hB : IsIntegral R B.gen)
    (heis : (minpoly R B.gen).IsEisensteinAt (Ideal.span {π}))
    {x : E} (hx : IsIntegral R x) :
    x ∈ Algebra.adjoin R ({B.gen} : Set E) := by
  obtain ⟨n, hn⟩ := powerBasis_clear_by_uniformizer B hπ x
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    hπ.prime hB hx hn heis

private theorem evaluate_mem_finite_intermediateField
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (E : IntermediateField K C) [FiniteDimensional K E]
    (f : PowerSeries (integers K)) {x : C}
    (hmem : x ∈ E) : evaluate (algebraMap K C) f x ∈ E := by
  letI : NormedAlgebra K C :=
    { norm_smul_le := by
        intro a y
        rw [Algebra.smul_def, norm_mul, hι] }
  have hclosed : IsClosed (E : Set C) :=
    E.toSubmodule.closed_of_finiteDimensional
  unfold evaluate
  apply tsum_mem hclosed
  intro k
  change coefficientMap (algebraMap K C) (PowerSeries.coeff k f) * x ^ k ∈ E
  exact E.mul_mem (E.algebraMap_mem _) (pow_mem hmem k)

private theorem towerPoint_mem_simpleField
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π) (n i : ℕ)
    {lam : C} (hlam : IsIntegral K lam) :
    towerPoint L n i lam ∈ IntermediateField.adjoin K ({lam} : Set C) := by
  letI : FiniteDimensional K (IntermediateField.adjoin K ({lam} : Set C)) :=
    IntermediateField.adjoin.finiteDimensional hlam
  exact evaluate_mem_finite_intermediateField hι (IntermediateField.adjoin K ({lam} : Set C))
    (uniformizerPowerSeries L (n - i))
    (IntermediateField.mem_adjoin_of_mem (F := K) (Set.mem_singleton lam))

private theorem primitivePoint_integral_mem_simple_adjoin
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ)
    {lam : C} (hlam : lam ∈ higherDivisionPoints L (m + 1) ∧
      lam ∉ higherDivisionPoints L m)
    {x : C} (hxfield : x ∈ IntermediateField.adjoin K ({lam} : Set C))
    (hxnorm : ‖x‖ ≤ 1) :
    x ∈ (Algebra.adjoin (integers K) ({lam} : Set C)) := by
  letI : NormedAlgebra K C :=
    { norm_smul_le := by
        intro a y
        rw [Algebra.smul_def, norm_mul, hι] }
  let E := IntermediateField.adjoin K ({lam} : Set C)
  letI : FiniteDimensional K E := by
    exact IntermediateField.adjoin.finiteDimensional
      ((higherDivisionPoint_isIntegral_K hι π hπ L (m + 1) lam hlam.1))
  letI : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  letI : IsIntegrallyClosed (integers K) := by
    rw [integers_eq K]
    infer_instance
  letI : IsFractionRing (integers K) K := by
    rw [integers_eq K]
    infer_instance
  let B : PowerBasis K E := IntermediateField.adjoin.powerBasis
    ((higherDivisionPoint_isIntegral_K hι π hπ L (m + 1) lam hlam.1))
  have hgen : (B.gen : C) = lam := by
    simpa [B, IntermediateField.adjoin.powerBasis_gen] using
      (AdjoinSimple.coe_gen K lam)
  have hBint : IsIntegral (integers K) B.gen := by
    apply norm_le_one_isIntegral K E (integers K) (fun a => Iff.rfl) B.gen
    change ‖(B.gen : C)‖ ≤ 1
    rw [hgen]
    exact hlam.1.1.le
  obtain ⟨P, _, hPeis, _, hPmin⟩ :=
    primitive_division_point_minpoly hι π hπ L m lam hlam
  have hminR : minpoly (integers K) B.gen = P := by
    have hK : minpoly K B.gen = minpoly K lam := by
      simpa [hgen] using
        (minpoly.algHom_eq E.val E.val.injective B.gen).symm
    exact (Polynomial.map_injective (algebraMap (integers K) K)
      (IsFractionRing.injective (integers K) K))
      (by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hBint,
        hK, ← hPmin])
  have hEis : (minpoly (integers K) B.gen).IsEisensteinAt (Ideal.span {π}) := by
    rw [hminR, ← hπ.maximalIdeal_eq]
    exact hPeis
  have hxint : IsIntegral (integers K) (⟨x, hxfield⟩ : E) := by
    apply norm_le_one_isIntegral K E (integers K) (fun a => Iff.rfl)
      ⟨x, hxfield⟩
    exact hxnorm
  have hadjoin := integral_mem_eisenstein_adjoin B hπ hBint hEis hxint
  change (⟨x, hxfield⟩ : E) ∈ Algebra.adjoin (integers K) ({B.gen} : Set E) at hadjoin
  let hmap : E →ₐ[integers K] C := E.val.restrictScalars (integers K)
  have hmemmap : x ∈ (Algebra.adjoin (integers K) ({B.gen} : Set E)).map hmap := by
    refine ⟨⟨x, hxfield⟩, hadjoin, ?_⟩
    simp [hmap]
  have hmapgen : hmap B.gen = lam := by
    simpa [hmap] using hgen
  rw [AlgHom.map_adjoin, Set.image_singleton, hmapgen] at hmemmap
  exact hmemmap

private theorem primitivePoint_integer_representation
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ)
    {lam : C} (hlam : lam ∈ higherDivisionPoints L (m + 1) ∧
      lam ∉ higherDivisionPoints L m)
    {x : C} (hxfield : x ∈ IntermediateField.adjoin K ({lam} : Set C))
    (hxnorm : ‖x‖ ≤ 1) :
    ∃ p : PowerSeries (integers K),
      evaluate (algebraMap K C) p lam = x := by
  have hmem := primitivePoint_integral_mem_simple_adjoin hι π hπ L m
    hlam hxfield hxnorm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  refine ⟨(P : PowerSeries (integers K)), ?_⟩
  rw [evaluate_coe]
  simpa [Polynomial.aeval_def, coefficientMap] using hP

private theorem higherDivisionPoints_subset_succ
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π) (m : ℕ) :
    (higherDivisionPoints L m : Set C) ⊆ higherDivisionPoints L (m + 1) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h := congrArg (fun f : PowerSeries (integers K) =>
    evaluate (algebraMap K C) f x)
      (uniformizerPowerSeries_mul_primitiveFactor L m)
  change evaluate (algebraMap K C) (uniformizerPowerSeries L (m + 1)) x =
    evaluate (algebraMap K C)
      (uniformizerPowerSeries L m * primitiveFactor L m) x at h
  rw [evaluate_mul (algebraMap K C) hι _ _ hx.1, hx.2, zero_mul] at h
  exact h

private theorem divisionField_le_succ
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π) (m : ℕ) :
    divisionField (K := K) (C := C) L m ≤ divisionField L (m + 1) := by
  exact IntermediateField.adjoin.mono K _ _
    (higherDivisionPoints_subset_succ hι L m)

private theorem evaluate_X
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C) (x : C) :
    evaluate ι (PowerSeries.X : PowerSeries (integers K)) x = x := by
  simpa using evaluate_coe ι (Polynomial.X : Polynomial (integers K)) x

private theorem evaluate_linearFactor_mul
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (x : C) (hx : ‖x‖ < 1) :
    evaluate ι L.e x = x * evaluate ι (linearFactor L) x := by
  rw [linearFactor_eq, evaluate_mul ι hι _ _ hx, evaluate_X]

private theorem towerPoint_zero_nonzero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    towerPoint L n 0 lam ≠ 0 := by
  have hp := towerPoint_primitive hι L n 0 (Nat.zero_le _) lam hlam
  intro hz
  exact hlam.2 ⟨hlam.1.1, by simpa [towerPoint] using hz⟩

private theorem linearFactor_vanishes_at_towerPoint_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (linearFactor L)
      (towerPoint L n 0 lam) = 0 := by
  have hp := towerPoint_primitive hι L n 0 (Nat.zero_le _) lam hlam
  have h := evaluate_linearFactor_mul (algebraMap K C) hι L
    (towerPoint L n 0 lam) hp.1.1
  have hz : evaluate (algebraMap K C) L.e (towerPoint L n 0 lam) = 0 := by
    simpa [uniformizerPowerSeries,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' L.constant_zero)]
      using hp.1.2
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (towerPoint_zero_nonzero hι L n lam hlam)

private theorem evaluate_constant
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C) (c : integers K) (x : C) :
    evaluate ι (PowerSeries.C c) x = coefficientMap ι c := by
  rw [← Polynomial.coe_C, evaluate_coe, Polynomial.eval₂_C]

private theorem evaluate_one
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C) (x : C) :
    evaluate ι (1 : PowerSeries (integers K)) x = 1 := by
  simpa using evaluate_constant ι (1 : integers K) x

private theorem evaluate_zero
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C) (x : C) :
    evaluate ι (0 : PowerSeries (integers K)) x = 0 := by
  unfold evaluate
  simp

private theorem evaluate_zero_constant_at_zero
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C)
    (f : PowerSeries (integers K))
    (hf : PowerSeries.constantCoeff f = 0) :
    evaluate ι f 0 = 0 := by
  unfold evaluate
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  · intro k hk
    simp [hk]

private theorem commutingSeries_maps_divisionPoints
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (H : PowerSeries (integers K))
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hcomm : PowerSeries.subst H L.e = PowerSeries.subst L.e H)
    (m : ℕ) {x : C} (hx : x ∈ higherDivisionPoints L m) :
    evaluate (algebraMap K C) H x ∈ higherDivisionPoints L m := by
  let ι := algebraMap K C
  have hHx : ‖evaluate ι H x‖ < 1 :=
    (evaluate_zero_constant_norm_le ι hι H hH0 hx.1).trans_lt hx.1
  have hpointcomm {z : C} (hz : ‖z‖ < 1) :
      evaluate ι L.e (evaluate ι H z) =
        evaluate ι H (evaluate ι L.e z) := by
    let zi : integers C := ⟨z, hz.le⟩
    have hleft := eval_subst ι hι L.e H hH0 zi hz
    have hright := eval_subst ι hι H L.e L.constant_zero zi hz
    exact hleft.symm.trans ((congrArg (fun f => evaluate ι f z) hcomm).trans hright)
  have hL1 : uniformizerPowerSeries L 1 = L.e := by
    rw [uniformizerPowerSeries_succ_alt]
    exact PowerSeries.map_algebraMap_eq_subst_X L.e |>.symm
  induction m generalizing x with
  | zero =>
      have hx0 : x = 0 := by
        simpa [higherDivisionPoints, uniformizerPowerSeries,
          evaluate_X] using hx.2
      subst x
      refine ⟨hHx, ?_⟩
      simpa [uniformizerPowerSeries, evaluate_X] using
        evaluate_zero_constant_at_zero ι H hH0
  | succ m ih =>
      have hex : ‖evaluate ι L.e x‖ < 1 :=
        (evaluate_zero_constant_norm_le ι hι L.e L.constant_zero hx.1).trans_lt hx.1
      have hstep : evaluate ι L.e x ∈ higherDivisionPoints L m := by
        refine ⟨hex, ?_⟩
        have h := evaluate_uniformizerPowerSeries_add ι hι L m 1 x hx.1
        simpa [Nat.add_comm, hL1] using h.symm.trans hx.2
      have hinner := ih hstep
        ((evaluate_zero_constant_norm_le ι hι H hH0 hex).trans_lt hex)
      refine ⟨hHx, ?_⟩
      have h := evaluate_uniformizerPowerSeries_add ι hι L m 1
        (evaluate ι H x) hHx
      rw [hL1] at h
      rw [hpointcomm hx.1] at h
      exact h.trans hinner.2

private theorem inverseCommutingSeries_maps_primitiveDivisionPoints
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (H G : PowerSeries (integers K))
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hG0 : PowerSeries.constantCoeff G = 0)
    (hcommH : PowerSeries.subst H L.e = PowerSeries.subst L.e H)
    (hcommG : PowerSeries.subst G L.e = PowerSeries.subst L.e G)
    (hinv : PowerSeries.subst H G = PowerSeries.X)
    (m : ℕ) {x : C}
    (hx : x ∈ higherDivisionPoints L (m + 1) ∧
      x ∉ higherDivisionPoints L m) :
    evaluate (algebraMap K C) H x ∈ higherDivisionPoints L (m + 1) ∧
      evaluate (algebraMap K C) H x ∉ higherDivisionPoints L m := by
  let ι := algebraMap K C
  have htop := commutingSeries_maps_divisionPoints hι L H hH0 hcommH
    (m + 1) hx.1
  refine ⟨htop, ?_⟩
  intro hdrop
  have hback := commutingSeries_maps_divisionPoints hι L G hG0 hcommG m hdrop
  have hident : evaluate ι G (evaluate ι H x) = x := by
    let xi : integers C := ⟨x, hx.1.1.le⟩
    have h := eval_subst ι hι G H hH0 xi hx.1.1
    rw [hinv] at h
    simpa [evaluate_X] using h.symm
  exact hx.2 (hident ▸ hback)

private theorem inverseCommutingSeries_nonzero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (H G : PowerSeries (integers K))
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hG0 : PowerSeries.constantCoeff G = 0)
    (hcommH : PowerSeries.subst H L.e = PowerSeries.subst L.e H)
    (hcommG : PowerSeries.subst G L.e = PowerSeries.subst L.e G)
    (hinv : PowerSeries.subst H G = PowerSeries.X)
    (m : ℕ) {x : C}
    (hx : x ∈ higherDivisionPoints L (m + 1) ∧
      x ∉ higherDivisionPoints L m) :
    evaluate (algebraMap K C) H x ≠ 0 :=
  primitive_division_point_ne_zero hι L m
    (inverseCommutingSeries_maps_primitiveDivisionPoints hι L H G
      hH0 hG0 hcommH hcommG hinv m hx)

private theorem inverseSeries_nonzero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (H G : PowerSeries (integers K))
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hG0 : PowerSeries.constantCoeff G = 0)
    (hinv : PowerSeries.subst H G = PowerSeries.X)
    (x : C) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    evaluate (algebraMap K C) H x ≠ 0 := by
  intro hzero
  let xi : integers C := ⟨x, hx.le⟩
  have h := eval_subst (algebraMap K C) hι G H hH0 xi hx
  rw [hinv, evaluate_X] at h
  change x = evaluate (algebraMap K C) G (evaluate (algebraMap K C) H x) at h
  rw [hzero, evaluate_zero_constant_at_zero (algebraMap K C) G hG0] at h
  exact hx0 h

private theorem evaluate_iterate_subst_uniformizer
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    {π : integers K} (L : GroupData (integers K) π)
    (r : ℕ) (x : C) :
    evaluate (algebraMap K C)
      ((PowerSeries.subst L.e)^[r] PowerSeries.X) x =
      evaluate (algebraMap K C) (uniformizerPowerSeries L r) x := by
  have hformal : (PowerSeries.subst L.e)^[r] PowerSeries.X =
      uniformizerPowerSeries L r := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
  rw [hformal]

private theorem evaluate_linearFactor_at_zero
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C)
    {π : integers K} (L : GroupData (integers K) π) :
    evaluate ι (linearFactor L) 0 = coefficientMap ι π := by
  unfold evaluate
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      linearFactor_constant]
  · intro n hn
    simp [hn]

private theorem towerPoint_uniformizer_eval
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i k : ℕ) (hi : i ≤ n) (hk : k ≤ i) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (uniformizerPowerSeries L k)
      (towerPoint L n i lam) = towerPoint L n (i - k) lam := by
  have hnorm : ‖lam‖ < 1 := hlam.1.1
  have h := evaluate_uniformizerPowerSeries_add (algebraMap K C) hι L
    k (n - i) lam hnorm
  have harith : k + (n - i) = n - (i - k) := by omega
  rw [harith] at h
  exact h.symm

private theorem towerPoint_uniformizer_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i k : ℕ) (hi : i ≤ n) (hk : i + 1 ≤ k) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (uniformizerPowerSeries L k)
      (towerPoint L n i lam) = 0 := by
  have hp := towerPoint_primitive hι L n i hi lam hlam
  have hnorm := hp.1.1
  have h := evaluate_uniformizerPowerSeries_add (algebraMap K C) hι L
    (k - (i + 1)) (i + 1) (towerPoint L n i lam) hnorm
  have harith : k - (i + 1) + (i + 1) = k := by omega
  rw [harith, hp.1.2] at h
  simpa [evaluate_zero_constant_at_zero (algebraMap K C)
    (uniformizerPowerSeries L (k - (i + 1)))
    (uniformizerPowerSeries_constantCoeff L _)] using h

private theorem evaluate_primitiveFactor
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (k : ℕ) (x : C) (hx : ‖x‖ < 1) :
    evaluate ι (primitiveFactor L k) x =
      evaluate ι (linearFactor L)
        (evaluate ι (uniformizerPowerSeries L k) x) := by
  let xi : integers C := ⟨x, hx.le⟩
  exact eval_subst ι hι (linearFactor L)
    (uniformizerPowerSeries L k)
    (uniformizerPowerSeries_constantCoeff L k) xi hx

private theorem primitiveFactor_tower_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n j k : ℕ) (hj : j ≤ n) (hk : j < k) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (primitiveFactor L k)
      (towerPoint L n j lam) = coefficientMap (algebraMap K C) π := by
  have hp := towerPoint_primitive hι L n j hj lam hlam
  rw [evaluate_primitiveFactor (algebraMap K C) hι L k _ hp.1.1]
  have hz := towerPoint_uniformizer_zero hι L n j k hj hk lam hlam
  rw [hz]
  exact evaluate_linearFactor_at_zero (algebraMap K C) L

private theorem primitiveFactor_tower_diagonal_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n j : ℕ) (hj : j ≤ n) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (primitiveFactor L j)
      (towerPoint L n j lam) = 0 := by
  have hp := towerPoint_primitive hι L n j hj lam hlam
  have hnorm := hp.1.1
  rw [evaluate_primitiveFactor (algebraMap K C) hι L j _ hnorm]
  have hpoint := towerPoint_uniformizer_eval hι L n j j hj (le_refl _) lam hlam
  rw [hpoint]
  simpa using linearFactor_vanishes_at_towerPoint_zero hι L n lam hlam

private theorem evaluate_pow
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (f : PowerSeries (integers K)) (m : ℕ)
    (x : C) (hx : ‖x‖ < 1) :
    evaluate ι (f ^ m) x = evaluate ι f x ^ m := by
  induction m with
  | zero =>
    simp [evaluate_one]
  | succ m ih =>
    rw [pow_succ, evaluate_mul ι hι _ _ hx, ih, pow_succ]

private theorem evaluate_finset_prod
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (s : Finset ℕ) (f : ℕ → PowerSeries (integers K))
    (x : C) (hx : ‖x‖ < 1) :
    evaluate ι (∏ k ∈ s, f k) x = ∏ k ∈ s, evaluate ι (f k) x := by
  induction s using Finset.induction_on with
  | empty => simp [evaluate_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evaluate_mul ι hι _ _ hx, ih]

private def interpolationKernel
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {π : integers K} (L : GroupData (integers K) π)
    (n i : ℕ) : PowerSeries (integers K) :=
  uniformizerPowerSeries L i *
    ∏ k ∈ Finset.Icc (i + 1) n, primitiveFactor L k

private theorem interpolationKernel_eval_off_lower
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i j : ℕ) (hi : i ≤ n) (hj : j < i)
    (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (interpolationKernel L n i)
      (towerPoint L n j lam) = 0 := by
  have hp := towerPoint_primitive hι L n j (by omega) lam hlam
  rw [interpolationKernel, evaluate_mul (algebraMap K C) hι _ _ hp.1.1,
    towerPoint_uniformizer_zero hι L n j i (by omega) hj lam hlam]
  simp

private theorem interpolationKernel_eval_off_upper
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i j : ℕ) (hj : j ≤ n) (hij : i < j)
    (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (interpolationKernel L n i)
      (towerPoint L n j lam) = 0 := by
  have hp := towerPoint_primitive hι L n j hj lam hlam
  rw [interpolationKernel, evaluate_mul (algebraMap K C) hι _ _ hp.1.1,
    evaluate_finset_prod (algebraMap K C) hι _ _ _ hp.1.1]
  have hjmem : j ∈ Finset.Icc (i + 1) n := Finset.mem_Icc.mpr ⟨by omega, hj⟩
  have hzero : ∏ k ∈ Finset.Icc (i + 1) n,
      evaluate (algebraMap K C) (primitiveFactor L k) (towerPoint L n j lam) = 0 := by
    apply Finset.prod_eq_zero hjmem
    exact primitiveFactor_tower_diagonal_zero hι L n j hj lam hlam
  rw [hzero, mul_zero]

private theorem interpolationKernel_eval_diagonal
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (n i : ℕ) (hi : i ≤ n)
    (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n) :
    evaluate (algebraMap K C) (interpolationKernel L n i)
      (towerPoint L n i lam) =
        towerPoint L n 0 lam *
          algebraMap K C (π : K) ^ (n - i) := by
  have hp := towerPoint_primitive hι L n i hi lam hlam
  rw [interpolationKernel, evaluate_mul (algebraMap K C) hι _ _ hp.1.1,
    evaluate_finset_prod (algebraMap K C) hι _ _ _ hp.1.1,
    towerPoint_uniformizer_eval hι L n i i hi (le_refl _) lam hlam]
  simp only [Nat.sub_self]
  have hprod : ∏ k ∈ Finset.Icc (i + 1) n,
      evaluate (algebraMap K C) (primitiveFactor L k)
        (towerPoint L n i lam) =
      ∏ k ∈ Finset.Icc (i + 1) n, algebraMap K C (π : K) := by
    apply Finset.prod_congr rfl
    intro k hk
    exact primitiveFactor_tower_zero hι L n i k hi
      (by have := (Finset.mem_Icc.mp hk).1; omega) lam hlam
  rw [hprod]
  simp [Nat.card_Icc]

private theorem evaluate_add
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g h : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (g + h) x = evaluate ι g x + evaluate ι h x := by
  unfold evaluate
  simp only [map_add, map_add, add_mul]
  exact Summable.tsum_add (evaluation_summable ι hι g hx)
    (evaluation_summable ι hι h hx)

private theorem evaluate_finset_sum
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {α : Type*} (s : Finset α) (f : α → PowerSeries (integers K))
    (x : C) (hx : ‖x‖ < 1) :
    evaluate ι (∑ i ∈ s, f i) x = ∑ i ∈ s, evaluate ι (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evaluate_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evaluate_add ι hι _ _ hx, ih]

private theorem interpolation_of_integer_representation
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (_hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n)
    (hrep : ∀ i : Fin (n + 1), ∀ c ∈ divisionIntegers L (i.val + 1),
      ∃ p : PowerSeries (integers K),
        evaluate (algebraMap K C) p (towerPoint L n i.val lam) = c)
    (β : Fin (n + 1) → C)
    (hβ : ∀ i : Fin (n + 1), ∃ c ∈ divisionIntegers L (i.val + 1),
      β i = algebraMap K C (π : K) ^ (n - i.val) *
        towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n + 1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  classical
  choose c hc hcβ using hβ
  choose p hp using fun i => hrep i (c i) (hc i)
  let h : PowerSeries (integers K) :=
    ∑ i : Fin (n + 1), p i * interpolationKernel L n i.val
  refine ⟨h, ?_⟩
  intro j
  have hnorm : ‖towerPoint L n j.val lam‖ < 1 :=
    towerPoint_norm_lt_one hι L n j.val hlam.1.1
  change evaluate (algebraMap K C)
    (∑ i : Fin (n + 1), p i * interpolationKernel L n i.val)
    (towerPoint L n j.val lam) = β j
  rw [evaluate_finset_sum (algebraMap K C) hι _ _ _ hnorm]
  have hterm (i : Fin (n + 1)) :
      evaluate (algebraMap K C) (p i * interpolationKernel L n i.val)
        (towerPoint L n j.val lam) =
      if i = j then c j *
        (towerPoint L n 0 lam * algebraMap K C (π : K) ^ (n - j.val))
      else 0 := by
    rw [evaluate_mul (algebraMap K C) hι _ _ hnorm]
    by_cases hij : i = j
    · subst i
      simp only [↓reduceIte]
      rw [hp, interpolationKernel_eval_diagonal hι L n j.val
        (Nat.le_of_lt_succ j.isLt) lam hlam]
    · simp only [if_neg hij]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rw [interpolationKernel_eval_off_upper hι L n i.val j.val
          (Nat.le_of_lt_succ j.isLt) hlt lam hlam, mul_zero]
      · rw [interpolationKernel_eval_off_lower hι L n i.val j.val
          (Nat.le_of_lt_succ i.isLt) hgt lam hlam, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hcβ j]
  ring

#print axioms interpolation_of_integer_representation

private theorem interpolation_of_one_point_generation
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n)
    (hgen : ∀ i : Fin (n + 1),
      divisionField L (i.val + 1) ≤
        IntermediateField.adjoin K ({towerPoint L n i.val lam} : Set C))
    (β : Fin (n + 1) → C)
    (hβ : ∀ i : Fin (n + 1), ∃ c ∈ divisionIntegers L (i.val + 1),
      β i = algebraMap K C (π : K) ^ (n - i.val) *
        towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n + 1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  apply interpolation_of_integer_representation hι π hπ L n lam hlam
  · intro i c hc
    apply primitivePoint_integer_representation hι π hπ L i.val
      (towerPoint_primitive hι L n i.val (Nat.le_of_lt_succ i.isLt) lam hlam)
    · apply hgen i
      exact hc.1
    · exact hc.2
  · exact hβ

#print axioms interpolation_of_one_point_generation


end
private theorem uniformizer_pow_dvd_unit_mul_pow_iff
    {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π)
    (u : Rˣ) (m j : ℕ) :
    π ^ m ∣ (u : R) * π ^ j ↔ m ≤ j := by
  rw [(Units.isUnit u).dvd_mul_left]
  exact pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit

private theorem recursiveScalar_eval_zero_iff_mem_pow
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (a : integers K) (x : C)
    (hx : x ∈ higherDivisionPoints L m ∧
      x ∉ higherDivisionPoints L (m - 1)) :
    evaluate (algebraMap K C) (recursiveScalar hπ L a) x = 0 ↔
      a ∈ Ideal.span {π} ^ m := by
  classical
  by_cases ha : a = 0
  · subst a
    rw [recursiveScalar_zero]
    simp [evaluate_zero]
  obtain ⟨r, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hmember : a ∈ Ideal.span {π} ^ m ↔ m ≤ r := by
    rw [hu, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact uniformizer_pow_dvd_unit_mul_pow_iff hπ u m r
  rw [hmember]
  have hcomp : recursiveScalar hπ L a =
      PowerSeries.subst (recursiveScalar hπ L (π ^ r))
        (recursiveScalar hπ L (u : integers K)) := by
    rw [hu]
    exact (recursiveScalar_comp hπ L (u : integers K) (π ^ r)).symm
  have hpowzero : PowerSeries.constantCoeff
      (recursiveScalar hπ L (π ^ r)) = 0 :=
    recursiveScalar_constantCoeff hπ L _
  have heval : evaluate (algebraMap K C) (recursiveScalar hπ L a) x =
      evaluate (algebraMap K C) (recursiveScalar hπ L (u : integers K))
        (evaluate (algebraMap K C) (uniformizerPowerSeries L r) x) := by
    rw [hcomp]
    let xi : integers C := ⟨x, hx.1.1.le⟩
    rw [eval_subst (algebraMap K C) hι
      (recursiveScalar hπ L (u : integers K))
      (recursiveScalar hπ L (π ^ r)) hpowzero xi hx.1.1,
      recursiveScalar_pi_pow, evaluate_iterate_subst_uniformizer]
  rw [heval]
  constructor
  · intro hz
    by_contra hnot
    have hr : r < m := Nat.lt_of_not_ge hnot
    have hp := uniformizerPowerSeries_eval_primitive hι L m r hr hx
    have hnonzero := primitive_division_point_ne_zero hι L (m-r-1)
      (by simpa [show m-r-1+1=m-r by omega] using hp)
    have hnorm : ‖evaluate (algebraMap K C)
        (uniformizerPowerSeries L r) x‖ < 1 :=
      (evaluate_zero_constant_norm_le (algebraMap K C) hι
        (uniformizerPowerSeries L r)
        (uniformizerPowerSeries_constantCoeff L r) hx.1.1).trans_lt hx.1.1
    exact (inverseSeries_nonzero hι
      (recursiveScalar hπ L (u : integers K))
      (recursiveScalar hπ L ((u⁻¹ : (integers K)ˣ) : integers K))
      (recursiveScalar_constantCoeff hπ L _)
      (recursiveScalar_constantCoeff hπ L _)
      (by
        rw [recursiveScalar_comp, Units.inv_mul, recursiveScalar_one])
      _ hnorm hnonzero) hz
  · intro hr
    have hzero : evaluate (algebraMap K C)
        (uniformizerPowerSeries L r) x = 0 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
      have h := evaluate_uniformizerPowerSeries_add (algebraMap K C)
        hι L d m x hx.1.1
      rw [hx.1.2] at h
      have hzero_d : evaluate (algebraMap K C)
          (uniformizerPowerSeries L d) 0 = 0 :=
        evaluate_zero_constant_at_zero (algebraMap K C)
          (uniformizerPowerSeries L d)
          (uniformizerPowerSeries_constantCoeff L d)
      rw [hzero_d] at h
      simpa only [Nat.add_comm] using h
    rw [hzero]
    exact evaluate_zero_constant_at_zero (algebraMap K C)
      (recursiveScalar hπ L (u : integers K))
      (recursiveScalar_constantCoeff hπ L _)

#print axioms recursiveScalar_eval_zero_iff_mem_pow

private theorem evaluate₂_formalGroup_right_unit
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    {π : integers K} (L : GroupData (integers K) π)
    {x : C} (hx : ‖x‖ < 1) :
    evaluate₂ (algebraMap K C) L.formalGroup.series x 0 = x := by
  have h := evaluate_bivariate_subst_field (algebraMap K C) hι
    L.formalGroup.series PowerSeries.X 0
    (by simp) (by simp) hx
  rw [L.formalGroup.right_unit] at h
  simpa [evaluate_X, evaluate_zero] using h.symm

private theorem recursiveScalar_evaluate_add
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (x : C) (hx : ‖x‖ < 1)
    (a b : integers K) :
    evaluate (algebraMap K C) (recursiveScalar hπ L (a+b)) x =
      evaluate₂ (algebraMap K C) L.formalGroup.series
        (evaluate (algebraMap K C) (recursiveScalar hπ L a) x)
        (evaluate (algebraMap K C) (recursiveScalar hπ L b) x) := by
  rw [recursiveScalar_add hπ L a b]
  exact evaluate_bivariate_subst_field (algebraMap K C) hι
    L.formalGroup.series
    (recursiveScalar hπ L a) (recursiveScalar hπ L b)
    (recursiveScalar_constantCoeff hπ L a)
    (recursiveScalar_constantCoeff hπ L b) hx

private theorem scalar_eval_eq_iff_sub_zero_of_add
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (x : C) (hx : ‖x‖ < 1)
    (hadd : ∀ a b : integers K,
      evaluate (algebraMap K C) (recursiveScalar hπ L (a+b)) x =
        evaluate₂ (algebraMap K C) L.formalGroup.series
          (evaluate (algebraMap K C) (recursiveScalar hπ L a) x)
          (evaluate (algebraMap K C) (recursiveScalar hπ L b) x))
    (a b : integers K) :
    evaluate (algebraMap K C) (recursiveScalar hπ L a) x =
        evaluate (algebraMap K C) (recursiveScalar hπ L b) x ↔
      evaluate (algebraMap K C) (recursiveScalar hπ L (a-b)) x = 0 := by
  have hb0 : evaluate (algebraMap K C)
      (recursiveScalar hπ L (b + -b)) x = 0 := by
    simpa [recursiveScalar_zero, evaluate_zero] using rfl
  have hminus : b + -b = (0 : integers K) := add_neg_cancel b
  have hnorm (c : integers K) :
      ‖evaluate (algebraMap K C) (recursiveScalar hπ L c) x‖ < 1 :=
    (evaluate_zero_constant_norm_le (algebraMap K C) hι _
      (recursiveScalar_constantCoeff hπ L c) hx).trans_lt hx
  constructor
  · intro hab
    have hsub := hadd a (-b)
    rw [hab] at hsub
    have hcancel := hadd b (-b)
    rw [hminus, recursiveScalar_zero, evaluate_zero] at hcancel
    simpa [sub_eq_add_neg] using hsub.trans hcancel.symm
  · intro hsub
    have h := hadd (a-b) b
    rw [sub_add_cancel, hsub] at h
    have hleft : evaluate₂ (algebraMap K C) L.formalGroup.series 0
        (evaluate (algebraMap K C) (recursiveScalar hπ L b) x) =
        evaluate (algebraMap K C) (recursiveScalar hπ L b) x := by
      have hu := evaluate_bivariate_subst_field (algebraMap K C) hι
        L.formalGroup.series 0 PowerSeries.X
        (by simp) (by simp) (hnorm b)
      rw [L.formalGroup.left_unit] at hu
      simpa [evaluate_X, evaluate_zero] using hu.symm
    exact h.trans hleft

private theorem recursiveScalar_eval_eq_iff_mem_pow
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (x : C)
    (hx : x ∈ higherDivisionPoints L m ∧
      x ∉ higherDivisionPoints L (m - 1))
    (a b : integers K) :
    evaluate (algebraMap K C) (recursiveScalar hπ L a) x =
        evaluate (algebraMap K C) (recursiveScalar hπ L b) x ↔
      a - b ∈ Ideal.span {π} ^ m := by
  exact (scalar_eval_eq_iff_sub_zero_of_add hι π hπ L x hx.1.1
    (recursiveScalar_evaluate_add hι π hπ L x hx.1.1) a b).trans
    (recursiveScalar_eval_zero_iff_mem_pow hι π hπ L m (a-b) x hx)

#print axioms recursiveScalar_eval_eq_iff_mem_pow

private theorem quotient_orbit_eq_of_kernel
    {R C : Type*} [CommRing R] [Field C]
    (I : Ideal R) (f : R → C)
    (hcong : ∀ a b, a - b ∈ I → f a = f b)
    (hker : ∀ a b, f a = f b → a - b ∈ I) :
    ∃ g : R ⧸ I → C,
      Function.Injective g ∧ ∀ a, g (Ideal.Quotient.mk I a) = f a := by
  let g : R ⧸ I → C := fun q => f (Quotient.out q)
  have hg (a : R) : g (Ideal.Quotient.mk I a) = f a := by
    apply hcong
    exact Ideal.Quotient.eq.mp (by rw [Ideal.Quotient.mk_out])
  refine ⟨g, ?_, hg⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  apply hker
  simpa only [hg] using hxy

private theorem scalar_orbit_covers_divisionPoints_of_eq_criterion
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L m)
    (heq : ∀ a b : integers K,
      evaluate (algebraMap K C) (recursiveScalar hπ L a) lam =
        evaluate (algebraMap K C) (recursiveScalar hπ L b) lam ↔
        a - b ∈ Ideal.span {π} ^ m) :
    ∀ x ∈ higherDivisionPoints L m,
      ∃ a : integers K,
        evaluate (algebraMap K C) (recursiveScalar hπ L a) lam = x := by
  let f : integers K → C := fun a =>
    evaluate (algebraMap K C) (recursiveScalar hπ L a) lam
  obtain ⟨g, hginj, hg⟩ := quotient_orbit_eq_of_kernel
    (Ideal.span {π} ^ m) f
    (fun a b h => (heq a b).2 h)
    (fun a b h => (heq a b).1 h)
  have hmem (q : integers K ⧸ Ideal.span {π} ^ m) :
      g q ∈ higherDivisionPoints L m := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hg]
    exact commutingSeries_maps_divisionPoints hι L
      (recursiveScalar hπ L a)
      (recursiveScalar_constantCoeff hπ L a)
      (recursiveScalar_intertwines hπ L a) m hlam
  have hcard : Nat.card (integers K ⧸ Ideal.span {π} ^ m) =
      Nat.card (IsLocalRing.ResidueField (integers K)) ^ m :=
    quotient_uniformizer_pow_natCard hπ m
  haveI : Finite (integers K ⧸ Ideal.span {π} ^ m) :=
    quotient_uniformizer_pow_finite hπ m
  have hcover := higherDivisionPoints_eq_image_of_injective_orbit
    hι π hπ L m g hmem hginj hcard
  intro x hx
  obtain ⟨q, hq⟩ : x ∈ Set.range g := hcover.symm ▸ hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hg a |>.symm.trans hq⟩

#print axioms scalar_orbit_covers_divisionPoints_of_eq_criterion

private theorem divisionField_eq_adjoin_of_scalar_eq_criterion
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L m)
    (heq : ∀ a b : integers K,
      evaluate (algebraMap K C) (recursiveScalar hπ L a) lam =
        evaluate (algebraMap K C) (recursiveScalar hπ L b) lam ↔
        a - b ∈ Ideal.span {π} ^ m) :
    divisionField L m = IntermediateField.adjoin K {lam} := by
  letI : NormedAlgebra K C :=
    { norm_smul_le := by
        intro a y
        rw [Algebra.smul_def, norm_mul, hι] }
  letI : FiniteDimensional K (IntermediateField.adjoin K {lam}) :=
    IntermediateField.adjoin.finiteDimensional
      (higherDivisionPoint_isIntegral_K hι π hπ L m lam hlam)
  apply le_antisymm
  · change IntermediateField.adjoin K (higherDivisionPoints L m) ≤
      IntermediateField.adjoin K {lam}
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨a, ha⟩ := scalar_orbit_covers_divisionPoints_of_eq_criterion
      hι π hπ L m lam hlam heq x hx
    rw [← ha]
    exact evaluate_mem_finite_intermediateField hι
      (IntermediateField.adjoin K {lam}) _
      (IntermediateField.mem_adjoin_simple_self K lam)
  · change IntermediateField.adjoin K {lam} ≤
      IntermediateField.adjoin K (higherDivisionPoints L m)
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact IntermediateField.subset_adjoin K _ hlam

private theorem interpolation_of_scalar_eq_criterion
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n)
    (heq : ∀ i : Fin (n + 1), ∀ a b : integers K,
      evaluate (algebraMap K C) (recursiveScalar hπ L a)
          (towerPoint L n i.val lam) =
        evaluate (algebraMap K C) (recursiveScalar hπ L b)
          (towerPoint L n i.val lam) ↔
        a - b ∈ Ideal.span {π} ^ (i.val + 1))
    (β : Fin (n + 1) → C)
    (hβ : ∀ i : Fin (n + 1), ∃ c ∈ divisionIntegers L (i.val + 1),
      β i = algebraMap K C (π : K) ^ (n - i.val) *
        towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n + 1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  apply interpolation_of_one_point_generation hι π hπ L n lam hlam
  · intro i
    rw [divisionField_eq_adjoin_of_scalar_eq_criterion hι π hπ L
      (i.val + 1) (towerPoint L n i.val lam)
      (towerPoint_primitive hι L n i.val (Nat.le_of_lt_succ i.isLt) lam hlam).1
      (heq i)]
  · exact hβ

#print axioms divisionField_eq_adjoin_of_scalar_eq_criterion
#print axioms interpolation_of_scalar_eq_criterion

private theorem divisionField_eq_adjoin_of_primitive_scalar
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (m : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L m ∧
      lam ∉ higherDivisionPoints L (m - 1)) :
    divisionField L m = IntermediateField.adjoin K {lam} := by
  exact divisionField_eq_adjoin_of_scalar_eq_criterion hι π hπ L m lam
    hlam.1 (recursiveScalar_eval_eq_iff_mem_pow hι π hπ L m lam hlam)

theorem exercise_5_4
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ b : K, ‖algebraMap K C b‖ = ‖b‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n + 1) ∧
      lam ∉ higherDivisionPoints L n)
    (β : Fin (n + 1) → C)
    (hβ : ∀ i : Fin (n + 1), ∃ c ∈ divisionIntegers L (i.val + 1),
      β i = algebraMap K C (π : K) ^ (n - i.val) *
        towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n + 1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  apply interpolation_of_one_point_generation hι π hπ L n lam hlam
  · intro i
    rw [divisionField_eq_adjoin_of_primitive_scalar hι π hπ L
      (i.val + 1) (towerPoint L n i.val lam)]
    exact towerPoint_primitive hι L n i.val
      (Nat.le_of_lt_succ i.isLt) lam hlam
  · exact hβ

#print axioms divisionField_eq_adjoin_of_primitive_scalar
#print axioms exercise_5_4

end NT0351ScalarRecursion

namespace Neukirch_ANT_V_5_Ex4
namespace Neukirch.Chapter5.Exercises
open LeanNTBench.LocalField.LubinTate

/-- Neukirch V.5 Exercise 4, printed p. 352.
For lam ∈ F⟨n+1⟩ \ F⟨n⟩ set lam_i = [π^(n-i)](lam).
Write O_(i+1) for the actual valuation ring of K(F⟨i+1⟩).
Every family β_i ∈ π^(n-i) p_1 O_(i+1) can be interpolated by one
h ∈ O_K[[X]]. Here p_1 = lam_0 O_1, so the ideal condition uses lam_0
at every level, exactly as in the book's hypothesis and hint.
All points, fields, integer rings and evaluations are constructed from the
Lubin–Tate series. No surjectivity of evaluation or interpolation is assumed. -/
theorem exercise_5_4
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [Algebra K C]
    (hι : ∀ a : K, ‖algebraMap K C a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (n : ℕ) (lam : C)
    (hlam : lam ∈ higherDivisionPoints L (n+1) ∧ lam ∉ higherDivisionPoints L n)
    (β : Fin (n+1) → C)
    (hβ : ∀ i : Fin (n+1), ∃ c ∈ divisionIntegers L (i.val+1),
      β i = algebraMap K C (π : K) ^ (n-i.val) * towerPoint L n 0 lam * c) :
    ∃ h : PowerSeries (integers K), ∀ i : Fin (n+1),
      evaluate (algebraMap K C) h (towerPoint L n i.val lam) = β i := by
  exact NT0351ScalarRecursion.exercise_5_4 hι π hπ L n lam hlam β hβ

end Neukirch.Chapter5.Exercises
end Neukirch_ANT_V_5_Ex4

#print axioms Neukirch_ANT_V_5_Ex4.Neukirch.Chapter5.Exercises.exercise_5_4
