/- @problem
id:          NT-0344
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex6.lean
status:      in-review
targets:     exercise_3_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/353
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalClassField.ConcreteValuedAdicComplete
import Common.LocalField.LaurentSeries

namespace Neukirch_ANT_V_3_Ex6


namespace Neukirch.Chapter5.Exercises

open scoped Classical WithZero
set_option maxHeartbeats 1000000

private noncomputable instance laurent_rankOneDiscrete (κ : Type) [Field κ] :
    (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).IsRankOneDiscrete := by
  let v : Valuation (LaurentSeries κ) ℤᵐ⁰ := Valued.v
  letI : v.IsNontrivial := by
    obtain ⟨x, hx⟩ := LaurentSeries.valuation_surjective κ (WithZero.exp (-1))
    exact ⟨x, by simp [v, hx], by simp [v, hx]⟩
  letI : IsCyclic (MonoidWithZeroHom.valueGroup v) := Subgroup.isCyclic _
  infer_instance

private example (κ : Type) [Field κ] :
    HenselianRing
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring) := by
  letI : IsAdicComplete
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring)
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  infer_instance

private theorem hensel_root_one_add (R : Type) [CommRing R] (I : Ideal R)
    [HenselianRing R I] (q : R) (hq : q ∈ I)
    (n : ℕ) (hn : 0 < n)
    (hunit : IsUnit (n : R)) : ∃ b : R, b ^ n = 1 + q := by
  let f : Polynomial R := Polynomial.X ^ n - Polynomial.C (1 + q)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C (1 + q) (by omega : n ≠ 0)
  have hf1 : f.eval 1 ∈ I := by
    simpa [f] using I.neg_mem hq
  have hfd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    have hd : f.derivative.eval 1 = (n : R) := by
      simp [f, Polynomial.derivative_pow]
    rw [hd]
    exact hunit.map (Ideal.Quotient.mk I)
  obtain ⟨b, hb, _⟩ := HenselianRing.is_henselian f hf 1 hf1 hfd
  refine ⟨b, ?_⟩
  have hbe := hb
  simp [Polynomial.IsRoot, f] at hbe
  exact sub_eq_zero.mp hbe

private theorem natCast_unit_laurent_integer (κ : Type) [Field κ]
    (n : ℕ) (hn : (n : κ) ≠ 0) :
    IsUnit (n : (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring) := by
  have hp : IsUnit (n : PowerSeries κ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa using (isUnit_iff_ne_zero.mpr hn)
  have hh := hp.map (LeanNTBench.LocalField.powerSeriesEquivLaurentIntegers κ).toRingHom
  simpa using hh

private theorem exists_unit_exponent (κ : Type) [Field κ] :
    ∃ n : ℕ, 2 ≤ n ∧
      IsUnit (n : (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring) := by
  by_cases h2 : (2 : κ) = 0
  · refine ⟨3, by omega, natCast_unit_laurent_integer κ 3 ?_⟩
    intro h3
    have h31 : (3 : κ) = 1 := by
      calc
        (3 : κ) = (2 : κ) + 1 := by norm_num
        _ = 1 := by rw [h2, zero_add]
    exact one_ne_zero (h31.symm.trans h3)
  · exact ⟨2, by omega, natCast_unit_laurent_integer κ 2 h2⟩

private theorem powerSeries_map_invOfUnit_one
    (R S : Type) [CommRing R] [CommRing S] (φ : PowerSeries R)
    (hφ : PowerSeries.constantCoeff φ = 1) (F : R →+* S) :
    PowerSeries.map F (PowerSeries.invOfUnit φ 1) =
      PowerSeries.invOfUnit (PowerSeries.map F φ) 1 := by
  have hmap : PowerSeries.constantCoeff (PowerSeries.map F φ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hφ, map_one]
  have hleft : PowerSeries.map F φ *
      PowerSeries.map F (PowerSeries.invOfUnit φ 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit φ 1 hφ, map_one]
  have hright : PowerSeries.invOfUnit (PowerSeries.map F φ) 1 *
      PowerSeries.map F φ = 1 :=
    PowerSeries.invOfUnit_mul (PowerSeries.map F φ) 1 hmap
  calc
    PowerSeries.map F (PowerSeries.invOfUnit φ 1) =
        (PowerSeries.invOfUnit (PowerSeries.map F φ) 1 *
          PowerSeries.map F φ) * PowerSeries.map F (PowerSeries.invOfUnit φ 1) := by
      rw [hright, one_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.map F φ) 1 := by
      rw [mul_assoc, hleft, mul_one]

private abbrev universalCoeffRing := MvPolynomial ℕ ℤ

private noncomputable def universalUnit : PowerSeries universalCoeffRing :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => MvPolynomial.X n

private theorem universalUnit_constantCoeff :
    PowerSeries.constantCoeff universalUnit = 1 := rfl

private theorem universalUnit_specializes (κ : Type) [Field κ]
    (u : PowerSeries κ) (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map
      (MvPolynomial.eval₂Hom (Int.castRingHom κ)
        (fun n => PowerSeries.coeff (n + 1) u)) universalUnit = u := by
  ext n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero => simpa [universalUnit, hu] using hu.symm
  | succ n => simp [universalUnit]

private theorem powerSeries_derivative_invOfUnit_one
    (R : Type) [CommRing R] (u : PowerSeries R)
    (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.derivative R (PowerSeries.invOfUnit u 1) =
      -(PowerSeries.invOfUnit u 1) ^ 2 * PowerSeries.derivative R u := by
  let v := PowerSeries.invOfUnit u 1
  have huv : u * v = 1 := PowerSeries.mul_invOfUnit u 1 hu
  have hvu : v * u = 1 := PowerSeries.invOfUnit_mul u 1 hu
  have hd := congrArg (PowerSeries.derivative R) huv
  change PowerSeries.derivativeFun (u * v) = PowerSeries.derivativeFun (1 : PowerSeries R) at hd
  rw [PowerSeries.derivativeFun_mul, PowerSeries.derivativeFun_one] at hd
  simp only [smul_eq_mul] at hd
  have hd' := congrArg (fun z : PowerSeries R => v * z) hd
  simp only [mul_zero, mul_add, ← mul_assoc, hvu, one_mul] at hd'
  have hh : PowerSeries.derivativeFun v =
      -(v ^ 2 * PowerSeries.derivativeFun u) := by
    linear_combination hd'
  simpa [PowerSeries.derivative, v] using hh

private theorem powerSeries_residue_identity_charZero
    (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (u : PowerSeries R) (hu : PowerSeries.constantCoeff u = 1)
    (m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff m
      ((PowerSeries.invOfUnit u 1) ^ (m + 1) *
        (u + PowerSeries.X * PowerSeries.derivative R u)) = 0 := by
  let v := PowerSeries.invOfUnit u 1
  have hvu : v * u = 1 := PowerSeries.invOfUnit_mul u 1 hu
  have hder : PowerSeries.derivative R (v ^ m) =
      -((m : PowerSeries R) * (v ^ (m + 1) * PowerSeries.derivative R u)) := by
    rw [PowerSeries.derivative_pow, powerSeries_derivative_invOfUnit_one R u hu]
    have hsub : m - 1 + 2 = m + 1 := by omega
    rw [show u.invOfUnit 1 = v by rfl]
    have hp : v ^ (m - 1) * v ^ 2 = v ^ (m + 1) := by
      rw [← pow_add, hsub]
    calc
      _ = -((m : PowerSeries R) *
            ((v ^ (m - 1) * v ^ 2) * PowerSeries.derivative R u)) := by ring
      _ = _ := by rw [hp]
  have hc := congrArg (PowerSeries.coeff (m - 1)) hder
  rw [PowerSeries.coeff_derivative] at hc
  have hm' : m - 1 + 1 = m := by omega
  rw [hm'] at hc
  have hcoeff : (m : R) *
      (PowerSeries.coeff m (v ^ m) +
        PowerSeries.coeff (m - 1) (v ^ (m + 1) * PowerSeries.derivative R u)) = 0 := by
    have hmul : PowerSeries.coeff (m - 1)
        ((m : PowerSeries R) * (v ^ (m + 1) * PowerSeries.derivative R u)) =
        (m : R) * PowerSeries.coeff (m - 1)
          (v ^ (m + 1) * PowerSeries.derivative R u) := by
      convert PowerSeries.coeff_C_mul (m - 1)
        (v ^ (m + 1) * PowerSeries.derivative R u) (m : R) using 1 <;> simp
    rw [map_neg, hmul] at hc
    have hcast : ((m - 1 : ℕ) : R) + 1 = (m : R) := by
      exact_mod_cast hm'
    rw [hcast] at hc
    linear_combination hc
  have hsum : PowerSeries.coeff m
      (v ^ (m + 1) * (u + PowerSeries.X * PowerSeries.derivative R u)) =
      PowerSeries.coeff m (v ^ m) +
        PowerSeries.coeff (m - 1) (v ^ (m + 1) * PowerSeries.derivative R u) := by
    have hfirst : v ^ (m + 1) * u = v ^ m := by
      rw [pow_succ, mul_assoc, hvu, mul_one]
    have hsecond : PowerSeries.coeff m
        (v ^ (m + 1) * (PowerSeries.X * PowerSeries.derivative R u)) =
        PowerSeries.coeff (m - 1)
          (v ^ (m + 1) * PowerSeries.derivative R u) := by
      rw [← mul_assoc, mul_comm (v ^ (m + 1)) PowerSeries.X, mul_assoc]
      rw [mul_comm PowerSeries.X (v ^ (m + 1) * PowerSeries.derivative R u)]
      simpa only [hm', pow_one] using
        PowerSeries.coeff_mul_X_pow
          (v ^ (m + 1) * PowerSeries.derivative R u) 1 (m - 1)
    rw [mul_add, map_add, hfirst, hsecond]
  rw [hsum]
  exact (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private theorem powerSeries_derivative_map
    (R S : Type) [CommRing R] [CommRing S]
    (F : R →+* S) (u : PowerSeries R) :
    PowerSeries.map F (PowerSeries.derivative R u) =
      PowerSeries.derivative S (PowerSeries.map F u) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul]

private theorem powerSeries_residue_identity
    (κ : Type) [Field κ] (u : PowerSeries κ)
    (hu : PowerSeries.constantCoeff u = 1)
    (m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff m
      ((PowerSeries.invOfUnit u 1) ^ (m + 1) *
        (u + PowerSeries.X * PowerSeries.derivative κ u)) = 0 := by
  let F : universalCoeffRing →+* κ :=
    MvPolynomial.eval₂Hom (Int.castRingHom κ)
      (fun n => PowerSeries.coeff (n + 1) u)
  have hmap : PowerSeries.map F universalUnit = u :=
    universalUnit_specializes κ u hu
  have hU := powerSeries_residue_identity_charZero universalCoeffRing
    universalUnit universalUnit_constantCoeff m hm
  have hmapExpr : PowerSeries.map F
      ((PowerSeries.invOfUnit universalUnit 1) ^ (m + 1) *
        (universalUnit + PowerSeries.X *
          PowerSeries.derivative universalCoeffRing universalUnit)) =
      (PowerSeries.invOfUnit u 1) ^ (m + 1) *
        (u + PowerSeries.X * PowerSeries.derivative κ u) := by
    simp [map_mul, map_add, map_pow, PowerSeries.map_X,
      powerSeries_map_invOfUnit_one, powerSeries_derivative_map, hmap,
      universalUnit_constantCoeff]
  have hc := congrArg F hU
  rw [← PowerSeries.coeff_map, hmapExpr] at hc
  exact hc

private theorem derivative_coe_powerSeries (κ : Type) [Field κ]
    (u : PowerSeries κ) :
    LaurentSeries.derivative κ (u : LaurentSeries κ) =
      ((PowerSeries.derivative κ u : PowerSeries κ) : LaurentSeries κ) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [Nat.cast_one]
  rw [PowerSeries.coeff_coe u (n + 1),
    PowerSeries.coeff_coe (PowerSeries.derivative κ u) n]
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [not_lt.mpr hn, not_lt.mpr hn1, ite_false,
      PowerSeries.coeff_derivative]
    have hnat : (n + 1).natAbs = n.natAbs + 1 := by omega
    rw [hnat, Ring.choose_one_right]
    simp only [zsmul_eq_mul]
    have hcast : ((n + 1 : ℤ) : κ) = ((n.natAbs + 1 : ℕ) : κ) := by
      have h : (n + 1 : ℤ) = ((n.natAbs + 1 : ℕ) : ℤ) := by
        simp [Int.natAbs_of_nonneg hn]
      simpa using congrArg (fun z : ℤ => (z : κ)) h
    rw [hcast]
    push_cast
    ring
  · by_cases hn1 : n = -1
    · subst n
      simp
    · have hlt : n + 1 < 0 := by omega
      simp [hn, hlt]

private theorem derivative_single_one (κ : Type) [Field κ] :
    LaurentSeries.derivative κ (HahnSeries.single (1 : ℤ) (1 : κ)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

private theorem positive_order_root_exists (κ : Type) [Field κ]
    (π a : LaurentSeries κ) (hπ : π.order = 1)
    (ha : 0 ≤ a.order) (n : ℕ) (hn : 0 < n)
    (hunit : IsUnit (n :
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring)) :
    ∃ b : LaurentSeries κ, b ^ n = 1 + π * a ^ n := by
  by_cases ha0 : a = 0
  · exact ⟨1, by simp [ha0, zero_pow (by omega : n ≠ 0)]⟩
  let v : Valuation (LaurentSeries κ) ℤᵐ⁰ := Valued.v
  let q : LaurentSeries κ := π * a ^ n
  have hqord : 1 ≤ q.order := by
    have hπ0 : π ≠ 0 := by
      intro hz
      simpa [hz] using hπ
    change 1 ≤ (π * a ^ n).order
    rw [HahnSeries.order_mul hπ0 (pow_ne_zero n ha0), hπ,
      HahnSeries.order_pow]
    simp only [nsmul_eq_mul]
    nlinarith
  have hqv : v q ≤ WithZero.exp (-1 : ℤ) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero κ).2
    intro j hj
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj hqord)
  have hqint : v q ≤ 1 := le_trans hqv (by decide)
  let qint : v.valuationSubring := ⟨q, hqint⟩
  have hqmax : qint ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
    apply (Valuation.mem_maximalIdeal_iff (K := LaurentSeries κ) (v := v)).2
    exact lt_of_le_of_lt hqv (by decide)
  letI : IsAdicComplete (IsLocalRing.maximalIdeal v.valuationSubring)
      v.valuationSubring :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  obtain ⟨b, hb⟩ := hensel_root_one_add v.valuationSubring
    (IsLocalRing.maximalIdeal v.valuationSubring) qint hqmax n hn hunit
  exact ⟨b, congrArg Subtype.val hb⟩

private theorem residue_derivative_zero (κ : Type) [Field κ]
    (g : LaurentSeries κ) : (LaurentSeries.derivative κ g).coeff (-1) = 0 := by
  simp [LaurentSeries.derivative_apply]

private theorem derivative_uniformizer_order (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1) :
    (LaurentSeries.derivative κ π).order = 0 := by
  have hc : (LaurentSeries.derivative κ π).coeff 0 = π.coeff 1 := by
    simp [LaurentSeries.derivative_apply]
  have hp : π.coeff 1 ≠ 0 := by
    rw [← hπ]
    exact (HahnSeries.coeff_order_eq_zero).not.mpr (by
      intro hz
      simpa [hz] using hπ)
  have hd : LaurentSeries.derivative κ π ≠ 0 := by
    intro hz
    simpa [hz] using hc.trans_ne hp
  have hle : (LaurentSeries.derivative κ π).order ≤ 0 := by
    exact HahnSeries.order_le_of_coeff_ne_zero (hc.trans_ne hp)
  have hge : 0 ≤ (LaurentSeries.derivative κ π).order := by
    by_contra hn
    have hn' : (LaurentSeries.derivative κ π).order < 0 := by omega
    have hlt : (LaurentSeries.derivative κ π).order + (1 : ℤ) < π.order := by
      rw [hπ]
      omega
    have hz' : π.coeff ((LaurentSeries.derivative κ π).order + 1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order hlt
    have hz : (LaurentSeries.derivative κ π).coeff
        (LaurentSeries.derivative κ π).order = 0 := by
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
      have hz'' : π.coeff (HahnSeries.order ((LaurentSeries.hasseDeriv κ 1) π) + 1) = 0 := by
        simpa only [LaurentSeries.derivative_apply] using hz'
      have hz''' : π.coeff (HahnSeries.order ((LaurentSeries.hasseDeriv κ 1) π) +
          ((1 : ℕ) : ℤ)) = 0 := by simpa using hz''
      rw [hz''', smul_zero]
    exact hd (HahnSeries.coeff_order_eq_zero.mp hz)
  omega

private theorem residue_log_uniformizer (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1) :
    (π⁻¹ * LaurentSeries.derivative κ π).coeff (-1) = 1 := by
  have hπ0 : π ≠ 0 := by
    intro hz
    simpa [hz] using hπ
  have hinv : π⁻¹ ≠ 0 := inv_ne_zero hπ0
  have hdi : (LaurentSeries.derivative κ π).order = 0 :=
    derivative_uniformizer_order κ π hπ
  have hder0 : (LaurentSeries.derivative κ π).coeff 0 = π.coeff 1 := by
    simp [LaurentSeries.derivative_apply]
  have horder : (π⁻¹).order = -1 := by
    have h := HahnSeries.order_mul hinv hπ0
    rw [inv_mul_cancel₀ hπ0, HahnSeries.order_one, hπ] at h
    omega
  have hleft : (π⁻¹ * LaurentSeries.derivative κ π).coeff (-1) =
      (π⁻¹).coeff (-1) * (LaurentSeries.derivative κ π).coeff 0 := by
    have h := HahnSeries.coeff_mul_order_add_order π⁻¹ (LaurentSeries.derivative κ π)
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, horder, hdi] at h
    simpa [horder, hdi] using h
  have hright : (π⁻¹).coeff (-1) * π.coeff 1 = 1 := by
    have h := HahnSeries.coeff_mul_order_add_order π⁻¹ π
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, horder, hπ] at h
    simpa [horder, hπ, inv_mul_cancel₀ hπ0] using h.symm
  rw [hleft, hder0]
  exact hright

private def euler (κ : Type) [Field κ] (f : LaurentSeries κ) : LaurentSeries κ :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => (n : κ) * f.coeff n) <| by
    refine ⟨f.order, ?_⟩
    intro n hn
    apply HahnSeries.order_le_of_coeff_ne_zero
    intro hz
    exact hn (by simp [hz])

private theorem euler_coeff (κ : Type) [Field κ] (f : LaurentSeries κ) (n : ℤ) :
    (euler κ f).coeff n = (n : κ) * f.coeff n := rfl

private theorem euler_support (κ : Type) [Field κ] (f : LaurentSeries κ) :
    (euler κ f).support ⊆ f.support := by
  intro n hn
  by_contra hf
  have hz : f.coeff n = 0 := by simpa using hf
  exact hn (by simp [euler_coeff, hz])


private theorem euler_mul (κ : Type) [Field κ] (f g : LaurentSeries κ) :
    euler κ (f * g) = euler κ f * g + f * euler κ g := by
  ext n
  rw [euler_coeff, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_left' f.isPWO_support (euler_support κ f),
    HahnSeries.coeff_mul_right' g.isPWO_support (euler_support κ g),
    HahnSeries.coeff_mul]
  simp only [euler_coeff]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = n :=
    (Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 hij)).2.2
  rw [← hsum]
  push_cast
  ring

private theorem derivative_eq_euler (κ : Type) [Field κ] (f : LaurentSeries κ) :
    LaurentSeries.derivative κ f = HahnSeries.single (-1) (1 : κ) * euler κ f := by
  ext n
  rw [HahnSeries.coeff_single_mul, one_mul, euler_coeff,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [sub_neg_eq_add]
  rw [Ring.choose_one_right]
  simp only [zsmul_eq_mul]
  ring

private theorem derivative_mul (κ : Type) [Field κ] (f g : LaurentSeries κ) :
    LaurentSeries.derivative κ (f * g) =
      LaurentSeries.derivative κ f * g + f * LaurentSeries.derivative κ g := by
  rw [derivative_eq_euler, euler_mul, derivative_eq_euler, derivative_eq_euler]
  ring

private theorem derivative_uniformizer_via_powerSeries (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1) :
    LaurentSeries.derivative κ π =
      ((π.powerSeriesPart : PowerSeries κ) : LaurentSeries κ) +
        HahnSeries.single (1 : ℤ) (1 : κ) *
          ((PowerSeries.derivative κ π.powerSeriesPart : PowerSeries κ) :
            LaurentSeries κ) := by
  have hfactor : HahnSeries.single (1 : ℤ) (1 : κ) *
      (π.powerSeriesPart : LaurentSeries κ) = π := by
    simpa [hπ] using π.single_order_mul_powerSeriesPart
  conv_lhs => rw [← hfactor]
  rw [derivative_mul, derivative_single_one,
    derivative_coe_powerSeries]
  ring

private theorem derivative_C (κ : Type) [Field κ] (c : κ) :
    LaurentSeries.derivative κ (HahnSeries.C c : LaurentSeries κ) = 0 := by
  rw [HahnSeries.C_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single]
  simp

private theorem derivative_one (κ : Type) [Field κ] :
    LaurentSeries.derivative κ (1 : LaurentSeries κ) = 0 := by
  have h := derivative_mul κ (1 : LaurentSeries κ) 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

private theorem derivative_pow_succ (κ : Type) [Field κ]
    (f : LaurentSeries κ) (n : ℕ) :
    LaurentSeries.derivative κ (f ^ (n + 1)) =
      (n + 1 : LaurentSeries κ) * f ^ n * LaurentSeries.derivative κ f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ,
        derivative_mul, ih]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private theorem derivative_inv (κ : Type) [Field κ]
    (f : LaurentSeries κ) (hf : f ≠ 0) :
    LaurentSeries.derivative κ f⁻¹ =
      -(f⁻¹ ^ 2 * LaurentSeries.derivative κ f) := by
  have h := derivative_mul κ f f⁻¹
  rw [mul_inv_cancel₀ hf, derivative_one] at h
  have hh : f * LaurentSeries.derivative κ f⁻¹ =
      -(LaurentSeries.derivative κ f * f⁻¹) := by
    linear_combination -h
  calc
    LaurentSeries.derivative κ f⁻¹ =
        f⁻¹ * (f * LaurentSeries.derivative κ f⁻¹) := by
      rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
    _ = -(f⁻¹ ^ 2 * LaurentSeries.derivative κ f) := by
      rw [hh]
      ring

private theorem residue_negative_power_normalized (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (hc : π.coeff 1 = 1) (m : ℕ) (hm : 0 < m) :
    ((π⁻¹) ^ (m + 1) * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
  let w : PowerSeries κ := π.powerSeriesPart
  let v : PowerSeries κ := PowerSeries.invOfUnit w 1
  have hw : PowerSeries.constantCoeff w = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [w, hπ] using hc
  have hwv : w * v = 1 := PowerSeries.mul_invOfUnit w 1 hw
  have hvinv : (v : LaurentSeries κ) = (w : LaurentSeries κ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← PowerSeries.coe_mul, hwv, PowerSeries.coe_one]
  let X : LaurentSeries κ := HahnSeries.single (1 : ℤ) (1 : κ)
  have hfactor : π = X * (w : LaurentSeries κ) := by
    simpa [X, w, hπ] using π.single_order_mul_powerSeriesPart.symm
  have hD : LaurentSeries.derivative κ π =
      ((w + PowerSeries.X * PowerSeries.derivative κ w : PowerSeries κ) :
        LaurentSeries κ) := by
    rw [derivative_uniformizer_via_powerSeries κ π hπ]
    simp only [w, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X]
  have hpower : (π⁻¹) ^ (m + 1) * LaurentSeries.derivative κ π =
      (X⁻¹) ^ (m + 1) *
        (((v ^ (m + 1) *
          (w + PowerSeries.X * PowerSeries.derivative κ w)) : PowerSeries κ) :
          LaurentSeries κ) := by
    rw [hD, hfactor, mul_inv_rev, ← hvinv]
    simp only [PowerSeries.coe_mul, PowerSeries.coe_pow]
    rw [mul_pow]
    ring
  rw [hpower]
  have hXpow : (X⁻¹) ^ (m + 1) =
      HahnSeries.single (-(m + 1 : ℤ)) (1 : κ) := by
    simp [X, HahnSeries.inv_single, HahnSeries.single_pow, nsmul_eq_mul]
  rw [hXpow, HahnSeries.coeff_single_mul]
  have hzero : (((v ^ (m + 1) *
      (w + PowerSeries.X * PowerSeries.derivative κ w) : PowerSeries κ) :
      LaurentSeries κ)).coeff (m : ℤ) = 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact powerSeries_residue_identity κ w hw m hm
  simpa only [one_mul, show (-1 : ℤ) - (-(m + 1 : ℤ)) = (m : ℤ) by omega] using hzero

private theorem residue_negative_power_all (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (m : ℕ) (hm : 0 < m) :
    ((π⁻¹) ^ (m + 1) * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
  let c : κ := π.coeff 1
  have hπ0 : π ≠ 0 := by
    intro hz
    simpa [hz] using hπ
  have hc0 : c ≠ 0 := by
    have hh : π.coeff π.order ≠ 0 :=
      (HahnSeries.coeff_order_eq_zero).not.mpr hπ0
    simpa [c, hπ] using hh
  let ρ : LaurentSeries κ := HahnSeries.C c⁻¹ * π
  have hρorder : ρ.order = 1 := by
    change (HahnSeries.C c⁻¹ * π).order = 1
    rw [HahnSeries.order_mul (HahnSeries.C_ne_zero (inv_ne_zero hc0)) hπ0,
      HahnSeries.order_C, hπ]
    omega
  have hρcoeff : ρ.coeff 1 = 1 := by
    simp [ρ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, c, inv_mul_cancel₀ hc0]
  have hπfactor : π = HahnSeries.C c * ρ := by
    change π = HahnSeries.C c * (HahnSeries.C c⁻¹ * π)
    rw [← mul_assoc]
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, mul_inv_cancel₀ hc0]
  have hder : LaurentSeries.derivative κ π =
      HahnSeries.C c * LaurentSeries.derivative κ ρ := by
    conv_lhs => rw [hπfactor]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
  have hCunit : (HahnSeries.C c : LaurentSeries κ) * HahnSeries.C c⁻¹ = 1 := by
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, mul_inv_cancel₀ hc0]
  have hCunit' : (HahnSeries.C c⁻¹ : LaurentSeries κ) * HahnSeries.C c = 1 := by
    rw [mul_comm]
    exact hCunit
  have hinvC : (HahnSeries.C c : LaurentSeries κ)⁻¹ = HahnSeries.C c⁻¹ :=
    inv_eq_of_mul_eq_one_right hCunit
  have hcalc : (π⁻¹) ^ (m + 1) * LaurentSeries.derivative κ π =
      (HahnSeries.C c⁻¹ : LaurentSeries κ) ^ m *
        ((ρ⁻¹) ^ (m + 1) * LaurentSeries.derivative κ ρ) := by
    rw [hder, hπfactor, mul_inv_rev, hinvC, mul_pow, pow_succ]
    calc
      _ = (HahnSeries.C c⁻¹ : LaurentSeries κ) ^ m *
          ((HahnSeries.C c⁻¹ * HahnSeries.C c) *
            ((ρ⁻¹) ^ (m + 1) * LaurentSeries.derivative κ ρ)) := by ring
      _ = _ := by rw [hCunit']; ring
  rw [hcalc]
  have hzero := residue_negative_power_normalized κ ρ hρorder hρcoeff m hm
  have hCpow : (HahnSeries.C c⁻¹ : LaurentSeries κ) ^ m =
      HahnSeries.C ((c⁻¹) ^ m) := by
    simp [HahnSeries.C_apply, HahnSeries.single_pow]
  rw [hCpow, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rw [hzero, smul_zero]

private theorem residue_nonnegative_power (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1) (n : ℕ) :
    (π ^ n * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
  have hπ0 : π ≠ 0 := by
    intro hz
    simpa [hz] using hπ
  have hπ1 : π.coeff 1 ≠ 0 := by
    rw [← hπ]
    exact (HahnSeries.coeff_order_eq_zero).not.mpr hπ0
  have hder0 : LaurentSeries.derivative κ π ≠ 0 := by
    intro hz
    have hc : (LaurentSeries.derivative κ π).coeff 0 = π.coeff 1 := by
      simp [LaurentSeries.derivative_apply]
    exact hπ1 (by simpa [hz] using hc.symm)
  have horder : (π ^ n * LaurentSeries.derivative κ π).order = n := by
    rw [HahnSeries.order_mul (pow_ne_zero n hπ0) hder0,
      HahnSeries.order_pow, hπ, derivative_uniformizer_order κ π hπ]
    simp
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [horder]
  omega

private theorem residue_negative_power_of_nonzero (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π ≠ 0) (m : ℕ) (hm : (m + 1 : κ) ≠ 0) :
    ((π⁻¹) ^ (m + 2) * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
  have h := derivative_pow_succ κ π⁻¹ m
  rw [derivative_inv κ π hπ] at h
  have h' : LaurentSeries.derivative κ ((π⁻¹) ^ (m + 1)) =
      -((m + 1 : LaurentSeries κ) * ((π⁻¹) ^ (m + 2) *
        LaurentSeries.derivative κ π)) := by
    calc
      _ = (m + 1 : LaurentSeries κ) * (π⁻¹) ^ m *
          (-(π⁻¹ ^ 2 * LaurentSeries.derivative κ π)) := h
      _ = _ := by ring
  have hc := congrArg (fun x : LaurentSeries κ => x.coeff (-1)) h'
  dsimp only at hc
  rw [residue_derivative_zero] at hc
  simp only [HahnSeries.coeff_neg] at hc
  have hcast : ((m : LaurentSeries κ) + 1) = ((m + 1 : ℕ) : LaurentSeries κ) := by
    norm_cast
  rw [hcast, ← nsmul_eq_mul, HahnSeries.coeff_nsmul] at hc
  simp only [Pi.smul_apply, nsmul_eq_mul] at hc
  have hc' : (m + 1 : κ) *
      (π⁻¹ ^ (m + 2) * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using neg_eq_zero.mp hc.symm
  exact (mul_eq_zero.mp hc').resolve_left hm

private theorem residue_integration_by_parts (κ : Type) [Field κ]
    (f g : LaurentSeries κ) :
    (f * LaurentSeries.derivative κ g).coeff (-1) =
      -(LaurentSeries.derivative κ f * g).coeff (-1) := by
  have h := residue_derivative_zero κ (f * g)
  rw [derivative_mul, HahnSeries.coeff_add] at h
  linear_combination h

private theorem negative_order_root_obstruction (κ : Type) [Field κ]
    (π a b : LaurentSeries κ) (hπ : π.order = 1) (n : ℕ) (hn : 2 ≤ n)
    (ha : a.order < 0)
    (hab : b ^ n = 1 + π * a ^ n) : False := by
  have ha0 : a ≠ 0 := by
    intro hz
    simpa [hz] using ha
  have hπ0 : π ≠ 0 := by
    intro hz
    simpa [hz] using hπ
  have hqorder : (π * a ^ n).order = 1 + (n : ℤ) * a.order := by
    rw [HahnSeries.order_mul hπ0 (pow_ne_zero n ha0), hπ,
      HahnSeries.order_pow]
    simp
  have hqneg : (π * a ^ n).order < 0 := by
    rw [hqorder]
    have hneg : a.order ≤ -1 := by omega
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hsum : (1 + π * a ^ n).order = (π * a ^ n).order := by
    have hq0 : π * a ^ n ≠ 0 := mul_ne_zero hπ0 (pow_ne_zero n ha0)
    have hlt : (π * a ^ n).orderTop < (1 : LaurentSeries κ).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hq0,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (one_ne_zero), HahnSeries.order_one]
      exact_mod_cast hqneg
    have h := HahnSeries.orderTop_add_eq_right hlt
    have hs0 : 1 + π * a ^ n ≠ 0 := by
      intro hz
      rw [hz, HahnSeries.orderTop_zero] at h
      exact (HahnSeries.orderTop_ne_top.mpr hq0) h.symm
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hq0] at h
    exact_mod_cast h
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : n ≠ 0)] at hab
    have hs := hsum
    rw [← hab, HahnSeries.order_zero] at hs
    omega
  have hporder : (b ^ n).order = (n : ℤ) * b.order := by
    rw [HahnSeries.order_pow]
    simp
  rw [hab, hsum, hqorder] at hporder
  have hdvd : (n : ℤ) ∣ 1 := by
    refine ⟨b.order - a.order, ?_⟩
    nlinarith [hporder]
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hdvd
  exact (by omega : ¬ (n : ℤ) ≤ 1) hle

private theorem algEquiv_preserves_nonnegative_order_of_unit (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (n : ℕ) (hn : 2 ≤ n)
    (hunit : IsUnit (n :
      (Valued.v : Valuation (LaurentSeries κ) ℤᵐ⁰).valuationSubring))
    (a : LaurentSeries κ) (ha : 0 ≤ a.order) :
    0 ≤ (σ a).order := by
  obtain ⟨b, hb⟩ := positive_order_root_exists κ
    (HahnSeries.single (1 : ℤ) (1 : κ)) a
    (HahnSeries.order_single one_ne_zero) ha n (by omega) hunit
  by_contra hneg
  have hneg' : (σ a).order < 0 := by omega
  apply negative_order_root_obstruction κ π (σ a) (σ b) hπ n hn hneg'
  calc
    (σ b) ^ n = σ (b ^ n) := (map_pow σ b n).symm
    _ = σ (1 + HahnSeries.single (1 : ℤ) (1 : κ) * a ^ n) := by rw [hb]
    _ = 1 + π * (σ a) ^ n := by simp [hσX]

private theorem algEquiv_preserves_nonnegative_order (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (a : LaurentSeries κ) (ha : 0 ≤ a.order) :
    0 ≤ (σ a).order := by
  obtain ⟨n, hn, hu⟩ := exists_unit_exponent κ
  exact algEquiv_preserves_nonnegative_order_of_unit κ π hπ σ hσX n hn hu a ha

private theorem algEquiv_preserves_order_lower_bound (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (f : LaurentSeries κ) (N : ℕ) (hf : (N : ℤ) ≤ f.order) :
    (N : ℤ) ≤ (σ f).order := by
  by_cases hf0 : f = 0
  · simp [hf0, HahnSeries.order_zero] at hf ⊢
    omega
  let X : LaurentSeries κ := HahnSeries.single (1 : ℤ) (1 : κ)
  have hX0 : X ≠ 0 := by simp [X]
  let g : LaurentSeries κ := (X⁻¹) ^ N * f
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero N (inv_ne_zero hX0)) hf0
  have hgo : g.order = -(N : ℤ) + f.order := by
    change ((X⁻¹) ^ N * f).order = _
    rw [HahnSeries.order_mul (pow_ne_zero N (inv_ne_zero hX0)) hf0,
      HahnSeries.order_pow, HahnSeries.inv_single]
    simp [X, HahnSeries.order_single, nsmul_eq_mul]
  have hgord : 0 ≤ g.order := by rw [hgo]; omega
  have hσgord := algEquiv_preserves_nonnegative_order κ π hπ σ hσX g hgord
  have hfactor : f = X ^ N * g := by
    change f = X ^ N * ((X⁻¹) ^ N * f)
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hX0), one_mul]
  have hπ0 : π ≠ 0 := by
    intro hz
    simpa [hz] using hπ
  have hσg0 : σ g ≠ 0 := (map_ne_zero σ).mpr hg0
  have horderfactor : (σ (X ^ N * g)).order =
      (N : ℤ) + (σ g).order := by
    have hσX' : σ X = π := hσX
    conv_lhs => rw [map_mul, map_pow, hσX']
    rw [HahnSeries.order_mul (pow_ne_zero N hπ0) hσg0,
      HahnSeries.order_pow, hπ]
    simp [nsmul_eq_mul]
  calc
    (N : ℤ) ≤ (N : ℤ) + (σ g).order := by omega
    _ = (σ (X ^ N * g)).order := horderfactor.symm
    _ = (σ f).order := congrArg (fun x : LaurentSeries κ => (σ x).order) hfactor.symm

private theorem residue_high_order_after_change (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (f : LaurentSeries κ) (hf : 1 ≤ f.order) :
    (σ f * LaurentSeries.derivative κ π).coeff (-1) = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  have hσf0 : σ f ≠ 0 := (map_ne_zero σ).mpr hf0
  have hσfo : 1 ≤ (σ f).order :=
    algEquiv_preserves_order_lower_bound κ π hπ σ hσX f 1 hf
  have hπd0 : LaurentSeries.derivative κ π ≠ 0 := by
    intro hz
    have hp : π.coeff 1 ≠ 0 := by
      rw [← hπ]
      exact (HahnSeries.coeff_order_eq_zero).not.mpr (by
        intro hzero
        simpa [hzero] using hπ)
    have hc : (LaurentSeries.derivative κ π).coeff 0 = π.coeff 1 := by
      simp [LaurentSeries.derivative_apply]
    exact hp (by simpa [hz] using hc.symm)
  have hdord := derivative_uniformizer_order κ π hπ
  have horder : 1 ≤ (σ f * LaurentSeries.derivative κ π).order := by
    rw [HahnSeries.order_mul hσf0 hπd0, hdord]
    omega
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega : (-1 : ℤ) <
    (σ f * LaurentSeries.derivative κ π).order)

private theorem truncLT_one_tail_order (κ : Type) [Field κ]
    (f : LaurentSeries κ) :
    f - HahnSeries.truncLT (1 : ℤ) f = 0 ∨
      1 ≤ (f - HahnSeries.truncLT (1 : ℤ) f).order := by
  let t := f - HahnSeries.truncLT (1 : ℤ) f
  by_cases ht : t = 0
  · exact Or.inl ht
  right
  apply (HahnSeries.le_order_iff_forall ht).2
  intro j hj
  simp [t, HahnSeries.coeff_sub, HahnSeries.coeff_truncLT_of_lt hj]

private theorem truncLT_one_finite (κ : Type) [Field κ]
    (f : LaurentSeries κ) :
    (HahnSeries.truncLT (1 : ℤ) f).support.Finite := by
  apply (Set.finite_Icc f.order 0).subset
  intro j hj
  have hj' : j ∈ f.support ∧ j < (1 : ℤ) := by
    simpa [HahnSeries.support_truncLT] using hj
  exact ⟨HahnSeries.order_le_of_coeff_ne_zero (by simpa using hj'.1), by omega⟩

private theorem finite_support_sum (κ : Type) [Field κ]
    (f : LaurentSeries κ) (hf : f.support.Finite) :
    f = ∑ j ∈ hf.toFinset, HahnSeries.single j (f.coeff j) := by
  classical
  ext i
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  have hs : (∑ j ∈ hf.toFinset, if i = j then f.coeff j else 0) =
      if i ∈ hf.toFinset then f.coeff i else 0 :=
    Finset.sum_ite_eq hf.toFinset i (fun j => f.coeff j)
  convert hs.symm using 1
  · by_cases hi : i ∈ hf.toFinset
    · simp [hi]
    · have hz : f.coeff i = 0 := by
        by_contra hne
        have hmem : i ∈ f.support := (HahnSeries.mem_support f i).2 hne
        exact hi (by simpa using hmem)
      simp [hi, hz]
  · apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> rfl

private theorem algEquiv_single_formula (κ : Type) [Field κ]
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (π : LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (j : ℤ) (a : κ) :
    σ (HahnSeries.single j a) = HahnSeries.C a * π ^ j := by
  have hC : σ (HahnSeries.C a : LaurentSeries κ) = HahnSeries.C a := by
    simpa only [← LaurentSeries.algebraMap_apply] using σ.commutes a
  have hrep : (HahnSeries.single j a : LaurentSeries κ) =
      HahnSeries.C a * (HahnSeries.single (1 : ℤ) (1 : κ)) ^ j := by
    rw [← RatFunc.single_zpow]
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single]
  rw [hrep, map_mul, map_zpow₀ σ, hC, hσX]

private theorem residue_zpow_uniformizer (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1) (j : ℤ) :
    (π ^ j * LaurentSeries.derivative κ π).coeff (-1) =
      if j = -1 then 1 else 0 := by
  cases j with
  | ofNat n =>
      have h := residue_nonnegative_power κ π hπ n
      simpa [zpow_natCast] using h
  | negSucc n =>
      cases n with
      | zero =>
          simpa [zpow_negSucc] using residue_log_uniformizer κ π hπ
      | succ m =>
          have h := residue_negative_power_all κ π hπ (m + 1) (by omega)
          have hpow : π ^ (Int.negSucc (m + 1)) = (π⁻¹) ^ (m + 2) := by
            rw [show (Int.negSucc (m + 1) : ℤ) = -((m + 2 : ℕ) : ℤ) by omega,
              zpow_neg, zpow_natCast, inv_pow]
          rw [hpow, if_neg (show (Int.negSucc (m + 1) : ℤ) ≠ -1 by omega)]
          simpa only [show m + 2 = (m + 1) + 1 by omega] using h

private theorem residue_single_change (κ : Type) [Field κ]
    (π : LaurentSeries κ) (hπ : π.order = 1)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π)
    (j : ℤ) (a : κ) :
    (σ (HahnSeries.single j a) * LaurentSeries.derivative κ π).coeff (-1) =
      (HahnSeries.single j a : LaurentSeries κ).coeff (-1) := by
  rw [algEquiv_single_formula κ σ π hσX j a, mul_assoc,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    residue_zpow_uniformizer κ π hπ j, HahnSeries.coeff_single]
  split_ifs <;> simp_all


/-- §3 Exercise 6: Let `κ` be the residue field of `K` and `π` a prime element, with
`K = κ((π))`. Let `d : K → Ω¹_{K|κ}`, `f ↦ df`, be the canonical map to the
differential module. For every `f ∈ K`, `df = f'_π dπ`, where `f'_π` is the formal
derivative in the `π`-expansion. Show that for `ω = (∑_i a_i π^i) dπ`, the residue
`Res ω := a_{-1}` does not depend on the choice of prime element `π`.
CONCRETE MODEL: we realise `K = κ((X))` as `LaurentSeries κ`, with the *genuine* formal
derivative `d = LaurentSeries.derivative κ` (a κ-derivation: it kills constants, `d c = 0`,
and the residue of an exact form vanishes, `Res (d h) := (d h).coeff (-1) = 0` for every
`h`) and the residue of a Laurent series taken as its `(-1)`-coefficient. A change of prime
element is a change of coordinate `X ↦ π'` (with `π'` of order `1`, i.e. a genuine
uniformiser), realised by the κ-algebra automorphism `σ` with `σ X = π'` — the
"re-expansion in `π'`" map — obeying the chain rule `d (σ g) = (σ (d g)) · (d π')`. Writing
the differential `ω` by its `π'`-density `f'` (so `ω = f' dπ'` and `Res_{π'} ω = f'.coeff (-1)`),
its `X`-density is `σ f' · dπ'`, and uniformiser-independence of the residue is the classical
change-of-variables identity `Res_X ω = Res_{π'} ω`, i.e. `(σ f' · dπ').coeff (-1) = f'.coeff (-1)`.
This is genuinely entailed — the chain rule together with `σ X = π'` forces `σ` to be the
substitution by `π'`, so the equality is the residue theorem — and non-trivial (it is a real
cancellation of coefficients, not `rfl`); it carries no hypothesis of the form `res = Res`. -/
theorem exercise_3_6
    (κ : Type) [Field κ]
    -- second prime element `π'` and the "re-expand in `π'`" change of coordinate `σ : X ↦ π'`:
    (π' : LaurentSeries κ)
    (hπ' : π'.order = 1)                                   -- `π'` is a prime element (order `1`)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)            -- the change of uniformiser
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π')     -- `σ` sends the standard uniformiser `X` to `π'`
    (hchain : ∀ g : LaurentSeries κ,                       -- chain rule `d(g∘π') = (dg∘π')·dπ'`
        LaurentSeries.derivative κ (σ g)
          = σ (LaurentSeries.derivative κ g) * LaurentSeries.derivative κ π')
    (f' : LaurentSeries κ) :                               -- the `π'`-density of the differential `ω`
    -- residue computed in the `X`-coordinate equals residue computed in the `π'`-coordinate:
    (σ f' * LaurentSeries.derivative κ π').coeff (-1) = f'.coeff (-1) := by
  let t : LaurentSeries κ := HahnSeries.truncLT (1 : ℤ) f'
  let r : LaurentSeries κ := f' - t
  have hdecomp : f' = t + r := by dsimp [r]; abel
  have htail : r = 0 ∨ 1 ≤ r.order :=
    truncLT_one_tail_order κ f'
  have htailcoeff : r.coeff (-1) = 0 := by
    rcases htail with hz | ho
    · simp [hz]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have htailres : (σ r * LaurentSeries.derivative κ π').coeff (-1) = 0 := by
    rcases htail with hz | ho
    · simp [hz]
    · exact residue_high_order_after_change κ π' hπ' σ hσX r ho
  have htfinite : t.support.Finite := truncLT_one_finite κ f'
  have htres : (σ t * LaurentSeries.derivative κ π').coeff (-1) =
      t.coeff (-1) := by
    rw [finite_support_sum κ t htfinite]
    simp only [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact residue_single_change κ π' hπ' σ hσX j (t.coeff j)
  calc
    (σ f' * LaurentSeries.derivative κ π').coeff (-1) =
        (σ (t + r) * LaurentSeries.derivative κ π').coeff (-1) := by rw [hdecomp]
    _ = t.coeff (-1) := by
      rw [map_add, add_mul, HahnSeries.coeff_add, htres, htailres, add_zero]
    _ = f'.coeff (-1) := by
      rw [hdecomp, HahnSeries.coeff_add, htailcoeff, add_zero]

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex6
