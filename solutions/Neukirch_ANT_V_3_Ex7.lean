/- @problem
id:          NT-0345
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex7.lean
status:      in-review
targets:     exercise_3_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/354
upstream:
reviewed_by:
defects:     pre-repair convention defect fixed 2026-10-22 (commit c924462a4e):
             length-1 symbol flipped to arithmetic normalization; statement
             text unchanged. See metadata/NT-0345-source-audit.md.
-/
import Mathlib
import Common.LocalField.ScalarArtinSchreierSymbol

set_option autoImplicit false


/-! ### Inlined from `.workspace/tmp/NT0345R5Cartier.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5Cartier

/-! Round 5: prove Cartier for logarithmic derivatives by splitting finite
polynomial approximations over an algebraic closure. -/

namespace NT0345R5Cartier

noncomputable section
set_option linter.unusedSectionVars false

variable {k : Type*} [Field k]

def elog (f : PowerSeries k) : PowerSeries k :=
  PowerSeries.X * PowerSeries.derivative k f * f⁻¹

lemma elog_mul (f g : PowerSeries k)
    (hf : PowerSeries.constantCoeff f ≠ 0)
    (hg : PowerSeries.constantCoeff g ≠ 0) :
    elog (f * g) = elog f + elog g := by
  unfold elog
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  have hff := PowerSeries.mul_inv_cancel f hf
  have hgg := PowerSeries.mul_inv_cancel g hg
  calc
    PowerSeries.X * (f * PowerSeries.derivative k g +
        g * PowerSeries.derivative k f) * (g⁻¹ * f⁻¹) =
      (PowerSeries.X * PowerSeries.derivative k f * f⁻¹) * (g * g⁻¹) +
      (PowerSeries.X * PowerSeries.derivative k g * g⁻¹) * (f * f⁻¹) := by ring
    _ = _ := by rw [hff, hgg]; ring

lemma elog_C (c : k) : elog (PowerSeries.C c) = 0 := by
  simp [elog]

lemma inv_X_sub_C (r : k) (hr : r ≠ 0) :
    (PowerSeries.X - PowerSeries.C r)⁻¹ =
      PowerSeries.mk (fun n => -(r⁻¹ ^ (n + 1))) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hr)).2
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_mul, inv_mul_cancel₀ hr]
  | succ n =>
    rw [mul_sub, map_sub]
    rw [mul_comm _ PowerSeries.X]
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, pow_succ,
      mul_assoc, inv_mul_cancel₀ hr]
    ring

lemma coeff_elog_X_sub_C (r : k) (hr : r ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (elog (PowerSeries.X - PowerSeries.C r)) =
      if n = 0 then 0 else -(r⁻¹ ^ n) := by
  simp only [elog, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_C,
    sub_zero, mul_one, inv_X_sub_C r hr]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

def IsCartier (g : PowerSeries k) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff (p * n) g = (PowerSeries.coeff n g) ^ p

lemma isCartier_zero : IsCartier (p := p) (0 : PowerSeries k) := by
  intro n
  simp [Nat.Prime.ne_zero (Fact.out : p.Prime)]

lemma IsCartier.add {f g : PowerSeries k}
    (hf : IsCartier (p := p) f) (hg : IsCartier (p := p) g) :
    IsCartier (p := p) (f + g) := by
  intro n
  rw [map_add, map_add, hf n, hg n, add_pow_char]

lemma isCartier_elog_X_sub_C (r : k) (hr : r ≠ 0) :
    IsCartier (p := p) (elog (PowerSeries.X - PowerSeries.C r)) := by
  intro n
  rw [coeff_elog_X_sub_C r hr, coeff_elog_X_sub_C r hr]
  by_cases hn : n = 0
  · simp [hn, Nat.Prime.ne_zero (Fact.out : p.Prime)]
  · have hpn : p * n ≠ 0 := mul_ne_zero (Fact.out : p.Prime).ne_zero hn
    rw [if_neg hpn, if_neg hn]
    change -(r⁻¹ ^ (p * n)) = (frobenius k p) (-(r⁻¹ ^ n))
    rw [map_neg]
    change -(r⁻¹ ^ (p * n)) = -((r⁻¹ ^ n) ^ p)
    rw [← pow_mul, Nat.mul_comm p n]

lemma coeff_inv_congr (n : ℕ) (f g : PowerSeries k)
    (h : ∀ i ≤ n, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff n f⁻¹ = PowerSeries.coeff n g⁻¹ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g :=
      by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
        h 0 (Nat.zero_le _)
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv, h0]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      congr 1
      apply Finset.sum_congr rfl
      intro ij hij
      by_cases hj : ij.2 < n
      · rw [if_pos hj, if_pos hj, h ij.1 (Finset.antidiagonal.fst_le hij)]
        rw [ih ij.2 hj (fun i hi => h i (hi.trans hj.le))]
      · simp [hj]

lemma coeff_elog_congr (n : ℕ) (f g : PowerSeries k)
    (h : ∀ i ≤ n, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff n (elog f) = PowerSeries.coeff n (elog g) := by
  cases n with
  | zero => simp [elog, mul_assoc]
  | succ n =>
    rw [elog, elog, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      h (ij.1 + 1) (by have := Finset.antidiagonal.fst_le hij; omega),
      coeff_inv_congr ij.2 f g (fun i hi =>
        h i (by have := Finset.antidiagonal.snd_le hij; omega))]

lemma isCartier_elog_of_splits (f : Polynomial k) (hf : f.Splits)
    (h0 : f.coeff 0 ≠ 0) : IsCartier (p := p) (elog (f : PowerSeries k)) := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨c, rfl⟩ | ⟨r, rfl⟩
    · simpa [elog_C] using (isCartier_zero (k := k) (p := p))
    · have hr : r ≠ 0 := by simpa using h0
      convert isCartier_elog_X_sub_C (p := p) (-r) (neg_ne_zero.mpr hr) using 1 <;>
        simp
  | one => simpa [elog] using (isCartier_zero (k := k) (p := p))
  | mul f g _ _ hf hg =>
    have hfg : f.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 := by
      simpa [Polynomial.mul_coeff_zero] using h0
    rw [Polynomial.coe_mul, elog_mul _ _ (by simpa using hfg.1) (by simpa using hfg.2)]
    exact (hf hfg.1).add (hg hfg.2)

lemma map_derivative {l : Type*} [Field l] (ι : k →+* l) (f : PowerSeries k) :
    PowerSeries.map ι (PowerSeries.derivative k f) =
      PowerSeries.derivative l (PowerSeries.map ι f) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

lemma map_inv {l : Type*} [Field l] (ι : k →+* l) (f : PowerSeries k)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map ι f⁻¹ = (PowerSeries.map ι f)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by
    change ι (PowerSeries.constantCoeff f) ≠ 0
    exact (map_ne_zero ι).2 hf)).2
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

lemma map_elog {l : Type*} [Field l] (ι : k →+* l) (f : PowerSeries k)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map ι (elog f) = elog (PowerSeries.map ι f) := by
  simp only [elog, map_mul, PowerSeries.map_X, map_derivative, map_inv ι f hf]

lemma isCartier_elog_polynomial (f : Polynomial k) (h0 : f.coeff 0 ≠ 0) :
    IsCartier (p := p) (elog (f : PowerSeries k)) := by
  let ι := algebraMap k (AlgebraicClosure k)
  have hmap0 : (f.map ι).coeff 0 ≠ 0 := by
    simpa using (map_ne_zero ι).2 h0
  have hcart := isCartier_elog_of_splits (p := p) (f.map ι)
    (IsAlgClosed.splits _) hmap0
  intro n
  apply ι.injective
  rw [map_pow]
  have hmap : PowerSeries.map ι (f : PowerSeries k) =
      (f.map ι : PowerSeries (AlgebraicClosure k)) := by
    ext i
    simp [PowerSeries.coeff_map]
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
    map_elog ι _ (by simpa using h0), hmap]
  exact hcart n

/-- Cartier's logarithmic-derivative coefficient identity, for any prime,
proved through finite polynomial approximation and splitting. -/
theorem isCartier_elog (f : PowerSeries k) (hf : PowerSeries.constantCoeff f ≠ 0) :
    IsCartier (p := p) (elog f) := by
  intro n
  let m := p * n + 1
  let q := PowerSeries.trunc m f
  have h0 : q.coeff 0 ≠ 0 := by
    simpa [q, PowerSeries.coeff_trunc, m] using hf
  have hp : n ≤ p * n := Nat.le_mul_of_pos_left n (Fact.out : p.Prime).pos
  have hc (i : ℕ) (hi : i ≤ p * n) :
      PowerSeries.coeff i f = PowerSeries.coeff i (q : PowerSeries k) := by
    simp [q, PowerSeries.coeff_trunc, m, show i < p * n + 1 by omega]
  rw [coeff_elog_congr (p * n) f q hc,
    coeff_elog_congr n f q (fun i hi => hc i (hi.trans hp))]
  exact isCartier_elog_polynomial (p := p) q h0 n


open LeanNTBench.LocalField

local instance : CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective k (LaurentSeries k)) p

def euler (f : LaurentSeries k) : LaurentSeries k :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => (n : k) * f.coeff n) <| by
    refine ⟨f.order, ?_⟩
    intro n hn
    apply HahnSeries.order_le_of_coeff_ne_zero
    intro hz
    exact hn (by simp [hz])

lemma euler_coeff (f : LaurentSeries k) (n : ℤ) :
    (euler f).coeff n = (n : k) * f.coeff n := rfl

lemma euler_support (f : LaurentSeries k) :
    (euler f).support ⊆ f.support := by
  intro n hn
  by_contra hf
  have hz : f.coeff n = 0 := by simpa using hf
  exact hn (by simp [euler_coeff, hz])

-- The coefficientwise Leibniz proof is reused from earlier NT0345 rounds.
lemma euler_mul (f g : LaurentSeries k) :
    euler (f * g) = euler f * g + f * euler g := by
  ext n
  rw [euler_coeff, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_left' f.isPWO_support (euler_support f),
    HahnSeries.coeff_mul_right' g.isPWO_support (euler_support g),
    HahnSeries.coeff_mul]
  simp only [euler_coeff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = n :=
    (Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 hij)).2.2
  rw [← hsum]
  push_cast
  ring

lemma euler_single (n : ℤ) (c : k) :
    euler (HahnSeries.single n c) = HahnSeries.single n ((n : k) * c) := by
  ext i
  by_cases hi : i = n <;> simp [euler_coeff, HahnSeries.coeff_single, hi]

lemma euler_powerSeries (f : PowerSeries k) :
    euler (f : LaurentSeries k) =
      ((PowerSeries.X * PowerSeries.derivative k f : PowerSeries k) : LaurentSeries k) := by
  ext i
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    cases n with
    | zero =>
      rw [euler_coeff, LaurentSeries.coeff_coe_powerSeries,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_X_mul]
      simp
    | succ n =>
      rw [euler_coeff, LaurentSeries.coeff_coe_powerSeries,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring
  · rw [euler_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
      if_pos (by omega), if_pos (by omega), mul_zero]

lemma coe_powerSeries_inv (f : PowerSeries k) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : PowerSeries k) : LaurentSeries k) = (f : LaurentSeries k)⁻¹ := by
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hfL : (f : LaurentSeries k) ≠ 0 := by
    intro h
    apply hf0
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)) (by simpa using h)
  apply (mul_left_inj' hfL).mp
  rw [inv_mul_cancel₀ hfL]
  rw [← PowerSeries.coe_mul, PowerSeries.inv_mul_cancel f hf, PowerSeries.coe_one]

lemma coe_elog (f : PowerSeries k) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((elog f : PowerSeries k) : LaurentSeries k) =
      euler (f : LaurentSeries k) / (f : LaurentSeries k) := by
  rw [elog, PowerSeries.coe_mul, coe_powerSeries_inv f hf,
    euler_powerSeries, div_eq_mul_inv]

lemma powerSeriesPart_constant_ne_zero (f : LaurentSeries k) (hf : f ≠ 0) :
    PowerSeries.constantCoeff f.powerSeriesPart ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
  simpa using (HahnSeries.coeff_order_eq_zero.not).2 hf

lemma logarithmic_euler_eq (a : (LaurentSeries k)ˣ) :
    euler (a : LaurentSeries k) / (a : LaurentSeries k) =
      HahnSeries.single 0 ((a : LaurentSeries k).order : k) +
        ((elog (a : LaurentSeries k).powerSeriesPart : PowerSeries k) : LaurentSeries k) := by
  let f := (a : LaurentSeries k).powerSeriesPart
  have hf := powerSeriesPart_constant_ne_zero (a : LaurentSeries k) a.ne_zero
  rw [coe_elog _ hf]
  apply (div_eq_iff a.ne_zero).2
  conv_rhs => arg 2; rw [← (a : LaurentSeries k).single_order_mul_powerSeriesPart]
  conv_lhs => arg 1; rw [← (a : LaurentSeries k).single_order_mul_powerSeriesPart]
  rw [euler_mul, euler_single]
  have hfL : ((a : LaurentSeries k).powerSeriesPart : LaurentSeries k) ≠ 0 := by
    intro h
    apply a.ne_zero
    rw [← (a : LaurentSeries k).single_order_mul_powerSeriesPart, h, mul_zero]
  have hsingle : HahnSeries.single 0 ((a : LaurentSeries k).order : k) *
      HahnSeries.single (a : LaurentSeries k).order (1 : k) =
        HahnSeries.single (a : LaurentSeries k).order ((a : LaurentSeries k).order : k) := by
    rw [HahnSeries.single_mul_single]
    simp
  rw [add_mul, ← mul_assoc, hsingle]
  simp only [mul_one]
  field_simp
  <;> ring

lemma coeff_logarithmic_euler (a : (LaurentSeries k)ˣ) (n : ℤ) :
    (euler (a : LaurentSeries k) / (a : LaurentSeries k)).coeff ((p : ℤ) * n) =
      ((euler (a : LaurentSeries k) / (a : LaurentSeries k)).coeff n) ^ p := by
  rw [logarithmic_euler_eq]
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, add_pow_char]
  congr 1
  · by_cases hn : n = 0
    · simp only [hn, mul_zero, HahnSeries.coeff_single_same]
      exact (map_intCast (frobenius k p) (a : LaurentSeries k).order).symm
    · have hpn : (p : ℤ) * n ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hn
      simp [HahnSeries.coeff_single, hn, hpn, (Fact.out : p.Prime).ne_zero]
  · by_cases hn : 0 ≤ n
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hcast : (p : ℤ) * (i : ℤ) = (p * i : ℕ) := by push_cast; rfl
      rw [hcast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
      exact isCartier_elog _ (powerSeriesPart_constant_ne_zero _ a.ne_zero) i
    · have hpn : (p : ℤ) * n < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast (Fact.out : p.Prime).pos) (by omega)
      simp [PowerSeries.coeff_coe, hpn, show n < 0 by omega,
        (Fact.out : p.Prime).ne_zero]


lemma coeff_logarithmic_euler_neg (a : (LaurentSeries k)ˣ) (n : ℤ) (hn : n < 0) :
    (euler (a : LaurentSeries k) / (a : LaurentSeries k)).coeff n = 0 := by
  rw [logarithmic_euler_eq, HahnSeries.coeff_add, PowerSeries.coeff_coe,
    if_pos hn, add_zero, HahnSeries.coeff_single_of_ne (by omega)]

lemma coeff_zero_mul_eq_zero (f g : LaurentSeries k)
    (hf : ∀ i ≤ 0, f.coeff i = 0) (hg : ∀ j < 0, g.coeff j = 0) :
    (f * g).coeff 0 = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij0 := (Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 hij)).2.2
  by_cases hi : ij.1 ≤ 0
  · rw [hf _ hi, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma coeff_zero_mul_congr (f h g : LaurentSeries k)
    (hfh : ∀ i ≤ 0, f.coeff i = h.coeff i) (hg : ∀ j < 0, g.coeff j = 0) :
    (f * g).coeff 0 = (h * g).coeff 0 := by
  have he := coeff_zero_mul_eq_zero (f - h) g
    (fun i hi => by rw [HahnSeries.coeff_sub, hfh i hi, sub_self]) hg
  rw [sub_mul, HahnSeries.coeff_sub] at he
  exact sub_eq_zero.mp he

def principalPart (f : LaurentSeries k) : LaurentSeries k :=
  ∑ i ∈ Finset.Icc f.order 0, HahnSeries.single i (f.coeff i)

lemma coeff_principalPart (f : LaurentSeries k) (i : ℤ) (hi : i ≤ 0) :
    (principalPart f).coeff i = f.coeff i := by
  simp only [principalPart, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  by_cases hlow : f.order ≤ i
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · intro hni
      exact (hni (Finset.mem_Icc.mpr ⟨hlow, hi⟩)).elim
  · have hz : f.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hz]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)]

lemma coeff_pow_positive (f : LaurentSeries k)
    (hf : ∀ i ≤ 0, f.coeff i = 0) (m : ℕ) (hm : 0 < m) :
    ∀ i ≤ 0, (f ^ m).coeff i = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0, hm.ne']
  · have hord : 1 ≤ f.order := (HahnSeries.le_order_iff_forall hf0).2
      (fun i hi => hf i (by omega))
    intro i hi
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_pow, nsmul_eq_mul]
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith

lemma coeff_zero_pow_mul_congr (f h g : LaurentSeries k)
    (hfh : ∀ i ≤ 0, f.coeff i = h.coeff i) (hg : ∀ j < 0, g.coeff j = 0) :
    (f ^ p * g).coeff 0 = (h ^ p * g).coeff 0 := by
  have hd : ∀ i ≤ 0, (f - h).coeff i = 0 :=
    fun i hi => by rw [HahnSeries.coeff_sub, hfh i hi, sub_self]
  have he := coeff_zero_mul_eq_zero ((f - h) ^ p) g
    (coeff_pow_positive _ hd p (Fact.out : p.Prime).pos) hg
  rw [sub_pow_char, sub_mul, HahnSeries.coeff_sub] at he
  exact sub_eq_zero.mp he

theorem coeff_zero_pow_mul_log (f : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    (f ^ p * (euler (a : LaurentSeries k) / (a : LaurentSeries k))).coeff 0 =
      ((f * (euler (a : LaurentSeries k) / (a : LaurentSeries k))).coeff 0) ^ p := by
  let g := euler (a : LaurentSeries k) / (a : LaurentSeries k)
  have hg : ∀ j < 0, g.coeff j = 0 := coeff_logarithmic_euler_neg a
  have hfh : ∀ i ≤ 0, f.coeff i = (principalPart f).coeff i :=
    fun i hi => (coeff_principalPart f i hi).symm
  change (f ^ p * g).coeff 0 = ((f * g).coeff 0) ^ p
  rw [coeff_zero_pow_mul_congr f (principalPart f) g hfh hg,
    coeff_zero_mul_congr f (principalPart f) g hfh hg]
  simp only [principalPart]
  rw [sum_pow_char]
  simp only [Finset.sum_mul, HahnSeries.coeff_sum, HahnSeries.single_pow,
    HahnSeries.coeff_single_mul, nsmul_eq_mul, zero_sub]
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]
  congr 1
  change g.coeff (-((p : ℤ) * i)) = g.coeff (-i) ^ p
  rw [← mul_neg]
  exact coeff_logarithmic_euler a (-i)


-- The Laurent differentiation bridge is reused from earlier NT0345 rounds.
lemma differential_eq_euler (f : LaurentSeries k) :
    differential k f = HahnSeries.single (-1) (1 : k) * euler f := by
  ext n
  rw [HahnSeries.coeff_single_mul, one_mul, euler_coeff, differential,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [sub_neg_eq_add]
  rw [Ring.choose_one_right]
  simp only [zsmul_eq_mul]
  ring

lemma residue_euler_log (f : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    residue k (f * logarithmicDifferential k a) =
      (f * (euler (a : LaurentSeries k) / (a : LaurentSeries k))).coeff 0 := by
  rw [logarithmicDifferential, differential_eq_euler]
  have h : f * (HahnSeries.single (-1) (1 : k) * euler (a : LaurentSeries k) /
      (a : LaurentSeries k)) =
      HahnSeries.single (-1) (1 : k) *
        (f * (euler (a : LaurentSeries k) / (a : LaurentSeries k))) := by ring
  rw [h, residue, HahnSeries.coeff_single_mul]
  simp

variable [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

-- Matrix-trace proof reused inline from NT0345TraceFrobenius (round 2).
lemma trace_frobenius (u : k) :
    Algebra.trace (ZMod p) k (u ^ p) = Algebra.trace (ZMod p) k u := by
  let b := Module.Free.chooseBasis (ZMod p) k
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  have hm : (Algebra.leftMulMatrix b (u ^ p)) =
      (Algebra.leftMulMatrix b u) ^ p := by rw [← map_pow]
  rw [hm, ZMod.trace_pow_card]
  exact ZMod.pow_card _

/-- Full arbitrary-prime Cartier trace identity for all Laurent units. -/
theorem traceResidue_coboundary (f : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    traceResidue k p (f ^ p - f) a = 0 := by
  unfold traceResidue
  rw [sub_mul, residue, HahnSeries.coeff_sub, map_sub]
  change Algebra.trace (ZMod p) k (residue k (f ^ p * logarithmicDifferential k a)) -
    Algebra.trace (ZMod p) k (residue k (f * logarithmicDifferential k a)) = 0
  rw [residue_euler_log, residue_euler_log, coeff_zero_pow_mul_log,
    trace_frobenius]
  exact sub_self _


end
end NT0345R5Cartier

end NT0345Inline_R5Cartier


/-! ### Inlined from `.workspace/tmp/NT0345R5SeparableDifferential.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5SeparableDifferential

/-!
The following extension construction adapts Daniel Weber's 2024 proof in
Mathlib.FieldTheory.Differential.Basic (Apache 2.0), replacing CharZero by
explicit polynomial separability.
-/
namespace NT0345R5SeparableDifferential
noncomputable section
open Polynomial Differential IntermediateField
variable {F : Type*} [Field F] [Differential F]

set_option backward.isDefEq.respectTransparency false in
@[reducible]
noncomputable def adjoinRootDifferential (p : F[X]) [Fact (Irreducible p)] [Fact p.Monic]
    [Fact p.Separable] :
    Differential (AdjoinRoot p) where
  deriv := Derivation.liftOfSurjective (f := (AdjoinRoot.mk p).toIntAlgHom) AdjoinRoot.mk_surjective
    (d := implicitDeriv <| AdjoinRoot.modByMonicHom Fact.out <|
      - (aeval (AdjoinRoot.root p) (mapCoeffs p)) / (aeval (AdjoinRoot.root p) (derivative p))) (by
      rintro x hx
      simp_all only [RingHom.toIntAlgHom_apply, AdjoinRoot.mk_eq_zero]
      obtain ⟨q, rfl⟩ := hx
      simp only [Derivation.leibniz, smul_eq_mul]
      apply dvd_add (dvd_mul_right ..)
      apply dvd_mul_of_dvd_right
      rw [← AdjoinRoot.mk_eq_zero]
      unfold implicitDeriv
      simp only [AdjoinRoot.aeval_eq, Derivation.coe_add, Derivation.coe_smul, Pi.add_apply,
        Pi.smul_apply, Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_add,
        map_mul, AdjoinRoot.mk_leftInverse Fact.out _]
      rw [div_mul_cancel₀, add_neg_cancel]
      rw [← AdjoinRoot.aeval_eq]
      exact (Fact.out : p.Separable).aeval_derivative_ne_zero
        (AdjoinRoot.eval₂_root p))

set_option backward.isDefEq.respectTransparency false in
@[reducible]
def adjoinRootDifferentialAlgebra (p : F[X]) [Fact (Irreducible p)] [Fact p.Monic]
    [Fact p.Separable] :
    letI := adjoinRootDifferential p
    DifferentialAlgebra F (AdjoinRoot p) := by
  letI := adjoinRootDifferential p
  refine { deriv_algebraMap := ?_ }
  intro a
  change (Derivation.liftOfSurjective _ _) ((AdjoinRoot.mk p).toIntAlgHom (C a)) = _
  rw [Derivation.liftOfSurjective_apply, implicitDeriv_C]
  rfl

variable {K : Type*} [Field K] [Algebra F K] [Algebra.IsSeparable F K]

variable (F K) in
/--
If `K` is a finite field extension of `F` then we can define a differential algebra on `K`, by
choosing a primitive element of `K`, `k` and then using the equivalence to `AdjoinRoot (minpoly k)`.
-/
@[reducible]
noncomputable def separableDifferential [FiniteDimensional F K] : Differential K :=
  let k := (Field.exists_primitive_element F K).choose
  have h : F⟮k⟯ = ⊤ := (Field.exists_primitive_element F K).choose_spec
  have : Fact (minpoly F k).Monic := ⟨minpoly.monic (IsAlgebraic.of_finite ..).isIntegral⟩
  have : Fact (Irreducible (minpoly F k)) :=
    ⟨minpoly.irreducible (IsAlgebraic.of_finite ..).isIntegral⟩
  haveI : Fact (minpoly F k).Separable := ⟨Algebra.IsSeparable.isSeparable F k⟩
  letI := adjoinRootDifferential (minpoly F k)
  Differential.equiv (IntermediateField.adjoinRootEquivAdjoin F
    (IsAlgebraic.of_finite F k).isIntegral |>.trans (IntermediateField.equivOfEq h) |>.trans
    IntermediateField.topEquiv).symm.toRingEquiv

lemma separableDifferentialAlgebra [FiniteDimensional F K] :
    letI := separableDifferential F K
    DifferentialAlgebra F K := by
  let k := (Field.exists_primitive_element F K).choose
  haveI h : F⟮k⟯ = ⊤ := (Field.exists_primitive_element F K).choose_spec
  haveI : Fact (minpoly F k).Monic := ⟨minpoly.monic (IsAlgebraic.of_finite ..).isIntegral⟩
  haveI : Fact (Irreducible (minpoly F k)) :=
    ⟨minpoly.irreducible (IsAlgebraic.of_finite ..).isIntegral⟩
  haveI : Fact (minpoly F k).Separable := ⟨Algebra.IsSeparable.isSeparable F k⟩
  letI := adjoinRootDifferential (minpoly F k)
  letI := adjoinRootDifferentialAlgebra (minpoly F k)
  apply DifferentialAlgebra.equiv


lemma derivation_ext (D E : Derivation ℤ K K)
    (h : ∀ a : F, D (algebraMap F K a) = E (algebraMap F K a)) : D = E := by
  ext y
  let q := minpoly F y
  have hd := D.apply_aeval_eq y q
  have he := E.apply_aeval_eq y q
  have hmap : (D.compAlgebraMap F).mapCoeffs q = (E.compAlgebraMap F).mapCoeffs q := by
    apply Finsupp.ext
    intro i
    exact h (q.coeff i)
  have hq : aeval y q = 0 := minpoly.aeval F y
  rw [hq, map_zero, hmap] at hd
  rw [hq, map_zero] at he
  have hne : aeval y (derivative q) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero hq
  have heq : aeval y (derivative q) • D y = aeval y (derivative q) • E y := by
    exact add_left_cancel (hd.symm.trans he)
  simpa only [smul_eq_mul, mul_right_inj' hne] using heq

end
end NT0345R5SeparableDifferential

end NT0345Inline_R5SeparableDifferential


/-! ### Inlined from `.workspace/tmp/NT0345R5DifferentialCartier.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5DifferentialCartier

/-! Round 5: a differential Cartier identity via truncated Taylor series.
The iterated Leibniz proof below adapts Mathlib.Algebra.Polynomial.Derivative,
whose authors and Apache 2.0 copyright remain attributed in Mathlib. -/
namespace NT0345R5DifferentialCartier
noncomputable section
open Finset
variable {k : Type*} [Field k]
variable (D : Derivation ℤ k k)

theorem iterate_leibniz {n} (x y : k) :
    D^[n] (x * y) =
      ∑ k ∈ range n.succ, (n.choose k • (D^[n - k] x * D^[k] y)) := by
  induction n with
  | zero =>
    simp [Finset.range]
  | succ n IH =>
    calc
      D^[n + 1] (x * y) =
          D (∑ k ∈ range n.succ,
              n.choose k • (D^[n - k] x * D^[k] y)) := by
        rw [Function.iterate_succ_apply', IH]
      _ = (∑ k ∈ range n.succ,
            n.choose k • (D^[n - k + 1] x * D^[k] y)) +
          ∑ k ∈ range n.succ,
            n.choose k • (D^[n - k] x * D^[k + 1] y) := by
        simp_rw [map_sum, map_nsmul, Derivation.leibniz, Function.iterate_succ_apply',
          smul_add, sum_add_distrib, smul_eq_mul]
        simp only [mul_comm, add_comm]
      _ = (∑ k ∈ range n.succ,
                n.choose k.succ • (D^[n - k] x * D^[k + 1] y)) +
              1 • (D^[n + 1] x * D^[0] y) +
            ∑ k ∈ range n.succ, n.choose k • (D^[n - k] x * D^[k + 1] y) :=
        ?_
      _ = ((∑ k ∈ range n.succ, n.choose k • (D^[n - k] x * D^[k + 1] y)) +
              ∑ k ∈ range n.succ,
                n.choose k.succ • (D^[n - k] x * D^[k + 1] y)) +
            1 • (D^[n + 1] x * D^[0] y) := by
        rw [add_comm, add_assoc]
      _ = (∑ i ∈ range n.succ,
              (n + 1).choose (i + 1) • (D^[n + 1 - (i + 1)] x * D^[i + 1] y)) +
            1 • (D^[n + 1] x * D^[0] y) := by
        simp_rw [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib]
      _ = ∑ k ∈ range n.succ.succ,
            n.succ.choose k • (D^[n.succ - k] x * D^[k] y) := by
        rw [sum_range_succ' _ n.succ, Nat.choose_zero_right, tsub_zero]
    congr
    refine (sum_range_succ' _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
    · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      congr
      lia
    · rw [Nat.choose_zero_right, tsub_zero]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

lemma factorial_ne_zero {n : ℕ} (hn : n < p) : (n.factorial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p, (Fact.out : p.Prime).dvd_factorial]
  omega

def taylor (x : k) : PowerSeries k :=
  PowerSeries.mk (fun n => D^[n] x / (n.factorial : k))

@[simp] lemma coeff_taylor (x : k) (n : ℕ) :
    PowerSeries.coeff n (taylor D x) = D^[n] x / (n.factorial : k) := by
  simp [taylor]

@[simp] lemma constant_taylor (x : k) : PowerSeries.constantCoeff (taylor D x) = x := by
  simp [taylor, PowerSeries.constantCoeff_mk]

lemma taylor_mul (x y : k) (n : ℕ) (hn : n < p) :
    PowerSeries.coeff n (taylor D (x*y)) =
      PowerSeries.coeff n (taylor D x * taylor D y) := by
  rw [coeff_taylor, mul_comm x y, iterate_leibniz, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  simp only [coeff_taylor, nsmul_eq_mul]
  have hc : (n.choose i : k) * (i.factorial : k) * ((n-i).factorial : k) =
      (n.factorial : k) := by
    have hh := congrArg (fun a : ℕ => (a : k)) (Nat.choose_mul_factorial_mul_factorial hi')
    simpa only [Nat.cast_mul] using hh
  have hfn := factorial_ne_zero (k := k) hn
  have hfi := factorial_ne_zero (k := k) (hi'.trans_lt hn)
  have hfj := factorial_ne_zero (k := k) ((Nat.sub_le n i).trans_lt hn)
  field_simp
  linear_combination (D^[n-i] y * D^[i] x) * hc


lemma coeff_mul_right_congr (f g h : PowerSeries k) (n : ℕ)
    (he : ∀ i ≤ n, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff n (f*h) = PowerSeries.coeff n (g*h) := by
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [he ij.1 (Finset.antidiagonal.fst_le hij)]

lemma wilson : ((p-1).factorial : k) = -1 := by
  have h := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.wilsons_lemma p)
  simpa only [map_natCast, map_neg, map_one] using h

lemma coeff_derivative_taylor (b : k) (i : ℕ) (hi : i < p - 1) :
    PowerSeries.coeff i (PowerSeries.derivative k (taylor D b)) =
      PowerSeries.coeff i (taylor D (D b)) := by
  simp only [PowerSeries.coeff_derivative, coeff_taylor]
  rw [Nat.factorial_succ, Nat.cast_mul, Function.iterate_succ_apply]
  have hfac := factorial_ne_zero (k := k) (n := i) (by omega : i < p)
  have his : (i+1 : k) ≠ 0 := by
    rw [← Nat.cast_add_one, Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  push_cast
  field_simp

lemma derivative_taylor_congr (b : k) (i : ℕ) (hi : i ≤ p-1) :
    PowerSeries.coeff i (PowerSeries.derivative k (taylor D b)) =
      PowerSeries.coeff i (taylor D (D b) + PowerSeries.monomial (p-1) (D^[p] b)) := by
  by_cases hie : i = p-1
  · subst i
    have hp : p-1+1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
    simp only [PowerSeries.coeff_derivative, hp, coeff_taylor, map_add,
      PowerSeries.coeff_monomial_same]
    rw [show D^[p-1] (D b) = D^[p] b by
      rw [← Function.iterate_succ_apply]
      exact congrArg (fun n => D^[n] b) hp]
    have hpc : (p : k) = 0 := CharP.cast_eq_zero k p
    rw [← Nat.cast_add_one, hp, hpc, mul_zero, wilson, div_neg, div_one, neg_add_cancel]
  · rw [map_add, PowerSeries.coeff_monomial, if_neg hie, add_zero]
    exact coeff_derivative_taylor D b i (by omega)

lemma taylor_log_product (b : k) (hb : b ≠ 0) (i : ℕ) (hi : i < p) :
    PowerSeries.coeff i (taylor D (D b) * (taylor D b)⁻¹) =
      PowerSeries.coeff i (taylor D (D b / b)) := by
  have he : ∀ j ≤ i, PowerSeries.coeff j (taylor D (D b)) =
      PowerSeries.coeff j (taylor D (D b / b) * taylor D b) := by
    intro j hj
    convert taylor_mul D (D b / b) b j (hj.trans_lt hi) using 1
    rw [div_mul_cancel₀ _ hb]
  rw [coeff_mul_right_congr _ _ _ i he, mul_assoc,
    PowerSeries.mul_inv_cancel _ (by simpa using hb), mul_one]

lemma logarithmic_cartier (b : k) (hb : b ≠ 0) :
    D^[p-1] (D b / b) = D^[p] b / b - (D b / b)^p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlow : p-1 < p := by omega
  have he := NT0345R5Cartier.isCartier_elog (p := p) (taylor D b) (by simpa using hb) 1
  have hcoef : PowerSeries.coeff (p-1)
      (PowerSeries.derivative k (taylor D b) * (taylor D b)⁻¹) = (D b / b)^p := by
    have hshift : PowerSeries.coeff p (NT0345R5Cartier.elog (taylor D b)) =
        PowerSeries.coeff (p-1) (PowerSeries.derivative k (taylor D b) * (taylor D b)⁻¹) := by
      unfold NT0345R5Cartier.elog
      rw [mul_assoc]
      conv_lhs => rw [← Nat.sub_add_cancel hp]
      exact PowerSeries.coeff_succ_X_mul _ _
    have he1 : PowerSeries.coeff 1 (NT0345R5Cartier.elog (taylor D b)) = D b / b := by
      unfold NT0345R5Cartier.elog
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, constant_taylor]
      have hd : PowerSeries.constantCoeff (PowerSeries.derivative k (taylor D b)) = D b := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
        simp
      rw [hd, div_eq_mul_inv]
    rw [Nat.mul_one, hshift, he1] at he
    exact he

  rw [coeff_mul_right_congr _ _ _ (p-1) (derivative_taylor_congr D b), add_mul,
    map_add, taylor_log_product D b hb _ hlow] at hcoef
  have hm : PowerSeries.coeff (p-1)
      (PowerSeries.monomial (p-1) (D^[p] b) * (taylor D b)⁻¹) = D^[p] b / b := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single (p-1)]
    · simp [div_eq_mul_inv]
    · intro j hj hjne
      simp [PowerSeries.coeff_monomial, hjne]
    · simp
  rw [coeff_taylor, wilson (k := k), div_neg, div_one, hm] at hcoef
  linear_combination -hcoef


lemma iterate_prime_mul (x y : k) :
    D^[p] (x*y) = x * D^[p] y + y * D^[p] x := by
  rw [iterate_leibniz, Finset.sum_range_succ]
  simp only [Nat.choose_self, one_nsmul, Nat.sub_self, Function.iterate_zero_apply]
  have hs : ∑ i ∈ range p, p.choose i • (D^[p-i] x * D^[i] y) = D^[p] x * y := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have hpc : (p.choose i : k) = 0 :=
        (CharP.cast_eq_zero_iff k p _).2
          ((Fact.out : p.Prime).dvd_choose_self hi0 (Finset.mem_range.1 hi))
      simp [nsmul_eq_mul, hpc]
    · simp [(Fact.out : p.Prime).ne_zero]
  rw [hs]
  ring

def primeDerivation : Derivation ℤ k k where
  __ := D.toLinearMap ^ p
  map_one_eq_zero' := by
    rw [Module.End.pow_apply]
    change D^[p] 1 = 0
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hn, Function.iterate_succ_apply, D.map_one_eq_zero]
    simpa only [Module.End.pow_apply] using (D.toLinearMap ^ n).map_zero
  leibniz' := by
    intro x y
    simp only [Module.End.pow_apply]
    change D^[p] (x*y) = x • D^[p] y + y • D^[p] x
    simpa only [smul_eq_mul] using iterate_prime_mul D x y

@[simp] lemma primeDerivation_apply (x : k) : primeDerivation (p := p) D x = D^[p] x := by
  exact Module.End.pow_apply D.toLinearMap p x

end
end NT0345R5DifferentialCartier

end NT0345Inline_R5DifferentialCartier


/-! ### Inlined from `.workspace/tmp/NT0345R5NormalForm.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5NormalForm

/-! Round 5 continuation: explicit Artin--Schreier reduction and detectors.
This scratch file imports the freshly gated Cartier artifact. -/

namespace NT0345R5NormalForm
noncomputable section
open LeanNTBench.LocalField
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma powerSeries_coeff_pow (f : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  have he : PowerSeries.map (frobenius k p)
      (PowerSeries.expand p (Fact.out : p.Prime).ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero
  rw [← he, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split <;> simp_all [frobenius_def, (Fact.out : p.Prime).ne_zero]

def positiveRootCoeff (p : ℕ) [Fact p.Prime] (f : PowerSeries k) (n : ℕ) : k :=
  if hn : n = 0 then 0 else
    if hd : p ∣ n then (positiveRootCoeff p f (n / p)) ^ p - PowerSeries.coeff n f
    else -PowerSeries.coeff n f
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt

def positiveRoot (p : ℕ) [Fact p.Prime] (f : PowerSeries k) : PowerSeries k :=
  PowerSeries.mk (positiveRootCoeff p f)

theorem positiveRoot_equation (f : PowerSeries k) (hf : PowerSeries.constantCoeff f = 0) :
    positiveRoot p f ^ p - positiveRoot p f = f := by
  ext n
  rw [map_sub, powerSeries_coeff_pow]
  simp only [positiveRoot, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    have hzero : positiveRootCoeff p f 0 = 0 := by rw [positiveRootCoeff]; simp
    simp [hzero, hf, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (Fact.out : p.Prime).ne_zero]
  · have hy : positiveRootCoeff p f n = if p ∣ n then
        positiveRootCoeff p f (n / p) ^ p - PowerSeries.coeff n f else
        -PowerSeries.coeff n f := by
      rw [positiveRootCoeff]
      simp only [dif_neg hn]
      split <;> rfl
    rw [hy]
    split <;> ring


variable [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

def asLinear : k →ₗ[ZMod p] k :=
  (FiniteField.frobeniusAlgHom (ZMod p) k).toLinearMap - LinearMap.id

lemma asLinear_apply (u : k) : asLinear (p := p) u = u ^ p - u := by
  simp [asLinear, FiniteField.frobeniusAlgHom, ZMod.card]

lemma asLinear_ker : LinearMap.ker (asLinear (p := p) (k := k)) =
    Submodule.span (ZMod p) ({1} : Set k) := by
  ext u
  rw [LinearMap.mem_ker, asLinear_apply, sub_eq_zero, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have hbot : u ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2 hu
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p k).1 hbot
    refine ⟨(n : ZMod p), ?_⟩
    simpa [Algebra.smul_def] using hn
  · rintro ⟨c, rfl⟩
    simp only [Algebra.smul_def, mul_one, ← map_pow, ZMod.pow_card]

lemma asLinear_range : LinearMap.range (asLinear (p := p) (k := k)) =
    LinearMap.ker (Algebra.trace (ZMod p) k) := by
  haveI : Finite k := Module.finite_of_finite (ZMod p)
  have hle : LinearMap.range (asLinear (p := p) (k := k)) ≤
      LinearMap.ker (Algebra.trace (ZMod p) k) := by
    rintro u ⟨v, rfl⟩
    rw [LinearMap.mem_ker, asLinear_apply, map_sub,
      NT0345R5Cartier.trace_frobenius, sub_self]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have has := (asLinear (p := p) (k := k)).finrank_range_add_finrank_ker
  rw [asLinear_ker, finrank_span_singleton (one_ne_zero : (1 : k) ≠ 0)] at has
  have htr := (Algebra.trace (ZMod p) k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective (ZMod p) k),
    finrank_top, Module.finrank_self] at htr
  omega

theorem exists_as_iff_trace_zero (u : k) :
    (∃ v : k, v ^ p - v = u) ↔ Algebra.trace (ZMod p) k u = 0 := by
  rw [← LinearMap.mem_ker, ← asLinear_range, LinearMap.mem_range]
  simp only [asLinear_apply]


local instance : CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective k (LaurentSeries k)) p

local instance : CharP (PowerSeries k) p :=
  charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective k (PowerSeries k)) p

lemma exists_as_of_no_negative_coeff (x : LaurentSeries k)
    (hx : ∀ i < 0, x.coeff i = 0)
    (ht : Algebra.trace (ZMod p) k (x.coeff 0) = 0) :
    ∃ y : LaurentSeries k, y ^ p - y = x := by
  let f : PowerSeries k := PowerSeries.mk (fun n => x.coeff n)
  have hf : (f : LaurentSeries k) = x := by
    ext i
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      simp [f, LaurentSeries.coeff_coe_powerSeries]
    · rw [PowerSeries.coeff_coe, if_pos (by omega), hx i (by omega)]
  obtain ⟨c, hc⟩ := (exists_as_iff_trace_zero (p := p) (x.coeff 0)).2 ht
  let g := f - PowerSeries.C (x.coeff 0)
  have hg : PowerSeries.constantCoeff g = 0 := by simp [g, f]
  have he := positiveRoot_equation (p := p) g hg
  let y := positiveRoot p g + PowerSeries.C c
  have hy : y ^ p - y = f := by
    dsimp [y]
    rw [add_pow_char, ← map_pow]
    have hcC := congrArg PowerSeries.C hc
    rw [map_sub] at hcC
    linear_combination he + hcC
  refine ⟨(y : LaurentSeries k), ?_⟩
  rw [← map_pow, ← map_sub, hy, hf]

def binomialPS (N : ℕ) (c : k) : PowerSeries k :=
  1 + PowerSeries.C c * PowerSeries.X ^ N

lemma binomialPS_constant (N : ℕ) (hN : 0 < N) (c : k) :
    PowerSeries.constantCoeff (binomialPS N c) = 1 := by
  simp [binomialPS, hN.ne']

def binomialUnit (N : ℕ) (hN : 0 < N) (c : k) : (LaurentSeries k)ˣ :=
  Units.mk0 ((binomialPS N c : PowerSeries k) : LaurentSeries k) (by
    intro h
    have hz := congrArg (fun z : LaurentSeries k => z.coeff 0) h
    have hc := binomialPS_constant N hN c
    change ((binomialPS N c : PowerSeries k) : LaurentSeries k).coeff ((0 : ℕ) : ℤ) = 0 at hz
    rw [LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hc] at hz
    exact one_ne_zero hz)

lemma binomial_euler (N : ℕ) (hN : 0 < N) (c : k) :
    NT0345R5Cartier.euler ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single (N : ℤ) ((N : k) * c) := by
  have hval : ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k) =
      1 + HahnSeries.single (N : ℤ) c := by
    simp only [binomialUnit, Units.val_mk0, binomialPS]
    rw [map_add, map_one, map_mul, map_pow, PowerSeries.coe_C, PowerSeries.coe_X,
      HahnSeries.single_pow]
    change 1 + HahnSeries.single 0 c * HahnSeries.single (N • (1 : ℤ)) (1 ^ N) = _
    rw [HahnSeries.single_mul_single]
    simp
  ext i
  rw [NT0345R5Cartier.euler_coeff, hval, HahnSeries.coeff_add]
  by_cases hi : i = N
  · subst i
    simp [HahnSeries.coeff_one, hN.ne']
  · simp [HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_one]
    intro h
    simp [h]

lemma binomial_log_coeff (N : ℕ) (hN : 0 < N) (c : k) (i : ℤ) :
    (NT0345R5Cartier.euler ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k) /
      ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k)).coeff i =
      (N : k) * c *
        (((((binomialPS N c)⁻¹ : PowerSeries k) : LaurentSeries k)).coeff (i - N)) := by
  rw [binomial_euler, div_eq_mul_inv]
  change (HahnSeries.single (N : ℤ) ((N : k) * c) *
    (binomialPS N c : LaurentSeries k)⁻¹).coeff i = _
  rw [← NT0345R5Cartier.coe_powerSeries_inv _ (by
    rw [binomialPS_constant N hN c]; exact one_ne_zero), HahnSeries.coeff_single_mul]

lemma coeff_zero_mul_at_lower (f g : LaurentSeries k) (N : ℤ)
    (hf : ∀ i < -N, f.coeff i = 0) (hg : ∀ j < N, g.coeff j = 0) :
    (f * g).coeff 0 = f.coeff (-N) * g.coeff N := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_single (-N, N)
  · intro ij hij hne
    have hsum := (Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 hij)).2.2
    by_cases hi : ij.1 < -N
    · rw [hf _ hi, zero_mul]
    · rw [hg _ (by
        by_contra hn
        have heq : ij = (-N, N) := Prod.ext (by omega) (by omega)
        exact hne heq), mul_zero]
  · intro hnot
    by_contra hnz
    have hfnz := (mul_ne_zero_iff.mp hnz).1
    have hgnz := (mul_ne_zero_iff.mp hnz).2
    apply hnot
    apply Finset.mem_coe.2
    exact Finset.mem_addAntidiagonal.2 ⟨hfnz, hgnz, by simp⟩

theorem traceResidue_binomial (x : LaurentSeries k) (N : ℕ) (hN : 0 < N)
    (hx : ∀ i < -(N : ℤ), x.coeff i = 0) (c : k) :
    traceResidue k p x (binomialUnit N hN c) =
      Algebra.trace (ZMod p) k (x.coeff (-(N : ℤ)) * ((N : k) * c)) := by
  unfold traceResidue
  rw [NT0345R5Cartier.residue_euler_log]
  let g := NT0345R5Cartier.euler
    ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k) /
      ((binomialUnit N hN c : (LaurentSeries k)ˣ) : LaurentSeries k)
  have hg : ∀ j < (N : ℤ), g.coeff j = 0 := by
    intro j hj
    rw [show g.coeff j = _ from binomial_log_coeff N hN c j,
      PowerSeries.coeff_coe, if_pos (by omega), mul_zero]
  rw [coeff_zero_mul_at_lower x g N hx hg]
  congr 1
  rw [show g.coeff N = _ from binomial_log_coeff N hN c N,
    sub_self, PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    binomialPS_constant N hN c]


lemma traceResidue_sub (x y : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    traceResidue k p (x - y) a = traceResidue k p x a - traceResidue k p y a := by
  simp [traceResidue, residue, sub_mul, map_sub]

lemma trace_zero_of_all (x : LaurentSeries k)
    (hx : ∀ a : (LaurentSeries k)ˣ, traceResidue k p x a = 0) :
    Algebra.trace (ZMod p) k (x.coeff 0) = 0 := by
  let t : (LaurentSeries k)ˣ := Units.mk0 (HahnSeries.single 1 (1 : k)) (by simp)
  have he : NT0345R5Cartier.euler (t : LaurentSeries k) / (t : LaurentSeries k) = 1 := by
    change NT0345R5Cartier.euler (HahnSeries.single 1 (1 : k)) /
      HahnSeries.single 1 (1 : k) = 1
    rw [NT0345R5Cartier.euler_single]
    simp
  have ht := hx t
  rw [traceResidue, NT0345R5Cartier.residue_euler_log, he, mul_one] at ht
  exact ht

lemma pole_coeff_zero_of_all (x : LaurentSeries k) (N : ℕ) (hN : 0 < N)
    (hbound : ∀ i < -(N : ℤ), x.coeff i = 0) (hd : ¬ p ∣ N)
    (hx : ∀ a : (LaurentSeries k)ˣ, traceResidue k p x a = 0) :
    x.coeff (-(N : ℤ)) = 0 := by
  by_contra hnz
  have hNc : (N : k) ≠ 0 := by
    intro h
    exact hd ((CharP.cast_eq_zero_iff k p N).1 h)
  have hnon : x.coeff (-(N : ℤ)) * (N : k) ≠ 0 := mul_ne_zero hnz hNc
  have htrace := (traceForm_nondegenerate (ZMod p) k).1
    (x.coeff (-(N : ℤ)) * (N : k))
  apply hnon
  apply htrace
  intro c
  have he := hx (binomialUnit N hN c)
  rw [traceResidue_binomial x N hN hbound c] at he
  simpa only [Algebra.traceForm_apply, mul_assoc] using he

lemma remove_divisible_pole (x : LaurentSeries k) (N : ℕ) (hN : 0 < N)
    (hbound : ∀ i < -(N : ℤ), x.coeff i = 0) (hd : p ∣ N) :
    ∃ b : LaurentSeries k, ∀ i < -((N - 1 : ℕ) : ℤ),
      (x - (b ^ p - b)).coeff i = 0 := by
  haveI : Finite k := Module.finite_of_finite (ZMod p)
  obtain ⟨m, hm⟩ := hd
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hm
    omega
  have hmlt : m < N := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    nlinarith
  obtain ⟨c, hc⟩ := surjective_frobenius k p (x.coeff (-(N : ℤ)))
  change c ^ p = x.coeff (-(N : ℤ)) at hc
  let b : LaurentSeries k := HahnSeries.single (-(m : ℤ)) c
  have hbp : b ^ p = HahnSeries.single (-(N : ℤ)) (x.coeff (-(N : ℤ))) := by
    dsimp [b]
    rw [HahnSeries.single_pow, hc, nsmul_eq_mul]
    have hidx : (p : ℤ) * -(m : ℤ) = -(N : ℤ) := by
      have hm' : (N : ℤ) = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
      rw [hm']
      ring
    rw [hidx]
  refine ⟨b, ?_⟩
  intro i hi
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hbp]
  have hib : b.coeff i = 0 := by
    apply HahnSeries.coeff_single_of_ne
    have hmlt' : (m : ℤ) < N := by exact_mod_cast hmlt
    have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    omega
  rw [hib, sub_zero]
  by_cases hiN : i = -(N : ℤ)
  · rw [hiN, HahnSeries.coeff_single_same, sub_self]
  · rw [HahnSeries.coeff_single_of_ne hiN, sub_zero]
    apply hbound
    have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    omega

theorem exists_as_of_all_trace_zero_aux (N : ℕ) :
    ∀ x : LaurentSeries k,
      (∀ i < -(N : ℤ), x.coeff i = 0) →
      (∀ a : (LaurentSeries k)ˣ, traceResidue k p x a = 0) →
      ∃ y : LaurentSeries k, y ^ p - y = x := by
  induction N with
  | zero =>
    intro x hbound hx
    exact exists_as_of_no_negative_coeff x (by simpa using hbound) (trace_zero_of_all x hx)
  | succ N ih =>
    intro x hbound hx
    by_cases hd : p ∣ N + 1
    · obtain ⟨b, hb⟩ := remove_divisible_pole x (N + 1) (by omega) hbound hd
      have hr : ∀ a : (LaurentSeries k)ˣ,
          traceResidue k p (x - (b ^ p - b)) a = 0 := by
        intro a
        rw [traceResidue_sub, hx a, NT0345R5Cartier.traceResidue_coboundary, sub_self]
      obtain ⟨y, hy⟩ := ih (x - (b ^ p - b)) (by simpa using hb) hr
      refine ⟨y + b, ?_⟩
      rw [add_pow_char]
      linear_combination hy
    · have hzero := pole_coeff_zero_of_all x (N + 1) (by omega) hbound hd hx
      apply ih x _ hx
      intro i hi
      by_cases he : i = -((N + 1 : ℕ) : ℤ)
      · rw [he, hzero]
      · apply hbound
        push_cast
        omega

/-- The trace-residue pairing detects every nontrivial Artin--Schreier class. -/
theorem traceResidue_all_zero_iff (x : LaurentSeries k) :
    (∀ a : (LaurentSeries k)ˣ, traceResidue k p x a = 0) ↔
      ∃ y : LaurentSeries k, y ^ p - y = x := by
  constructor
  · intro hx
    let N := (-x.order).toNat
    apply exists_as_of_all_trace_zero_aux N x _ hx
    intro i hi
    apply HahnSeries.coeff_eq_zero_of_lt_order
    dsimp [N] at hi
    omega
  · rintro ⟨y, rfl⟩ a
    exact NT0345R5Cartier.traceResidue_coboundary y a

theorem exists_detector (x : LaurentSeries k) (hx : ¬ ∃ y : LaurentSeries k, y ^ p - y = x) :
    ∃ a : (LaurentSeries k)ˣ, traceResidue k p x a ≠ 0 := by
  simpa only [not_forall] using mt (traceResidue_all_zero_iff x).1 hx


end
end NT0345R5NormalForm

end NT0345Inline_R5NormalForm


/-! ### Inlined from `.workspace/tmp/NT0345R5NormDifferential.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5NormDifferential

namespace NT0345R5NormDifferential
noncomputable section
open Differential
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [Algebra.IsSeparable F K] [Differential F] [Differential K] [DifferentialAlgebra F K]

lemma automorphism_deriv (σ : K ≃ₐ[F] K) (b : K) :
    (σ b)′ = σ b′ := by
  let d : Derivation ℤ K K := (Differential.equiv σ.toRingEquiv).deriv
  have he : d = Differential.deriv := NT0345R5SeparableDifferential.derivation_ext (F := F) d
      Differential.deriv (by
        intro a
        change σ.symm (Differential.deriv (σ (algebraMap F K a))) = Differential.deriv (algebraMap F K a)
        rw [σ.commutes, deriv_algebraMap, σ.symm.commutes])
  have h := congrArg (fun e : Derivation ℤ K K => e b) he
  change σ.symm ((σ b)′) = b′ at h
  simpa only [AlgEquiv.apply_symm_apply] using congrArg σ h

variable [FiniteDimensional F K] [IsGalois F K]

lemma trace_deriv (b : K) : (Algebra.trace F K b)′ = Algebra.trace F K b′ := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [← deriv_algebraMap, trace_eq_sum_automorphisms,
    trace_eq_sum_automorphisms, map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  exact automorphism_deriv σ b

lemma norm_logarithmic (b : K) (hb : b ≠ 0) :
    logDeriv (Algebra.norm F b) = Algebra.trace F K (logDeriv b) := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [← logDeriv_algebraMap, Algebra.norm_eq_prod_automorphisms,
    trace_eq_sum_automorphisms, Differential.logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro σ hσ
    simp only [Differential.logDeriv, map_div₀, automorphism_deriv]
  · intro σ hσ
    exact fun h => hb (σ.injective (h.trans (map_zero σ).symm))

variable {p : ℕ} [Fact p.Prime] [CharP F p] [CharP K p]

lemma trace_frobenius (b : K) :
    Algebra.trace F K (b^p) = (Algebra.trace F K b)^p := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [trace_eq_sum_automorphisms, map_pow,
    trace_eq_sum_automorphisms, sum_pow_char]
  simp only [map_pow]

lemma iterate_base (n : ℕ) (a : F) :
    Differential.deriv^[n] (algebraMap F K a) = algebraMap F K (Differential.deriv^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', deriv_algebraMap]

lemma prime_deriv_eq (hF : ∀ a : F, Differential.deriv^[p] a = a′) :
    ∀ b : K, Differential.deriv^[p] b = b′ := by
  have he := NT0345R5SeparableDifferential.derivation_ext (F := F) (K := K)
    (NT0345R5DifferentialCartier.primeDerivation (p := p) Differential.deriv)
    Differential.deriv (by
      intro a
      rw [NT0345R5DifferentialCartier.primeDerivation_apply, iterate_base (F := F) (K := K), hF,
        deriv_algebraMap])
  intro b
  simpa only [NT0345R5DifferentialCartier.primeDerivation_apply] using
    congrArg (fun d : Derivation ℤ K K => d b) he

end
end NT0345R5NormDifferential

end NT0345Inline_R5NormDifferential


/-! ### Inlined from `.workspace/tmp/NT0345R5ASNorm.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ASNorm

namespace NT0345R5ASNorm
noncomputable section
set_option maxHeartbeats 1000000
open Differential LeanNTBench.LocalField

section Abstract
variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p] [Differential K]

lemma lambda_coboundary_log (Λ : K →+ ZMod p)
    (hΛD : ∀ u : K, Λ u′ = 0) (hΛp : ∀ u : K, Λ (u^p) = Λ u)
    (hD : ∀ u : K, Differential.deriv^[p] u = u′)
    (z b : K) (hb : b ≠ 0) : Λ ((z^p-z) * logDeriv b) = 0 := by
  let g := logDeriv b
  have hg : Differential.deriv^[p-1] g = g - g^p := by
    have he := NT0345R5DifferentialCartier.logarithmic_cartier Differential.deriv b hb
    rw [hD b] at he
    exact he
  have hzp : (z^p)′ = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K,
      CharP.cast_eq_zero K p, zero_smul]
  have hpred : p-2+1 = p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hz : Λ (z^p * (g-g^p)) = 0 := by
    rw [← hg, ← hpred, Function.iterate_succ_apply']
    have he := hΛD (z^p * Differential.deriv^[p-2] g)
    simpa only [Derivation.leibniz, smul_eq_mul, hzp, mul_zero, add_zero] using he
  rw [mul_sub, map_sub, sub_eq_zero] at hz
  rw [sub_mul, map_sub, hz, ← mul_pow, hΛp, sub_self]
end Abstract

section Laurent
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

abbrev F := LaurentSeries k

local instance : Algebra ℤ (F (k := k)) := Ring.toIntAlgebra _
local instance : Module (F (k := k)) (F (k := k)) := Semiring.toModule

def eulerAddHom : F (k := k) →+ F (k := k) where
  toFun := NT0345R5Cartier.euler
  map_zero' := by ext n; simp [NT0345R5Cartier.euler_coeff]
  map_add' := by
    intro x y
    ext n
    simp only [NT0345R5Cartier.euler_coeff, HahnSeries.coeff_add, mul_add]

def eulerDerivation : Derivation ℤ (F (k := k)) (F (k := k)) where
  __ := (eulerAddHom (k := k)).toIntLinearMap
  map_one_eq_zero' := by
    ext n
    change (NT0345R5Cartier.euler 1).coeff n = (0 : F).coeff n
    simp only [NT0345R5Cartier.euler_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases hn : n = 0 <;> simp [hn]
  leibniz' := by
    intro x y
    change NT0345R5Cartier.euler (x*y) = x * NT0345R5Cartier.euler y + y * NT0345R5Cartier.euler x
    rw [NT0345R5Cartier.euler_mul]
    ring

local instance : Differential (F (k := k)) := ⟨eulerDerivation⟩

lemma euler_iterate_coeff (n : ℕ) (x : F (k := k)) (i : ℤ) :
    (Differential.deriv^[n] x).coeff i = (i : k)^n * x.coeff i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (NT0345R5Cartier.euler (Differential.deriv^[n] x)).coeff i = _
    rw [NT0345R5Cartier.euler_coeff, ih, pow_succ]
    ring

lemma euler_prime (x : F (k := k)) : Differential.deriv^[p] x = x′ := by
  ext i
  rw [euler_iterate_coeff]
  change (i : k)^p * x.coeff i = (i : k) * x.coeff i
  have he : (i : k)^p = (i : k) := by
    change (frobenius k p) (i : k) = (i : k)
    exact map_intCast (frobenius k p) i
  rw [he]

lemma powerSeries_coeff_pow_prime (f : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff (p * n) (f ^ p) = (PowerSeries.coeff n f) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : PowerSeries.map (frobenius k p) (PowerSeries.expand p hp f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp
  rw [← h, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  rfl

lemma laurent_coeff_pow_prime (f : LaurentSeries k) (n : ℤ) :
    (f ^ p).coeff ((p : ℤ) * n) = (f.coeff n) ^ p := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let g := f.powerSeriesPart
  have h : f ^ p = HahnSeries.single ((p : ℤ) * f.order) (1 : k) *
      ((g ^ p : PowerSeries k) : LaurentSeries k) := by
    conv_lhs => rw [← f.single_order_mul_powerSeriesPart]
    rw [mul_pow, HahnSeries.single_pow]
    simp only [one_pow, nsmul_eq_mul]
    rw [← map_pow]
  rw [h, HahnSeries.coeff_single_mul, one_mul]
  by_cases hn : f.order ≤ n
  · let k : ℕ := (n - f.order).toNat
    have hk : (k : ℤ) = n - f.order := Int.toNat_of_nonneg (sub_nonneg.mpr hn)
    have he : (p : ℤ) * n - (p : ℤ) * f.order = (p * k : ℕ) := by
      push_cast
      rw [hk]
      ring
    rw [he, LaurentSeries.coeff_coe_powerSeries, powerSeries_coeff_pow_prime]
    congr 1
    rw [LaurentSeries.powerSeriesPart_coeff]
    congr 1
    omega
  · have he : (p : ℤ) * n - (p : ℤ) * f.order < 0 := by nlinarith
    rw [PowerSeries.coeff_coe]
    simp only [if_pos he]
    have hz : f.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hn)
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero]


def lambdaBase : F (k := k) →+ ZMod p :=
  (Algebra.trace (ZMod p) k).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom 0)

variable {L : Type*} [Field L] [Algebra (F (k := k)) L]
  [FiniteDimensional (F (k := k)) L] [IsGalois (F (k := k)) L]

variable [CharP L p] [Differential L] [DifferentialAlgebra (F (k := k)) L]

def lambdaExtension : L →+ ZMod p :=
  lambdaBase.comp (Algebra.trace (F (k := k)) L).toAddMonoidHom

lemma lambdaExtension_deriv (u : L) : lambdaExtension (p := p) (k := k) u′ = 0 := by
  change Algebra.trace (ZMod p) k ((Algebra.trace (F (k := k)) L u′).coeff 0) = 0
  rw [← NT0345R5NormDifferential.trace_deriv]
  change Algebra.trace (ZMod p) k ((NT0345R5Cartier.euler _).coeff 0) = 0
  simp [NT0345R5Cartier.euler_coeff]

lemma lambdaExtension_frobenius (u : L) : lambdaExtension (p := p) (k := k) (u^p) = lambdaExtension (p := p) (k := k) u := by
  change Algebra.trace (ZMod p) k ((Algebra.trace (F (k := k)) L (u^p)).coeff 0) = _
  rw [NT0345R5NormDifferential.trace_frobenius]
  have hc := laurent_coeff_pow_prime (Algebra.trace (F (k := k)) L u) (0 : ℤ)
  simp only [mul_zero] at hc
  rw [hc, NT0345R5Cartier.trace_frobenius]
  rfl

theorem norm_trace_zero_of_root (x : F (k := k)) (z : L)
    (hz : z^p-z = algebraMap (F (k := k)) L x) (b : Lˣ) :
    traceResidue k p x (Units.map (Algebra.norm (F (k := k))) b) = 0 := by
  have hD : ∀ u : L, Differential.deriv^[p] u = u′ :=
    NT0345R5NormDifferential.prime_deriv_eq (F := F (k := k)) (K := L) (euler_prime (p := p))
  have he := lambda_coboundary_log (lambdaExtension (p := p) (k := k) (L := L))
    lambdaExtension_deriv lambdaExtension_frobenius hD z (b : L) b.ne_zero
  change Algebra.trace (ZMod p) k
    ((Algebra.trace (F (k := k)) L ((z^p-z) * Differential.logDeriv (b : L))).coeff 0) = 0 at he
  rw [hz, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
    ← NT0345R5NormDifferential.norm_logarithmic (b : L) b.ne_zero] at he
  rw [traceResidue, NT0345R5Cartier.residue_euler_log]
  exact he

end Laurent
end
end NT0345R5ASNorm

end NT0345Inline_R5ASNorm


/-! ### Inlined from `.workspace/tmp/NT0345R5ActualNorm.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ActualNorm

namespace NT0345R5ActualNorm
noncomputable section
open LeanNTBench.LocalField
variable {p : ℕ} [Fact p.Prime]
variable (K : Type*) [Field K] [CharP K p]

def asRootValue (x : K) : scalarArtinSchreierRootField p K x :=
  wittLengthOneEquiv p (scalarArtinSchreierRootField p K x)
    (artinSchreierWittRootInField p K 1
      ((wittLengthOneEquiv p K).symm x))

theorem asRootValue_equation (x : K) :
    (asRootValue K x : scalarArtinSchreierRootField p K x) ^ p - asRootValue K x =
      algebraMap K (scalarArtinSchreierRootField p K x) x := by
  let ξ := artinSchreierWittRootInField p K 1
    ((wittLengthOneEquiv p K).symm x)
  have heq := artinSchreierWittRootInField_eq p K 1
    ((wittLengthOneEquiv p K).symm x)
  have hcoord := congrArg (wittLengthOneEquiv p (scalarArtinSchreierRootField p K x)) heq
  rw [wittLengthOneEquiv_artinSchreier p (scalarArtinSchreierRootField p K x) ξ] at hcoord
  have hmap : (wittLengthOneEquiv p (scalarArtinSchreierRootField p K x))
      (truncatedWittMap (algebraMap K (scalarArtinSchreierRootField p K x))
        ((wittLengthOneEquiv p K).symm x)) = algebraMap K (scalarArtinSchreierRootField p K x) x := by
    change (truncatedWittMap (algebraMap K (scalarArtinSchreierRootField p K x))
      ((wittLengthOneEquiv p K).symm x)).coeff 0 = _
    rw [truncatedWittMap_coeff]
    have hcoeff : (((wittLengthOneEquiv p K).symm x).coeff 0) = x := by
      change (wittLengthOneEquiv p K) ((wittLengthOneEquiv p K).symm x) = x
      exact RingEquiv.apply_symm_apply (wittLengthOneEquiv p K) x
    have hi := congrArg (algebraMap K (scalarArtinSchreierRootField p K x)) hcoeff
    simpa [wittLengthOneEquiv, wittLengthOneCoordinate] using hi
  rw [hmap] at hcoord
  have hcoord' : (asRootValue K x : scalarArtinSchreierRootField p K x) ^ p - asRootValue K x =
      algebraMap K (scalarArtinSchreierRootField p K x) x := by
    simpa [asRootValue, ξ] using hcoord
  exact hcoord'

variable {k : Type} [Field k] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

instance rootFiniteDimensional (x : LaurentSeries k) :
    FiniteDimensional (LaurentSeries k) (scalarArtinSchreierRootField p (LaurentSeries k) x) :=
  artinSchreierWittRootField_finiteDimensional p (LaurentSeries k) 1
    ((wittLengthOneEquiv p (LaurentSeries k)).symm x)

theorem actual_norm_trace_zero (x : LaurentSeries k) (a : (LaurentSeries k)ˣ)
    (ha : a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries k)
      (scalarArtinSchreierRootField p (LaurentSeries k) x)) : traceResidue k p x a = 0 := by
  let L := scalarArtinSchreierRootField p (LaurentSeries k) x
  letI : FiniteDimensional (LaurentSeries k) L :=
    artinSchreierWittRootField_finiteDimensional p (LaurentSeries k) 1
      ((wittLengthOneEquiv p (LaurentSeries k)).symm x)
  letI : Differential (LaurentSeries k) := ⟨NT0345R5ASNorm.eulerDerivation⟩
  letI : Differential L := NT0345R5SeparableDifferential.separableDifferential (LaurentSeries k) L
  letI : DifferentialAlgebra (LaurentSeries k) L :=
    NT0345R5SeparableDifferential.separableDifferentialAlgebra
  obtain ⟨b, hb⟩ := ha
  have he := NT0345R5ASNorm.norm_trace_zero_of_root x
    (asRootValue (LaurentSeries k) x) (asRootValue_equation (LaurentSeries k) x) b
  have hval : Units.map (Algebra.norm (LaurentSeries k)) b = a := by
    apply Units.ext
    exact congrArg (fun c : (LaurentSeries k)ˣ => (c : LaurentSeries k)) hb
  rw [hval] at he
  exact he

end
end NT0345R5ActualNorm

end NT0345Inline_R5ActualNorm


/-! ### Inlined from `.workspace/tmp/NT0345BlockedDevelopment-20261021.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_BlockedDevelopment

/-! NT0345 development, 2026-10-21. Elementary Laurent derivation and
residue lemmas reused from NT0345ResidueProof (earlier NT0345 workers).
ASW splitting argument below adapted inline from NT0349Partial.
BLOCKED DEVELOPMENT: this file does NOT claim the benchmark target.
The exact remaining mathematical obligations are isolated by
exercise_3_7_iff_norms_and_calibration below; see NT0345Status-20261021.md. -/

namespace Neukirch_ANT_V_3_Ex7
namespace Neukirch.Chapter5.Exercises

open LeanNTBench.LocalField
noncomputable section
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- The residue of an exact Laurent differential is zero. -/
theorem residue_differential_zero (f : LaurentSeries κ) :
    residue κ (differential κ f) = 0 := by
  simp [residue, differential, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]

-- Adapted from the formal derivative computation in NT-0344, Exercise 6.
def euler (f : LaurentSeries κ) : LaurentSeries κ :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => (n : κ) * f.coeff n) <| by
    refine ⟨f.order, ?_⟩
    intro n hn
    apply HahnSeries.order_le_of_coeff_ne_zero
    intro hz
    exact hn (by simp [hz])

theorem euler_coeff (f : LaurentSeries κ) (n : ℤ) :
    (euler f).coeff n = (n : κ) * f.coeff n := rfl

theorem euler_support (f : LaurentSeries κ) :
    (euler f).support ⊆ f.support := by
  intro n hn
  by_contra hf
  have hz : f.coeff n = 0 := by simpa using hf
  exact hn (by simp [euler_coeff, hz])

theorem euler_mul (f g : LaurentSeries κ) :
    euler (f * g) = euler f * g + f * euler g := by
  ext n
  rw [euler_coeff, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_left' f.isPWO_support (euler_support f),
    HahnSeries.coeff_mul_right' g.isPWO_support (euler_support g),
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

theorem differential_eq_euler (f : LaurentSeries κ) :
    differential κ f = HahnSeries.single (-1) (1 : κ) * euler f := by
  ext n
  rw [HahnSeries.coeff_single_mul, one_mul, euler_coeff, differential,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [sub_neg_eq_add]
  rw [Ring.choose_one_right]
  simp only [zsmul_eq_mul]
  ring

theorem differential_mul (f g : LaurentSeries κ) :
    differential κ (f * g) = differential κ f * g + f * differential κ g := by
  rw [differential_eq_euler, euler_mul, differential_eq_euler, differential_eq_euler]
  ring

theorem logarithmicDifferential_mul (a b : (LaurentSeries κ)ˣ) :
    logarithmicDifferential κ (a * b) =
      logarithmicDifferential κ a + logarithmicDifferential κ b := by
  simp only [logarithmicDifferential, Units.val_mul, differential_mul]
  have ha : (a : LaurentSeries κ) ≠ 0 := a.ne_zero
  have hb : (b : LaurentSeries κ) ≠ 0 := b.ne_zero
  field_simp

theorem traceResidue_mul (x : LaurentSeries κ)
    (a b : (LaurentSeries κ)ˣ) :
    traceResidue κ p x (a * b) =
      traceResidue κ p x a + traceResidue κ p x b := by
  rw [traceResidue, traceResidue, traceResidue,
    logarithmicDifferential_mul, mul_add]
  simp [residue, map_add]

/-- The explicit residue expression is additive in its Artin--Schreier parameter. -/
theorem traceResidue_add (x y : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p (x + y) a = traceResidue κ p x a + traceResidue κ p y a := by
  simp [traceResidue, residue, add_mul, map_add]

theorem traceResidue_zero (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p 0 a = 0 := by
  simp [traceResidue, residue]

theorem traceResidue_neg (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p (-x) a = -traceResidue κ p x a := by
  simp [traceResidue, residue]

theorem scalarArtinSchreierSymbol_one (x : LaurentSeries κ) :
    scalarArtinSchreierSymbol p κ x 1 = 0 := by
  unfold scalarArtinSchreierSymbol scalarArtinSchreierCharacter
  change wittLengthOneEquiv p (ZMod p)
      (artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)
        (scalarLocalArtinHom p κ x 1)) = 0
  simp only [map_one]
  have h := artinSchreierWittCharacter_mul p (LaurentSeries κ) 1
    ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 1
  have h0 : artinSchreierWittCharacter p (LaurentSeries κ) 1
      ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 = 0 := by
    simpa using (add_right_cancel
      (show artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 +
        artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 =
        0 + artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 by
          simpa using h.symm))
  simp [h0]

/-- The character applied to local reciprocity is additive in the target group. -/
theorem scalarArtinSchreierSymbol_mul (x : LaurentSeries κ)
    (a b : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x (a * b) =
      scalarArtinSchreierSymbol p κ x a +
        scalarArtinSchreierSymbol p κ x b := by
  unfold scalarArtinSchreierSymbol scalarArtinSchreierCharacter
  rw [map_mul, artinSchreierWittCharacter_mul, map_add]

/-- The length-one symbol computed through the shared Witt symbol at the
inverse unit (the arithmetic-normalization flip of 2026-10-22). -/
theorem scalarArtinSchreierSymbol_eq_witt (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) :
    letI : Finite κ := Module.finite_of_finite (ZMod p)
    scalarArtinSchreierSymbol p κ x a =
      wittLengthOneEquiv p (ZMod p)
        (wittNormResidueSymbol p (LaurentSeries κ) 1
          ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) a⁻¹) := rfl

/-- Finiteness is a theorem of the concrete root-field construction. -/
instance scalarRoot_finiteDimensional (x : LaurentSeries κ) :
    FiniteDimensional (LaurentSeries κ)
      (scalarArtinSchreierRootField p (LaurentSeries κ) x) :=
  artinSchreierWittRootField_finiteDimensional p (LaurentSeries κ) 1
    ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)

theorem scalarArtinSchreierSymbol_norm_zero (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ)

    (ha : a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
      (scalarArtinSchreierRootField p (LaurentSeries κ) x)) :
    scalarArtinSchreierSymbol p κ x a = 0 := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  letI := artinSchreierWittRootField_finiteDimensional p (LaurentSeries κ) 1
    ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)
  have hartin : scalarLocalArtinHom p κ x a = 1 := by
    apply (MonoidHom.mem_ker).mp
    unfold scalarLocalArtinHom wittLocalArtinHom
    rw [LocalClassFieldTheory.concreteLocalAbelianArtinHom]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show (MulEquiv.inv (LaurentSeries κ)ˣ).toMonoidHom a = a⁻¹ from rfl,
      ← MonoidHom.mem_ker, ClassFormation.concreteAbelianArtinHom_ker]
    exact inv_mem ha
  rw [show scalarArtinSchreierSymbol p κ x a =
      scalarArtinSchreierCharacter p (LaurentSeries κ) x
        (scalarLocalArtinHom p κ x a) from rfl, hartin]
  change wittLengthOneEquiv p (ZMod p)
    (artinSchreierWittCharacter p (LaurentSeries κ) 1
      ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1) = 0
  have hc : artinSchreierWittCharacter p (LaurentSeries κ) 1
      ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 = 0 := by
    have h := artinSchreierWittCharacter_mul p (LaurentSeries κ) 1
      ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 1
    simpa using (add_right_cancel
      (show artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 +
        artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 =
        0 + artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 by
          simpa using h.symm))
  simp [hc]

theorem scalarArtinSchreierSymbol_eq_zero_iff_norm (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ)
 :
    scalarArtinSchreierSymbol p κ x a = 0 ↔
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  letI := artinSchreierWittRootField_finiteDimensional p (LaurentSeries κ) 1
    ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)
  constructor
  · intro h
    have hc : artinSchreierWittCharacter p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)
        (scalarLocalArtinHom p κ x a) = 0 := by
      apply (wittLengthOneEquiv p (ZMod p)).injective
      simpa [scalarArtinSchreierSymbol, scalarArtinSchreierCharacter] using h
    have heq : scalarLocalArtinHom p κ x a = 1 := by
      apply artinSchreierWittCharacter_injective p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)
      rw [hc]
      have h1 := artinSchreierWittCharacter_mul p (LaurentSeries κ) 1
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 1
      simpa using (add_right_cancel
        (show artinSchreierWittCharacter p (LaurentSeries κ) 1
          ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 +
          artinSchreierWittCharacter p (LaurentSeries κ) 1
          ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 =
          0 + artinSchreierWittCharacter p (LaurentSeries κ) 1
          ((wittLengthOneEquiv p (LaurentSeries κ)).symm x) 1 by
            simpa using h1.symm)).symm
    have hm : a ∈ (scalarLocalArtinHom p κ x).ker :=
      (MonoidHom.mem_ker).mpr heq
    unfold scalarLocalArtinHom wittLocalArtinHom at hm
    rw [LocalClassFieldTheory.concreteLocalAbelianArtinHom] at hm
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show (MulEquiv.inv (LaurentSeries κ)ˣ).toMonoidHom a = a⁻¹ from rfl,
      ← MonoidHom.mem_ker, ClassFormation.concreteAbelianArtinHom_ker] at hm
    exact inv_mem_iff.mp hm
  · exact scalarArtinSchreierSymbol_norm_zero (p := p) (κ := κ) x a

theorem traceResidue_one (x : LaurentSeries κ) :
    traceResidue κ p x 1 = 0 := by
  have hder : differential κ (1 : LaurentSeries κ) = 0 := by
    ext n
    simp [differential, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff]
    intro hn
    simp only [add_eq_zero_iff_eq_neg] at hn
    subst n
    simp
  simp [traceResidue, residue, logarithmicDifferential, hder]

theorem traceResidue_pow (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) (n : ℕ) :
    traceResidue κ p x (a ^ n) = n • traceResidue κ p x a := by
  induction n with
  | zero => simp [traceResidue_one]
  | succ n ih =>
      rw [pow_succ, traceResidue_mul, ih, succ_nsmul]

theorem traceResidue_pow_char (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p x (a ^ p) = 0 := by
  rw [traceResidue_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem exercise_3_7_one (x : LaurentSeries κ) :
    scalarArtinSchreierSymbol p κ x 1 = traceResidue κ p x 1 := by
  rw [scalarArtinSchreierSymbol_one, traceResidue_one]


end
end Neukirch.Chapter5.Exercises
end Neukirch_ANT_V_3_Ex7

namespace NT0345Splitting
open LeanNTBench.LocalField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (n : ℕ)

theorem asw_all_symbols_zero_implies_coboundary (x : TruncatedWittVector p n K)
    (h : ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0) :
    x ∈ artinSchreierWittRange p n K := by
  let L := artinSchreierWittRootField p K n x
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 := by
    exact congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n x).map_one)
  have hfix (σ : L ≃ₐ[K] L) : σ = 1 := by
    obtain ⟨a, ha⟩ := ClassFormation.concreteAbelianArtinHom_surjective K L
      (artinSchreierWittRootEmbedding p K n x)
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K) σ
    apply artinSchreierWittCharacter_injective p K n x
    rw [← ha]
    exact (h a).trans hzero.symm
  have hcoord (i : Fin n) :
      (artinSchreierWittRootInField p K n x).coeff i ∈
        Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := L) _).2
    intro σ
    rw [hfix σ]
    rfl
  let y : TruncatedWittVector p n K :=
    TruncatedWittVector.mk p fun i => Classical.choose (hcoord i)
  have hy : truncatedWittMap (algebraMap K L) y =
      artinSchreierWittRootInField p K n x := by
    apply TruncatedWittVector.ext
    intro i
    simpa [y, truncatedWittMap_coeff] using Classical.choose_spec (hcoord i)
  change ∃ y, truncatedArtinSchreierWitt p n K y = x
  refine ⟨y, ?_⟩
  apply truncatedWittMap_injective (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
  rw [truncatedWittMap_artinSchreierWitt, hy]
  exact artinSchreierWittRootInField_eq p K n x

theorem asw_coboundary_all_symbols_zero (x : TruncatedWittVector p n K)
    (hx : x ∈ artinSchreierWittRange p n K) :
    ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0 := by
  obtain ⟨b, rfl⟩ := hx
  let L := artinSchreierWittRootField p K n (truncatedArtinSchreierWitt p n K b)
  let ξ := artinSchreierWittRootInField p K n (truncatedArtinSchreierWitt p n K b)
  let β := truncatedWittMap (algebraMap K L) b
  have hker : truncatedArtinSchreierWitt p n L (ξ - β) = 0 := by
    rw [map_sub, artinSchreierWittRootInField_eq,
      ← truncatedWittMap_artinSchreierWitt]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n L)) (ξ - β)).mpr hker
  have hfix (σ : L ≃ₐ[K] L) :
      truncatedWittMap σ.toRingEquiv.toRingHom ξ = ξ := by
    have hconst : truncatedWittMap σ.toRingEquiv.toRingHom
        (primeFieldTruncatedWittMap p n L c) =
        primeFieldTruncatedWittMap p n L c := by
      apply TruncatedWittVector.ext
      intro i
      simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
      exact RingHom.congr_fun (Subsingleton.elim
        (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) L))
        (ZMod.castHom (dvd_refl p) L)) (c.coeff i)
    have hβ : truncatedWittMap σ.toRingEquiv.toRingHom β = β := by
      apply TruncatedWittVector.ext
      intro i
      simp [β, truncatedWittMap_coeff, σ.commutes]
    have hξ : ξ = primeFieldTruncatedWittMap p n L c + β := by
      calc
        ξ = (ξ - β) + β := (sub_add_cancel _ _).symm
        _ = primeFieldTruncatedWittMap p n L c + β := by rw [hc]
    rw [hξ, map_add, hconst, hβ]
  intro a
  have hzero : artinSchreierWittCharacter p K n
      (truncatedArtinSchreierWitt p n K b) 1 = 0 :=
    congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n
        (truncatedArtinSchreierWitt p n K b)).map_one)
  have hchar (σ : L ≃ₐ[K] L) :
      artinSchreierWittCharacter p K n
        (truncatedArtinSchreierWitt p n K b) σ = 0 := by
    apply primeFieldTruncatedWittMap_injective p n L
    rw [artinSchreierWittCharacter_spec, map_zero]
    change truncatedWittMap σ.toRingEquiv.toRingHom ξ - ξ = 0
    rw [hfix σ]
    exact sub_self _
  exact hchar _


end
end NT0345Splitting

namespace Neukirch_ANT_V_3_Ex7
namespace Neukirch.Chapter5.Exercises
open LeanNTBench.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- Actual local reciprocity and displacement vanish identically precisely on
scalar Artin--Schreier coboundaries. No residue comparison is used. -/
theorem scalarArtinSchreierSymbol_all_zero_iff (x : LaurentSeries κ) :
    (∀ a : (LaurentSeries κ)ˣ, scalarArtinSchreierSymbol p κ x a = 0) ↔
      ∃ f : LaurentSeries κ, f ^ p - f = x := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  let y := (wittLengthOneEquiv p (LaurentSeries κ)).symm x
  constructor
  · intro h
    have hy : ∀ a : (LaurentSeries κ)ˣ,
        wittNormResidueSymbol p (LaurentSeries κ) 1 y a = 0 := by
      intro a
      apply (wittLengthOneEquiv p (ZMod p)).injective
      have h1 := h a⁻¹
      rw [scalarArtinSchreierSymbol_eq_witt, inv_inv] at h1
      simpa [y] using h1
    obtain ⟨f, hf⟩ := NT0345Splitting.asw_all_symbols_zero_implies_coboundary 1 y hy
    refine ⟨wittLengthOneEquiv p (LaurentSeries κ) f, ?_⟩
    have ht := congrArg (wittLengthOneEquiv p (LaurentSeries κ)) hf
    simpa [wittLengthOneEquiv_artinSchreier, y] using ht
  · rintro ⟨f, hf⟩
    have hy : y = truncatedArtinSchreierWitt p 1 (LaurentSeries κ)
        ((wittLengthOneEquiv p (LaurentSeries κ)).symm f) := by
      apply (wittLengthOneEquiv p (LaurentSeries κ)).injective
      simpa [wittLengthOneEquiv_artinSchreier, y] using hf.symm
    have hz := NT0345Splitting.asw_coboundary_all_symbols_zero 1 y
      (show y ∈ artinSchreierWittRange p 1 (LaurentSeries κ) from
        ⟨(wittLengthOneEquiv p (LaurentSeries κ)).symm f, hy.symm⟩)
    intro a
    change wittLengthOneEquiv p (ZMod p)
      (wittNormResidueSymbol p (LaurentSeries κ) 1 y a⁻¹) = 0
    rw [hz a⁻¹, map_zero]

theorem scalarArtinSchreierSymbol_coboundary (f : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ (f ^ p - f) a = 0 :=
  (scalarArtinSchreierSymbol_all_zero_iff _).2 ⟨f, rfl⟩ a

theorem scalarArtinSchreierSymbol_pow (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) (n : ℕ) :
    scalarArtinSchreierSymbol p κ x (a ^ n) =
      n • scalarArtinSchreierSymbol p κ x a := by
  induction n with
  | zero => simp [scalarArtinSchreierSymbol_one]
  | succ n ih => rw [pow_succ, scalarArtinSchreierSymbol_mul, ih, succ_nsmul]

theorem scalarArtinSchreierSymbol_inv (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a⁻¹ = -scalarArtinSchreierSymbol p κ x a := by
  have h := scalarArtinSchreierSymbol_mul x a a⁻¹
  simpa [scalarArtinSchreierSymbol_one, eq_neg_iff_add_eq_zero, add_comm] using h.symm

theorem traceResidue_inv (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p x a⁻¹ = -traceResidue κ p x a := by
  have h := traceResidue_mul x a a⁻¹
  simpa [traceResidue_one, eq_neg_iff_add_eq_zero, add_comm] using h.symm

/-- Multiplicative F_p-valued characters with nested kernels agree after their
value on a generator is calibrated. This is purely elementary group theory. -/
theorem characters_equal_of_norms_and_calibration {G : Type*} [Group G]
    (s t : G → ZMod p) (hs : ∀ a b, s (a * b) = s a + s b)
    (ht : ∀ a b, t (a * b) = t a + t b)
    (hker : ∀ a, s a = 0 → t a = 0)
    (b : G) (hsb : s b ≠ 0) (hb : s b = t b) : s = t := by
  have hs1 : s 1 = 0 := by
    have h := hs 1 1
    simpa using (add_left_cancel (a := s 1) (by simpa using h.symm))
  have ht1 : t 1 = 0 := by
    have h := ht 1 1
    simpa using (add_left_cancel (a := t 1) (by simpa using h.symm))
  have hspow (n : ℕ) : s (b ^ n) = (n : ZMod p) * s b := by
    induction n with
    | zero => simp [hs1]
    | succ n ih => rw [pow_succ, hs, ih]; push_cast; ring
  have htpow (n : ℕ) : t (b ^ n) = (n : ZMod p) * t b := by
    induction n with
    | zero => simp [ht1]
    | succ n ih => rw [pow_succ, ht, ih]; push_cast; ring
  have hsinv (a : G) : s a⁻¹ = -s a := by
    have h := hs a a⁻¹
    simpa [hs1, eq_neg_iff_add_eq_zero, add_comm] using h.symm
  have htinv (a : G) : t a⁻¹ = -t a := by
    have h := ht a a⁻¹
    simpa [ht1, eq_neg_iff_add_eq_zero, add_comm] using h.symm
  funext a
  let n := (s a / s b).val
  have hn : (n : ZMod p) * s b = s a := by
    rw [ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ hsb
  have hz : s (a * (b ^ n)⁻¹) = 0 := by
    rw [hs, hsinv, hspow, hn, add_neg_cancel]
  have htzero := hker _ hz
  rw [ht, htinv, htpow, ← hb, hn] at htzero
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using htzero)).symm

/-- For a fixed nontrivial AS class it suffices to prove residue vanishing on
actual norms and ONE correct nonzero comparison value. -/
theorem exercise_3_7_of_norm_vanishing_and_calibration
    (x : LaurentSeries κ)
    (hnorm : ∀ a : (LaurentSeries κ)ˣ,
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) →
        traceResidue κ p x a = 0)
    (b : (LaurentSeries κ)ˣ)
    (hb : scalarArtinSchreierSymbol p κ x b ≠ 0)
    (hcal : scalarArtinSchreierSymbol p κ x b = traceResidue κ p x b)
    (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a := by
  have h := characters_equal_of_norms_and_calibration
    (scalarArtinSchreierSymbol p κ x) (traceResidue κ p x)
    (scalarArtinSchreierSymbol_mul x) (traceResidue_mul x)
    (fun u hu => hnorm u ((scalarArtinSchreierSymbol_eq_zero_iff_norm x u).1 hu))
    b hb hcal
  exact congrFun h a

/-- An exact reduction of the entire benchmark. The three hypotheses are
mathematical obligations, not additional assumptions of the benchmark. -/
theorem exercise_3_7_of_explicit_obligations
    (hcartier : ∀ (f : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      traceResidue κ p (f ^ p - f) a = 0)
    (hnorm : ∀ (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) →
      traceResidue κ p x a = 0)
    (hcal : ∀ x : LaurentSeries κ, (¬ ∃ f : LaurentSeries κ, f ^ p - f = x) →
      ∃ b : (LaurentSeries κ)ˣ,
        scalarArtinSchreierSymbol p κ x b ≠ 0 ∧
        scalarArtinSchreierSymbol p κ x b = traceResidue κ p x b)
    (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a := by
  by_cases hx : ∃ f : LaurentSeries κ, f ^ p - f = x
  · obtain ⟨f, rfl⟩ := hx
    rw [scalarArtinSchreierSymbol_coboundary, hcartier]
  · obtain ⟨b, hb, hcalb⟩ := hcal x hx
    exact exercise_3_7_of_norm_vanishing_and_calibration x (hnorm x) b hb hcalb a

/-- A more economical reduction: norm annihilation already includes Cartier
vanishing for coboundaries, since then every unit is a norm. -/
theorem exercise_3_7_of_norms_and_nontrivial_calibration
    (hnorm : ∀ (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) →
      traceResidue κ p x a = 0)
    (hcal : ∀ x : LaurentSeries κ, (¬ ∃ f : LaurentSeries κ, f ^ p - f = x) →
      ∃ b : (LaurentSeries κ)ˣ,
        scalarArtinSchreierSymbol p κ x b ≠ 0 ∧
        scalarArtinSchreierSymbol p κ x b = traceResidue κ p x b)
    (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a := by
  by_cases hx : ∃ f : LaurentSeries κ, f ^ p - f = x
  · have hz := (scalarArtinSchreierSymbol_all_zero_iff x).2 hx a
    rw [hz]
    exact (hnorm x a ((scalarArtinSchreierSymbol_eq_zero_iff_norm x a).1 hz)).symm
  · obtain ⟨b, hb, hcalb⟩ := hcal x hx
    exact exercise_3_7_of_norm_vanishing_and_calibration x (hnorm x) b hb hcalb a

/-- The outstanding norm calculation and normalization are together equivalent
to the exact benchmark statement. In particular, kernel information alone is
not a proof of the benchmark. -/
theorem exercise_3_7_iff_norms_and_calibration :
    (∀ (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a) ↔
    (∀ (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) →
      traceResidue κ p x a = 0) ∧
    (∀ x : LaurentSeries κ, (¬ ∃ f : LaurentSeries κ, f ^ p - f = x) →
      ∃ b : (LaurentSeries κ)ˣ,
        scalarArtinSchreierSymbol p κ x b ≠ 0 ∧
        scalarArtinSchreierSymbol p κ x b = traceResidue κ p x b) := by
  classical
  constructor
  · intro h
    constructor
    · intro x a ha
      rw [← h]
      exact scalarArtinSchreierSymbol_norm_zero x a ha
    · intro x hx
      have hnonzero : ¬ ∀ a : (LaurentSeries κ)ˣ,
          scalarArtinSchreierSymbol p κ x a = 0 := by
        intro hz
        exact hx ((scalarArtinSchreierSymbol_all_zero_iff x).1 hz)
      obtain ⟨b, hb⟩ := not_forall.mp hnonzero
      exact ⟨b, hb, h x b⟩
  · rintro ⟨hnorm, hcal⟩
    exact exercise_3_7_of_norms_and_nontrivial_calibration hnorm hcal


end
end Neukirch.Chapter5.Exercises
end Neukirch_ANT_V_3_Ex7


/-! Coefficient Frobenius for Laurent series, needed for the Cartier formula.
No reciprocity comparison is assumed. -/
namespace NT0345FrobeniusCoefficients
noncomputable section
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]

lemma powerSeries_coeff_pow_prime (f : PowerSeries κ) (n : ℕ) :
    PowerSeries.coeff (p * n) (f ^ p) = (PowerSeries.coeff n f) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : PowerSeries.map (frobenius κ p) (PowerSeries.expand p hp f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp
  rw [← h, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  rfl

lemma laurent_coeff_pow_prime (f : LaurentSeries κ) (n : ℤ) :
    (f ^ p).coeff ((p : ℤ) * n) = (f.coeff n) ^ p := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let g := f.powerSeriesPart
  have h : f ^ p = HahnSeries.single ((p : ℤ) * f.order) (1 : κ) *
      ((g ^ p : PowerSeries κ) : LaurentSeries κ) := by
    conv_lhs => rw [← f.single_order_mul_powerSeriesPart]
    rw [mul_pow, HahnSeries.single_pow]
    simp only [one_pow, nsmul_eq_mul]
    rw [← map_pow]
  rw [h, HahnSeries.coeff_single_mul, one_mul]
  by_cases hn : f.order ≤ n
  · let k : ℕ := (n - f.order).toNat
    have hk : (k : ℤ) = n - f.order := Int.toNat_of_nonneg (sub_nonneg.mpr hn)
    have he : (p : ℤ) * n - (p : ℤ) * f.order = (p * k : ℕ) := by
      push_cast
      rw [hk]
      ring
    rw [he, LaurentSeries.coeff_coe_powerSeries, powerSeries_coeff_pow_prime]
    congr 1
    rw [LaurentSeries.powerSeriesPart_coeff]
    congr 1
    omega
  · have he : (p : ℤ) * n - (p : ℤ) * f.order < 0 := by nlinarith
    rw [PowerSeries.coeff_coe]
    simp only [if_pos he]
    have hz : f.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hn)
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero]

end
end NT0345FrobeniusCoefficients

namespace NT0345SpecialResidue
open LeanNTBench.LocalField
variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]
noncomputable def monomialUnit (n : ℤ) : (LaurentSeries κ)ˣ :=
  Units.mk0 (HahnSeries.single n (1 : κ)) (by simp)

theorem monomial_logarithmicDifferential (n : ℤ) :
    logarithmicDifferential κ (monomialUnit (κ := κ) n) =
      HahnSeries.single (-1) (n : κ) := by
  unfold logarithmicDifferential monomialUnit differential
  rw [Units.val_mk0, div_eq_mul_inv, HahnSeries.inv_single]
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp only [Ring.choose_one_right, zsmul_eq_mul, inv_one]
  rw [HahnSeries.single_mul_single]
  have h : n - 1 + -n = (-1 : ℤ) := by omega
  have hh : n - (1 : ℕ) + -n = (-1 : ℤ) := by omega
  rw [hh]
  simp

private theorem residue_mul_single_neg_one (x : LaurentSeries κ) (r : κ) :
    residue κ (x * HahnSeries.single (-1) r) = x.coeff 0 * r := by
  simp [residue, HahnSeries.coeff_mul_single]

/-- The residue trace for a pure Laurent monomial in the multiplicative slot. -/
theorem traceResidue_monomialUnit (x : LaurentSeries κ) (n : ℤ) :
    traceResidue κ p x (monomialUnit (κ := κ) n) =
      Algebra.trace (ZMod p) κ (x.coeff 0 * (n : κ)) := by
  rw [traceResidue, monomial_logarithmicDifferential,
    residue_mul_single_neg_one]


end NT0345SpecialResidue


namespace NT0345TraceFrobenius
variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

theorem trace_frobenius (u : κ) :
    Algebra.trace (ZMod p) κ (u ^ p) = Algebra.trace (ZMod p) κ u := by
  let b := Module.Free.chooseBasis (ZMod p) κ
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  have hm : (Algebra.leftMulMatrix b (u ^ p)) =
      (Algebra.leftMulMatrix b u) ^ p := by
    rw [← map_pow]
  rw [hm, ZMod.trace_pow_card]
  exact ZMod.pow_card _

end NT0345TraceFrobenius

namespace NT0345MonomialCartier
open LeanNTBench.LocalField NT0345SpecialResidue NT0345FrobeniusCoefficients
noncomputable section
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- Cartier trace vanishing is fully established when the multiplicative
argument is a Laurent monomial, without restricting the additive argument. -/
theorem traceResidue_coboundary_monomial (f : LaurentSeries κ) (n : ℤ) :
    traceResidue κ p (f ^ p - f) (monomialUnit (κ := κ) n) = 0 := by
  rw [traceResidue_monomialUnit, HahnSeries.coeff_sub]
  have hcoeff : (f ^ p).coeff 0 = (f.coeff 0) ^ p := by
    simpa using laurent_coeff_pow_prime f 0
  rw [hcoeff, sub_mul, map_sub]
  have hn : (n : κ) ^ p = (n : κ) := by
    exact map_intCast (frobenius κ p) n
  have ht := NT0345TraceFrobenius.trace_frobenius (p := p) (f.coeff 0 * (n : κ))
  rw [mul_pow, hn] at ht
  exact sub_eq_zero.mpr ht

end
end NT0345MonomialCartier

namespace Neukirch_ANT_V_3_Ex7
namespace Neukirch.Chapter5.Exercises
open LeanNTBench.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- Nontrivial scalar AS classes have genuinely surjective concrete symbols. -/
theorem scalarArtinSchreierSymbol_surjective_of_not_coboundary
    (x : LaurentSeries κ) (hx : ¬ ∃ f : LaurentSeries κ, f ^ p - f = x) :
    Function.Surjective (scalarArtinSchreierSymbol p κ x) := by
  classical
  have hnonzero : ¬ ∀ a : (LaurentSeries κ)ˣ,
      scalarArtinSchreierSymbol p κ x a = 0 := by
    intro hz
    exact hx ((scalarArtinSchreierSymbol_all_zero_iff x).1 hz)
  obtain ⟨a, ha⟩ := not_forall.mp hnonzero
  intro z
  refine ⟨a ^ (z / scalarArtinSchreierSymbol p κ x a).val, ?_⟩
  rw [scalarArtinSchreierSymbol_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ ha

/-- The precise first residue obligation implies the general Cartier trace
identity; the Cartier calculation cannot be omitted in the split case. -/
theorem cartier_of_residue_norm_vanishing
    (hnorm : ∀ (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ),
      a ∈ ClassFieldTheory.fieldNormSubgroup (LaurentSeries κ)
        (scalarArtinSchreierRootField p (LaurentSeries κ) x) →
      traceResidue κ p x a = 0)
    (f : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    traceResidue κ p (f ^ p - f) a = 0 := by
  apply hnorm
  exact (scalarArtinSchreierSymbol_eq_zero_iff_norm _ a).1
    (scalarArtinSchreierSymbol_coboundary f a)

/-- The benchmark comparison is verified when the multiplicative argument is
a pth power, for arbitrary x. -/
theorem exercise_3_7_pth_power (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x (a ^ p) = traceResidue κ p x (a ^ p) := by
  rw [scalarArtinSchreierSymbol_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    traceResidue_pow_char]

/-- The benchmark comparison is verified for all additive coboundaries paired
with all Laurent monomials. This is a special case, not the final target. -/
theorem exercise_3_7_coboundary_monomial (f : LaurentSeries κ) (n : ℤ) :
    scalarArtinSchreierSymbol p κ (f ^ p - f)
      (NT0345SpecialResidue.monomialUnit (κ := κ) n) =
    traceResidue κ p (f ^ p - f)
      (NT0345SpecialResidue.monomialUnit (κ := κ) n) := by
  rw [scalarArtinSchreierSymbol_coboundary,
    NT0345MonomialCartier.traceResidue_coboundary_monomial]


end
end Neukirch.Chapter5.Exercises
end Neukirch_ANT_V_3_Ex7

end NT0345Inline_BlockedDevelopment


/-! ### Inlined from `.workspace/tmp/NT0345R5ConstantResidue.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ConstantResidue

namespace NT0345R5ConstantResidue
noncomputable section
set_option maxHeartbeats 1000000
variable {k E : Type*} [Field k] [Finite k] [Field E]

lemma finite_image_valuation (A : ValuationSubring E) (ι : k →+* E) (x : k) (hx : x ≠ 0) :
    A.valuation (ι x) = 1 := by
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite (Units.mk0 x hx)).exists_pow_eq_one
  have he' : x^n = 1 := congrArg Units.val he
  have hv : A.valuation (ι x)^n = 1 := by
    rw [← map_pow, ← map_pow, he', map_one, map_one]
  exact pow_left_injective hn.ne' (by simpa only [one_pow] using hv)

lemma finite_image_mem (A : ValuationSubring E) (ι : k →+* E) (x : k) : ι x ∈ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff]
    rw [finite_image_valuation A ι x hx]

def finiteLift (A : ValuationSubring E) (ι : k →+* E) : k →+* A :=
  ι.codRestrict A (finite_image_mem A ι)

def finiteResidue (A : ValuationSubring E) (ι : k →+* E) : k →+* IsLocalRing.ResidueField A :=
  (IsLocalRing.residue A).comp (finiteLift A ι)

lemma finiteResidue_injective (A : ValuationSubring E) (ι : k →+* E) :
    Function.Injective (finiteResidue A ι) := (finiteResidue A ι).injective

variable [Algebra k E]

lemma integral_mem (A : ValuationSubring E) (z : E) (hz : IsIntegral k z) : z ∈ A := by
  let F := IntermediateField.adjoin k ({z} : Set E)
  letI : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional hz
  letI : Finite F := Module.finite_of_finite k
  exact finite_image_mem A F.val.toRingHom ⟨z, IntermediateField.subset_adjoin k _ (by simp)⟩

def integralLift (A : ValuationSubring E) (z : E) (hz : IsIntegral k z) : A :=
  ⟨z, integral_mem A z hz⟩

lemma residue_integral_injective (A : ValuationSubring E) (z w : E)
    (hz : IsIntegral k z) (hw : IsIntegral k w)
    (he : IsLocalRing.residue A (integralLift A z hz) =
      IsLocalRing.residue A (integralLift A w hw)) : z = w := by
  let F := IntermediateField.adjoin k ({z,w} : Set E)
  letI : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin_pair hz hw
  letI : Finite F := Module.finite_of_finite k
  let z' : F := ⟨z, IntermediateField.subset_adjoin k _ (by simp)⟩
  let w' : F := ⟨w, IntermediateField.subset_adjoin k _ (by simp)⟩
  have he' : finiteResidue A F.val.toRingHom z' = finiteResidue A F.val.toRingHom w' := he
  exact congrArg Subtype.val ((finiteResidue_injective A F.val.toRingHom) he')


lemma integral_as_root {p : ℕ} [Fact p.Prime] (c : k) (z : E)
    (hz : z^p-z = algebraMap k E c) : IsIntegral k z := by
  refine ⟨Polynomial.X^p - (Polynomial.X + Polynomial.C c), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  · change Polynomial.aeval z (Polynomial.X^p - (Polynomial.X + Polynomial.C c)) = 0
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
    linear_combination hz

section Local
open ClassFormation LocalClassFieldTheory RamificationTheory LocalFieldTheory
open RamificationTheory.HilbertRamification.ValuationSubring
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [Algebra k K] [Algebra k (SeparableClosure K)] [IsScalarTower k K (SeparableClosure K)]

lemma residue_action_of_degree_zero (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : localResidueDegree K σ = 1) : localSeparableResidueAlgAction K σ = 1 := by
  let k₀ := decompositionResidueField K (localSeparableValuationSubring K)
  let Ω := selectedResidueField (localSeparableValuationSubring K)
  apply (residueAbsoluteFrobeniusEquivIn k₀ Ω).symm.injective
  change localResidueDegree K σ = _
  rw [hσ, map_one]

lemma residue_action_of_degree_one (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : localResidueDegree K σ = Multiplicative.ofAdd (1 : ZHat)) :
    localSeparableResidueAlgAction K σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic
        (decompositionResidueField K (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K)) := by
  apply (residueAbsoluteFrobeniusEquivIn
    (decompositionResidueField K (localSeparableValuationSubring K))
    (selectedResidueField (localSeparableValuationSubring K))).symm.injective
  change localResidueDegree K σ = _
  rw [hσ]
  exact (residueAbsoluteDegreeIn_frobenius _ _).symm

lemma inertia_fixes_integral (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : localResidueDegree K σ = 1)
    (z : SeparableClosure K) (hz : IsIntegral k z) : σ z = z := by
  let A := localSeparableValuationSubring K
  have hσz : IsIntegral k (σ z) := (isIntegral_algHom_iff (σ.toAlgHom.restrictScalars k) σ.injective).2 hz
  apply residue_integral_injective A (σ z) z hσz hz
  have he := congrArg (fun τ => τ (IsLocalRing.residue A (integralLift A z hz)))
    (residue_action_of_degree_zero K σ hσ)
  have heq : (toDecompositionGroupOfEqTop K A
      (localSeparableDecompositionGroup_eq_top K) σ) • integralLift A z hz =
      integralLift A (σ z) hσz := by
    apply Subtype.ext
    rfl
  change decompositionGroupResidueAction (K := K) A
      (toDecompositionGroupOfEqTop K A (localSeparableDecompositionGroup_eq_top K) σ)
      (IsLocalRing.residue A (integralLift A z hz)) = _ at he
  rw [decompositionGroupResidueAction_residue, heq] at he
  exact he
lemma frobenius_integral (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : localResidueDegree K σ = Multiplicative.ofAdd (1 : ZHat))
    (z : SeparableClosure K) (hz : IsIntegral k z) :
    σ z = z ^ Fintype.card
      (decompositionResidueField K (localSeparableValuationSubring K)) := by
  let A := localSeparableValuationSubring K
  let q := Fintype.card (decompositionResidueField K A)
  have hσz : IsIntegral k (σ z) :=
    (isIntegral_algHom_iff (σ.toAlgHom.restrictScalars k) σ.injective).2 hz
  apply residue_integral_injective A (σ z) (z^q) hσz (hz.pow q)
  have he := congrArg (fun τ => τ (IsLocalRing.residue A (integralLift A z hz)))
    (residue_action_of_degree_one K σ hσ)
  have heq : (toDecompositionGroupOfEqTop K A
      (localSeparableDecompositionGroup_eq_top K) σ) • integralLift A z hz =
      integralLift A (σ z) hσz := by
    apply Subtype.ext
    rfl
  change decompositionGroupResidueAction (K := K) A
      (toDecompositionGroupOfEqTop K A (localSeparableDecompositionGroup_eq_top K) σ)
      (IsLocalRing.residue A (integralLift A z hz)) =
      (IsLocalRing.residue A (integralLift A z hz)) ^ q at he
  rw [decompositionGroupResidueAction_residue, heq, ← map_pow] at he
  exact he
end Local

end
end NT0345R5ConstantResidue

end NT0345Inline_R5ConstantResidue


/-! ### Inlined from `.workspace/tmp/NT0345R5ArtinFrobenius.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ArtinFrobenius

namespace NT0345R5ArtinFrobenius
noncomputable section
open ClassFormation LocalFieldTheory LocalClassFieldTheory
open CyclicCohomology
set_option maxHeartbeats 2000000
variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def chosenPrime : Kˣ :=
  ((concreteBaseUnitsEquivFixed K).symm
    ((concreteLocalHenselianValuation K).chosenPrimeElement (concreteFiniteAbstractBase K))).toMul

lemma artin_chosenPrime (i : L →ₐ[K] SeparableClosure K)
    (hu : (DegreeData.AbstractExtension.mk
      (concreteFiniteAbstractExtension K L i).field
      (concreteFiniteAbstractBase K).field
      (concreteFiniteAbstractExtension K L i).below).IsUnramified (localResidueDatum K)) :
    concreteLocalAbelianArtinHom K L i (chosenPrime K) =
    concreteFiniteQuotientEquivGal K L i
      ((localResidueDatum K).unramifiedFrobenius
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField (localResidueDatum K))
        (concreteFiniteAbstractExtension K L i).field
        (concreteFiniteAbstractExtension K L i).below) := by
  let D := localResidueDatum K
  let A := concreteAbsoluteUnits K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  let B := concreteFiniteAbstractBase K
  let E := concreteFiniteAbstractExtension K L i
  letI : Finite (B.field.toSubgroup ⧸ extensionSubgroup B.field E.field E.below) := E.finite
  let q := D.unramifiedFrobenius (B.toFiniteResidueAbstractField D) E.field E.below
  have hf := v.unramifiedReciprocity_frobenius_image
    (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf) B E.field E.below hu
  have hr := D.normResidueSymbol_finiteReciprocityHom A v hcf B E q
  rw [hf] at hr
  have hp : concreteBaseUnitsEquivFixed K (Additive.ofMul (chosenPrime K)) =
      v.chosenPrimeElement B := (concreteBaseUnitsEquivFixed K).apply_symm_apply _
  have he : concreteFiniteArtinClass K L i D v hcf (Additive.ofMul (chosenPrime K)) =
      Additive.ofMul (Abelianization.of q) := by
    change D.normResidueSymbol A v hcf B E
      (finiteNormClass A B.field E.field E.below
        (concreteBaseUnitsEquivFixed K (Additive.ofMul (chosenPrime K)))) = _
    rw [hp]
    exact hr
  change (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
    ((concreteFiniteQuotientEquivGal K L i).abelianizationCongr
      (concreteFiniteArtinClass K L i D v hcf (Additive.ofMul (chosenPrime K))).toMul) = _
  rw [he]
  change (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
    ((concreteFiniteQuotientEquivGal K L i).abelianizationCongr (Abelianization.of q)) = _
  rw [abelianizationCongr_of]
  exact (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm_apply_apply _

lemma base_residueDegree :
    (concreteFiniteAbstractBase K).residueDegree (localResidueDatum K) = 1 := by
  apply Subtype.ext
  change (((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
    (localResidueDatum K)).residueDegree : ℕ) = 1
  apply Nat.cast_injective (R := Cardinal)
  rw [← DegreeData.FiniteResidueAbstractField.residueDegreeCardinal_eq_coe]
  change (localResidueDatum K).residueDegreeCardinal (concreteAbsoluteBase K) = 1
  rw [concreteAbsoluteBase_eq_base]
  exact (localResidueDatum K).residueDegreeCardinal_baseField

lemma normToBase_eq_cast {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (H : ClosedSubgroup G) (hH : H = baseField G)
    [Finite ((baseField G).toSubgroup ⧸ extensionSubgroup (baseField G) H (le_baseField H))]
    (a : KummerTheory.ambientFixedAddSubgroup A H) :
    normToBase A H a = (AddEquiv.addSubgroupCongr
      (congrArg (KummerTheory.ambientFixedAddSubgroup A) hH)) a := by
  subst H
  exact relativeNorm_self A (baseField G) a

lemma chosenPrime_valuationMap :
    concreteValuationMap K (Additive.ofMul (chosenPrime K)) = 1 := by
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let B := concreteFiniteAbstractBase K
  letI : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
    extensionSubgroup (baseField (concreteAbsoluteGalois K)) B.field (le_baseField B.field)) := B.finite
  let π := v.chosenPrimeElement B
  have hr : B.residueDegree D = 1 := base_residueDegree K
  have hv : v.dividedAt B π = 1 :=
    congrArg Subtype.val (v.valuationAt_chosenPrimeElement B)
  have hn : v.normCompositeAt B π = 1 := by
    rw [← v.residueDegree_nsmul_dividedAt B π, hr, PNat.val_ofNat, one_nsmul, hv]
  have hn' : concreteBaseValuation K
      (concreteBaseUnitsEquiv K (Additive.ofMul (chosenPrime K))) = 1 := by
    change concreteBaseValuation K _ = 1 at hn
    rw [show normToBase (concreteAbsoluteUnits K) B.field π =
      concreteBaseUnitsEquiv K (Additive.ofMul (chosenPrime K)) by
        rw [@normToBase_eq_cast (concreteAbsoluteGalois K) _ _
          (concreteAbsoluteUnits K) B.field (concreteAbsoluteBase_eq_base K) B.finite π]
        simp only [concreteBaseUnitsEquiv, chosenPrime, AddEquiv.trans_apply,
          ofMul_toMul, AddEquiv.apply_symm_apply]
        rfl] at hn
    exact hn
  rw [concreteBaseValuation_apply_unit] at hn'
  change ((concreteValuationMap K (Additive.ofMul (chosenPrime K)) : ℤ) : ZHat) = (1 : ZHat) at hn'
  have hi : Function.Injective (fun n : ℤ => (n : ZHat)) := by
    intro a b hab
    have hh : ∀ n : ℕ, 0 < n → (a : ZMod n) = (b : ZMod n) := by
      intro n hn
      exact congrArg (zHatReduction n hn) hab
    have hd : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ a-b := by
      intro n hn
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub b a n).1 (hh n hn).symm
    by_contra hne
    have hab0 : a-b ≠ 0 := sub_ne_zero.mpr hne
    have hm := hd ((a-b).natAbs+1) (by omega)
    have hdn : (a-b).natAbs+1 ∣ (a-b).natAbs := by
      exact Int.natCast_dvd.mp hm
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hab0) hdn
    omega
  apply hi
  simpa using hn'

end
end NT0345R5ArtinFrobenius

end NT0345Inline_R5ArtinFrobenius


/-! ### Inlined from `.workspace/tmp/NT0345R5LaurentNormalization.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5LaurentNormalization

namespace NT0345R5LaurentNormalization
noncomputable section
open scoped ValuativeRel WithZero
open LeanNTBench.LocalField LocalFieldTheory LocalClassFieldTheory
open RamificationTheory.HilbertRamification.ValuationSubring
variable (k : Type) [Field k] [Finite k]

def integerEquiv :
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).integer ≃+* 𝒪[LaurentSeries k] := by
  let h : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).integer =
      (ValuativeRel.valuation (LaurentSeries k)).integer := by
    ext x
    exact (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).vle_one_iff.symm.trans
      (ValuativeRel.valuation (LaurentSeries k)).vle_one_iff
  exact RingEquiv.subringCongr h

def residueEquiv : k ≃+*
    decompositionResidueField (LaurentSeries k) (localSeparableValuationSubring (LaurentSeries k)) :=
  (PowerSeries.residueFieldOfPowerSeries (k := k)).symm.trans
    ((IsLocalRing.ResidueField.mapEquiv
      ((powerSeriesEquivLaurentIntegers k).trans (integerEquiv k))).trans
        (localBaseResidueEquivDecompositionResidue (LaurentSeries k)))

lemma residue_card : Fintype.card
    (decompositionResidueField (LaurentSeries k) (localSeparableValuationSubring (LaurentSeries k))) =
    Nat.card k := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (residueEquiv k).toEquiv).symm

lemma orderIso_int_eq (e : ℤ ≃+o ℤ) (n : ℤ) : e n = n := by
  have h1 : e 1 = 1 := by
    have hp : 0 < e 1 := by simpa using e.strictMono (show (0:ℤ)<1 by omega)
    have hp' : 0 < e.symm 1 := by simpa using e.symm.strictMono (show (0:ℤ)<1 by omega)
    have hle : e 1 ≤ 1 := by
      have := e.strictMono.monotone (show 1 ≤ e.symm 1 by omega)
      simpa using this
    omega
  have h := map_zsmul e n (1 : ℤ)
  change e (n * 1) = n * e 1 at h
  simpa only [mul_one, h1] using h

lemma orderIso_withZero_eq (e : ℤᵐ⁰ ≃*o ℤᵐ⁰) (x : ℤᵐ⁰) : e x = x := by
  let u : Multiplicative ℤ ≃*o Multiplicative ℤ :=
    OrderMonoidIso.unitsWithZero.symm.trans (e.unitsCongr.trans OrderMonoidIso.unitsWithZero)
  have hu : ∀ n : ℤ, (u (Multiplicative.ofAdd n)).toAdd = n :=
    orderIso_int_eq (OrderMonoidIso.toAdditive u)
  cases x with
  | zero => exact map_zero e
  | coe a =>
    have h := congrArg (fun n : ℤ => WithZero.exp n) (hu a.toAdd)
    simpa [u, OrderMonoidIso.unitsWithZero, OrderMonoidIso.unitsCongr, WithZero.exp] using h

abbrev v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v

def fullValueIso : ValuativeRel.ValueGroupWithZero (LaurentSeries k) ≃*o ℤᵐ⁰ := by
  let f := MonoidWithZeroHom.ValueGroup₀.embedding (f := v k)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := LaurentSeries.valuation_surjective k y
    refine ⟨MonoidWithZeroHom.ValueGroup₀.restrict₀ (v k) x, ?_⟩
    change MonoidWithZeroHom.ValueGroup₀.embedding (MonoidWithZeroHom.ValueGroup₀.restrict₀ (v k) x) = y
    rw [MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
    exact hx
  let e : MonoidWithZeroHom.ValueGroup₀ (v k) ≃*o ℤᵐ⁰ :=
    { __ := MulEquiv.ofBijective f.toMonoidHom
        ⟨MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective, hs⟩
      map_le_map_iff' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.le_iff_le }
  exact (ValuativeRel.ValueGroupWithZero.orderMonoidIso (v k)).trans e

lemma fullValueIso_apply (x : LaurentSeries k) :
    fullValueIso k (ValuativeRel.valuation (LaurentSeries k) x) = v k x := by
  change MonoidWithZeroHom.ValueGroup₀.embedding
    ((ValuativeRel.ValueGroupWithZero.orderMonoidIso (v k))
      (ValuativeRel.valuation (LaurentSeries k) x)) = v k x
  rw [ValuativeRel.ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀,
    MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]

lemma normalized_valuation (x : LaurentSeries k) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LaurentSeries k)
      (ValuativeRel.valuation (LaurentSeries k) x) = v k x := by
  let e := (fullValueIso k).symm.trans
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LaurentSeries k))
  have h := orderIso_withZero_eq e (fullValueIso k (ValuativeRel.valuation (LaurentSeries k) x))
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LaurentSeries k)
    ((fullValueIso k).symm (fullValueIso k (ValuativeRel.valuation (LaurentSeries k) x))) = _ at h
  rw [(fullValueIso k).symm_apply_apply, fullValueIso_apply] at h
  exact h

lemma valuation_eq_order (x : LaurentSeries k) (hx : x ≠ 0) :
    v k x = WithZero.exp (-x.order) := by
  have hv0 : v k x ≠ 0 := (map_ne_zero (v k)).2 hx
  apply le_antisymm
  · exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).2
      (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi)
  · rw [← WithZero.exp_log hv0]
    apply WithZero.exp_le_exp.mpr
    by_contra h
    have hc : x.coeff x.order = 0 :=
      (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero k hv0).1 le_rfl
        x.order (by omega)
    exact HahnSeries.coeff_order_ne_zero hx hc

lemma valuationMap_eq_order (a : (LaurentSeries k)ˣ) :
    ClassFormation.concreteValuationMap (LaurentSeries k) (Additive.ofMul a) =
      -(a : LaurentSeries k).order := by
  rw [ClassFormation.concreteValuationMap_apply]
  apply WithZero.exp_injective
  have he (z : ℤᵐ⁰) (hz : z ≠ 0) :
      WithZero.exp (Multiplicative.toAdd (WithZero.unzero hz)) = z := by
    exact WithZero.coe_unzero hz
  rw [he]
  exact (normalized_valuation k (a : LaurentSeries k)).trans
    (valuation_eq_order k (a : LaurentSeries k) a.ne_zero)

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

lemma traceResidue_constant (c : k) (a : (LaurentSeries k)ˣ) :
    traceResidue k p (HahnSeries.single 0 c) a =
      Algebra.trace (ZMod p) k (c * ((a : LaurentSeries k).order : k)) := by
  rw [traceResidue, NT0345R5Cartier.residue_euler_log,
    HahnSeries.coeff_single_mul, sub_self,
    NT0345R5Cartier.logarithmic_euler_eq, HahnSeries.coeff_add,
    HahnSeries.coeff_single_same]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries]
  simp [NT0345R5Cartier.elog]

end
end NT0345R5LaurentNormalization

end NT0345Inline_R5LaurentNormalization


/-! ### Inlined from `.workspace/tmp/NT0345R5ConstantArtin.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ConstantArtin

namespace NT0345R5ConstantArtin
noncomputable section
open ClassFormation LocalFieldTheory LocalClassFieldTheory
open LeanNTBench.LocalField
open NT0345R5ActualNorm NT0345R5ConstantResidue NT0345R5ArtinFrobenius
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime]
variable (K : Type) [Field K] [CharP K p]

abbrev L := scalarArtinSchreierRootField p K (1 : K)
abbrev rootEmbedding : L K →ₐ[K] SeparableClosure K :=
  artinSchreierWittRootEmbedding p K 1 ((wittLengthOneEquiv p K).symm (1 : K))

lemma root_adjoin_eq_top :
    IntermediateField.adjoin K ({asRootValue K (1 : K)} : Set (L K)) = ⊤ := by
  apply IntermediateField.map_injective (L K).val
  have hval : ((asRootValue K (1 : K) : L K) : AlgebraicClosure K) =
      (artinSchreierWittRootInAlgebraicClosure p K 1
        ((wittLengthOneEquiv p K).symm (1 : K))).coeff 0 := rfl
  have hs : (L K).val '' ({asRootValue K (1 : K)} : Set (L K)) =
      Set.range (fun i : Fin 1 =>
        (artinSchreierWittRootInAlgebraicClosure p K 1
          ((wittLengthOneEquiv p K).symm (1 : K))).coeff i) := by
    ext y
    simp [hval, eq_comm]
  rw [IntermediateField.adjoin_map, hs, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

lemma embedded_root_equation :
    (rootEmbedding K (asRootValue K (1 : K)))^p - rootEmbedding K (asRootValue K (1 : K)) = 1 := by
  have h := congrArg (rootEmbedding K) (asRootValue_equation K (1 : K))
  simpa only [map_sub, map_pow, map_one] using h

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [hK : Algebra (ZMod p) K] [hE : Algebra (ZMod p) (SeparableClosure K)]
  [hTower : @IsScalarTower (ZMod p) K (SeparableClosure K) hK.toSMul
    (inferInstance : Algebra K (SeparableClosure K)).toSMul hE.toSMul]
include hK hE hTower

lemma embedded_root_integral :
    IsIntegral (ZMod p) (rootEmbedding K (asRootValue K (1 : K))) :=
  integral_as_root (1 : ZMod p) _ (by simpa using embedded_root_equation K)

instance rootFinite : FiniteDimensional K (L K) :=
  artinSchreierWittRootField_finiteDimensional p K 1
    ((wittLengthOneEquiv p K).symm (1 : K))

lemma root_unramified :
    (DegreeData.AbstractExtension.mk
      (concreteFiniteAbstractExtension K (L K) (rootEmbedding K)).field
      (concreteFiniteAbstractBase K).field
      (concreteFiniteAbstractExtension K (L K) (rootEmbedding K)).below).IsUnramified
        (localResidueDatum K) := by
  intro σ hσ
  change σ ∈ (AlgHom.fieldRange (rootEmbedding K)).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := (AlgHom.mem_fieldRange).mp hy
  have he : σ.toAlgHom.comp (rootEmbedding K) = rootEmbedding K := by
    apply IntermediateField.adjoin_algHom_ext K
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact @inertia_fixes_integral (ZMod p) _ _ K _ _ _ _ hK hE hTower
      σ hσ.2 _ (embedded_root_integral (p := p) K)
  exact AlgHom.congr_fun he z

def chosenSigma : (concreteFiniteAbstractBase K).field.toSubgroup :=
  Classical.choose ((localResidueDatum K).normalizedDegree_surjective
    ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField (localResidueDatum K))
    (Multiplicative.ofAdd (1 : ZHat)))

lemma chosenSigma_degree : localResidueDegree K (chosenSigma K).1 =
    Multiplicative.ofAdd (1 : ZHat) := by
  let D := localResidueDatum K
  let B := concreteFiniteAbstractBase K
  have hn : D.normalizedDegree (B.toFiniteResidueAbstractField D) (chosenSigma K) =
      Multiplicative.ofAdd (1 : ZHat) := Classical.choose_spec
        (D.normalizedDegree_surjective (B.toFiniteResidueAbstractField D)
          (Multiplicative.ofAdd (1 : ZHat)))
  have he := D.residueDegree_nsmul_normalizedDegree (B.toFiniteResidueAbstractField D) (chosenSigma K)
  have hr : ((B.toFiniteResidueAbstractField D).residueDegree : ℕ) = 1 :=
    congrArg PNat.val (NT0345R5ArtinFrobenius.base_residueDegree K)
  rw [hr, one_nsmul, hn] at he
  exact congrArg Multiplicative.ofAdd he.symm

lemma artin_chosenPrime_root :
    rootEmbedding K ((concreteLocalAbelianArtinHom K (L K) (rootEmbedding K)
      (chosenPrime K)) (asRootValue K (1 : K))) =
      (chosenSigma K).1 (rootEmbedding K (asRootValue K (1 : K))) := by
  rw [artin_chosenPrime K (L K) (rootEmbedding K) (root_unramified K)]
  change rootEmbedding K ((concreteFiniteQuotientEquivGal K (L K) (rootEmbedding K)
    (QuotientGroup.mk' _ (chosenSigma K))) (asRootValue K (1 : K))) = _
  exact concreteFiniteQuotientEquivGal_mk_apply K (L K) (rootEmbedding K) _ _

lemma scalar_character_spec (τ : L K ≃ₐ[K] L K) :
    algebraMap (ZMod p) (L K) (scalarArtinSchreierCharacter p K (1 : K) τ) =
      τ (asRootValue K (1 : K)) - asRootValue K (1 : K) := by
  have he := artinSchreierWittCharacter_spec p K 1
    ((wittLengthOneEquiv p K).symm (1 : K)) τ
  have hc := congrArg (wittLengthOneEquiv p (L K)) he
  rw [artinSchreierWittDisplacement, map_sub] at hc
  change (primeFieldTruncatedWittMap p 1 (L K)
    (artinSchreierWittCharacter p K 1 ((wittLengthOneEquiv p K).symm (1 : K)) τ)).coeff 0 =
    (artinSchreierWittConjugate p K 1 ((wittLengthOneEquiv p K).symm (1 : K)) τ).coeff 0 -
    (artinSchreierWittRootInField p K 1 ((wittLengthOneEquiv p K).symm (1 : K))).coeff 0 at hc
  rw [primeFieldTruncatedWittMap, artinSchreierWittConjugate,
    truncatedWittMap_coeff, truncatedWittMap_coeff] at hc
  convert hc using 1
  exact congrArg (fun f : ZMod p →+* L K =>
    f (scalarArtinSchreierCharacter p K (1 : K) τ)) (RingHom.ext_zmod _ _)

end
end NT0345R5ConstantArtin

end NT0345Inline_R5ConstantArtin


/-! ### Inlined from `.workspace/tmp/NT0345R5ScalarComparison.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5ScalarComparison

namespace NT0345R5ScalarComparison
noncomputable section
open LeanNTBench.LocalField
open Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

lemma exists_scalar_comparison (x : LaurentSeries k) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a : (LaurentSeries k)ˣ,
      scalarArtinSchreierSymbol p k x a = c * traceResidue k p x a := by
  by_cases hx : ∃ y : LaurentSeries k, y^p-y=x
  · obtain ⟨y, rfl⟩ := hx
    refine ⟨1, one_ne_zero, ?_⟩
    intro a
    rw [scalarArtinSchreierSymbol_coboundary, NT0345R5Cartier.traceResidue_coboundary, mul_zero]
  · obtain ⟨b, hb⟩ := NT0345R5NormalForm.exists_detector x hx
    have hs : scalarArtinSchreierSymbol p k x b ≠ 0 := by
      intro h
      exact hb (NT0345R5ActualNorm.actual_norm_trace_zero x b
        ((scalarArtinSchreierSymbol_eq_zero_iff_norm x b).1 h))
    let c := scalarArtinSchreierSymbol p k x b / traceResidue k p x b
    refine ⟨c, div_ne_zero hs hb, ?_⟩
    have he := characters_equal_of_norms_and_calibration
      (scalarArtinSchreierSymbol p k x) (fun a => c * traceResidue k p x a)
      (scalarArtinSchreierSymbol_mul x)
      (by intro a d; change c * traceResidue k p x (a*d) = _; rw [traceResidue_mul, mul_add])
      (by
        intro a ha
        change c * traceResidue k p x a = 0
        rw [NT0345R5ActualNorm.actual_norm_trace_zero x a
          ((scalarArtinSchreierSymbol_eq_zero_iff_norm x a).1 ha), mul_zero])
      b hs (by dsimp [c]; rw [div_mul_cancel₀ _ hb])
    exact congrFun he

lemma scalar_zero_iff (x : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    scalarArtinSchreierSymbol p k x a = 0 ↔ traceResidue k p x a = 0 := by
  obtain ⟨c, hc, he⟩ := exists_scalar_comparison x
  rw [he a, mul_eq_zero, or_iff_right hc]

end
end NT0345R5ScalarComparison

end NT0345Inline_R5ScalarComparison


/-! ### Inlined from `.workspace/tmp/NT0345R5Bilinearity.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5Bilinearity

/-! Inline reuse of NT0349 scratch, retaining its attribution.
The tower restriction code derives from the verified NT0347 solution. -/

/-! Inlined from NT0349ArtinTowerRestrict.lean -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000

/-! The tower restriction of the concrete local abelian Artin map,
copy-inlined from `solutions/Neukirch_ANT_V_1_Ex3.lean` (the NT-0347 chain),
inside the NT0349 scratch namespace. -/

namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) =
      concreteFiniteQuotientEquivGal K E E.val
        (QuotientGroup.mk σ) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val ((AlgEquiv.restrictNormalHom E)
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) x) =
      F.val ((concreteFiniteQuotientEquivGal K F F.val
        (QuotientGroup.mk σ))
          (IntermediateField.inclusion hEF x)) :=
            congrArg F.val (AlgEquiv.restrictNormal_commutes
              (concreteFiniteQuotientEquivGal K F F.val
                (QuotientGroup.mk σ)) E x)
    _ = σ.1 (F.val (IntermediateField.inclusion hEF x)) :=
      ClassFormation.concreteFiniteQuotientEquivGal_mk_apply
        K F F.val σ (IntermediateField.inclusion hEF x)
    _ = σ.1 (E.val x) := rfl
    _ = E.val ((concreteFiniteQuotientEquivGal K E E.val
          (QuotientGroup.mk σ)) x) :=
      (ClassFormation.concreteFiniteQuotientEquivGal_mk_apply K E E.val σ x).symm

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation

theorem concreteExtension_field_le
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    (concreteFiniteAbstractExtension K F F.val).field.toSubgroup ≤
      (concreteFiniteAbstractExtension K E E.val).field.toSubgroup := by
  change
    (concreteClosedFixingSubgroup K (AlgHom.fieldRange F.val)).toSubgroup ≤
      (concreteClosedFixingSubgroup K (AlgHom.fieldRange E.val)).toSubgroup
  simp only [IntermediateField.fieldRange_val]
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

theorem commGroup_abelianizationCongr_of
    {G H : Type*} [Group G] [CommGroup H]
    (q : G ≃* H) (x : G) :
    (Abelianization.equivOfComm (H := H)).symm
        (q.abelianizationCongr (Abelianization.of x)) = q x := by
  exact
    (congrArg (Abelianization.equivOfComm (H := H)).symm
      (abelianizationCongr_of q x)).trans
      ((Abelianization.equivOfComm (H := H)).symm_apply_apply (q x))

end NT0349Scratch


set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  let B := concreteAbsoluteBase K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let qE := concreteFiniteQuotientEquivGal K E E.val
  let qF := concreteFiniteQuotientEquivGal K F F.val
  have hrestriction :
      normResidueNaturalityAbelianizedRestriction
          B B EE.field EF.field EE.below EF.below le_rfl
          (concreteExtension_field_le K E F hEF)
          (Abelianization.of (QuotientGroup.mk σ)) =
        Abelianization.of (QuotientGroup.mk σ) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      B B EE.field EF.field EE.below EF.below le_rfl
      (concreteExtension_field_le K E F hEF) σ
  calc
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          (qF.abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      AlgEquiv.restrictNormalHom E (qF (QuotientGroup.mk σ)) :=
      congrArg (AlgEquiv.restrictNormalHom E)
        (commGroup_abelianizationCongr_of qF (QuotientGroup.mk σ))
    _ = qE (QuotientGroup.mk σ) :=
      concreteQuotient_restrict_mk K E F hEF σ
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (Abelianization.of (QuotientGroup.mk σ))) :=
      (commGroup_abelianizationCongr_of qE (QuotientGroup.mk σ)).symm
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl
            (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) :=
      congrArg (fun w =>
        (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
          (qE.abelianizationCongr w)) hrestriction.symm

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (z : Abelianization
      (concreteFiniteAbstractExtension K F F.val).extensionQuotient) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr z)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF) z)) := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  exact concreteQuotient_abelianized_restrict_mk K E F hEF σ

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

theorem concreteLocalAbelianArtinHom_restrict
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (a : Kˣ) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        (concreteLocalAbelianArtinHom K F F.val a) =
      concreteLocalAbelianArtinHom K E E.val a := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
    (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
  let B := concreteAbsoluteBase K
  let A := concreteAbsoluteUnits K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EF.field EF.below).Normal := EF.normal
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) := EE.finite
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below) := EF.finite
  let xE := finiteNormClass A B EE.field EE.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  let xF := finiteNormClass A B EF.field EF.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  have hFE : EF.field.toSubgroup ≤ EE.field.toSubgroup :=
    concreteExtension_field_le K E F hEF
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext σ
      constructor
      · intro _
        trivial
      · intro _
        exact σ.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) := {
    field := concreteFiniteAbstractBase K
    base := concreteFiniteAbstractBase K
    below := le_rfl
    finiteQuotient := hBBFinite }
  letI : (extensionSubgroup T.base.field EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup T.field.field EF.field EF.below).Normal := EF.normal
  letI : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := EE.finite
  letI : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EF.field EF.below) := EF.finite
  have hnorm : finiteReciprocityNaturalityNormMap A
      B B EE.field EF.field EE.below EF.below le_rfl hFE xF = xE := by
    let aB := concreteBaseUnitsEquivFixed K (Additive.ofMul a)
    have hmap := finiteReciprocityNaturalityNormMap_finiteNormClass
      A B B EE.field EF.field EE.below EF.below le_rfl hFE aB
    exact hmap.trans (congrArg
      (finiteNormClass A B EE.field EE.below)
      (relativeNorm_self A B aB))
  have hraw := D.normResidueNaturality_norm_restriction
    A v hcf T EE.field EF.field EE.below EF.below hFE
  have hrawa := DFunLike.congr_fun hraw xF
  change _ = D.normResidueSymbol A v hcf
    (concreteFiniteAbstractBase K) EE
    (finiteReciprocityNaturalityNormMap A B B EE.field EF.field
      EE.below EF.below le_rfl hFE xF) at hrawa
  rw [hnorm] at hrawa
  let zF := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EF xF
  let zE := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
      B B EE.field EF.field EE.below EF.below le_rfl hFE
      (Additive.toMul zF) = Additive.toMul zE :=
    congrArg Additive.toMul hrawa
  change AlgEquiv.restrictNormalHom E
      ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
        ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
          (Additive.toMul zF))) =
    (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
        (Additive.toMul zE))
  calc
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl hFE
            (Additive.toMul zF))) :=
      concreteQuotient_abelianized_restrict K E F hEF (Additive.toMul zF)
    _ = _ := congrArg (fun w =>
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr w)) hz

end NT0349Scratch


namespace NT0349Scratch

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

/-- Pointwise restriction of the concrete finite quotient Galois equivalence
in an arbitrary finite abelian tower.  Ported from the recovered
`LocalReciprocity/GeneralTowerNaturality.lean`
(`towerRestrict_abstractQuotient_mk`). -/
theorem concreteFiniteQuotientEquivGal_restrictNormalHom_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (sigma : (concreteAbsoluteBase K).toSubgroup) :
    AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma)) =
      concreteFiniteQuotientEquivGal K E
        (iL.comp (IsScalarTower.toAlgHom K E L))
        (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma)) := by
  let iE := iL.comp (IsScalarTower.toAlgHom K E L)
  apply AlgEquiv.ext
  intro x
  apply iE.injective
  calc
    iE ((AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))) x) =
        iL ((concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))
          (algebraMap E L x)) := by
      change
        iL (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))) x)) =
          iL ((concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))
            (algebraMap E L x))
      exact congrArg iL
        (AlgEquiv.restrictNormal_commutes
          (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma)) E x)
    _ = sigma.1 (iL (algebraMap E L x)) :=
      concreteFiniteQuotientEquivGal_mk_apply K L iL sigma (algebraMap E L x)
    _ = sigma.1 (iE x) := rfl
    _ = iE ((concreteFiniteQuotientEquivGal K E iE
          (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))) x) :=
      (concreteFiniteQuotientEquivGal_mk_apply K E iE
        (Subgroup.inclusion le_rfl sigma) x).symm

/-- Restriction of abelianized finite quotients computes to the abstract
norm-residue restriction, in an arbitrary finite abelian tower.  Ported from
the recovered reference (`towerRestrict_abstractAbelianization`). -/
theorem concreteQuotient_abelianized_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (z : Abelianization
      (concreteFiniteAbstractExtension K L iL).extensionQuotient) :
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          ((concreteFiniteQuotientEquivGal K L iL).abelianizationCongr z)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E
          (iL.comp (IsScalarTower.toAlgHom K E L))).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E
              (iL.comp (IsScalarTower.toAlgHom K E L))).field
            (concreteFiniteAbstractExtension K L iL).field
            (concreteFiniteAbstractExtension K E
              (iL.comp (IsScalarTower.toAlgHom K E L))).below
            (concreteFiniteAbstractExtension K L iL).below
            le_rfl
            (by
              change (AlgHom.fieldRange iL).fixingSubgroup ≤
                (AlgHom.fieldRange
                  (iL.comp (IsScalarTower.toAlgHom K E L))).fixingSubgroup
              apply IntermediateField.fixingSubgroup_le
              intro x hx
              obtain ⟨y, rfl⟩ := hx
              exact ⟨algebraMap E L y, rfl⟩)
            z)) := by
  let B := concreteAbsoluteBase K
  let EE := concreteFiniteAbstractExtension K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let EL := concreteFiniteAbstractExtension K L iL
  let qE := concreteFiniteQuotientEquivGal K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let qL := concreteFiniteQuotientEquivGal K L iL
  let : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  let : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr
            (Abelianization.of (QuotientGroup.mk sigma)))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            _
            (Abelianization.of (QuotientGroup.mk sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            _
            (Abelianization.of (QuotientGroup.mk sigma))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (Abelianization.of
            (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      qE (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))
  exact concreteFiniteQuotientEquivGal_restrictNormalHom_tower K E L iL sigma

/-- The concrete abelian local Artin map restricts along the actual Galois
restriction map in an arbitrary finite abelian tower, for embeddings into the
chosen separable closure.  Ported from the recovered reference
(`concreteNormResidueAutomorphism_restrict_tower` at the Artin level). -/
theorem concreteAbelianArtinHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K))
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E (concreteAbelianArtinHom K L iL D v hcf a) =
      concreteAbelianArtinHom K E (iL.comp (IsScalarTower.toAlgHom K E L))
        D v hcf a := by
  let B := concreteAbsoluteBase K
  let BF := concreteFiniteAbstractBase K
  let EE := concreteFiniteAbstractExtension K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let EL := concreteFiniteAbstractExtension K L iL
  let qE := concreteFiniteQuotientEquivGal K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let qL := concreteFiniteQuotientEquivGal K L iL
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) := EE.finite
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below) := EL.finite
  let xE := finiteNormClass (concreteAbsoluteUnits K) B EE.field EE.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  let xL := finiteNormClass (concreteAbsoluteUnits K) B EL.field EL.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  have hLE : EL.field.toSubgroup ≤ EE.field.toSubgroup := by
    change (AlgHom.fieldRange iL).fixingSubgroup ≤
      (AlgHom.fieldRange (iL.comp (IsScalarTower.toAlgHom K E L))).fixingSubgroup
    apply IntermediateField.fixingSubgroup_le
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨algebraMap E L y, rfl⟩
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  letI : (extensionSubgroup T.base.field EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup T.field.field EL.field EL.below).Normal := EL.normal
  letI : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := EE.finite
  letI : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EL.field EL.below) := EL.finite
  have hnorm : finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL = xE := by
    dsimp only [xL, xE]
    rw [finiteReciprocityNaturalityNormMap_finiteNormClass,
      relativeNorm_self]
  have hraw := D.normResidueNaturality_norm_restriction
    (concreteAbsoluteUnits K) v hcf
    T EE.field EL.field EE.below EL.below hLE
  have hrawa := DFunLike.congr_fun hraw xL
  change _ =
    D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL) at hrawa
  rw [hnorm] at hrawa
  let zL := D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EL xL
  let zE := D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl hLE
        (Additive.toMul zL) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  change
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr (Additive.toMul zE))
  calc
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl hLE
            (Additive.toMul zL))) :=
      concreteQuotient_abelianized_restrict_tower K E L iL (Additive.toMul zL)
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
          (qE.abelianizationCongr w)) hz

/-- The actual finite abelian local Artin maps commute with the genuine
restriction homomorphism in every finite abelian tower `K ⊂ E ⊂ L`. -/
theorem concreteLocalAbelianArtinHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K) :
    (AlgEquiv.restrictNormalHom E).comp
        (concreteLocalAbelianArtinHom K L iL) =
      concreteLocalAbelianArtinHom K E
        (iL.comp (IsScalarTower.toAlgHom K E L)) := by
  apply MonoidHom.ext
  intro a
  exact concreteAbelianArtinHom_restrict_tower K E L iL
    (localResidueDatum K) (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K) a

end NT0349Scratch


/-! Inlined from nt0349_partial.lean -/

namespace NT0349Partial
open LeanNTBench.LocalField
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : ℕ)

theorem property_one (x : TruncatedWittVector p n K) (a : Kˣ) :
    primeFieldTruncatedWittMap p n (artinSchreierWittRootField p K n x)
      (wittNormResidueSymbol p K n x a) =
      artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a) := by
  exact artinSchreierWittCharacter_spec p K n x _

theorem property_three (x : TruncatedWittVector p n K) (a b : Kˣ) :
    wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b := by
  change artinSchreierWittCharacter p K n x
      (wittLocalArtinHom p K n x (a * b)) = _
  rw [map_mul]
  exact artinSchreierWittCharacter_mul p K n x _ _

theorem property_four (x : TruncatedWittVector p n K) (a : Kˣ) :
    wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a := by
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hk := ClassFormation.concreteAbelianArtinHom_ker K
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootEmbedding p K n x)
    (LocalClassFieldTheory.localResidueDatum K)
    (LocalClassFieldTheory.concreteLocalHenselianValuation K)
    (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 := by
    have h := (artinSchreierWittCharacterHom p K n x).map_one
    exact congrArg Multiplicative.toAdd h
  constructor
  · intro h
    have hchar : artinSchreierWittCharacter p K n x
        (wittLocalArtinHom p K n x a) =
        artinSchreierWittCharacter p K n x 1 := by
      simpa [wittNormResidueSymbol, hzero] using h
    have hartin : wittLocalArtinHom p K n x a = 1 :=
      (artinSchreierWittCharacter_injective p K n x) hchar
    change a ∈ (artinSchreierWittRootNorm p K n x).range
    change a ∈ ClassFieldTheory.fieldNormSubgroup K
      (artinSchreierWittRootField p K n x)
    rw [← hk]
    exact hartin
  · intro h
    have hartin : wittLocalArtinHom p K n x a = 1 := by
      have hn : a ∈ ClassFieldTheory.fieldNormSubgroup K
          (artinSchreierWittRootField p K n x) := h
      rw [← hk] at hn
      exact hn
    simp [wittNormResidueSymbol, hartin, hzero]

theorem property_five_forward (x : TruncatedWittVector p n K)
    (h : ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0) :
    x ∈ artinSchreierWittRange p n K := by
  let L := artinSchreierWittRootField p K n x
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 := by
    exact congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n x).map_one)
  have hfix (σ : L ≃ₐ[K] L) : σ = 1 := by
    obtain ⟨a, ha⟩ := ClassFormation.concreteAbelianArtinHom_surjective K L
      (artinSchreierWittRootEmbedding p K n x)
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K) σ
    apply artinSchreierWittCharacter_injective p K n x
    rw [← ha]
    exact (h a).trans hzero.symm
  have hcoord (i : Fin n) :
      (artinSchreierWittRootInField p K n x).coeff i ∈
        Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := L) _).2
    intro σ
    rw [hfix σ]
    rfl
  let y : TruncatedWittVector p n K :=
    TruncatedWittVector.mk p fun i => Classical.choose (hcoord i)
  have hy : truncatedWittMap (algebraMap K L) y =
      artinSchreierWittRootInField p K n x := by
    apply TruncatedWittVector.ext
    intro i
    simpa [y, truncatedWittMap_coeff] using Classical.choose_spec (hcoord i)
  change ∃ y, truncatedArtinSchreierWitt p n K y = x
  refine ⟨y, ?_⟩
  apply truncatedWittMap_injective (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
  rw [truncatedWittMap_artinSchreierWitt, hy]
  exact artinSchreierWittRootInField_eq p K n x

theorem property_five_reverse (x : TruncatedWittVector p n K)
    (hx : x ∈ artinSchreierWittRange p n K) :
    ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0 := by
  obtain ⟨b, rfl⟩ := hx
  let L := artinSchreierWittRootField p K n (truncatedArtinSchreierWitt p n K b)
  let ξ := artinSchreierWittRootInField p K n (truncatedArtinSchreierWitt p n K b)
  let β := truncatedWittMap (algebraMap K L) b
  have hker : truncatedArtinSchreierWitt p n L (ξ - β) = 0 := by
    rw [map_sub, artinSchreierWittRootInField_eq,
      ← truncatedWittMap_artinSchreierWitt]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n L)) (ξ - β)).mpr hker
  have hfix (σ : L ≃ₐ[K] L) :
      truncatedWittMap σ.toRingEquiv.toRingHom ξ = ξ := by
    have hconst : truncatedWittMap σ.toRingEquiv.toRingHom
        (primeFieldTruncatedWittMap p n L c) =
        primeFieldTruncatedWittMap p n L c := by
      apply TruncatedWittVector.ext
      intro i
      simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
      exact RingHom.congr_fun (Subsingleton.elim
        (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) L))
        (ZMod.castHom (dvd_refl p) L)) (c.coeff i)
    have hβ : truncatedWittMap σ.toRingEquiv.toRingHom β = β := by
      apply TruncatedWittVector.ext
      intro i
      simp [β, truncatedWittMap_coeff, σ.commutes]
    have hξ : ξ = primeFieldTruncatedWittMap p n L c + β := by
      calc
        ξ = (ξ - β) + β := (sub_add_cancel _ _).symm
        _ = primeFieldTruncatedWittMap p n L c + β := by rw [hc]
    rw [hξ, map_add, hconst, hβ]
  intro a
  have hzero : artinSchreierWittCharacter p K n
      (truncatedArtinSchreierWitt p n K b) 1 = 0 :=
    congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n
        (truncatedArtinSchreierWitt p n K b)).map_one)
  have hchar (σ : L ≃ₐ[K] L) :
      artinSchreierWittCharacter p K n
        (truncatedArtinSchreierWitt p n K b) σ = 0 := by
    apply primeFieldTruncatedWittMap_injective p n L
    rw [artinSchreierWittCharacter_spec, map_zero]
    change truncatedWittMap σ.toRingEquiv.toRingHom ξ - ξ = 0
    rw [hfix σ]
    exact sub_self _
  exact hchar _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem coboundary_root_field_eq_bot (b : TruncatedWittVector p n K) :
    artinSchreierWittRootField p K n
      (truncatedArtinSchreierWitt p n K b) = ⊥ := by
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n
    (truncatedArtinSchreierWitt p n K b)
  let β := truncatedWittMap (algebraMap K (AlgebraicClosure K)) b
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K) (ξ - β) = 0 := by
    rw [map_sub, artinSchreierWittRootInAlgebraicClosure_eq,
      ← truncatedWittMap_artinSchreierWitt]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (AlgebraicClosure K)))
      (ξ - β)).mpr hker
  have hfac : (algebraMap K (AlgebraicClosure K)).comp
      (ZMod.castHom (dvd_refl p) K) =
      ZMod.castHom (dvd_refl p) (AlgebraicClosure K) :=
    RingHom.ext_zmod _ _
  have hconst : truncatedWittMap (algebraMap K (AlgebraicClosure K))
      (primeFieldTruncatedWittMap p n K c) =
        primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun hfac (c.coeff i)
  have hξ : ξ = truncatedWittMap (algebraMap K (AlgebraicClosure K))
      (b + primeFieldTruncatedWittMap p n K c) := by
    rw [map_add, hconst]
    change ξ = β + primeFieldTruncatedWittMap p n (AlgebraicClosure K) c
    rw [hc]
    abel
  apply le_antisymm ?_ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨i, rfl⟩
  have hi := congrArg (TruncatedWittVector.coeff i) hξ
  rw [truncatedWittMap_coeff] at hi
  change ξ.coeff i ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
  rw [hi, IntermediateField.mem_bot]
  exact ⟨(b + primeFieldTruncatedWittMap p n K c).coeff i, rfl⟩

theorem property_five (x : TruncatedWittVector p n K) :
    (∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K := by
  constructor
  · exact property_five_forward n x
  · exact property_five_reverse n x

theorem property_six_reverse (a : Kˣ)
    (ha : IsPpowUnit K p n a) :
    ∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0 := by
  obtain ⟨b, rfl⟩ := ha
  intro x
  have hcard : Fintype.card (primeFieldTruncatedWitt p n) = p ^ n := by
    rw [TruncatedWittVector.card, ZMod.card]
  have hz : (p ^ n) • wittNormResidueSymbol p K n x b = 0 := by
    rw [← hcard]
    exact card_nsmul_eq_zero
  change artinSchreierWittCharacter p K n x
    (wittLocalArtinHom p K n x (b ^ p ^ n)) = 0
  rw [map_pow]
  have hm : ∀ m : ℕ, artinSchreierWittCharacter p K n x
      ((wittLocalArtinHom p K n x b) ^ m) =
        m • artinSchreierWittCharacter p K n x
          (wittLocalArtinHom p K n x b) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, zero_nsmul]
              exact congrArg Multiplicative.toAdd
                ((artinSchreierWittCharacterHom p K n x).map_one)
    | succ m ih =>
      rw [pow_succ, artinSchreierWittCharacter_mul, ih, succ_nsmul]
  exact (hm _).trans hz

/-- Clause (vi) reduces exactly to identifying the intersection of the
concrete Witt-root norm groups with the group of `p ^ n`-th powers. -/
theorem property_six_norm_reduction (a : Kˣ) :
    (∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0) ↔
    (∀ x : TruncatedWittVector p n K,
      IsArtinSchreierWittRootNorm p K n x a) := by
  exact forall_congr' fun x => property_four n x a

theorem property_six_of_norm_intersection
    (h : ∀ a : Kˣ,
      (∀ x : TruncatedWittVector p n K,
        IsArtinSchreierWittRootNorm p K n x a) →
        IsPpowUnit K p n a)
    (a : Kˣ) :
    (∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0) ↔
        IsPpowUnit K p n a := by
  constructor
  · exact h a ∘ (property_six_norm_reduction n a).mp
  · exact property_six_reverse n a

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_root_comparison (x y : TruncatedWittVector p n K) :
    ∃ c : primeFieldTruncatedWitt p n,
      artinSchreierWittRootInAlgebraicClosure p K n (x + y) =
        artinSchreierWittRootInAlgebraicClosure p K n x +
          artinSchreierWittRootInAlgebraicClosure p K n y +
            primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n (x + y)
  let η := artinSchreierWittRootInAlgebraicClosure p K n x +
    artinSchreierWittRootInAlgebraicClosure p K n y
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K)
      (ξ - η) = 0 := by
    rw [map_sub, show ξ = artinSchreierWittRootInAlgebraicClosure p K n (x + y) from rfl]
    rw [artinSchreierWittRootInAlgebraicClosure_eq, map_add]
    dsimp only [η]
    rw [map_add, artinSchreierWittRootInAlgebraicClosure_eq,
      artinSchreierWittRootInAlgebraicClosure_eq]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (AlgebraicClosure K)))
      (ξ - η)).mpr hker
  refine ⟨c, ?_⟩
  change ξ = η + primeFieldTruncatedWittMap p n (AlgebraicClosure K) c
  rw [hc]
  abel

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_root_field_le (x y : TruncatedWittVector p n K) :
    artinSchreierWittRootField p K n (x + y) ≤
      artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y := by
  let M := artinSchreierWittRootField p K n x ⊔
    artinSchreierWittRootField p K n y
  obtain ⟨c, hc⟩ := additive_root_comparison n x y
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨i, rfl⟩
  let X : TruncatedWittVector p n M := TruncatedWittVector.mk p
    (fun j => ⟨(artinSchreierWittRootInAlgebraicClosure p K n x).coeff j,
      (le_sup_left : artinSchreierWittRootField p K n x ≤ M)
        (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩)
  let Y : TruncatedWittVector p n M := TruncatedWittVector.mk p
    (fun j => ⟨(artinSchreierWittRootInAlgebraicClosure p K n y).coeff j,
      (le_sup_right : artinSchreierWittRootField p K n y ≤ M)
        (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩)
  have hX : truncatedWittMap M.subtype X =
      artinSchreierWittRootInAlgebraicClosure p K n x := by
    ext j
    rw [truncatedWittMap_coeff]
    rfl
  have hY : truncatedWittMap M.subtype Y =
      artinSchreierWittRootInAlgebraicClosure p K n y := by
    ext j
    rw [truncatedWittMap_coeff]
    rfl
  have hC : truncatedWittMap M.subtype
      (primeFieldTruncatedWittMap p n M c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext j
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (M.subtype.comp (ZMod.castHom (dvd_refl p) M))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff j)
  have hroot : artinSchreierWittRootInAlgebraicClosure p K n (x + y) =
      truncatedWittMap M.subtype (X + Y + primeFieldTruncatedWittMap p n M c) := by
    rw [map_add, map_add, hX, hY, hC]
    exact hc
  have hi := congrArg (TruncatedWittVector.coeff i) hroot
  rw [truncatedWittMap_coeff] at hi
  change (artinSchreierWittRootInAlgebraicClosure p K n (x + y)).coeff i ∈ M
  rw [hi]
  exact Subtype.property _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Additivity of the displacement of arbitrary chosen Witt roots under one
ambient Galois automorphism. This is the algebraic part of clause (ii). -/
theorem ambient_displacement_add (x y : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (truncatedWittMap σ.toRingEquiv.toRingHom
        (artinSchreierWittRootInAlgebraicClosure p K n (x + y)) -
      artinSchreierWittRootInAlgebraicClosure p K n (x + y)) =
      (truncatedWittMap σ.toRingEquiv.toRingHom
          (artinSchreierWittRootInAlgebraicClosure p K n x) -
        artinSchreierWittRootInAlgebraicClosure p K n x) +
      (truncatedWittMap σ.toRingEquiv.toRingHom
          (artinSchreierWittRootInAlgebraicClosure p K n y) -
        artinSchreierWittRootInAlgebraicClosure p K n y) := by
  obtain ⟨c, hc⟩ := additive_root_comparison n x y
  have hconst : truncatedWittMap σ.toRingEquiv.toRingHom
      (primeFieldTruncatedWittMap p n (AlgebraicClosure K) c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (σ.toRingEquiv.toRingHom.comp
          (ZMod.castHom (dvd_refl p) (AlgebraicClosure K)))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff i)
  rw [hc, map_add, map_add, hconst]
  abel

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A compositum of two abelian Galois intermediate fields is abelian Galois. -/
theorem abelianGalois_sup
    (E F : IntermediateField K (AlgebraicClosure K))
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    IsAbelianGalois K ↑(E ⊔ F : IntermediateField K (AlgebraicClosure K)) := by
  let M : IntermediateField K (AlgebraicClosure K) := E ⊔ F
  haveI : IsGalois K M := inferInstance
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  obtain ⟨σ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (K₁ := M) (E := AlgebraicClosure K) σ
  obtain ⟨τ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (K₁ := M) (E := AlgebraicClosure K) τ
  let δ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    (σ' * τ') / (τ' * σ')
  have hE : δ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom E) σ')
        ((AlgEquiv.restrictNormalHom E) τ')]
    exact div_self' _
  have hF : δ ∈ F.fixingSubgroup := by
    rw [← F.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom F) σ')
        ((AlgEquiv.restrictNormalHom F) τ')]
    exact div_self' _
  have hM : δ ∈ M.fixingSubgroup := by
    rw [show M.fixingSubgroup = E.fixingSubgroup ⊓ F.fixingSubgroup from
      IntermediateField.fixingSubgroup_sup]
    exact ⟨hE, hF⟩
  have hδ : (AlgEquiv.restrictNormalHom M) δ = 1 := by
    rw [← M.restrictNormalHom_ker] at hM
    exact MonoidHom.mem_ker.mp hM
  dsimp [δ] at hδ
  rw [map_div, map_mul, map_mul, div_eq_one] at hδ
  exact hδ

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem separable_image_le
    (E F : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsSeparable K E] [Algebra.IsSeparable K F]
    (hEF : E ≤ F) :
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) E)).fieldRange ≤
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) F)).fieldRange := by
  intro z hz
  obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  apply AlgHom.mem_fieldRange.mpr
  refine ⟨IntermediateField.inclusion hEF w, ?_⟩
  apply Subtype.ext
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_common_root_field_isAbelianGalois
    (x y : TruncatedWittVector p n K) :
    IsAbelianGalois K
      ↑((artinSchreierWittRootField p K n x) ⊔
        (artinSchreierWittRootField p K n y) :
          IntermediateField K (AlgebraicClosure K)) := by
  letI : IsAbelianGalois K (artinSchreierWittRootField p K n x) :=
    { is_comm := inferInstance }
  letI : IsAbelianGalois K (artinSchreierWittRootField p K n y) :=
    { is_comm := inferInstance }
  exact abelianGalois_sup
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootField p K n y)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem separable_image_isAbelianGalois
    (E : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsSeparable K E] [IsAbelianGalois K E] :
    IsAbelianGalois K
      ↑(IntermediateField.inclusion
        (le_separableClosure K (AlgebraicClosure K) E)).fieldRange := by
  let e := ClassFormation.concreteFiniteFieldRangeEquiv K E
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) E))
  letI : IsGalois K
      (IntermediateField.inclusion
        (le_separableClosure K (AlgebraicClosure K) E)).fieldRange :=
    IsGalois.of_algEquiv e
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  let q := AlgEquiv.autCongr e
  obtain ⟨σ', rfl⟩ := q.surjective σ
  obtain ⟨τ', rfl⟩ := q.surjective τ
  change (AlgEquiv.autCongr e) σ' * (AlgEquiv.autCongr e) τ' =
    (AlgEquiv.autCongr e) τ' * (AlgEquiv.autCongr e) σ'
  rw [← map_mul, ← map_mul, mul_comm]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Evaluating the chosen Witt character on an ambient automorphism agrees
with displacement of its root in the ambient algebraic closure. -/
theorem ambient_character_spec
    (x : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    primeFieldTruncatedWittMap p n (AlgebraicClosure K)
      (artinSchreierWittCharacter p K n x
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n x)) σ)) =
      truncatedWittMap σ.toRingEquiv.toRingHom
        (artinSchreierWittRootInAlgebraicClosure p K n x) -
        artinSchreierWittRootInAlgebraicClosure p K n x := by
  let E := artinSchreierWittRootField p K n x
  let τ := (AlgEquiv.restrictNormalHom E) σ
  have hroot : truncatedWittMap E.subtype
      (artinSchreierWittRootInField p K n x) =
        artinSchreierWittRootInAlgebraicClosure p K n x := by
    ext i
    rw [truncatedWittMap_coeff]
    rfl
  have hconst (c : primeFieldTruncatedWitt p n) :
      truncatedWittMap E.subtype
        (primeFieldTruncatedWittMap p n E c) =
          primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (E.subtype.comp (ZMod.castHom (dvd_refl p) E))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff i)
  rw [← hconst, artinSchreierWittCharacter_spec]
  change truncatedWittMap E.subtype
      (truncatedWittMap
        ((AlgEquiv.restrictNormalHom E) σ).toRingEquiv.toRingHom
        (artinSchreierWittRootInField p K n x) -
          artinSchreierWittRootInField p K n x) = _
  rw [map_sub, hroot]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  rw [truncatedWittMap_coeff, truncatedWittMap_coeff, truncatedWittMap_coeff]
  change E.subtype
      (((AlgEquiv.restrictNormalHom E) σ)
        ((artinSchreierWittRootInField p K n x).coeff i)) =
    σ (E.subtype ((artinSchreierWittRootInField p K n x).coeff i))
  exact (AlgEquiv.restrictNormal_commutes σ E
    ((artinSchreierWittRootInField p K n x).coeff i))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ambient_character_add
    (x y : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    artinSchreierWittCharacter p K n (x + y)
      ((AlgEquiv.restrictNormalHom
        (artinSchreierWittRootField p K n (x + y))) σ) =
      artinSchreierWittCharacter p K n x
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n x)) σ) +
      artinSchreierWittCharacter p K n y
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n y)) σ) := by
  apply primeFieldTruncatedWittMap_injective p n (AlgebraicClosure K)
  rw [map_add, ambient_character_spec, ambient_character_spec,
    ambient_character_spec]
  exact ambient_displacement_add n x y σ

end
end NT0349Partial


/-! Inlined from NT0349PropertyTwo.lean -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (n : ℕ)

/-- Clause (ii): the Witt norm-residue symbol is additive in the
Witt-vector argument. -/
theorem property_two (x y : TruncatedWittVector p n K) (a : Kˣ) :
    wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a + wittNormResidueSymbol p K n y a := by
  haveI := artinSchreierWittRootField_finiteDimensional p K n x
  haveI := artinSchreierWittRootField_finiteDimensional p K n y
  haveI := artinSchreierWittRootField_finiteDimensional p K n (x + y)
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n x) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n y) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n (x + y)) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K ((artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K))) :=
    NT0349Partial.additive_common_root_field_isAbelianGalois n x y
  haveI : FiniteDimensional K ((artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K))) := inferInstance
  have hMsep : (artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)) ≤ separableClosure K (AlgebraicClosure K) :=
    sup_le (le_separableClosure K (AlgebraicClosure K) _)
      (le_separableClosure K (AlgebraicClosure K) _)
  let iM : ↥(artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)) →ₐ[K] SeparableClosure K :=
    IntermediateField.inclusion hMsep
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
    (E := AlgebraicClosure K)
    (K₁ := ↥(artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)))
      (concreteLocalAbelianArtinHom K ↥(artinSchreierWittRootField
        p K n x ⊔ artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) iM a)
  -- restriction of the compositum Artin automorphism to each root field
  have key : ∀ (E : IntermediateField K (AlgebraicClosure K))
      (hEM : E ≤ (artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)))
      [FiniteDimensional K ↥E] [IsGalois K ↥E]
      [IsMulCommutative (↥E ≃ₐ[K] ↥E)],
      AlgEquiv.restrictNormalHom ↥E σ =
        concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IntermediateField.inclusion hEM)) a := by
    intro E hEM hFd hGal hComm
    letI : IsAbelianGalois K ↥E := { is_comm := inferInstance }
    letI : Algebra ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) :=
      (IntermediateField.inclusion hEM).toRingHom.toAlgebra
    letI : IsScalarTower K ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) :=
      IsScalarTower.of_algebraMap_eq fun r => rfl
    letI : IsScalarTower ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) (AlgebraicClosure K) :=
      IsScalarTower.of_algebraMap_eq fun w => rfl
    have htalg : IsScalarTower.toAlgHom K ↥E
        ↥(artinSchreierWittRootField p K n x ⊔
          artinSchreierWittRootField p K n y : IntermediateField K
            (AlgebraicClosure K)) =
        IntermediateField.inclusion hEM := AlgHom.ext fun _ => rfl
    calc AlgEquiv.restrictNormalHom ↥E σ
        = AlgEquiv.restrictNormalHom ↥E
            (AlgEquiv.restrictNormalHom ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) σ) :=
          IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply ↥E
            ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) σ
      _ = AlgEquiv.restrictNormalHom ↥E
            (concreteLocalAbelianArtinHom K ↥(artinSchreierWittRootField
              p K n x ⊔ artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) iM a) := by rw [hσ]
      _ = concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IsScalarTower.toAlgHom K ↥E
            ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)))) a := by
          have h := congrArg (fun φ : Kˣ →* Gal(↥E/K) => φ a)
            (concreteLocalAbelianArtinHom_restrict_tower K ↥E
              ↥(artinSchreierWittRootField p K n x ⊔
                artinSchreierWittRootField p K n y : IntermediateField K
                  (AlgebraicClosure K)) iM)
          simpa using h
      _ = concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IntermediateField.inclusion hEM)) a := by rw [htalg]
  -- identify the restrictions with the ASW local Artin maps
  have keyX : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n x) σ =
      wittLocalArtinHom p K n x a := by
    have h1 := key (artinSchreierWittRootField p K n x) le_sup_left
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n x)
      (iM.comp (IntermediateField.inclusion le_sup_left))
      (artinSchreierWittRootEmbedding p K n x)] at h1
    exact h1
  have keyY : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n y) σ =
      wittLocalArtinHom p K n y a := by
    have h1 := key (artinSchreierWittRootField p K n y) le_sup_right
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n y)
      (iM.comp (IntermediateField.inclusion le_sup_right))
      (artinSchreierWittRootEmbedding p K n y)] at h1
    exact h1
  have keyXY : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n (x + y)) σ =
      wittLocalArtinHom p K n (x + y) a := by
    have h1 := key (artinSchreierWittRootField p K n (x + y))
      (NT0349Partial.additive_root_field_le n x y)
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n (x + y))
      (iM.comp (IntermediateField.inclusion
        (NT0349Partial.additive_root_field_le n x y)))
      (artinSchreierWittRootEmbedding p K n (x + y))] at h1
    exact h1
  -- assemble
  change artinSchreierWittCharacter p K n (x + y)
      (wittLocalArtinHom p K n (x + y) a) =
    artinSchreierWittCharacter p K n x (wittLocalArtinHom p K n x a) +
      artinSchreierWittCharacter p K n y (wittLocalArtinHom p K n y a)
  rw [← keyX, ← keyY, ← keyXY]
  exact NT0349Partial.ambient_character_add n x y σ

end
end NT0349Scratch


namespace NT0345R5Bilinearity
noncomputable section
open LeanNTBench.LocalField
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

theorem scalarArtinSchreierSymbol_add (x y : LaurentSeries k) (a : (LaurentSeries k)ˣ) :
    scalarArtinSchreierSymbol p k (x+y) a =
      scalarArtinSchreierSymbol p k x a + scalarArtinSchreierSymbol p k y a := by
  letI : Finite k := Module.finite_of_finite (ZMod p)
  rw [Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises.scalarArtinSchreierSymbol_eq_witt,
    Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises.scalarArtinSchreierSymbol_eq_witt,
    Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises.scalarArtinSchreierSymbol_eq_witt]
  let X := (wittLengthOneEquiv p (LaurentSeries k)).symm x
  let Y := (wittLengthOneEquiv p (LaurentSeries k)).symm y
  have he := NT0349Scratch.property_two 1 X Y a⁻¹
  have hm := congrArg (wittLengthOneEquiv p (ZMod p)) he
  rw [map_add] at hm
  dsimp only [X, Y] at hm
  rw [← map_add] at hm
  exact hm

end
end NT0345R5Bilinearity

end NT0345Inline_R5Bilinearity


/-! ### Inlined from `.workspace/tmp/NT0345R5GlobalScalar.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_R5GlobalScalar

namespace NT0345R5GlobalScalar
noncomputable section

lemma linear_pointwise_scalar {q V W : Type*} [Field q] [AddCommGroup V] [Module q V]
    [AddCommGroup W] [Module q W] (S R : V →ₗ[q] W)
    (h : ∀ x : V, ∃ c : q, S x = c • R x) : ∃ c : q, S = c • R := by
  let S' : V →ₗ[q] R.range := S.codRestrict R.range (by
    intro x
    obtain ⟨c, hc⟩ := h x
    rw [hc]
    exact R.range.smul_mem c (LinearMap.mem_range_self R x))
  obtain ⟨g, hg⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  let T : R.range →ₗ[q] R.range := S'.comp g
  have hT : ∀ v : R.range, ∃ c : q, T v = c • v := by
    intro v
    obtain ⟨c, hc⟩ := h (g v)
    refine ⟨c, ?_⟩
    apply Subtype.ext
    change S (g v) = c • (v : W)
    rw [hc]
    exact congrArg (fun w : R.range => c • (w : W)) (LinearMap.congr_fun hg v)
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := T) (by
    intro v hi
    obtain ⟨d, hd⟩ := hT v
    have he := hi.eq_zero_of_pair' (show d • v = (1 : q) • T v by simpa using hd.symm)
    exact one_ne_zero he.2)
  refine ⟨c, ?_⟩
  ext x
  have hR : R (g (R.rangeRestrict x) - x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hg (R.rangeRestrict x)))
  obtain ⟨d, hd⟩ := h (g (R.rangeRestrict x) - x)
  rw [hR, smul_zero, map_sub, sub_eq_zero] at hd
  have he := congrArg (fun f : R.range →ₗ[q] R.range => (f (R.rangeRestrict x) : W)) hc
  change S (g (R.rangeRestrict x)) = c • R x at he
  simpa only [LinearMap.smul_apply, hd] using he


section Comparison
open LeanNTBench.LocalField
open Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
  [Algebra (ZMod p) k] [FiniteDimensional (ZMod p) k]

def symbolLinear : LaurentSeries k →ₗ[ZMod p] ((LaurentSeries k)ˣ → ZMod p) :=
  (AddMonoidHom.mk' (fun x a => scalarArtinSchreierSymbol p k x a)
    (by intro x y; ext a; exact NT0345R5Bilinearity.scalarArtinSchreierSymbol_add x y a)).toZModLinearMap p

def residueLinear : LaurentSeries k →ₗ[ZMod p] ((LaurentSeries k)ˣ → ZMod p) :=
  (AddMonoidHom.mk' (fun x a => traceResidue k p x a)
    (by intro x y; ext a; exact traceResidue_add x y a)).toZModLinearMap p

theorem exists_global_scalar : ∃ c : ZMod p, ∀ x : LaurentSeries k,
    ∀ a : (LaurentSeries k)ˣ, scalarArtinSchreierSymbol p k x a = c * traceResidue k p x a := by
  obtain ⟨c, hc⟩ := linear_pointwise_scalar
    (symbolLinear (p := p) (k := k)) (residueLinear (p := p) (k := k)) (by
      intro x
      obtain ⟨c, _, hc⟩ := NT0345R5ScalarComparison.exists_scalar_comparison x
      refine ⟨c, ?_⟩
      ext a
      exact hc a)
  refine ⟨c, ?_⟩
  intro x a
  exact congrArg (fun f : LaurentSeries k →ₗ[ZMod p] ((LaurentSeries k)ˣ → ZMod p) => f x a) hc

theorem comparison_of_one_value (x₀ : LaurentSeries k) (a₀ : (LaurentSeries k)ˣ)
    (hne : traceResidue k p x₀ a₀ ≠ 0)
    (hcal : scalarArtinSchreierSymbol p k x₀ a₀ = traceResidue k p x₀ a₀) :
    ∀ x : LaurentSeries k, ∀ a : (LaurentSeries k)ˣ,
      scalarArtinSchreierSymbol p k x a = traceResidue k p x a := by
  obtain ⟨c, hc⟩ := exists_global_scalar (p := p) (k := k)
  have hc1 : c = 1 := by
    apply mul_right_cancel₀ hne
    rw [one_mul, ← hc x₀ a₀, hcal]
  intro x a
  rw [hc x a, hc1, one_mul]

lemma traceResidue_constant_monomial (c : k) :
    traceResidue k p (HahnSeries.single 0 c)
      (NT0345SpecialResidue.monomialUnit (κ := k) 1) = Algebra.trace (ZMod p) k c := by
  rw [NT0345SpecialResidue.traceResidue_monomialUnit]
  simp

/-- The entire arbitrary-prime exercise reduces to the single unramified
normalization: a constant with nonzero trace against the parameter t. -/
theorem comparison_of_unramified_value (c : k)
    (hc : Algebra.trace (ZMod p) k c ≠ 0)
    (hcal : scalarArtinSchreierSymbol p k (HahnSeries.single 0 c)
      (NT0345SpecialResidue.monomialUnit (κ := k) 1) = Algebra.trace (ZMod p) k c) :
    ∀ x : LaurentSeries k, ∀ a : (LaurentSeries k)ˣ,
      scalarArtinSchreierSymbol p k x a = traceResidue k p x a := by
  apply comparison_of_one_value (HahnSeries.single 0 c)
    (NT0345SpecialResidue.monomialUnit (κ := k) 1)
  · rwa [traceResidue_constant_monomial]
  · rwa [traceResidue_constant_monomial]

end Comparison
end
end NT0345R5GlobalScalar

end NT0345Inline_R5GlobalScalar


/-! ### Inlined from `.workspace/tmp/NT0345Laplace_ConstantCalibration.lean` (verified scratch, NT-0345 chain) -/

section NT0345Inline_LaplaceConstantCalibration

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

/-!
# NT-0345 (Laplace round): the constant-case calibration for the repaired symbol

The final missing ingredient for the repaired NT-0345.  With the
2026-10-22 arithmetic normalization of `scalarLocalArtinHom`
(precomposition with unit inversion), this file computes, for a finite
field `κ` of characteristic `p` and `c : κ`, the length-one symbol of the
constant `x = c` against the Laurent parameter `T`:

  `scalarArtinSchreierSymbol p κ c T = Tr_{κ|𝔽_p}(c)`

The argument: the constant AS extension is unramified (inertia fixes the
integral root); the repaired Artin map sends `T` to the arithmetic
Frobenius (value transport to the class formation's chosen prime, which has
value `+1` while `T⁻¹` has Laurent order `-1` and Common's valuation is
minus the order); the Frobenius acts on the root by `ξ ↦ ξ^q`,
`q = |κ|`, and `ξ^q = ξ + Tr(c)`; the character spec reads off `Tr(c)`.

Helper lemmas `base_normalized_value`, `base_value_eq_of_value_eq`,
`unramified_artin_eq_of_value_eq` are inlined from the round-7 file
`NT0345R7ExplicitParameter.lean` (detached NT0345 worker), unchanged except
for the namespace.  The constant-root machinery is modelled on the round-7
`NT0345R7ConstantFamily` development; here the constant ranges over the
general finite residue field `κ` (not only `𝔽_p`), and the integrality of
the root is taken through `ℤ` via the `X^{|κ|} - X` equation.
-/

namespace NT0345Laplace

open ClassFormation LocalFieldTheory LocalClassFieldTheory KummerTheory CyclicCohomology
open LeanNTBench.LocalField
open NT0345R5ConstantResidue NT0345R5ArtinFrobenius NT0345R5ConstantArtin
open NT0345R5ActualNorm
open scoped ValuativeRel

noncomputable section

/-- Inlined from `NT0345R7ExplicitParameter` (detached NT0345 worker):
the concrete valuation computes the abstract base value. -/
lemma base_normalized_value (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a : Kˣ) :
    (((concreteLocalHenselianValuation K).valuationAt (concreteFiniteAbstractBase K)
      (concreteBaseUnitsEquivFixed K (Additive.ofMul a))) : ZHat) =
        (concreteValuationMap K (Additive.ofMul a) : ZHat) := by
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let B := concreteFiniteAbstractBase K
  letI : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
    extensionSubgroup (baseField (concreteAbsoluteGalois K)) B.field (le_baseField B.field)) := B.finite
  have hr : B.residueDegree D = 1 := base_residueDegree K
  have hd := v.residueDegree_nsmul_dividedAt B
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  rw [hr, PNat.val_ofNat, one_nsmul] at hd
  change v.dividedAt B (concreteBaseUnitsEquivFixed K (Additive.ofMul a)) = _
  rw [hd]
  change concreteBaseValuation K (normToBase (concreteAbsoluteUnits K) B.field
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))) = _
  rw [@normToBase_eq_cast (concreteAbsoluteGalois K) _ _
    (concreteAbsoluteUnits K) B.field (concreteAbsoluteBase_eq_base K) B.finite]
  change concreteBaseValuation K (concreteBaseUnitsEquiv K (Additive.ofMul a)) = _
  exact concreteBaseValuation_apply_unit K (Additive.ofMul a)

/-- Inlined from `NT0345R7ExplicitParameter`: equal concrete values give equal
abstract base values. -/
lemma base_value_eq_of_value_eq (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a b : Kˣ)
    (hab : concreteValuationMap K (Additive.ofMul a) =
      concreteValuationMap K (Additive.ofMul b)) :
    (concreteLocalHenselianValuation K).valuationAt (concreteFiniteAbstractBase K)
      (concreteBaseUnitsEquivFixed K (Additive.ofMul a)) =
    (concreteLocalHenselianValuation K).valuationAt (concreteFiniteAbstractBase K)
      (concreteBaseUnitsEquivFixed K (Additive.ofMul b)) := by
  apply Subtype.ext
  rw [base_normalized_value, base_normalized_value, hab]

/-- Inlined from `NT0345R7ExplicitParameter`: on an unramified extension the
concrete Artin map depends only on the concrete valuation. -/
lemma unramified_artin_eq_of_value_eq (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (hu : (DegreeData.AbstractExtension.mk
      (concreteFiniteAbstractExtension K L i).field
      (concreteFiniteAbstractBase K).field
      (concreteFiniteAbstractExtension K L i).below).IsUnramified (localResidueDatum K))
    (a b : Kˣ) (hab : concreteValuationMap K (Additive.ofMul a) =
      concreteValuationMap K (Additive.ofMul b)) :
    concreteLocalAbelianArtinHom K L i a = concreteLocalAbelianArtinHom K L i b := by
  let D := localResidueDatum K
  let A := concreteAbsoluteUnits K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  let B := concreteFiniteAbstractBase K
  let E := concreteFiniteAbstractExtension K L i
  letI : Finite (B.field.toSubgroup ⧸ extensionSubgroup B.field E.field E.below) := E.finite
  have hc : finiteNormClass A B.field E.field E.below
      (concreteBaseUnitsEquivFixed K (Additive.ofMul a)) =
    finiteNormClass A B.field E.field E.below
      (concreteBaseUnitsEquivFixed K (Additive.ofMul b)) := by
    apply v.unramifiedNormQuotientValuation_injective
      (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf) B E.field E.below hu
    rw [v.unramifiedNormQuotientValuation_finiteNormClass,
      v.unramifiedNormQuotientValuation_finiteNormClass]
    change v.valueModulo _ _ (v.valuationAt B _) = v.valueModulo _ _ (v.valuationAt B _)
    rw [base_value_eq_of_value_eq K a b hab]
  have he : concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a) =
      concreteFiniteArtinClass K L i D v hcf (Additive.ofMul b) := by
    change D.normResidueSymbol A v hcf B E
      (finiteNormClass A B.field E.field E.below _) =
      D.normResidueSymbol A v hcf B E
        (finiteNormClass A B.field E.field E.below _)
    exact congrArg (D.normResidueSymbol A v hcf B E) hc
  change (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
    ((concreteFiniteQuotientEquivGal K L i).abelianizationCongr
      (concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a)).toMul) = _
  rw [he]
  rfl

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

local notation "K" => LaurentSeries κ

/-- Shared instances for the calibration development.  (In the final
standalone assembly this whole file section is wrapped in a scoping section,
so these do not leak.) -/
instance charPOmega : CharP (SeparableClosure K) p := charP_of_injective_algebraMap
  (FaithfulSMul.algebraMap_injective K (SeparableClosure K)) p
instance algebraZModK : Algebra (ZMod p) K := ZMod.algebra K p
instance algebraZModOmega : Algebra (ZMod p) (SeparableClosure K) := ZMod.algebra _ p

/-- The tower instance for the prime field below `K`, registered with the
module-structure fields that the algebra instances `algebraZModK` and
`algebraZModOmega` induce. -/
noncomputable instance towerZModKOmega :
    @IsScalarTower (ZMod p) K (SeparableClosure K)
      algebraZModK.toSMul (inferInstance : Algebra K (SeparableClosure K)).toSMul
      algebraZModOmega.toSMul :=
  @IsScalarTower.of_algebraMap_eq (ZMod p) K (SeparableClosure K) _ _ _
    algebraZModK (inferInstance : Algebra K (SeparableClosure K)) algebraZModOmega
    (fun x => by
      have e : algebraMap (ZMod p) (SeparableClosure K) =
          (algebraMap K (SeparableClosure K)).comp (algebraMap (ZMod p) K) :=
        RingHom.ext_zmod _ _
      rw [e]
      rfl)

/-- A constant parameter of the Laurent field. -/
noncomputable def constParam (c : κ) : K := algebraMap κ K c

lemma constParam_eq_single (c : κ) : constParam c = HahnSeries.single (0 : ℤ) c := by
  calc algebraMap κ K c = HahnSeries.C c := LaurentSeries.algebraMap_apply κ c
    _ = HahnSeries.single (0 : ℤ) c := rfl

/-- The AS root field of a constant parameter. -/
abbrev Lc (c : κ) := scalarArtinSchreierRootField p K (constParam c)

/-- The root embedding into the separable closure. -/
noncomputable def rootEmbeddingC (c : κ) : Lc c →ₐ[K] SeparableClosure K :=
  artinSchreierWittRootEmbedding p K 1 ((wittLengthOneEquiv p K).symm (constParam c))

/-- The distinguished root. -/
noncomputable def rootValueC (c : κ) : Lc c := asRootValue K (constParam c)

lemma rootValueC_equation (c : κ) :
    (rootValueC c : Lc c) ^ p - rootValueC c = algebraMap K (Lc c) (constParam c) :=
  asRootValue_equation K (constParam c)

lemma rootC_adjoin_eq_top (c : κ) :
    IntermediateField.adjoin K ({rootValueC c} : Set (Lc c)) = ⊤ := by
  apply IntermediateField.map_injective (Lc c).val
  have hval : ((rootValueC c : Lc c) : AlgebraicClosure K) =
      (artinSchreierWittRootInAlgebraicClosure p K 1
        ((wittLengthOneEquiv p K).symm (constParam c))).coeff 0 := rfl
  have hs : (Lc c).val '' ({rootValueC c} : Set (Lc c)) =
      Set.range (fun i : Fin 1 =>
        (artinSchreierWittRootInAlgebraicClosure p K 1
          ((wittLengthOneEquiv p K).symm (constParam c))).coeff i) := by
    ext y
    simp [hval, eq_comm]
  rw [IntermediateField.adjoin_map, hs, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

instance rootCFinite (c : κ) : FiniteDimensional K (Lc c) :=
  artinSchreierWittRootField_finiteDimensional p K 1
    ((wittLengthOneEquiv p K).symm (constParam c))

/-- Every element of a finite field of characteristic `p` is integral over
`ℤ` (it is a root of `X^{|κ|} - X`). -/
lemma isIntegral_int_of_finite_field (c : κ) [Finite κ] : IsIntegral ℤ c := by
  letI : Fintype κ := Fintype.ofFinite κ
  refine ⟨Polynomial.X ^ Fintype.card κ - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    have h2 : (1 : WithBot ℕ) < (Fintype.card κ : WithBot ℕ) := by
      exact_mod_cast Fintype.one_lt_card
    exact h2
  · have hcalc : Polynomial.eval₂ (algebraMap ℤ κ) c
        (Polynomial.X ^ Fintype.card κ - Polynomial.X : Polynomial ℤ) =
        c ^ Fintype.card κ - c := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [hcalc, FiniteField.pow_card, sub_self]

/-- The root equation in the separable closure. -/
lemma embedded_root_equation_c (c : κ) :
    rootEmbeddingC c (rootValueC c) ^ p - rootEmbeddingC c (rootValueC c) =
      algebraMap K (SeparableClosure K) (algebraMap κ K c) := by
  have h := congrArg (rootEmbeddingC c) (rootValueC_equation c)
  simpa only [map_sub, map_pow, AlgHom.commutes] using h

/-- The embedded root is integral over `ZMod p`: it satisfies
`X^p - X - c₀` over the subring generated by `c₀`, and `c₀` is integral over
`ℤ` (via `X^{|κ|} - X`), with the result pushed down to `ZMod p` by the
polynomial map. -/
lemma embedded_root_integral_c (c : κ) :
    IsIntegral (ZMod p) (rootEmbeddingC c (rootValueC c)) := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  set r := rootEmbeddingC c (rootValueC c) with hrdef
  set c₀ := algebraMap K (SeparableClosure K) (algebraMap κ K c) with hc₀def
  have heq : r ^ p - r = c₀ := embedded_root_equation_c c
  have hc₀ : IsIntegral ℤ c₀ :=
    map_isIntegral_int (algebraMap K (SeparableClosure K))
      (map_isIntegral_int (algebraMap κ K) (isIntegral_int_of_finite_field c))
  have hU : Algebra.IsIntegral ℤ (Algebra.adjoin ℤ {c₀}) :=
    Algebra.IsIntegral.adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hc₀)
  have hmem : c₀ ∈ Algebra.adjoin ℤ {c₀} :=
    Algebra.subset_adjoin (Set.mem_singleton_iff.mpr rfl)
  have hrU : IsIntegral (Algebra.adjoin ℤ {c₀}) r := by
    refine ⟨Polynomial.X ^ p - (Polynomial.X +
      Polynomial.C (⟨c₀, hmem⟩ : Algebra.adjoin ℤ {c₀})), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    · change Polynomial.aeval r (Polynomial.X ^ p - (Polynomial.X +
        Polynomial.C (⟨c₀, hmem⟩ : Algebra.adjoin ℤ {c₀}))) = 0
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      have hc₀val : (algebraMap (Algebra.adjoin ℤ {c₀}) (SeparableClosure K))
          (⟨c₀, hmem⟩ : Algebra.adjoin ℤ {c₀}) = c₀ := rfl
      rw [hc₀val, sub_eq_zero]
      rw [sub_eq_iff_eq_add, add_comm] at heq
      exact heq
  have hrZ : IsIntegral ℤ r :=
    isIntegral_trans (R := ℤ) (A := Algebra.adjoin ℤ {c₀}) (B := SeparableClosure K) r hrU
  obtain ⟨P, hPmonic, hP0⟩ := hrZ
  refine ⟨P.map (algebraMap ℤ (ZMod p)), hPmonic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have htow : (algebraMap (ZMod p) (SeparableClosure K)).comp (algebraMap ℤ (ZMod p)) =
      algebraMap ℤ (SeparableClosure K) := RingHom.ext_int _ _
  rw [htow]
  exact hP0

lemma root_unramified_c (c : κ) [Finite κ] :
    (DegreeData.AbstractExtension.mk
      (concreteFiniteAbstractExtension K (Lc c) (rootEmbeddingC c)).field
      (concreteFiniteAbstractBase K).field
      (concreteFiniteAbstractExtension K (Lc c) (rootEmbeddingC c)).below).IsUnramified
        (localResidueDatum K) := by
  letI hK : Algebra (ZMod p) K := algebraZModK
  letI hE : Algebra (ZMod p) (SeparableClosure K) := algebraZModOmega
  letI hTower : @IsScalarTower (ZMod p) K (SeparableClosure K)
      hK.toSMul (inferInstance : Algebra K (SeparableClosure K)).toSMul hE.toSMul :=
    towerZModKOmega
  intro σ hσ
  change σ ∈ (AlgHom.fieldRange (rootEmbeddingC c)).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := (AlgHom.mem_fieldRange).mp hy
  have he : σ.toAlgHom.comp (rootEmbeddingC c) = rootEmbeddingC c := by
    apply IntermediateField.adjoin_algHom_ext K
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact @inertia_fixes_integral (ZMod p) _ _ K _ _ _ _ hK hE hTower
      σ hσ.2 _ (embedded_root_integral_c c)
  exact AlgHom.congr_fun he z

lemma artin_chosenPrime_root_c (c : κ) [Finite κ] :
    rootEmbeddingC c ((concreteLocalAbelianArtinHom K (Lc c)
      (rootEmbeddingC c) (chosenPrime K)) (rootValueC c)) =
      (chosenSigma K).1 (rootEmbeddingC c (rootValueC c)) := by
  rw [artin_chosenPrime K (Lc c) (rootEmbeddingC c) (root_unramified_c c)]
  change rootEmbeddingC c ((concreteFiniteQuotientEquivGal K (Lc c)
    (rootEmbeddingC c) (QuotientGroup.mk' _ (chosenSigma K))) (rootValueC c)) = _
  exact concreteFiniteQuotientEquivGal_mk_apply K (Lc c) (rootEmbeddingC c) _ _

/-- The scalar displacement character evaluated on a Galois element. -/
lemma scalar_character_spec_c (c : κ) (τ : Lc c ≃ₐ[K] Lc c) :
    letI : CharP (Lc c) p := charP_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective K (Lc c)) p
    algebraMap (ZMod p) (Lc c)
      (scalarArtinSchreierCharacter p K (constParam c) τ) =
      τ (rootValueC c) - rootValueC c := by
  letI : CharP (Lc c) p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective K (Lc c)) p
  have he := artinSchreierWittCharacter_spec p K 1
    ((wittLengthOneEquiv p K).symm (constParam c)) τ
  have hc := congrArg (wittLengthOneEquiv p (Lc c)) he
  rw [artinSchreierWittDisplacement, map_sub] at hc
  change (primeFieldTruncatedWittMap p 1 (Lc c)
    (artinSchreierWittCharacter p K 1
      ((wittLengthOneEquiv p K).symm (constParam c)) τ)).coeff 0 =
    (artinSchreierWittConjugate p K 1
      ((wittLengthOneEquiv p K).symm (constParam c)) τ).coeff 0 -
    (artinSchreierWittRootInField p K 1
      ((wittLengthOneEquiv p K).symm (constParam c))).coeff 0 at hc
  rw [primeFieldTruncatedWittMap, artinSchreierWittConjugate,
    truncatedWittMap_coeff, truncatedWittMap_coeff] at hc
  convert hc using 1
  exact congrArg (fun f : ZMod p →+* Lc c =>
    f (scalarArtinSchreierCharacter p K (constParam c) τ))
      (RingHom.ext_zmod _ _)

/-- The telescoped Frobenius power of the root: `r^(p^j) = r + Σ c₀^(p^i)`. -/
lemma root_pow_prime_pow (c : κ) (j : ℕ) :
    (rootEmbeddingC c (rootValueC c)) ^ (p ^ j) =
      rootEmbeddingC c (rootValueC c) +
        ∑ i ∈ Finset.range j,
          (algebraMap K (SeparableClosure K) (algebraMap κ K c)) ^ (p ^ i) := by
  set r := rootEmbeddingC c (rootValueC c) with hrdef
  set cΩ := algebraMap K (SeparableClosure K) (algebraMap κ K c) with hcΩdef
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : r ^ (p ^ (j + 1)) = (r ^ (p ^ j)) ^ p := by
      rw [pow_succ p j, pow_mul]
    rw [h1, ih, add_pow_char _ _ p]
    have h3 : r ^ p = r + cΩ := by
      have h := embedded_root_equation_c c
      rw [sub_eq_iff_eq_add, add_comm] at h
      exact h
    rw [h3]
    have h4 : (∑ i ∈ Finset.range j, cΩ ^ (p ^ i)) ^ p =
        ∑ i ∈ Finset.range j, cΩ ^ (p ^ (i + 1)) := by
      rw [sum_pow_char]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, pow_succ]
    rw [h4, Finset.sum_range_succ']
    simp only [pow_zero, pow_one]
    abel

/-- The root to the `|κ|`-th power is the root plus the trace. -/
lemma root_pow_card (c : κ) [Finite κ] :
    (rootEmbeddingC c (rootValueC c)) ^ (Nat.card κ) =
      rootEmbeddingC c (rootValueC c) +
        algebraMap (ZMod p) (SeparableClosure K) (Algebra.trace (ZMod p) κ c) := by
  have hcard : Nat.card κ = p ^ Module.finrank (ZMod p) κ := by
    haveI : Fintype κ := Fintype.ofFinite κ
    have h : Fintype.card κ = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) κ :=
      Module.card_eq_pow_finrank
    rw [Nat.card_eq_fintype_card, h, ZMod.card]
  rw [hcard, root_pow_prime_pow]
  congr 1
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) κ c
  rw [Nat.card_zmod] at htr
  have htow : ((algebraMap K (SeparableClosure K)).comp (algebraMap κ K)).comp
      (algebraMap (ZMod p) κ) = algebraMap (ZMod p) (SeparableClosure K) :=
    RingHom.ext_zmod _ _
  have h2 := RingHom.congr_fun htow (Algebra.trace (ZMod p) κ c)
  rw [RingHom.comp_apply, RingHom.comp_apply] at h2
  rw [← h2, htr, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, map_pow]

/-- The value of the inverse Laurent parameter matches the chosen prime. -/
lemma value_parameter_inv [Finite κ] :
    ClassFormation.concreteValuationMap K
      (Additive.ofMul (NT0345SpecialResidue.monomialUnit (κ := κ) 1)⁻¹) =
      ClassFormation.concreteValuationMap K
        (Additive.ofMul (chosenPrime K)) := by
  rw [NT0345R5LaurentNormalization.valuationMap_eq_order,
    chosenPrime_valuationMap]
  have hser : (((NT0345SpecialResidue.monomialUnit (κ := κ) 1)⁻¹ : Kˣ) : K) =
      HahnSeries.single (-1 : ℤ) (1 : κ) := by
    unfold NT0345SpecialResidue.monomialUnit
    simp [Units.val_mk0, HahnSeries.inv_single]
  have ho : (((NT0345SpecialResidue.monomialUnit (κ := κ) 1)⁻¹ : Kˣ) : K).order = -1 := by
    rw [hser]
    exact HahnSeries.order_single (by simp)
  rw [ho]
  norm_num

/-- The repaired length-one Artin hom at the parameter is the concrete Artin
image of the chosen prime on the (unramified) constant root field. -/
lemma artinHom_parameter_eq_chosenPrime (c : κ) [Finite κ] :
    scalarLocalArtinHom p κ (constParam c)
        (NT0345SpecialResidue.monomialUnit (κ := κ) 1) =
      concreteLocalAbelianArtinHom K (Lc c) (rootEmbeddingC c) (chosenPrime K) := by
  have h1 : scalarLocalArtinHom p κ (constParam c)
      (NT0345SpecialResidue.monomialUnit (κ := κ) 1) =
      wittLocalArtinHom p K 1 ((wittLengthOneEquiv p K).symm (constParam c))
        (NT0345SpecialResidue.monomialUnit (κ := κ) 1)⁻¹ := rfl
  have h2 : wittLocalArtinHom p K 1 ((wittLengthOneEquiv p K).symm (constParam c)) =
      concreteLocalAbelianArtinHom K (Lc c) (rootEmbeddingC c) := rfl
  rw [h1, h2]
  exact unramified_artin_eq_of_value_eq K (Lc c) (rootEmbeddingC c) (root_unramified_c c)
    _ _ value_parameter_inv

/-- **The constant-case calibration.** The repaired length-one symbol of a
constant `c` against the Laurent parameter equals `Tr_{κ|𝔽_p}(c)`. -/
theorem symbol_constParam_parameter (c : κ) [Finite κ] :
    scalarArtinSchreierSymbol p κ (constParam c)
        (NT0345SpecialResidue.monomialUnit (κ := κ) 1) =
      Algebra.trace (ZMod p) κ c := by
  letI : CharP (Lc c) p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective K (Lc c)) p
  have hsymbol : scalarArtinSchreierSymbol p κ (constParam c)
      (NT0345SpecialResidue.monomialUnit (κ := κ) 1) =
      scalarArtinSchreierCharacter p K (constParam c)
        (concreteLocalAbelianArtinHom K (Lc c) (rootEmbeddingC c) (chosenPrime K)) := by
    unfold scalarArtinSchreierSymbol
    rw [artinHom_parameter_eq_chosenPrime]
  rw [hsymbol]
  have hdisp : (chosenSigma K).1 (rootEmbeddingC c (rootValueC c)) =
      rootEmbeddingC c (rootValueC c) +
        algebraMap (ZMod p) (SeparableClosure K) (Algebra.trace (ZMod p) κ c) := by
    have hf := frobenius_integral (k := ZMod p) K (chosenSigma K).1 (chosenSigma_degree K)
      (rootEmbeddingC c (rootValueC c)) (embedded_root_integral_c c)
    rw [NT0345R5LaurentNormalization.residue_card κ] at hf
    rw [hf]
    exact root_pow_card c
  apply (algebraMap (ZMod p) (Lc c)).injective
  rw [scalar_character_spec_c]
  apply (rootEmbeddingC c).injective
  rw [map_sub]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [artin_chosenPrime_root_c, hdisp, add_sub_cancel_left]
  have htow : (algebraMap (ZMod p) (SeparableClosure K)) =
      (rootEmbeddingC c).toRingHom.comp (algebraMap (ZMod p) (Lc c)) :=
    RingHom.ext_zmod _ _
  rw [htow]
  rfl

/-- There is a constant with nonzero trace, and the calibration holds. -/
theorem exists_calibration :
    ∃ c : κ, Algebra.trace (ZMod p) κ c ≠ 0 ∧
      scalarArtinSchreierSymbol p κ (HahnSeries.single (0 : ℤ) c)
        (NT0345SpecialResidue.monomialUnit (κ := κ) 1) =
        Algebra.trace (ZMod p) κ c := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  have hnd : ∃ c : κ, Algebra.trace (ZMod p) κ c ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 : Algebra.trace (ZMod p) κ = 0 := by
      ext c
      exact h c
    exact Algebra.trace_ne_zero (ZMod p) κ h0
  obtain ⟨c, hc⟩ := hnd
  refine ⟨c, hc, ?_⟩
  rw [← constParam_eq_single c]
  exact symbol_constParam_parameter c

end
end NT0345Laplace

end NT0345Inline_LaplaceConstantCalibration


/-! ## The Bench target (exact namespaces and signature) -/

/-! # NT-0345: final assembly of the repaired exercise (V.3 Ex7) -/

namespace Neukirch_ANT_V_3_Ex7

namespace Neukirch.Chapter5.Exercises

open scoped Classical
open LeanNTBench.LocalField

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {κ : Type} [Field κ] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

/-- §3 Exercise 7: In the case `n = 1` the symbol `[x, a]` is given by
`[x, a] = Tr_{κ|𝔽_p}( Res(x · da/a) )`,
where `Tr_{κ|𝔽_p}` is the trace of the residue field and `Res` the residue of §3
Exercise 6. -/
theorem exercise_3_7
    (x : LaurentSeries κ) (a : (LaurentSeries κ)ˣ) :
    scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  obtain ⟨c, hc, hcal⟩ := NT0345Laplace.exists_calibration (p := p) (κ := κ)
  exact NT0345R5GlobalScalar.comparison_of_unramified_value (p := p) (k := κ) c hc hcal x a

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex7


#print axioms Neukirch_ANT_V_3_Ex7.Neukirch.Chapter5.Exercises.exercise_3_7

