/- @problem
id:          NT-0367
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 7.Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_7_Ex4.lean
status:      in-review
targets:     exercise_7_4
interface:   Common.NumberField.IdealNumbers
issue:       https://github.com/EonMath/LeanNTBench/issues/376
upstream:
reviewed_by:
defects:
-/
import Common.NumberField.IdealNumbers

namespace Neukirch_ANT_VII_7_Ex4

open NumberField NumberField.IdealNumbers
open scoped nonZeroDivisors

private noncomputable def integralIdeal (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    (ha : IsIntegral K R a) : Ideal (𝓞 K) :=
  Classical.choose (FractionalIdeal.le_one_iff_exists_coeIdeal.mp ha)

private lemma integralIdeal_spec (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    (ha : IsIntegral K R a) :
    ((integralIdeal K R a ha : Ideal (𝓞 K)) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = (value K R a).val :=
  Classical.choose_spec (FractionalIdeal.le_one_iff_exists_coeIdeal.mp ha)

private lemma integralIdeal_coprime (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a b : IdealNumber K R)
    (ha : IsIntegral K R a) (hb : IsIntegral K R b)
    (hab : Coprime K R a b) :
    IsCoprime (integralIdeal K R a ha) (integralIdeal K R b hb) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change ((integralIdeal K R a ha ⊔ integralIdeal K R b hb : Ideal (𝓞 K)) :
    FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
    ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top]
  rw [integralIdeal_spec, integralIdeal_spec]
  exact hab

private lemma integralIdeal_nonzero (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    (ha : IsIntegral K R a) : integralIdeal K R a ha ≠ ⊥ := by
  apply (FractionalIdeal.coeIdeal_ne_zero (K := K)).mp
  rw [integralIdeal_spec K R a ha]
  exact Units.ne_zero _

private lemma common_modulus_element (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) {n : ℕ}
    (m : Fin n → IdealNumber K R) (hm : ∀ i, IsIntegral K R (m i)) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ ∀ i, c ∈ integralIdeal K R (m i) (hm i) := by
  classical
  have hchoose (i : Fin n) : ∃ c : 𝓞 K,
      c ∈ integralIdeal K R (m i) (hm i) ∧ c ≠ 0 :=
    (integralIdeal K R (m i) (hm i)).ne_bot_iff.mp
      (integralIdeal_nonzero K R (m i) (hm i))
  let c : Fin n → 𝓞 K := fun i => Classical.choose (hchoose i)
  have hc (i : Fin n) : c i ∈ integralIdeal K R (m i) (hm i) ∧ c i ≠ 0 :=
    Classical.choose_spec (hchoose i)
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro i _
    exact (hc i).2
  · intro i
    rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ i)]
    exact (integralIdeal K R (m i) (hm i)).mul_mem_right _ (hc i).1

private lemma integralCRT_selector (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) {n : ℕ}
    (m : Fin n → IdealNumber K R) (hm : ∀ i, IsIntegral K R (m i))
    (hcop : ∀ i j, i ≠ j → Coprime K R (m i) (m j))
    (i : Fin n) :
    ∃ e : 𝓞 K, ∀ j, e - (if i = j then 1 else 0) ∈ integralIdeal K R (m j) (hm j) := by
  classical
  have hc : Pairwise (fun j k => IsCoprime
      (integralIdeal K R (m j) (hm j)) (integralIdeal K R (m k) (hm k))) := by
    intro j k hjk
    exact integralIdeal_coprime K R (m j) (m k) (hm j) (hm k) (hcop j k hjk)
  exact Ideal.exists_forall_sub_mem_ideal hc (fun j => if i = j then 1 else 0)

private lemma integral_field_mul_of_mem (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    (u : K) (hu : u ≠ 0) (hmem : u ∈ (value K R a⁻¹).val) :
    IsIntegral K R (fromField K R (Units.mk0 u hu) * a) := by
  have hle := FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem
  have hm := mul_le_mul_right hle ((value K R a).val)
  have hc : (value K R a).val * (value K R a⁻¹).val = 1 := by
    rw [← Units.val_mul, ← map_mul]
    simp
  rw [hc] at hm
  change ((value K R (fromField K R (Units.mk0 u hu) * a)).val) ≤ 1
  rw [map_mul, Units.val_mul]
  have hv : (value K R (fromField K R (Units.mk0 u hu))).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) u := by
    exact coe_toPrincipalIdeal (Units.mk0 u hu)
  rw [hv]
  rw [mul_comm]
  exact hm

private lemma coefficient_mem_inverse (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    (u : Kˣ) (hu : IsIntegral K R (fromField K R u * a)) :
    (u : K) ∈ (value K R a⁻¹).val := by
  have hm := mul_le_mul_right hu ((value K R a⁻¹).val)
  have hv : (value K R (fromField K R u)).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) :=
    coe_toPrincipalIdeal u
  have hc : (value K R a⁻¹).val * (value K R (fromField K R u * a)).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) := by
    rw [map_mul, Units.val_mul, hv]
    rw [mul_comm, mul_assoc, ← Units.val_mul, ← map_mul]
    simp
  rw [hc, mul_one] at hm
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp hm

private lemma similar_as_field (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a b : IdealNumber K R)
    (h : Similar K R a b) :
    ∃ u : Kˣ, a = fromField K R u * b := h

private lemma integral_coefficient_sum (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R)
    {n : ℕ} (u : Fin n → K) (hu : ∀ i, u i ∈ (value K R a⁻¹).val)
    (e : Fin n → 𝓞 K) :
    (∑ i, (e i : K) * u i) ∈ (value K R a⁻¹).val := by
  apply Submodule.sum_mem
  intro i _
  simpa only [Algebra.smul_def] using
    ((value K R a⁻¹).val).val.smul_mem (e i) (hu i)

private lemma ideal_scalar_mul_mem (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (m a : IdealNumber K R)
    (hm : IsIntegral K R m) (e : 𝓞 K) (u : K)
    (he : e ∈ integralIdeal K R m hm)
    (hu : u ∈ (value K R a⁻¹).val) :
    (e : K) * u ∈ (value K R (m * a⁻¹)).val := by
  have he' : (e : K) ∈ (value K R m).val := by
    rw [← integralIdeal_spec K R m hm]
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) he
  have hh := FractionalIdeal.mul_mem_mul he' hu
  simpa only [map_mul, Units.val_mul] using hh

private lemma crt_coefficient_difference (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) {n : ℕ}
    (m : Fin n → IdealNumber K R) (hm : ∀ i, IsIntegral K R (m i))
    (a : IdealNumber K R) (u : Fin n → K)
    (hu : ∀ i, u i ∈ (value K R a⁻¹).val)
    (e : Fin n → 𝓞 K)
    (he : ∀ j i, e j - (if j = i then 1 else 0) ∈
      integralIdeal K R (m i) (hm i)) (i : Fin n) :
    (∑ j, (e j : K) * u j) - u i ∈ (value K R (m i * a⁻¹)).val := by
  classical
  have hsum : (∑ j : Fin n,
      (((e j - (if j = i then 1 else 0) : 𝓞 K) : K) * u j)) ∈
      (value K R (m i * a⁻¹)).val := by
    apply Submodule.sum_mem
    intro j _
    exact ideal_scalar_mul_mem K R (m i) a (hm i) _ (u j) (he j i) (hu j)
  convert hsum using 1
  have hdelta : (∑ j : Fin n, (if j = i then u j else 0)) = u i := by simp
  rw [← hdelta, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    simp only [if_true, map_sub, map_one]
    ring
  · simp only [if_neg hji, map_sub, map_zero]
    ring

private lemma shifted_coefficient_mem (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι)
    (m a x b : IdealNumber K R) (ha : IsIntegral K R a)
    (d : K) (hd : d ∈ (value K R (m * x⁻¹)).val)
    (q : Kˣ)
    (hq : value K R (fromField K R q) = value K R (a * x * b⁻¹)) :
    d * (q : K) ∈ (value K R (m * b⁻¹)).val := by
  have hqm : (q : K) ∈ (value K R (fromField K R q)).val := by
    have hv : (value K R (fromField K R q)).val =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (q : K) :=
      coe_toPrincipalIdeal q
    rw [hv]
    exact FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K)) _
  have hprod := FractionalIdeal.mul_mem_mul hd hqm
  rw [hq] at hprod
  have hident : (value K R (m * x⁻¹)).val * (value K R (a * x * b⁻¹)).val =
      (value K R (m * a * b⁻¹)).val := by
    rw [← Units.val_mul, ← map_mul]
    congr 1
    simp [mul_assoc, mul_left_comm]
  rw [hident] at hprod
  have hle : (value K R (m * a * b⁻¹)).val ≤ (value K R (m * b⁻¹)).val := by
    have hh := mul_le_mul_right ha ((value K R (m * b⁻¹)).val)
    simpa [map_mul, Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using hh
  exact hle hprod

private lemma comparison_factor_value (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι)
    (a x b : IdealNumber K R) (u v : Kˣ)
    (h : fromField K R u * b = fromField K R v * (a * x)) :
    value K R (fromField K R (u * v⁻¹)) = value K R (a * x * b⁻¹) := by
  have hv (z : Kˣ) : value K R (fromField K R z) =
      toPrincipalIdeal (𝓞 K) K z := rfl
  have hh := congrArg (value K R) h
  simp only [map_mul, hv] at hh
  calc
    value K R (fromField K R (u * v⁻¹)) =
        toPrincipalIdeal (𝓞 K) K u * (toPrincipalIdeal (𝓞 K) K v)⁻¹ := by
      rw [hv, map_mul, map_inv]
    _ = value K R (a * x * b⁻¹) := by
      simp only [map_mul, map_inv]
      calc
        _ = (toPrincipalIdeal (𝓞 K) K u * value K R b) *
            (toPrincipalIdeal (𝓞 K) K v)⁻¹ * (value K R b)⁻¹ := by
          simp [mul_assoc, mul_comm, mul_left_comm]
        _ = _ := by rw [hh]; simp [mul_assoc, mul_comm, mul_left_comm]

private lemma coordinatesRing_field_mul (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (a : IdealNumber K R) (u : Kˣ) :
    coordinatesRing K R (fromField K R u * a) =
      diagonalRing K (u : K) * coordinatesRing K R a := by
  funext σ
  change (((diagonal K u σ : ℂˣ) * coordinates K R a σ : ℂˣ) : ℂ) =
    σ (u : K) * ((coordinates K R a σ : ℂˣ) : ℂ)
  simp [diagonal]

private lemma coordinatesRing_injective (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) :
    Function.Injective (coordinatesRing K R) := by
  intro a b hab
  apply coordinates_injective K R
  funext σ
  apply Units.ext
  exact congrFun hab σ

private lemma fromField_mul (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (u v : Kˣ) :
    fromField K R (u * v) = fromField K R u * fromField K R v := by
  apply Subtype.ext
  exact Prod.ext (map_mul (diagonal K) u v)
    (map_mul (toPrincipalIdeal (𝓞 K) K) u v)

private lemma fromField_inv (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (u : Kˣ) :
    fromField K R u⁻¹ = (fromField K R u)⁻¹ := by
  apply Subtype.ext
  exact Prod.ext (map_inv (diagonal K) u)
    (map_inv (toPrincipalIdeal (𝓞 K) K) u)

private lemma congruent_field_mul_of_mem (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (m b : IdealNumber K R) (u : Kˣ)
    (hu : (u : K) - 1 ∈ (value K R (m * b⁻¹)).val) :
    Congruent K R m (fromField K R u * b) b := by
  classical
  refine ⟨⟨u, rfl⟩, ?_⟩
  by_cases hz : (u : K) - 1 = 0
  · refine ⟨none, trivial, ?_⟩
    have hu1 : u = 1 := by
      apply Units.ext
      exact sub_eq_zero.mp hz
    have hfrom : fromField K R (1 : Kˣ) = 1 := by
      apply Subtype.ext
      simp [fromField, diagonalWithIdeal]
    simp [hu1, hfrom, coordinatesWithZero]
  · let v : Kˣ := Units.mk0 ((u : K) - 1) hz
    let t : IdealNumber K R := fromField K R v * (b * m⁻¹)
    refine ⟨some t, ?_, ?_⟩
    · change IsIntegral K R t
      apply integral_field_mul_of_mem K R (b * m⁻¹) ((u : K) - 1) hz
      simpa [mul_inv_rev, mul_comm] using hu
    · change coordinatesRing K R (fromField K R u * b) - coordinatesRing K R b =
        coordinatesRing K R t * coordinatesRing K R m
      rw [coordinatesRing_field_mul, show t = fromField K R v * (b * m⁻¹) from rfl,
        coordinatesRing_field_mul]
      funext σ
      simp only [Pi.sub_apply, Pi.mul_apply]
      change σ (u : K) * ((coordinates K R b σ : ℂˣ) : ℂ) -
          ((coordinates K R b σ : ℂˣ) : ℂ) =
        σ ((u : K) - 1) *
          (((coordinates K R b σ : ℂˣ) * (coordinates K R m σ : ℂˣ)⁻¹ : ℂˣ) : ℂ) *
          ((coordinates K R m σ : ℂˣ) : ℂ)
      simp
      have hm0 : ((coordinates K R m σ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      field_simp [hm0]

private lemma congruent_field_mul_mem (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι) (m b : IdealNumber K R) (u : Kˣ)
    (hc : Congruent K R m (fromField K R u * b) b) :
    (u : K) - 1 ∈ (value K R (m * b⁻¹)).val := by
  classical
  by_cases hz : (u : K) - 1 = 0
  · simpa [hz] using (value K R (m * b⁻¹)).val.zero_mem
  obtain ⟨_, t, ht, hcoord⟩ := hc
  cases t with
  | none =>
      have heq : fromField K R u * b = b := by
        apply coordinatesRing_injective K R
        have hzero : coordinatesRing K R (fromField K R u * b) -
            coordinatesRing K R b = 0 := by simpa [coordinatesWithZero] using hcoord
        exact sub_eq_zero.mp hzero
      have hu1 : fromField K R u = 1 :=
        mul_right_cancel (show fromField K R u * b = (1 : IdealNumber K R) * b by
          simpa using heq)
      let σ : K →+* ℂ := Classical.choice inferInstance
      have hσ := congrFun (congrArg (coordinatesRing K R) hu1) σ
      have hσ' : σ (u : K) = 1 := by
        simpa [coordinatesRing, coordinates, fromField, diagonalWithIdeal, diagonal] using hσ
      exact False.elim (hz (sub_eq_zero.mpr (σ.injective (by simpa using hσ'))))
  | some t =>
      let v : Kˣ := Units.mk0 ((u : K) - 1) hz
      have heq : t = fromField K R v * (b * m⁻¹) := by
        apply coordinatesRing_injective K R
        funext σ
        have hs := congrFun hcoord σ
        have hm0 : ((coordinates K R m σ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        rw [coordinatesRing_field_mul] at hs ⊢
        change σ (u : K) * ((coordinates K R b σ : ℂˣ) : ℂ) -
            ((coordinates K R b σ : ℂˣ) : ℂ) =
          ((coordinates K R t σ : ℂˣ) : ℂ) * ((coordinates K R m σ : ℂˣ) : ℂ) at hs
        change ((coordinates K R t σ : ℂˣ) : ℂ) =
          σ ((u : K) - 1) *
            (((coordinates K R b σ : ℂˣ) * (coordinates K R m σ : ℂˣ)⁻¹ : ℂˣ) : ℂ)
        simp only [map_sub, map_one] at ⊢
        simp only [Units.val_mul, Units.val_inv_eq_inv_val] at ⊢
        field_simp [hm0] at ⊢
        linear_combination -hs
      rw [heq] at ht
      have hm := coefficient_mem_inverse K R (b * m⁻¹) v ht
      simpa [v, mul_inv_rev, mul_comm] using hm

private lemma congruent_after_coefficient_shift (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (R : ClassRootChoice K ι)
    (m a x b : IdealNumber K R) (ha : IsIntegral K R a)
    (u v w : Kˣ)
    (hrel : fromField K R u * b = fromField K R v * (a * x))
    (hc : Congruent K R m (fromField K R u * b) b)
    (hd : (w : K) - (v : K) ∈ (value K R (m * x⁻¹)).val) :
    Congruent K R m (a * (fromField K R w * x)) b := by
  let q : Kˣ := u * v⁻¹
  have hq := comparison_factor_value K R a x b u v hrel
  have hshift : ((w : K) - (v : K)) * (q : K) ∈
      (value K R (m * b⁻¹)).val :=
    shifted_coefficient_mem K R m a x b ha _ hd q hq
  have hold : (u : K) - 1 ∈ (value K R (m * b⁻¹)).val :=
    congruent_field_mul_mem K R m b u hc
  have hnew : ((u * w * v⁻¹ : Kˣ) : K) - 1 ∈
      (value K R (m * b⁻¹)).val := by
    have heq : ((u * w * v⁻¹ : Kˣ) : K) - 1 =
        ((u : K) - 1) + ((w : K) - (v : K)) * (q : K) := by
      dsimp [q]
      have hv0 : (v : K) ≠ 0 := Units.ne_zero v
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hv0]
      ring
    rw [heq]
    exact ((value K R (m * b⁻¹)).val).val.add_mem hold hshift
  have heq : a * (fromField K R w * x) = fromField K R (u * w * v⁻¹) * b := by
    calc
      a * (fromField K R w * x) = fromField K R w * (a * x) := by ac_rfl
      _ = fromField K R w * ((fromField K R v)⁻¹ * (fromField K R u * b)) := by
        rw [hrel]
        group
      _ = fromField K R (u * w * v⁻¹) * b := by
        rw [fromField_mul, fromField_mul, fromField_inv]
        ac_rfl
  rw [heq]
  exact congruent_field_mul_of_mem K R m b (u * w * v⁻¹) hnew

/-- Neukirch VII.7, Exercise 4. A finite system of ideal-number congruences
with pairwise coprime integral moduli has a common solution when its individual
integral solutions can be chosen in the same similarity class.

The coefficients and moduli are integral ideal numbers, as in the source's
ideal-integer semigroup. -/
theorem exercise_7_4
    (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) {n : ℕ}
    (m a b : Fin n → IdealNumber K R)
    (hmod : ∀ i, IsIntegral K R (m i))
    (ha : ∀ i, IsIntegral K R (a i))
    (hb : ∀ i, IsIntegral K R (b i))
    (hcop : ∀ i j, i ≠ j → Coprime K R (m i) (m j))
    (hsolv : ∃ x : Fin n → IdealNumber K R,
      (∀ i, IsIntegral K R (x i) ∧
        Congruent K R (m i) (a i * x i) (b i)) ∧
      (∀ i j, Similar K R (x i) (x j))) :
    ∃ x : IdealNumber K R,
      IsIntegral K R x ∧
      (∀ i, Congruent K R (m i) (a i * x) (b i)) := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, ?_, ?_⟩
    · simp [NumberField.IdealNumbers.IsIntegral]
    · intro i
      exact Fin.elim0 i
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hn0⟩
    obtain ⟨x, hx, hsim⟩ := hsolv
    let x₀ : IdealNumber K R := x i₀
    have huv (i : Fin n) : ∃ u : Kˣ, x i = fromField K R u * x₀ :=
      similar_as_field K R (x i) x₀ (hsim i i₀)
    let u : Fin n → Kˣ := fun i => Classical.choose (huv i)
    have hu (i : Fin n) : x i = fromField K R (u i) * x₀ :=
      Classical.choose_spec (huv i)
    have humem (i : Fin n) : ((u i : Kˣ) : K) ∈ (value K R x₀⁻¹).val := by
      apply coefficient_mem_inverse K R x₀ (u i)
      rw [← hu i]
      exact (hx i).1
    have hsel (j : Fin n) : ∃ e : 𝓞 K, ∀ i,
        e - (if j = i then 1 else 0) ∈ integralIdeal K R (m i) (hmod i) :=
      integralCRT_selector K R m hmod hcop j
    let e : Fin n → 𝓞 K := fun j => Classical.choose (hsel j)
    have he (j i : Fin n) : e j - (if j = i then 1 else 0) ∈
        integralIdeal K R (m i) (hmod i) :=
      Classical.choose_spec (hsel j) i
    let k : K := ∑ j, (e j : K) * (u j : K)
    have hkmem : k ∈ (value K R x₀⁻¹).val :=
      integral_coefficient_sum K R x₀ (fun j => (u j : K)) humem e
    have hki (i : Fin n) : k - (u i : K) ∈ (value K R (m i * x₀⁻¹)).val :=
      crt_coefficient_difference K R m hmod x₀ (fun j => (u j : K)) humem e he i
    obtain ⟨c, hc0, hcmem⟩ := common_modulus_element K R m hmod
    let q : K := (c : K) * (u i₀ : K)
    have hcK : (c : K) ≠ 0 := by exact_mod_cast hc0
    have hq0 : q ≠ 0 := mul_ne_zero hcK (Units.ne_zero (u i₀))
    have hqmem : q ∈ (value K R x₀⁻¹).val := by
      simpa [q, Algebra.smul_def] using
        ((value K R x₀⁻¹).val).val.smul_mem c (humem i₀)
    have hqmod (i : Fin n) : q ∈ (value K R (m i * x₀⁻¹)).val :=
      ideal_scalar_mul_mem K R (m i) x₀ (hmod i) c (u i₀ : K)
        (hcmem i) (humem i₀)
    let k' : K := if k = 0 then k + q else k
    have hk'0 : k' ≠ 0 := by
      dsimp [k']
      split_ifs with hzero
      · simpa [hzero] using hq0
      · exact hzero
    have hk'mem : k' ∈ (value K R x₀⁻¹).val := by
      dsimp [k']
      split_ifs
      · exact ((value K R x₀⁻¹).val).val.add_mem hkmem hqmem
      · exact hkmem
    have hk'mod (i : Fin n) : k' - (u i : K) ∈
        (value K R (m i * x₀⁻¹)).val := by
      dsimp [k']
      split_ifs
      · have hh := ((value K R (m i * x₀⁻¹)).val).val.add_mem (hki i) (hqmod i)
        have heq : k + q - (u i : K) = (k - (u i : K)) + q := by ring
        rw [heq]
        exact hh
      · exact hki i
    let w : Kˣ := Units.mk0 k' hk'0
    let y : IdealNumber K R := fromField K R w * x₀
    have hy : IsIntegral K R y := integral_field_mul_of_mem K R x₀ k' hk'0 hk'mem
    refine ⟨y, hy, ?_⟩
    intro i
    obtain ⟨v, hvi⟩ : ∃ v : Kˣ,
        a i * x i = fromField K R v * b i := (hx i).2.1
    have hrel : fromField K R v * b i = fromField K R (u i) * (a i * x₀) := by
      rw [← hvi, hu i]
      ac_rfl
    have hcong : Congruent K R (m i) (fromField K R v * b i) (b i) := by
      rw [← hvi]
      exact (hx i).2
    have hd : (w : K) - (u i : K) ∈ (value K R (m i * x₀⁻¹)).val := hk'mod i
    have hgoal := congruent_after_coefficient_shift K R (m i) (a i) x₀ (b i)
      (ha i) v (u i) w hrel hcong hd
    simpa [y] using hgoal

end Neukirch_ANT_VII_7_Ex4
