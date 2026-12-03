import Mathlib


set_option autoImplicit false
open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [IsSepClosed K]

noncomputable def linpoly (a : ℕ → K) (n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (p ^ i)

lemma deriv_linpoly (a : ℕ → K) (n : ℕ) : derivative (linpoly p a n) = C (a 0) := by
  classical
  rw [linpoly, derivative_sum]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hpi : p ∣ p ^ i := dvd_pow_self p (Nat.ne_zero_iff_zero_lt.mpr (Nat.pos_of_ne_zero hi0))
    have : ((p ^ i : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p (p ^ i)).mpr hpi
    rw [this]
    simp
  · simp

lemma sep_linpoly (a : ℕ → K) (n : ℕ) (ha0 : a 0 ≠ 0) : (linpoly p a n).Separable := by
  rw [Polynomial.separable_def, deriv_linpoly]
  have hu : IsUnit (C (a 0) : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
  simpa using (isCoprime_mul_unit_left_right hu (linpoly p a n) 1).mpr isCoprime_one_right

lemma degree_linpoly (a : ℕ → K) (n : ℕ) (han : a n ≠ 0) :
    (linpoly p a n).natDegree = p ^ n := by
  classical
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [linpoly]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    simp only [Finset.mem_range] at hi
    calc
      (C (a i) * X ^ (p ^ i)).natDegree ≤ (C (a i)).natDegree + (X ^ (p ^ i)).natDegree := Polynomial.natDegree_mul_le
      _ = p ^ i := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
      _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.lt_succ_iff.mp hi)
  · rw [linpoly, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single n]
    · simp [han]
    · intro i hi hin
      simp only [Finset.mem_range] at hi
      have hpow : p ^ i ≠ p ^ n := fun heq => hin ((Nat.pow_right_injective (Fact.out : p.Prime).two_le) heq)
      rw [if_neg hpow.symm]
      simp
    · simp

lemma nonzero_root_linpoly (a : ℕ → K) (n : ℕ) (hn : 1 ≤ n) (ha0 : a 0 ≠ 0) (han : a n ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ (linpoly p a n).eval x = 0 := by
  have hs := IsSepClosed.splits_of_separable (linpoly p a n) (sep_linpoly p a n ha0)
  have hd : 2 ≤ (linpoly p a n).natDegree := by
    rw [degree_linpoly p a n han]
    exact (Fact.out : p.Prime).two_le.trans (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn)
  have hf0 : linpoly p a n ≠ 0 := by intro h; simp [h] at hd
  classical
  by_contra! h
  have hsub : (linpoly p a n).roots.toFinset ⊆ {0} := by
    intro x hx
    simp only [Finset.mem_singleton]
    by_contra hx0
    exact h x hx0 ((Polynomial.mem_roots hf0).mp (by simpa using hx))
  have hc : (linpoly p a n).roots.toFinset.card ≤ 1 := by simpa using Finset.card_le_card hsub
  have heq : (linpoly p a n).roots.toFinset.card = (linpoly p a n).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (sep_linpoly p a n ha0))]
    exact hs.natDegree_eq_card_roots.symm
  omega

lemma iterate_semilinear_smul (T : V →ₛₗ[frobenius K p] V) (n : ℕ) (c : K) (v : V) :
    T.toFun^[n] (c • v) = (frobenius K p)^[n] c • T.toFun^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change T ((frobenius K p)^[n] c • T.toFun^[n] v) = _
    rw [T.map_smulₛₗ]
    simp only [Function.iterate_succ_apply']
    rfl

lemma iterate_semilinear_add (T : V →ₛₗ[frobenius K p] V) (n : ℕ) (x y : V) :
    T.toFun^[n] (x + y) = T.toFun^[n] x + T.toFun^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change T (T.toFun^[n] x + T.toFun^[n] y) = _
    rw [T.map_add]
    simp only [Function.iterate_succ_apply']
    rfl

lemma initial_iterates_independent_of_not_mem (T : V →ₛₗ[frobenius K p] V) (v : V)
    (n : ℕ) (h : ∀ i < n, T.toFun^[i] v ∉ Submodule.span K (Set.range (fun j : Fin i => T.toFun^[j] v))) :
    LinearIndependent K (fun j : Fin n => T.toFun^[j] v) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [linearIndependent_fin_succ']
    constructor
    · simpa [Fin.init] using ih (fun i hi => h i (Nat.lt.step hi))
    · simpa [Fin.init] using h n (Nat.lt_succ_self n)

lemma exists_minimal_cyclic_relation [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) {v : V} (hv : v ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      LinearIndependent K (fun j : Fin n => T.toFun^[j] v) ∧
      T.toFun^[n] v ∈ Submodule.span K (Set.range (fun j : Fin n => T.toFun^[j] v)) := by
  let d := Module.finrank K V
  have hex : ∃ n, T.toFun^[n] v ∈ Submodule.span K (Set.range (fun j : Fin n => T.toFun^[j] v)) := by
    by_contra hn
    push_neg at hn
    have hli := initial_iterates_independent_of_not_mem p T v (d + 1) (fun i _ => hn i)
    have hc := hli.fintype_card_le_finrank
    simp [d] at hc
  classical
  let n := Nat.find hex
  have hnmem := Nat.find_spec hex
  have hnpos : 1 ≤ n := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hn0
    have h0 : T.toFun^[0] v ∈ Submodule.span K (Set.range (fun j : Fin 0 => T.toFun^[j] v)) := by
      change Nat.find hex = 0 at hn0
      rw [hn0] at hnmem
      exact hnmem
    have hr : Set.range (fun j : Fin 0 => T.toFun^[j] v) = (∅ : Set V) := by ext x; simp
    rw [hr, Submodule.span_empty] at h0
    exact hv (by exact h0)
  refine ⟨n, hnpos, ?_, hnmem⟩
  apply initial_iterates_independent_of_not_mem p T v n
  intro i hi hmem
  exact (Nat.find_min hex hi) hmem

lemma map_fin_sum_semilinear (T : V →ₛₗ[frobenius K p] V) {n : ℕ}
    (c : Fin n → K) (w : Fin n → V) :
    T (∑ i, c i • w i) = ∑ i, frobenius K p (c i) • T (w i) := by
  rw [map_sum]
  congr 1
  funext i
  exact T.map_smulₛₗ _ _

lemma span_semilinear_image_basis_eq_top [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) (hT : Function.Surjective T)
    (b : Module.Basis (Fin (Module.finrank K V)) K V) :
    Submodule.span K (Set.range (fun j => T (b j))) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := hT x
  rw [← b.sum_repr y, map_fin_sum_semilinear]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

lemma image_basis_independent_of_semilinear_surjective [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) (hT : Function.Surjective T)
    (b : Module.Basis (Fin (Module.finrank K V)) K V) :
    LinearIndependent K (fun j => T (b j)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [span_semilinear_image_basis_eq_top p T hT b]
  · simp

lemma frobenius_surjective_of_semilinear_surjective [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) (hT : Function.Surjective T)
    {v : V} (hv : v ≠ 0) : Function.Surjective (frobenius K p) := by
  intro a
  let b : Module.Basis (Fin (Module.finrank K V)) K V := Module.finBasis K V
  have hli := image_basis_independent_of_semilinear_surjective p T hT b
  obtain ⟨u, hu⟩ := hT v
  let cu := b.repr u
  have hvsum : ∑ j, frobenius K p (cu j) • T (b j) = v := by
    rw [← map_fin_sum_semilinear]
    simpa [cu] using hu
  have hsome : ∃ i, cu i ≠ 0 := by
    by_contra hn
    push_neg at hn
    have : u = 0 := by
      apply b.repr.injective
      ext i
      simp [cu, hn i]
    exact hv (by rw [← hu, this, map_zero])
  obtain ⟨i, hi⟩ := hsome
  obtain ⟨w, hw⟩ := hT (a • v)
  let cw := b.repr w
  have hwsum : ∑ j, frobenius K p (cw j) • T (b j) = a • v := by
    rw [← map_fin_sum_semilinear]
    simpa [cw] using hw
  have hcoef : ∀ j, frobenius K p (cw j) = a * frobenius K p (cu j) := by
    intro j
    apply sub_eq_zero.mp
    apply (Fintype.linearIndependent_iff.mp hli
      (fun k => frobenius K p (cw k) - a * frobenius K p (cu k)))
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, hwsum]
    have hs : ∑ x, (a * frobenius K p (cu x)) • T (b x) = a • v := by
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, hvsum]
    rw [hs]
    simp
  refine ⟨cw i / cu i, ?_⟩
  rw [map_div₀, hcoef i]
  apply mul_div_cancel_right₀ a
  simpa using ((frobenius K p).injective.ne hi)

lemma cyclic_relation_coefficients [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) (hT : Function.Bijective T)
    {v : V} (hv : v ≠ 0) :
    ∃ (n : ℕ) (c : Fin n → K), 1 ≤ n ∧
      LinearIndependent K (fun j : Fin n => T.toFun^[j] v) ∧
      T.toFun^[n] v = ∑ j, c j • T.toFun^[j] v ∧ ∀ h0 : 0 < n, c ⟨0, h0⟩ ≠ 0 := by
  letI : PerfectRing K p := PerfectRing.ofSurjective K p
    (frobenius_surjective_of_semilinear_surjective p T hT.2 hv)
  obtain ⟨n, hn, hli, hmem⟩ := exists_minimal_cyclic_relation p T hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  refine ⟨n, c, hn, hli, hc.symm, ?_⟩
  intro h0n hc0
  have hnform : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  let cast : Fin (n - 1 + 1) ≃ Fin n := Fin.castOrderIso hnform.symm
  let c' : Fin (n - 1) → K := fun j => c (cast j.succ)
  have hcast (j : Fin (n - 1 + 1)) : (cast j : ℕ) = j := rfl
  have hsum0 : ∑ j : Fin n, c j • T.toFun^[j] v =
      ∑ j : Fin (n - 1), c' j • T.toFun^[j.succ] v := by
    rw [← Equiv.sum_comp cast]
    rw [Fin.sum_univ_succ]
    change c (cast 0) • T.toFun^[(cast 0 : ℕ)] v +
      ∑ x : Fin (n - 1), c (cast x.succ) • T.toFun^[(cast x.succ : ℕ)] v = _
    rw [hcast]
    have hz : c (cast 0) = 0 := by
      apply hc0
    rw [hz, zero_smul, zero_add]
    congr 1
  have hpre : T.toFun^[n - 1] v = ∑ j : Fin (n - 1),
      (frobeniusEquiv K p).symm (c' j) • T.toFun^[j] v := by
    apply hT.1
    rw [map_fin_sum_semilinear]
    simp_rw [← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
    have hleft : T (T.toFun^[n - 1] v) = T.toFun^[n] v := by
      rw [show n = (n - 1).succ from hnform]
      exact (Function.iterate_succ_apply' T.toFun (n - 1) v).symm
    have hright : (∑ j : Fin (n - 1), c' j • T (T.toFun^[j] v)) =
        ∑ j : Fin (n - 1), c' j • T.toFun^[j.succ] v := by
      congr 1
      funext j
      change c' j • T (T.toFun^[j.val] v) = c' j • T.toFun^[j.val + 1] v
      rw [Function.iterate_succ_apply']
      rfl
    rw [hleft, hright, ← hc, hsum0]
  have hmempre : T.toFun^[n - 1] v ∈
      Submodule.span K (Set.range (fun j : Fin (n - 1) => T.toFun^[j] v)) := by
    rw [hpre]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  rw [hnform] at hli
  exact (linearIndependent_fin_succ'.mp hli).2 hmempre

noncomputable def cyclicCoeff {n : ℕ} (c : Fin n → K) (t : K) (j : ℕ) : K :=
  ∑ r ∈ Finset.range (j + 1),
    (frobenius K p)^[j - r]
      (if h : r < n then c ⟨r, h⟩ else 0) *
      (frobenius K p)^[j - r + 1] t

lemma cyclicCoeff_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin n → K) (t : K) :
    cyclicCoeff p c t 0 = c ⟨0, hn⟩ * frobenius K p t := by
  simp only [cyclicCoeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_sub,
    Function.iterate_zero_apply]
  rw [dif_pos (by omega)]
  rfl

lemma cyclicCoeff_succ {n : ℕ} (c : Fin n → K) (t : K) (j : ℕ) (hj : j + 1 < n) :
    cyclicCoeff p c t (j + 1) =
      frobenius K p (cyclicCoeff p c t j) + c ⟨j + 1, hj⟩ * frobenius K p t := by
  classical
  rw [cyclicCoeff, cyclicCoeff, Finset.sum_range_succ]
  rw [Nat.sub_self, zero_add, Function.iterate_zero_apply, dif_pos hj]
  change _ + c ⟨j + 1, hj⟩ * frobenius K p t = _
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  rw [map_mul]
  congr 1
  · rw [show j + 1 - r = (j - r).succ by omega]
    exact Function.iterate_succ_apply' (frobenius K p) (j - r) _
  · rw [show j + 1 - r + 1 = (j - r + 1).succ by omega]
    exact Function.iterate_succ_apply' (frobenius K p) (j - r + 1) t

noncomputable def cyclicPolynomialCoeff {n : ℕ} (c : Fin n → K) : ℕ → K := fun k =>
  if hk0 : k = 0 then -1
  else if hkn : k ≤ n then
    (frobenius K p)^[k - 1] (c ⟨n - k, by omega⟩)
  else 0

lemma cyclicCoeff_last_eq_eval {n : ℕ} (hn : 1 ≤ n) (c : Fin n → K) (t : K) :
    cyclicCoeff p c t (n - 1) - t =
      (linpoly p (cyclicPolynomialCoeff p c) n).eval t := by
  rw [cyclicCoeff]
  unfold linpoly
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show n - 1 + 1 = n by omega]
  rw [Finset.sum_range_succ']
  simp only [cyclicPolynomialCoeff, ↓reduceDIte, neg_mul, one_mul]
  rw [show -t ^ p ^ 0 = -t by simp]
  rw [sub_eq_add_neg]
  apply congrArg (fun z : K => z + (-t))
  let f : ℕ → K := fun k =>
    (frobenius K p)^[k] (if h : n - 1 - k < n then c ⟨n - 1 - k, h⟩ else 0) *
      (frobenius K p)^[k + 1] t
  calc
    (∑ r ∈ Finset.range n,
        (frobenius K p)^[n - 1 - r] (if h : r < n then c ⟨r, h⟩ else 0) *
          (frobenius K p)^[n - 1 - r + 1] t) =
        ∑ r ∈ Finset.range n, f (n - 1 - r) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrn : r < n := Finset.mem_range.mp hr
          have heq : n - 1 - (n - 1 - r) = r := Nat.sub_sub_self (by omega)
          simp [f, hrn, heq]
    _ = ∑ k ∈ Finset.range n, f k := Finset.sum_range_reflect f n
    _ = ∑ x ∈ Finset.range n,
        (if hk0 : x + 1 = 0 then -1
          else if hkn : x + 1 ≤ n then
            (frobenius K p)^[x + 1 - 1] (c ⟨n - (x + 1), by omega⟩)
          else 0) * t ^ p ^ (x + 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have heq : n - (k + 1) = n - 1 - k := by omega
          have hidx : n - 1 - k < n := by omega
          simp [f, hkn, hidx, heq, iterate_frobenius]

lemma iterate_frobenius_injective (m : ℕ) : Function.Injective ((frobenius K p)^[m]) := by
  exact Function.Injective.iterate (frobenius K p).injective m

lemma exists_cyclicCoeff_last_fixed {n : ℕ} (hn : 1 ≤ n) (c : Fin n → K)
    (hc0 : c ⟨0, hn⟩ ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ cyclicCoeff p c t (n - 1) = t := by
  let a : ℕ → K := cyclicPolynomialCoeff p c
  have ha0 : a 0 ≠ 0 := by simp [a, cyclicPolynomialCoeff]
  have han : a n ≠ 0 := by
    dsimp [a, cyclicPolynomialCoeff]
    rw [dif_neg (by omega), dif_pos le_rfl]
    simpa using (iterate_frobenius_injective p (n - 1)).ne hc0
  obtain ⟨t, ht0, ht⟩ := nonzero_root_linpoly p a n hn ha0 han
  refine ⟨t, ht0, ?_⟩
  rw [← sub_eq_zero, cyclicCoeff_last_eq_eval p hn c t, ht]

lemma exists_fixed_of_cyclic_relation [Module.Finite K V]
    (T : V →ₛₗ[frobenius K p] V) {v : V} {n : ℕ} (c : Fin n → K)
    (hn : 1 ≤ n)
    (hli : LinearIndependent K (fun j : Fin n => T.toFun^[j] v))
    (hrel : T.toFun^[n] v = ∑ j, c j • T.toFun^[j] v)
    (hc0 : c ⟨0, hn⟩ ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ T w = w := by
  obtain ⟨t, ht0, ht⟩ := exists_cyclicCoeff_last_fixed p hn c hc0
  let d : Fin n → K := fun j => cyclicCoeff p c t j
  let w := ∑ j : Fin n, d j • T.toFun^[j] v
  refine ⟨w, ?_, ?_⟩
  · intro hw
    have hd0 : d ⟨0, hn⟩ = 0 := by
      apply (Fintype.linearIndependent_iff.mp hli d)
      simpa [w] using hw
    change cyclicCoeff p c t 0 = 0 at hd0
    rw [cyclicCoeff_zero p hn] at hd0
    exact ht0 (by
      apply (frobenius K p).injective
      simpa using (mul_eq_zero.mp hd0).resolve_left hc0)
  · change T (∑ j : Fin n, d j • T.toFun^[j] v) = ∑ j : Fin n, d j • T.toFun^[j] v
    rw [map_fin_sum_semilinear]
    have hnform : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    let cast : Fin (n - 1 + 1) ≃ Fin n := Fin.castOrderIso hnform.symm
    rw [← Equiv.sum_comp cast]
    rw [Fin.sum_univ_castSucc]
    have hcast (j : Fin (n - 1 + 1)) : (cast j : ℕ) = j := rfl
    simp_rw [hcast]
    have hlast : (Fin.last (n - 1) : ℕ) = n - 1 := rfl
    simp only [hlast]
    rw [show T (T.toFun^[n - 1] v) = T.toFun^[n] v by
      rw [hnform]; exact (Function.iterate_succ_apply' T.toFun (n - 1) v).symm]
    rw [hrel, Finset.smul_sum]
    change _ = ∑ j : Fin n, d j • T.toFun^[j] v
    have hshift :
        (∑ x : Fin (n - 1), frobenius K p (d (cast x.castSucc)) •
            T (T.toFun^[↑x.castSucc] v)) =
          ∑ j : Fin n,
            (if h : 0 < j.val then
              frobenius K p (d ⟨j.val - 1, by omega⟩) else 0) •
            T.toFun^[j.val] v := by
      rw [← Equiv.sum_comp cast]
      rw [Fin.sum_univ_succ]
      simp only [hcast, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add,
        Fin.val_succ, Nat.lt_add_one, dite_true]
      apply Finset.sum_congr rfl
      intro x _
      rw [Function.iterate_succ_apply']
      congr 2
    rw [hshift, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_smul, ← add_smul]
    congr 1
    by_cases hj : j.val = 0
    · have hjfin : j = ⟨0, hn⟩ := Fin.eq_of_val_eq hj
      rw [hjfin]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
      change 0 + frobenius K p (cyclicCoeff p c t (n - 1)) * c ⟨0, hn⟩ =
        cyclicCoeff p c t 0
      rw [zero_add]
      rw [ht, cyclicCoeff_zero p hn]
      ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hklt : k + 1 < n := by simpa [hk] using j.isLt
      have hjfin : j = ⟨k + 1, hklt⟩ := Fin.eq_of_val_eq hk
      rw [hjfin]
      simp only [Fin.val_mk, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      change frobenius K p (cyclicCoeff p c t k) +
          frobenius K p (cyclicCoeff p c t (n - 1)) * c ⟨k + 1, hklt⟩ =
        cyclicCoeff p c t (k + 1)
      rw [cyclicCoeff_succ p c t k hklt, ht]
      ring

lemma exists_nonzero_fixed_of_bijective [Module.Finite K V] [Nontrivial V]
    (T : V →ₛₗ[frobenius K p] V) (hT : Function.Bijective T) :
    ∃ w : V, w ≠ 0 ∧ T w = w := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨n, c, hn, hli, hrel, hc0⟩ := cyclic_relation_coefficients p T hT hv
  exact exists_fixed_of_cyclic_relation p T c hn hli hrel (hc0 hn)

set_option autoImplicit false

namespace NT0137AlgebraicClosureDescent

open Matrix

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]
  [Algebra K L] [Algebra.IsAlgebraic K L] [IsSepClosed K]

private lemma pow_pow_range_mono (x : L) {a b : ℕ} (hab : a ≤ b)
    (hx : x ^ p ^ a ∈ (algebraMap K L).range) :
    x ^ p ^ b ∈ (algebraMap K L).range := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c ^ p ^ (b - a), ?_⟩
  rw [map_pow, hc, ← pow_mul, ← pow_add]
  congr 2
  omega

/-- A vector over an algebraic extension of a separably closed field which
satisfies a Frobenius matrix equation with coefficients in the base field
already has all its coordinates in the base field.  This is the purely
inseparable descent step used in NT-0137. -/
theorem coordinates_mem_range_of_frobenius_matrix_fixed
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → L)
    (hfix : ∀ i, x i = ∑ j, algebraMap K L (A i j) * frobenius L p (x j)) :
    ∀ i, x i ∈ (algebraMap K L).range := by
  classical
  choose e he using fun i : Fin n => IsPurelyInseparable.pow_mem K p (x i)
  let N := ∑ i : Fin n, e i
  have heN (i : Fin n) : x i ^ p ^ N ∈ (algebraMap K L).range :=
    pow_pow_range_mono p (x i)
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (e j))
        (Finset.mem_univ i)) (he i)
  have hdown (m : ℕ)
      (hm : ∀ i, x i ^ p ^ (m + 1) ∈ (algebraMap K L).range) :
      ∀ i, x i ^ p ^ m ∈ (algebraMap K L).range := by
    intro i
    rw [← iterateFrobenius_def]
    rw [congrArg (iterateFrobenius L p m) (hfix i)]
    rw [map_sum]
    apply Subring.sum_mem
    intro j hj
    rw [map_mul]
    apply Subring.mul_mem
    · refine ⟨(A i j) ^ p ^ m, ?_⟩
      simp [iterateFrobenius_def, iterate_frobenius]
    · rw [iterateFrobenius_def]
      change (x j ^ p) ^ p ^ m ∈ (algebraMap K L).range
      convert hm j using 1 <;> ring
  have hall : ∀ m, m ≤ N → ∀ i, x i ^ p ^ (N - m) ∈ (algebraMap K L).range := by
    intro m hm
    induction m with
    | zero => simpa using heN
    | succ m ih =>
        have hmN : m < N := by omega
        have hi := ih (by omega)
        have hd := hdown (N - (m + 1))
        apply hd
        simpa [show N - (m + 1) + 1 = N - m by omega] using hi
  intro i
  simpa using hall N le_rfl i

end NT0137AlgebraicClosureDescent

set_option autoImplicit false

open Function Set

namespace NT0137QuotientInduction

universe u v

variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [Field K] [CharP K p] [IsSepClosed K]
variable (V : Type v) [AddCommGroup V] [Module K V]

/-- Additive Artin--Schreier surjectivity over a separably closed field. -/
lemma exists_frobenius_sub_eq (c : K) :
    ∃ x : K, frobenius K p x - x = c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : K) (-1 : K) (-c) (dvd_refl p) hp2 (neg_ne_zero.mpr one_ne_zero)
  refine ⟨x, ?_⟩
  rw [frobenius_def, sub_eq_iff_eq_add]
  linear_combination hx

variable (T : V →ₛₗ[frobenius K p] V)

/-- The `K`-span of the Frobenius-semilinear fixed vectors. -/
def fixedSpan : Submodule K V :=
  Submodule.span K {v : V | T v = v}

lemma map_fixedSpan (x : fixedSpan p K V T) : T x.1 ∈ fixedSpan p K V T := by
  refine Submodule.span_induction (p := fun x _ => T x ∈ fixedSpan p K V T) ?_ ?_ ?_ ?_ x.2
  · intro x hx
    have hx' : T x = x := hx
    exact Submodule.subset_span (show T (T x) = T x by rw [hx']; exact hx')
  · simpa using (fixedSpan p K V T).zero_mem
  · intro x y _ _ hx hy
    simpa only [map_add] using (fixedSpan p K V T).add_mem hx hy
  · intro a x _ hx
    rw [T.map_smulₛₗ]
    exact (fixedSpan p K V T).smul_mem _ hx

/-- The semilinear endomorphism induced on the quotient by the span of fixed vectors. -/
noncomputable def quotientMap :
    (V ⧸ fixedSpan p K V T) →ₛₗ[frobenius K p] (V ⧸ fixedSpan p K V T) :=
  (fixedSpan p K V T).mapQ (fixedSpan p K V T) T (by
    intro x hx
    exact map_fixedSpan p K V T ⟨x, hx⟩)

@[simp] lemma quotientMap_mk (x : V) :
    quotientMap p K V T ((fixedSpan p K V T).mkQ x) =
      (fixedSpan p K V T).mkQ (T x) := by
  exact Submodule.mapQ_apply _ _ _ _

/-- Étaleness (the image spans) passes to the quotient by the fixed-vector span. -/
lemma quotient_span_range_eq_top
    (hT : Submodule.span K (Set.range T) = ⊤) :
    Submodule.span K (Set.range (quotientMap p K V T)) = ⊤ := by
  have hrange : Set.range (quotientMap p K V T) =
      (fixedSpan p K V T).mkQ '' Set.range T := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      induction z using Submodule.Quotient.induction_on with
      | _ x => exact ⟨T x, ⟨x, rfl⟩, quotientMap_mk p K V T x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(fixedSpan p K V T).mkQ x, quotientMap_mk p K V T x⟩
  rw [hrange, ← Submodule.map_span, hT, Submodule.map_top,
    (fixedSpan p K V T).range_mkQ]

/-- On the span of fixed vectors, `T - 1` is surjective.  This is the lifting
step in the quotient induction and uses only additive Artin--Schreier. -/
lemma exists_sub_mem_fixedSpan (w : fixedSpan p K V T) :
    ∃ y : V, y ∈ fixedSpan p K V T ∧ T y - y = w.1 := by
  obtain ⟨c, s, hs, hc, hsum⟩ :=
    Submodule.mem_span_iff_exists_finset_subset.mp w.2
  choose b hb using fun v : V => exists_frobenius_sub_eq p K (c v)
  refine ⟨∑ v ∈ s, b v • v, ?_, ?_⟩
  · exact (fixedSpan p K V T).sum_mem fun v hv =>
      (fixedSpan p K V T).smul_mem (b v)
        (Submodule.subset_span (hs (Finset.mem_coe.mpr hv)))
  · simp_rw [map_sum, T.map_smulₛₗ]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ v ∈ s, ((frobenius K p) (b v) - b v) • v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hs (Finset.mem_coe.mpr hv), sub_smul]
      _ = ∑ v ∈ s, c v • v := by simp_rw [hb]
      _ = w.1 := hsum

/-- If the quotient by the fixed-vector span has a nonzero fixed vector whenever
the span is proper, then the fixed vectors span the whole space.  Applying the
nonzero fixed-vector theorem to `quotientMap` discharges the hypothesis. -/
lemma fixedSpan_eq_top_of_quotient_fixed
    (hquot : fixedSpan p K V T ≠ ⊤ →
      ∃ q : V ⧸ fixedSpan p K V T,
        q ≠ 0 ∧ quotientMap p K V T q = q) :
    fixedSpan p K V T = ⊤ := by
  by_contra hproper
  obtain ⟨q, hq0, hq⟩ := hquot hproper
  obtain ⟨x, rfl⟩ := (fixedSpan p K V T).mkQ_surjective q
  have hxmem : T x - x ∈ fixedSpan p K V T := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simpa [map_sub, quotientMap_mk] using sub_eq_zero.mpr hq
  obtain ⟨y, hymem, hy⟩ := exists_sub_mem_fixedSpan p K V T ⟨T x - x, hxmem⟩
  have hfixed : T (x - y) = x - y := by
    rw [map_sub]
    have hy' : T y - y = T x - x := hy
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm x]
    exact (sub_eq_sub_iff_add_eq_add.mp hy').symm
  have hxy_mem : x - y ∈ fixedSpan p K V T :=
    Submodule.subset_span hfixed
  exact hq0 (by
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (by simpa only [sub_add_cancel] using
        (fixedSpan p K V T).add_mem hxy_mem hymem))

/-- Packaged quotient induction: a nonzero fixed-vector theorem for every
finite-dimensional nontrivial étale Frobenius-semilinear space implies that
the fixed vectors span every such space. -/
lemma fixedSpan_eq_top
    [Module.Finite K V]
    (hT : Submodule.span K (Set.range T) = ⊤)
    (fixed_vector : ∀ (W : Type v) [AddCommGroup W] [Module K W]
      [Module.Finite K W] [Nontrivial W]
      (S : W →ₛₗ[frobenius K p] W),
      Submodule.span K (Set.range S) = ⊤ →
      ∃ w : W, w ≠ 0 ∧ S w = w) :
    fixedSpan p K V T = ⊤ := by
  apply fixedSpan_eq_top_of_quotient_fixed p K V T
  intro hproper
  letI : Nontrivial (V ⧸ fixedSpan p K V T) :=
    Submodule.Quotient.nontrivial_of_ne_top hproper
  exact fixed_vector (V ⧸ fixedSpan p K V T) (quotientMap p K V T)
    (quotient_span_range_eq_top p K V T hT)

end NT0137QuotientInduction

set_option autoImplicit false

namespace NT0137EtaleMatrixIntegration

open Matrix Function Set

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [CharP K p] [IsSepClosed K]
variable (V : Type*) [AddCommGroup V] [Module K V] [Module.Finite K V]

private noncomputable def matrixFrobeniusMap {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (Fin n → AlgebraicClosure K) →ₛₗ[frobenius (AlgebraicClosure K) p]
      (Fin n → AlgebraicClosure K) where
  toFun x := (A.map (algebraMap K (AlgebraicClosure K))).mulVec
    (fun j => frobenius (AlgebraicClosure K) p (x j))
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add, Matrix.mulVec, dotProduct, mul_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma matrixFrobeniusMap_bijective {n : ℕ}
    (b b' : Module.Basis (Fin n) K V)
    (A : Matrix (Fin n) (Fin n) K) (hA : A = b.toMatrix b') :
    Function.Bijective (matrixFrobeniusMap p K A) := by
  classical
  subst A
  let L := AlgebraicClosure K
  let A' := (b.toMatrix b').map (algebraMap K L)
  let B' := (b'.toMatrix b).map (algebraMap K L)
  let inv : (Fin n → L) → (Fin n → L) := fun y =>
    fun j => (frobeniusEquiv L p).symm (B'.mulVec y j)
  have hAB : A' * B' = 1 := by
    dsimp [A', B']
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    simp
  have hBA : B' * A' = 1 := by
    dsimp [A', B']
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    simp
  constructor
  · intro x y hxy
    have hi : inv (matrixFrobeniusMap p K (b.toMatrix b') x) = x := by
      funext i
      dsimp [inv, matrixFrobeniusMap]
      rw [show B'.mulVec (A'.mulVec (fun j => frobenius L p (x j))) =
          (B' * A').mulVec (fun j => frobenius L p (x j)) by
            exact Matrix.mulVec_mulVec _ _ _]
      rw [hBA, Matrix.one_mulVec]
      exact (frobeniusEquiv L p).symm_apply_apply (x i)
    have hj : inv (matrixFrobeniusMap p K (b.toMatrix b') y) = y := by
      funext i
      dsimp [inv, matrixFrobeniusMap]
      rw [show B'.mulVec (A'.mulVec (fun j => frobenius L p (y j))) =
          (B' * A').mulVec (fun j => frobenius L p (y j)) by
            exact Matrix.mulVec_mulVec _ _ _]
      rw [hBA, Matrix.one_mulVec]
      exact (frobeniusEquiv L p).symm_apply_apply (y i)
    rw [← hi, ← hj, hxy]
  · intro y
    refine ⟨inv y, ?_⟩
    funext i
    dsimp [matrixFrobeniusMap, inv]
    have hf : (fun j => frobenius L p ((frobeniusEquiv L p).symm (B'.mulVec y j))) =
        B'.mulVec y := by
      funext j
      exact (frobeniusEquiv L p).apply_symm_apply _
    rw [hf]
    rw [show A'.mulVec (B'.mulVec y) = (A' * B').mulVec y by
      exact Matrix.mulVec_mulVec _ _ _]
    rw [hAB, Matrix.one_mulVec]

/-- Every nonzero finite-dimensional étale Frobenius-semilinear space over a
separably closed field has a nonzero fixed vector, without a perfection
assumption on the base field. -/
theorem exists_nonzero_fixed_of_span_range [Nontrivial V]
    (T : V →ₛₗ[frobenius K p] V)
    (hT : Submodule.span K (Set.range T) = ⊤) :
    ∃ v : V, v ≠ 0 ∧ T v = v := by
  classical
  let n := Module.finrank K V
  let b : Module.Basis (Fin n) K V := Module.finBasis K V
  have hspan : Submodule.span K (Set.range (fun j : Fin n => T (b j))) = ⊤ := by
    apply top_unique
    intro x _
    have hxspan : x ∈ Submodule.span K (Set.range T) := by rw [hT]; trivial
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span K
      (Set.range (fun j : Fin n => T (b j)))) ?_ ?_ ?_ ?_ hxspan
    · rintro _ ⟨y, rfl⟩
      rw [← b.sum_repr y, map_sum]
      simp_rw [T.map_smulₛₗ]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (show T (b j) ∈ Submodule.span K (Set.range (fun j : Fin n => T (b j))) from
          Submodule.subset_span ⟨j, rfl⟩))
    · exact Submodule.zero_mem _
    · exact fun _ _ _ _ => Submodule.add_mem _
    · exact fun _ _ _ => Submodule.smul_mem _ _
  have hli : LinearIndependent K (fun j : Fin n => T (b j)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan]) (by simp [n])
  let bT : Module.Basis (Fin n) K V := Module.Basis.mk hli (by rw [hspan])
  let A : Matrix (Fin n) (Fin n) K := b.toMatrix bT
  have hn0 : n ≠ 0 := by
    intro hn
    have : Module.finrank K V = 0 := by simpa [n] using hn
    exact not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp this) inferInstance
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn0)
  let S := matrixFrobeniusMap p K A
  have hS : Function.Bijective S := matrixFrobeniusMap_bijective p K V b bT A rfl
  obtain ⟨x, hx0, hx⟩ := exists_nonzero_fixed_of_bijective p S hS
  have hxcoord : ∀ i, x i = ∑ j,
      algebraMap K (AlgebraicClosure K) (A i j) *
        frobenius (AlgebraicClosure K) p (x j) := by
    intro i
    have := congrFun hx i
    simpa [S, matrixFrobeniusMap, Matrix.mulVec, dotProduct] using this.symm
  have hdesc := NT0137AlgebraicClosureDescent.coordinates_mem_range_of_frobenius_matrix_fixed
    p A x hxcoord
  choose y hy using hdesc
  let v : V := b.equivFun.symm y
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hy0 : y = 0 := by
      apply b.equivFun.symm.injective
      simpa [v] using hv
    apply hx0
    funext i
    rw [← hy i]
    simp [hy0]
  · apply b.equivFun.injective
    funext i
    change (b.repr (T v)) i = (b.repr v) i
    have hvrepr : (b.repr v) i = y i := by
      change (b.equivFun v) i = y i
      exact congrFun (b.equivFun.apply_symm_apply y) i
    rw [hvrepr]
    have hcoord : (b.repr (T v)) i = ∑ j, A i j * frobenius K p (y j) := by
      rw [show v = ∑ j, y j • b j by simp [v]]
      rw [map_sum]
      simp_rw [T.map_smulₛₗ]
      rw [map_sum]
      rw [show (∑ j, b.repr ((frobenius K p) (y j) • T (b j))) i =
          ∑ j, (b.repr ((frobenius K p) (y j) • T (b j))) i by
        exact map_sum (Finsupp.lapply i : (Fin n →₀ K) →ₗ[K] K)
          (fun j => b.repr ((frobenius K p) (y j) • T (b j))) Finset.univ]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      change frobenius K p (y j) * (b.repr (T (b j))) i =
        A i j * frobenius K p (y j)
      rw [mul_comm]
      rw [show A i j = (b.repr (T (b j))) i by
        simp [A, bT, Module.Basis.toMatrix_apply, Module.Basis.mk_apply]]
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [hy i, hxcoord i, hcoord, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, (algebraMap K (AlgebraicClosure K)).map_frobenius, hy j]

/-- Fixed vectors span any finite-dimensional étale Frobenius-semilinear space. -/
theorem fixedSpan_eq_top
    (T : V →ₛₗ[frobenius K p] V)
    (hT : Submodule.span K (Set.range T) = ⊤) :
    NT0137QuotientInduction.fixedSpan p K V T = ⊤ := by
  apply NT0137QuotientInduction.fixedSpan_eq_top p K V T hT
  intro W _ _ _ _ S hS
  exact exists_nonzero_fixed_of_span_range p K W S hS

end NT0137EtaleMatrixIntegration


/-!
# Finite Galois semilinear descent for NT-0137

This file isolates the finite descent input needed when a continuous finite
representation is reduced to a finite Galois subextension.  The proof of
`finiteGalois_fixed_span` is adapted from the proof written for
`solutions/BrinonConrad_Prop_6_3_8.lean` (NT-0134).
-/

namespace NT0137FiniteDescent

/-- For a semilinear action of a finite Galois group, the invariant vectors
span the entire vector space over the extension field.

The proof averages with coefficients `τ c`.  If a linear functional vanishes
on all invariant vectors, Dedekind independence of the distinct automorphisms
forces it to vanish on every translate of every vector, hence everywhere. -/
theorem finiteGalois_fixed_span
    {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsGalois K L]
    [AddCommGroup M] [Module L M]
    (act : (L ≃ₐ[K] L) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    Submodule.span L {x : M | ∀ τ, act τ x = x} = ⊤ := by
  classical
  let U : Submodule L M := Submodule.span L {x : M | ∀ τ, act τ x = x}
  have hT (c : L) (x : M) :
      (∑ τ : L ≃ₐ[K] L, (τ c) • act τ x) ∈ U := by
    apply Submodule.subset_span
    intro σ
    rw [map_sum]
    simp_rw [hsemi, ← hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ)
      (fun τ : L ≃ₐ[K] L => (σ (τ c)) • act (σ * τ) x)
      (fun τ : L ≃ₐ[K] L => (τ c) • act τ x)
      (fun τ => rfl)
  apply (Submodule.dualAnnihilator_eq_bot_iff (W := U)).mp
  apply eq_bot_iff.mpr
  intro φ hφ
  have hLI : LinearIndependent L
      (fun τ : L ≃ₐ[K] L => (τ.toAlgHom : L →ₗ[K] L)) := by
    exact (linearIndependent_toLinearMap K L L).comp
      (fun τ : L ≃ₐ[K] L => τ.toAlgHom) AlgEquiv.coe_algHom_injective
  have hzero (x : M) (τ : L ≃ₐ[K] L) : φ (act τ x) = 0 := by
    have hrel : (∑ σ : L ≃ₐ[K] L,
        (φ (act σ x)) • (σ.toAlgHom : L →ₗ[K] L)) = 0 := by
      ext c
      have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _ (hT c x)
      simp only [map_sum, map_smul] at hz
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      simpa only [mul_comm] using hz
    exact (Fintype.linearIndependent_iff.mp hLI)
      (fun σ => φ (act σ x)) hrel τ
  apply LinearMap.ext
  intro x
  have hz := hzero x 1
  simpa only [hone] using hz

/-- A finite Galois semilinear representation admits an extension-field basis
consisting entirely of invariant vectors.  This is the concrete basis form of
finite semilinear descent used in NT-0137. -/
theorem exists_invariant_basis
    {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsGalois K L]
    [AddCommGroup M] [Module L M]
    (act : (L ≃ₐ[K] L) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    ∃ s : Set M, LinearIndepOn L id s ∧ Submodule.span L s = ⊤ ∧
      ∀ x ∈ s, ∀ τ, act τ x = x := by
  classical
  let fixed : Set M := {x | ∀ τ, act τ x = x}
  have hspan : ⊤ ≤ Submodule.span L fixed := by
    rw [finiteGalois_fixed_span act hsemi hone hmul]
  let s : Set M := (linearIndepOn_empty L id).extend (Set.empty_subset fixed)
  have hsli : LinearIndepOn L id s :=
    (linearIndepOn_empty L id).linearIndepOn_extend (Set.empty_subset fixed)
  have hssub : s ⊆ fixed :=
    (linearIndepOn_empty L id).extend_subset (Set.empty_subset fixed)
  have hs_span : Submodule.span L s = ⊤ := by
    rw [show Submodule.span L s = Submodule.span L fixed by
      exact (linearIndepOn_empty L id).span_extend_eq_span (Set.empty_subset fixed)]
    exact top_unique hspan
  exact ⟨s, hsli, hs_span, fun x hx => hssub hx⟩


/-- A packaged basis whose vectors are invariant.  The index type is the
maximal independent subset of the fixed vectors constructed above. -/
theorem exists_invariant_basis'
    {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsGalois K L]
    [AddCommGroup M] [Module L M]
    (act : (L ≃ₐ[K] L) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    ∃ (s : Set M) (hs : LinearIndepOn L id s),
      ∃ b : Module.Basis s L M, ∀ τ i, act τ (b i) = b i := by
  obtain ⟨s, hs, hspan, hfix⟩ := exists_invariant_basis act hsemi hone hmul
  let b : Module.Basis s L M := Module.Basis.mk hs.linearIndependent_restrict (by
    rw [show Set.range (s.restrict id) = s by
      ext x
      simp]
    rw [hspan])
  refine ⟨s, hs, b, ?_⟩
  intro τ i
  have hb : b i = (i : M) := Module.Basis.mk_apply _ _ _
  rw [hb]
  exact hfix i i.property τ

end NT0137FiniteDescent

namespace NT0137InfiniteDescent

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable (p : ℕ) [Fact p.Prime]
variable (E Es V : Type*) [Field E] [Field Es] [Algebra E Es]
  [CharP E p] [CharP Es p] [Algebra (ZMod p) Es] [IsSepClosure E Es]
local notation "G" => Gal(Es/E)
variable [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [DistribMulAction (Gal(Es/E)) V] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul (Gal(Es/E)) V]

private noncomputable def diag (g : G) : (Es ⊗[ZMod p] V) →+ (Es ⊗[ZMod p] V) :=
  (TensorProduct.map (g.toAddEquiv.toAddMonoidHom.toZModLinearMap p)
    ((DistribMulAction.toAddEquiv V g).toAddMonoidHom.toZModLinearMap p)).toAddMonoidHom

@[simp] private theorem diag_tmul (g : G) (a : Es) (v : V) :
    diag p E Es V g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v) := rfl

private theorem diag_smul (g : G) (a : Es) (x : Es ⊗[ZMod p] V) :
    diag p E Es V g (a • x) = (g • a) • diag p E Es V g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [TensorProduct.smul_tmul', diag_tmul, diag_tmul,
        TensorProduct.smul_tmul']
      congr 1
      exact map_mul g a b
  | add x y hx hy => simp [smul_add, hx, hy]

private theorem diag_one (x : Es ⊗[ZMod p] V) : diag p E Es V 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp
  | add x y hx hy => simp [hx, hy]

private theorem diag_mul (g h : G) (x : Es ⊗[ZMod p] V) :
    diag p E Es V (g * h) x = diag p E Es V g (diag p E Es V h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [smul_smul]
  | add x y hx hy => simp [hx, hy]

/-- Continuous semilinear Galois descent for a finite `F_p` representation:
the vectors fixed by the absolute Galois group span its scalar extension. -/
theorem infiniteGalois_fixed_span :
    Submodule.span Es {x : Es ⊗[ZMod p] V | ∀ g : G, diag p E Es V g x = x} = ⊤ := by
  classical
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  haveI : IsScalarTower (ZMod p) E Es := IsScalarTower.of_algebraMap_eq fun x => by
    have h := RingHom.ext_zmod (algebraMap (ZMod p) Es)
      ((algebraMap E Es).comp (algebraMap (ZMod p) E))
    exact RingHom.congr_fun h x
  let β := Module.finBasis (ZMod p) V
  let U : Set G := ⋂ i : Fin (Module.finrank (ZMod p) V),
    (MulAction.stabilizer G (β i) : Set G)
  have hUopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact stabilizer_isOpen G (β i)
  have hUone : (1 : G) ∈ U := by simp [U]
  obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen hUone
  let L : IntermediateField E Es := IntermediateField.fixedField N.toSubgroup
  have hfin : FiniteDimensional E L :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp ⟨by
      simpa [L, InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩] using N.isOpen,
      by simpa [L, InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩] using (inferInstance : N.toSubgroup.Normal)⟩ |>.1
  letI : Module.Finite E L := hfin
  have hgal : IsGalois E L :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp ⟨by
      simpa [L, InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩] using N.isOpen,
      by simpa [L, InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩] using (inferInstance : N.toSubgroup.Normal)⟩ |>.2
  letI : IsGalois E L := hgal
  have hNfix (n : N) (v : V) : (n : G) • v = v := by
    nth_rw 1 [← β.sum_repr v]
    change (DistribMulAction.toAddEquiv V (n : G)) (∑ i, (β.repr v) i • β i) = v
    rw [map_sum]
    nth_rw 2 [← β.sum_repr v]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ZMod.map_smul]
    have hnU : (n : G) ∈ U := hNU n.property
    have hni : (n : G) ∈ MulAction.stabilizer G (β i) := Set.mem_iInter.mp hnU i
    change (β.repr v) i • ((n : G) • β i) = _
    rw [hni]
  let lift : (L ≃ₐ[E] L) → G := fun τ => Classical.choose (AlgEquiv.restrictNormalHom_surjective Es τ)
  have hlift (τ : L ≃ₐ[E] L) : AlgEquiv.restrictNormalHom L (lift τ) = τ :=
    Classical.choose_spec (AlgEquiv.restrictNormalHom_surjective Es τ)
  have hfixN : L.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩
  have hliftN (τ σ : L ≃ₐ[E] L) : (lift (τ * σ))⁻¹ * (lift τ * lift σ) ∈ N := by
    change (lift (τ * σ))⁻¹ * (lift τ * lift σ) ∈ N.toSubgroup
    rw [← hfixN]
    rw [← IntermediateField.restrictNormalHom_ker L]
    apply (AlgEquiv.restrictNormalHom L).mem_ker.mpr
    simp [hlift]
  let actGal (τ : L ≃ₐ[E] L) : (L ⊗[ZMod p] V) →+ (L ⊗[ZMod p] V) :=
    (TensorProduct.map (τ.toAddEquiv.toAddMonoidHom.toZModLinearMap p)
      ((DistribMulAction.toAddEquiv V (lift τ)).toAddMonoidHom.toZModLinearMap p)).toAddMonoidHom
  have actGal_tmul (τ : L ≃ₐ[E] L) (a : L) (v : V) :
      actGal τ (a ⊗ₜ[ZMod p] v) = τ a ⊗ₜ[ZMod p] ((lift τ) • v) := rfl
  have hsemi (τ : L ≃ₐ[E] L) (a : L) (x : L ⊗[ZMod p] V) :
      actGal τ (a • x) = (τ a) • actGal τ x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        rw [TensorProduct.smul_tmul', actGal_tmul, actGal_tmul,
          TensorProduct.smul_tmul']
        congr 1
        exact map_mul τ a b
    | add x y hx hy => simp [smul_add, hx, hy]
  have hone (x : L ⊗[ZMod p] V) : actGal 1 x = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
        rw [actGal_tmul]
        have hn : (lift 1 : G) ∈ N := by
          change lift 1 ∈ N.toSubgroup
          rw [← hfixN]
          rw [← IntermediateField.restrictNormalHom_ker L]
          exact (AlgEquiv.restrictNormalHom L).mem_ker.mpr (by simp [hlift])
        rw [hNfix ⟨lift 1, hn⟩ v]
        simp
    | add x y hx hy => simp [hx, hy]
  have hmul (τ σ : L ≃ₐ[E] L) (x : L ⊗[ZMod p] V) :
      actGal (τ * σ) x = actGal τ (actGal σ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
        simp only [actGal_tmul, AlgEquiv.mul_apply, smul_smul]
        let n : N := ⟨(lift (τ * σ))⁻¹ * (lift τ * lift σ), hliftN τ σ⟩
        have hn := hNfix n v
        have heq : (lift τ * lift σ) • v = lift (τ * σ) • v := by
          calc
            (lift τ * lift σ) • v = lift (τ * σ) • ((n : G) • v) := by
              simp only [n, smul_smul]
              congr 1
              group
            _ = lift (τ * σ) • v := congrArg (fun w : V => lift (τ * σ) • w) hn
        rw [← heq]
    | add x y hx hy => simp [hx, hy]
  have hfinite := NT0137FiniteDescent.finiteGalois_fixed_span actGal hsemi hone hmul
  let inc : (L ⊗[ZMod p] V) →ₗ[L] (Es ⊗[ZMod p] V) :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap L Es) LinearMap.id
  have inc_tmul (a : L) (v : V) : inc (a ⊗ₜ[ZMod p] v) = (a : Es) ⊗ₜ[ZMod p] v := rfl
  let W : Submodule Es (Es ⊗[ZMod p] V) :=
    Submodule.span Es {x : Es ⊗[ZMod p] V | ∀ g : G, diag p E Es V g x = x}
  have hintertwine (g : G) (x : L ⊗[ZMod p] V) :
      diag p E Es V g (inc x) = inc (actGal (AlgEquiv.restrictNormal g L) x) := by
    let τ : L ≃ₐ[E] L := AlgEquiv.restrictNormal g L
    have hsame : g⁻¹ * lift τ ∈ N := by
      change g⁻¹ * lift τ ∈ N.toSubgroup
      rw [← hfixN]
      rw [← IntermediateField.restrictNormalHom_ker L]
      apply (AlgEquiv.restrictNormalHom L).mem_ker.mpr
      rw [map_mul, map_inv, hlift]
      change τ⁻¹ * τ = 1
      simp
    induction x using TensorProduct.induction_on with
    | zero => simp [inc]
    | tmul a v =>
        have hn := hNfix ⟨g⁻¹ * lift τ, hsame⟩ v
        have hgv : g • v = lift τ • v := by
          have := congrArg (fun w : V => g • w) hn
          simpa [smul_smul] using this.symm
        have hτa : (g • (a : Es)) = ((τ a : L) : Es) :=
          (AlgEquiv.restrictNormal_commutes g L a).symm
        rw [inc_tmul, diag_tmul, actGal_tmul, inc_tmul]
        rw [hgv, hτa]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hincfixed (x : L ⊗[ZMod p] V) (hx : ∀ τ, actGal τ x = x) : inc x ∈ W := by
    apply Submodule.subset_span
    intro g
    rw [hintertwine, hx]
  have hincTop : Submodule.map inc (Submodule.span L {x | ∀ τ, actGal τ x = x}) ≤ W.restrictScalars L := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    intro x hx
    exact hincfixed x hx
  rw [hfinite] at hincTop
  have hvW (v : V) : (1 : Es) ⊗ₜ[ZMod p] v ∈ W := by
    have : inc ((1 : L) ⊗ₜ[ZMod p] v) ∈ W := by
      exact hincTop (by simp)
    simpa [inc_tmul] using this
  apply top_unique
  intro x hx
  change x ∈ W
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact W.zero_mem
  | tmul a v =>
      have h := W.smul_mem a (hvW v)
      convert h using 1
      rw [TensorProduct.smul_tmul']
      simp
  | add x y hx hy => exact W.add_mem hx hy

end NT0137InfiniteDescent

namespace NT0137DescentIso

open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private theorem independent_fixed_vectors
    {K L M ι T : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    (v : ι → M) (hv : LinearIndependent K v)
    (actL : T → L → L) (honeL : ∀ τ, actL τ 1 = 1)
    (act : T → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (actL τ c) • act τ x)
    (hfixedL : ∀ c : L, (∀ τ, actL τ c = c) →
      ∃ k : K, algebraMap K L k = c)
    (hfix : ∀ τ i, act τ (v i) = v i) : LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → L),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → L := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        _ = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hrelTrans (τ : T) :
        (∑ k ∈ s, (actL τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : T) : ∀ k ∈ s.erase i, actL τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (actL τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (actL τ (d i) - d i) • v i = 0 := by
        rw [hdi, honeL, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (actL τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actL τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actL τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : T, actL τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using honeL τ
      · exact hdiff τ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedL (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K L (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        _ = ∑ k ∈ s, (algebraMap K L (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul L (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hv) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exact False.elim ((one_ne_zero (α := L)) (hdi ▸ hdizero))

variable (p : ℕ) [Fact p.Prime]
variable (E Es V : Type*) [Field E] [Field Es] [Algebra E Es]
  [CharP E p] [CharP Es p] [Algebra (ZMod p) Es] [IsSepClosure E Es]
local notation "G" => Gal(Es/E)
variable [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [DistribMulAction (Gal(Es/E)) V] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul (Gal(Es/E)) V]

/-- The scalar-extension comparison map for continuous absolute-Galois descent is
bijective.  The target action is allowed to be supplied externally, but is pinned
to the diagonal action on elementary tensors. -/
theorem comparison_bijective
    [DistribMulAction G (Es ⊗[ZMod p] V)]
    (hdiag : ∀ (g : G) (a : Es) (v : V),
      g • (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
    (D : Type*) [AddCommGroup D] [Module E D]
    (ιD : D →ₗ[E] (Es ⊗[ZMod p] V))
    (hιD : Function.Injective ιD)
    (hfixed : ∀ d, ιD d ∈ MulAction.fixedPoints G (Es ⊗[ZMod p] V))
    (honto : ∀ t ∈ MulAction.fixedPoints G (Es ⊗[ZMod p] V), ∃ d, ιD d = t) :
    Function.Bijective (ιD.liftBaseChange Es) := by
  classical
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  haveI : IsScalarTower (ZMod p) E Es := IsScalarTower.of_algebraMap_eq fun x => by
    have h := RingHom.ext_zmod (algebraMap (ZMod p) Es)
      ((algebraMap E Es).comp (algebraMap (ZMod p) E))
    exact RingHom.congr_fun h x
  have haction (g : G) (x : Es ⊗[ZMod p] V) :
      (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) x =
        NT0137InfiniteDescent.diag p E Es V g x := by
    induction x using TensorProduct.induction_on with
    | zero =>
        exact (map_zero (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g)).trans
          (map_zero (NT0137InfiniteDescent.diag p E Es V g)).symm
    | tmul a v =>
        exact (hdiag g a v).trans (NT0137InfiniteDescent.diag_tmul p E Es V g a v).symm
    | add x y hx hy =>
        calc
          (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) (x + y) =
              (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) x +
              (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) y := map_add _ x y
          _ = NT0137InfiniteDescent.diag p E Es V g x +
              NT0137InfiniteDescent.diag p E Es V g y := congrArg₂ (· + ·) hx hy
          _ = NT0137InfiniteDescent.diag p E Es V g (x + y) := (map_add _ x y).symm
  have hspan : Submodule.span Es
      {x : Es ⊗[ZMod p] V |
        ∀ g : G, (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) x = x} = ⊤ := by
    rw [show {x : Es ⊗[ZMod p] V |
        ∀ g : G, (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) x = x} =
        {x : Es ⊗[ZMod p] V |
          ∀ g : G, NT0137InfiniteDescent.diag p E Es V g x = x} by
      ext x
      simp only [Set.mem_setOf_eq]
      constructor <;> intro hx g
      · rw [← haction]
        exact hx g
      · rw [haction]
        exact hx g]
    exact NT0137InfiniteDescent.infiniteGalois_fixed_span p E Es V
  have hsurj : Function.Surjective (ιD.liftBaseChange Es) := by
    intro x
    have hx : x ∈ Submodule.span Es
        {y : Es ⊗[ZMod p] V |
          ∀ g : G, (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) y = y} := by
      rw [hspan]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨d, hd⟩ := honto x hx
        refine ⟨(1 : Es) ⊗ₜ[E] d, ?_⟩
        simpa [hd]
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy ihx ihy =>
        obtain ⟨x', rfl⟩ := ihx
        obtain ⟨y', rfl⟩ := ihy
        exact ⟨x' + y', map_add _ _ _⟩
    | smul c x hx ih =>
        obtain ⟨x', rfl⟩ := ih
        exact ⟨c • x', map_smul _ _ _⟩
  let γ := Module.Free.chooseBasis E D
  let w : Module.Free.ChooseBasisIndex E D → Es ⊗[ZMod p] V := fun j => ιD (γ j)
  have hwE : LinearIndependent E w := by
    exact γ.linearIndependent.map' ιD (LinearMap.ker_eq_bot.mpr hιD)
  have hsemi (g : G) (c : Es) (x : Es ⊗[ZMod p] V) :
      (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) (c • x) =
        (g • c) • (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g) x := by
    rw [haction, NT0137InfiniteDescent.diag_smul, ← haction]
  have hsemi' (g : G) (c : Es) (x : Es ⊗[ZMod p] V) :
      (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g).toAddMonoidHom (c • x) =
        (g • c) •
          (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g).toAddMonoidHom x :=
    hsemi g c x
  have hwEs : LinearIndependent Es w :=
    independent_fixed_vectors w hwE (fun g c => g • c) (fun g => by simp)
      (fun g => (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V) g).toAddMonoidHom)
      hsemi'
      (fun c hc => by
        rw [← Set.mem_range]
        rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
        exact hc)
      (fun g j => hfixed (γ j) g)
  let γEs := γ.baseChange Es
  have hγ (j : Module.Free.ChooseBasisIndex E D) : ιD.liftBaseChange Es (γEs j) = w j := by
    rw [Module.Basis.baseChange_apply]
    simp [w]
  have hLI : LinearIndependent Es (fun j => ιD.liftBaseChange Es (γEs j)) := by
    simpa only [hγ] using hwEs
  have hinj : Function.Injective (ιD.liftBaseChange Es) := by
    intro x y hxy
    have hz : ιD.liftBaseChange Es (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hr : Finsupp.linearCombination Es
        (fun j => ιD.liftBaseChange Es (γEs j)) (γEs.repr (x - y)) = 0 := by
      change (Finsupp.linearCombination Es (ιD.liftBaseChange Es ∘ γEs))
        (γEs.repr (x - y)) = 0
      rw [Finsupp.linearCombination_linear_comp]
      simpa only [LinearMap.comp_apply, γEs.linearCombination_repr] using hz
    have hc : γEs.repr (x - y) = 0 :=
      hLI.finsuppLinearCombination_injective (by simpa using hr)
    exact sub_eq_zero.mp (γEs.repr.injective (by simpa using hc))
  exact ⟨hinj, hsurj⟩

/-- The packaged scalar-extension equivalence furnished by continuous Galois descent. -/
noncomputable def comparisonEquiv
    [DistribMulAction G (Es ⊗[ZMod p] V)]
    (hdiag : ∀ (g : G) (a : Es) (v : V),
      g • (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
    (D : Type*) [AddCommGroup D] [Module E D]
    (ιD : D →ₗ[E] (Es ⊗[ZMod p] V))
    (hιD : Function.Injective ιD)
    (hfixed : ∀ d, ιD d ∈ MulAction.fixedPoints G (Es ⊗[ZMod p] V))
    (honto : ∀ t ∈ MulAction.fixedPoints G (Es ⊗[ZMod p] V), ∃ d, ιD d = t) :
    (Es ⊗[E] D) ≃ₗ[Es] (Es ⊗[ZMod p] V) :=
  LinearEquiv.ofBijective (ιD.liftBaseChange Es)
    (comparison_bijective p E Es V hdiag D ιD hιD hfixed honto)

end NT0137DescentIso

/- @problem
id:          NT-0137
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.3.1.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Thm_3_1_8.lean
status:      source-corrected-scratch
targets:     thm_3_1_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/147
upstream:
reviewed_by:
defects:
  - original abstract group action did not require the absolute Galois group or
    continuity of representations, so the symmetric descent clause was false
-/

namespace BrinonConrad_Thm_3_1_8


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-! ## §3.0 Semilinear algebra preliminaries. -/

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

/-- The `R`-submodule of `φ`-fixed points `{ x | φ x = x }` of an `R`-module `N`
equipped with an additive endomorphism `ψ : N → N` that is `R`-linear over a ring
endomorphism `φ₀ : R → R` *fixing the scalars in question*. For the φ-invariants used to
define `V_E`/`V_ℰ` (over `F_p` resp. `Z_p`, where the relevant scalars are φ-fixed) we
take `ψ` additive and require `R`-linearity, so the kernel of `ψ - id` is an
`R`-submodule. -/
def phiInvariantsSubmodule (R : Type*) [CommRing R]
    (N : Type*) [AddCommGroup N] [Module R N] (ψ : N →ₗ[R] N) : Submodule R N :=
  LinearMap.ker (ψ - LinearMap.id)

/-! ## §3.1 p-torsion representations

Throughout: `E` a field of characteristic `p > 0` with separable closure `E_s`,
`G_E = Gal(E_s/E)`, Frobenius `φ_E : x ↦ x^p`. -/

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

/-! ### The functors `D_E` and `V_E` (Definition 3.1.4) and their properties.

We carry the period ring `E_s` abstractly: an `E`-algebra that is a field of char `p`,
also a `ZMod p`-algebra, equipped with a `G`-action (`G = G_E`) by ring automorphisms
and the `p`-power Frobenius `φ_{E_s}`, satisfying `E_s^{G_E} = E`, `E_s^{φ=1} = F_p`. -/

variable (Es : Type*) [Field Es] [Algebra E Es] [CharP Es p] [Algebra (ZMod p) Es]
  [IsSepClosure E Es]

/-- The actual absolute Galois group of `E`, realized on its chosen separable closure `Es`. -/
local notation "G_E" => Gal(Es/E)

/-- The `p`-power Frobenius `φ_{E_s} : E_s → E_s`. -/
noncomputable def frobEs : Es →+* Es := frobenius Es p

section BrinonConrad_3_1_8

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open scoped TensorProduct
set_option autoImplicit false

namespace NT0137InvariantRankAndFirstIso

open BrinonConrad_Thm_3_1_8.PAdicHodge.Section03

variable {k K V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]

lemma fixed_linearIndependent
    (F : K →+* K) (T : V →ₛₗ[F] V)
    (hscalars : ∀ c : K, F c = c → ∃ a : k, algebraMap k K a = c)
    {I : Type*} (v : I → V) (hv : LinearIndependent k v)
    (hfix : ∀ i, T (v i) = v i) : LinearIndependent K v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset I) (c : I → K),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ q ∈ s, c q = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : I → K := fun q => c q * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ q ∈ s, d q • v q) = 0 := by
      calc
        _ = (c i)⁻¹ • ∑ q ∈ s, c q • v q := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          simp only [d]
          rw [mul_comm (c q), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have htrans : (∑ q ∈ s, F (d q) • v q) = 0 := by
      have h := congrArg T hdrel
      rw [map_zero, map_sum] at h
      simpa only [T.map_smulₛₗ, hfix] using h
    have hdiff : ∀ q ∈ s.erase i, F (d q) = d q := by
      have hsub : (∑ q ∈ s, (F (d q) - d q) • v q) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [htrans, hdrel, sub_self]
      have hzeroi : (F (d i) - d i) • v i = 0 := by
        rw [hdi, map_one, sub_self, zero_smul]
      have herase : (∑ q ∈ s.erase i, (F (d q) - d q) • v q) = 0 := by
        have hs := Finset.sum_erase_add s (fun q => (F (d q) - d q) • v q) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro q hq
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun q => F (d q) - d q) herase q hq)
    have hfixed (q : I) (hq : q ∈ s) : F (d q) = d q := by
      by_cases hqi : q = i
      · subst q; simpa [hdi]
      · exact hdiff q (Finset.mem_erase.mpr ⟨hqi, hq⟩)
    choose a ha using fun q : {q : I // q ∈ s} => hscalars (d q) (hfixed q q.property)
    let a' : I → k := fun q => if hq : q ∈ s then a ⟨q, hq⟩ else 0
    have ha' (q : I) (hq : q ∈ s) : algebraMap k K (a' q) = d q := by
      simpa [a', hq] using ha ⟨q, hq⟩
    have harel : (∑ q ∈ s, a' q • v q) = 0 := by
      rw [show (∑ q ∈ s, a' q • v q : V) =
          ∑ q ∈ s, (algebraMap k K (a' q)) • v q by
        apply Finset.sum_congr rfl
        intro q hq
        exact (IsScalarTower.algebraMap_smul K (a' q) (v q)).symm]
      calc
        _ = ∑ q ∈ s, d q • v q := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [ha' q hq]
        _ = 0 := hdrel
    have hai : a' i = 0 := (linearIndependent_iff'.mp hv) s a' harel i hi
    have : d i = 0 := by rw [← ha' i hi, hai, map_zero]
    exact False.elim (one_ne_zero (hdi.symm.trans this))

def fixedSubmodule (F : K →+* K) (T : V →ₛₗ[F] V)
    (hFk : ∀ a : k, F (algebraMap k K a) = algebraMap k K a) : Submodule k V where
  carrier := {x | T x = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by change T (x + y) = x + y; rw [map_add, hx, hy]
  smul_mem' a x hx := by
    change T (a • x) = a • x
    rw [show a • x = (algebraMap k K a) • x from
      (IsScalarTower.algebraMap_smul K a x).symm]
    rw [T.map_smulₛₗ, hFk, hx]

lemma finrank_fixedSubmodule
    (F : K →+* K) (T : V →ₛₗ[F] V)
    (hFk : ∀ a : k, F (algebraMap k K a) = algebraMap k K a)
    (hscalars : ∀ c : K, F c = c → ∃ a : k, algebraMap k K a = c)
    [Module.Finite K V]
    (hspan : Submodule.span K {x : V | T x = x} = ⊤) :
    Module.finrank k (fixedSubmodule F T hFk) = Module.finrank K V := by
  classical
  let W := fixedSubmodule F T hFk
  obtain ⟨f, hffix, hfspan, hfLI⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K {x : V | T x = x}
  have hn : Module.finrank K (Submodule.span K {x : V | T x = x}) =
      Module.finrank K V := by rw [hspan]; simp
  let n := Module.finrank K (Submodule.span K {x : V | T x = x})
  let bK : Module.Basis (Fin n) K V :=
    Module.Basis.mk hfLI (by simpa [hspan] using hfspan.ge)
  let fw : Fin n → W := fun i => ⟨f i, hffix i⟩
  have fwLI : LinearIndependent k fw := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    apply (algebraMap k K).injective
    rw [map_zero]
    apply (linearIndependent_iff'.mp hfLI) s (fun j => algebraMap k K (g j))
    · calc
        (∑ j ∈ s, algebraMap k K (g j) • f j) = ∑ j ∈ s, g j • f j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact IsScalarTower.algebraMap_smul K (g j) (f j)
        _ = 0 := by
          have hv := congrArg W.subtype hg
          simpa only [map_sum, map_smul, map_zero] using hv
    · exact hi
  have fwspan : Submodule.span k (Set.range fw) = ⊤ := by
    apply top_unique
    intro x hx
    let c : Fin n → K := fun i => bK.repr x.1 i
    have hsum : ∑ i, c i • f i = x.1 := by
      simpa [c, bK] using bK.sum_repr x.1
    have hTsum : ∑ i, F (c i) • f i = x.1 := by
      calc
        _ = T (∑ i, c i • f i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [T.map_smulₛₗ, hffix i]
        _ = T x.1 := by rw [hsum]
        _ = x.1 := x.property
    have hcfix : ∀ i, F (c i) = c i := by
      intro i
      apply sub_eq_zero.mp
      apply (Fintype.linearIndependent_iff.mp hfLI
        (fun j => F (c j) - c j))
      calc
        _ = (∑ i, F (c i) • f i) - ∑ i, c i • f i := by
          calc
            _ = ∑ j, (F (c j) • f j - c j • f j) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact sub_smul (F (c j)) (c j) (f j)
            _ = _ := Finset.sum_sub_distrib (s := Finset.univ) _ _
        _ = 0 := by rw [hTsum, hsum, sub_self]
    choose a ha using fun i => hscalars (c i) (hcfix i)
    have hxsum : ∑ i, a i • fw i = x := by
      apply Subtype.ext
      have hv : W.subtype (∑ i, a i • fw i) = W.subtype x := by
        calc
          _ = ∑ i, W.subtype (a i • fw i) := by
            exact map_sum W.subtype (fun i => a i • fw i) Finset.univ
          _ = ∑ i, (algebraMap k K (a i)) • f i := by
            apply Finset.sum_congr rfl
            intro i hi
            change a i • f i = (algebraMap k K (a i)) • f i
            exact (IsScalarTower.algebraMap_smul K (a i) (f i)).symm
          _ = ∑ i, c i • f i := by simp only [ha]
          _ = x.1 := hsum
      exact hv
    rw [← hxsum]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  let bw : Module.Basis (Fin n) k W := Module.Basis.mk fwLI fwspan.ge
  calc
    Module.finrank k W = Fintype.card (Fin n) := Module.finrank_eq_card_basis bw
    _ = n := by simp
    _ = Module.finrank K V := hn

end NT0137InvariantRankAndFirstIso

namespace NT0137InvariantRankAndFirstIso

open BrinonConrad_Thm_3_1_8.PAdicHodge.Section03

variable (p : ℕ) [Fact p.Prime]
variable (E Es M : Type*) [Field E] [CharP E p] [Field Es] [CharP Es p]
  [Algebra E Es] [Algebra (ZMod p) Es] [IsSepClosure E Es]
  [AddCommGroup M] [Module E M] [Module.Finite E M]

noncomputable def totalSemilinear
    (T : SemilinearEnd E (frobE p E) M)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m) :
    (Es ⊗[E] M) →ₛₗ[frobenius Es p] (Es ⊗[E] M) where
  toFun := φTot
  map_add' := φTot.map_add
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
        rw [TensorProduct.smul_tmul', hφTot, hφTot]
        change frobenius Es p (c * a) ⊗ₜ[E] T.toFun m =
          (frobenius Es p c * frobenius Es p a) ⊗ₜ[E] T.toFun m
        rw [map_mul]
    | add x y hx hy =>
        rw [smul_add, map_add, hx, hy, map_add]
        exact (smul_add _ _ _).symm

lemma totalSemilinear_span
    (T : SemilinearEnd E (frobE p E) M)
    (hT : IsEtaleSemilinear E (frobE p E) M T)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m) :
    Submodule.span Es (Set.range (totalSemilinear p E Es M T φTot hφTot)) = ⊤ := by
  let P := Submodule.span Es (Set.range (totalSemilinear p E Es M T φTot hφTot))
  have hone (m : M) : (1 : Es) ⊗ₜ[E] m ∈ P := by
    have hm : m ∈ Submodule.span E (Set.range T.toFun) := by rw [hT.span_range]; trivial
    refine Submodule.span_induction (p := fun m _ => (1 : Es) ⊗ₜ[E] m ∈ P) ?_ ?_ ?_ ?_ hm
    · rintro m ⟨u, rfl⟩
      exact Submodule.subset_span ⟨(1 : Es) ⊗ₜ[E] u, by
        simp [totalSemilinear, hφTot]⟩
    · simpa using P.zero_mem
    · intro x y hx hy ihx ihy
      rw [TensorProduct.tmul_add]
      exact P.add_mem ihx ihy
    · intro c m hm ih
      rw [TensorProduct.tmul_smul]
      rw [show c • ((1 : Es) ⊗ₜ[E] m) =
        (algebraMap E Es c) • ((1 : Es) ⊗ₜ[E] m) from
          (IsScalarTower.algebraMap_smul Es c ((1 : Es) ⊗ₜ[E] m)).symm]
      exact P.smul_mem (algebraMap E Es c) ih
  apply top_unique
  intro x hx
  refine TensorProduct.induction_on x P.zero_mem ?_ ?_
  · intro a m
    simpa [TensorProduct.smul_tmul'] using P.smul_mem a (hone m)
  · intro x y hx hy
    exact P.add_mem hx hy

lemma numerical
    (T : SemilinearEnd E (frobE p E) M)
    (hT : IsEtaleSemilinear E (frobE p E) M T)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m)
    (hfix : ∀ x : Es, frobEs p Es x = x →
      ∃ c : ZMod p, algebraMap (ZMod p) Es c = x) :
    Module.finrank (ZMod p)
      (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot) =
      Module.finrank E M := by
  letI : IsSepClosed Es := IsSepClosure.sep_closed E
  let S := totalSemilinear p E Es M T φTot hφTot
  have hFp (a : ZMod p) : frobenius Es p (algebraMap (ZMod p) Es a) =
      algebraMap (ZMod p) Es a := by
    rw [frobenius_def, ← map_pow, ZMod.pow_card]
  have hr := finrank_fixedSubmodule (k := ZMod p) (K := Es)
    (V := Es ⊗[E] M) (frobenius Es p) S hFp hfix
    (NT0137EtaleMatrixIntegration.fixedSpan_eq_top p Es (Es ⊗[E] M) S
      (totalSemilinear_span p E Es M T hT φTot hφTot))
  have heq : fixedSubmodule (frobenius Es p) S hFp =
      phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot := by
    ext x
    simp only [fixedSubmodule, Set.mem_setOf_eq, phiInvariantsSubmodule,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, S, totalSemilinear]
    change φTot x = x ↔ φTot x - x = 0
    exact (sub_eq_zero (a := φTot x) (b := x)).symm
  rw [← heq]
  rw [hr]
  simpa using (Module.finrank_tensorProduct (R := Es) (S := E)
    (M := Es) (M' := M))

end NT0137InvariantRankAndFirstIso


open scoped TensorProduct
set_option autoImplicit false

namespace NT0137FirstFrobeniusIsoComplete
open BrinonConrad_Thm_3_1_8.PAdicHodge.Section03

variable (p : ℕ) [Fact p.Prime]
variable (E Es M V₁ : Type*) [Field E] [CharP E p] [Field Es] [CharP Es p]
  [Algebra E Es] [Algebra (ZMod p) Es] [IsSepClosure E Es]
  [AddCommGroup M] [Module E M] [Module.Finite E M]
  [AddCommGroup V₁] [Module (ZMod p) V₁]

noncomputable def invariantInclusion
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot) :
    V₁ →ₗ[ZMod p] Es ⊗[E] M :=
  (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot).subtype.comp ν.toLinearMap

noncomputable def invariantComparison
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot) :
    (Es ⊗[ZMod p] V₁) →ₗ[Es] (Es ⊗[E] M) :=
  (invariantInclusion p E Es M V₁ φTot ν).liftBaseChange Es

lemma invariantComparison_tmul
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot)
    (a : Es) (v : V₁) :
    invariantComparison p E Es M V₁ φTot ν (a ⊗ₜ[ZMod p] v) = a • (ν v : Es ⊗[E] M) := by
  rfl

lemma invariantComparison_bijective
    (T : SemilinearEnd E (frobE p E) M)
    (hT : IsEtaleSemilinear E (frobE p E) M T)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m)
    (hfix : ∀ x : Es, frobEs p Es x = x →
      ∃ c : ZMod p, algebraMap (ZMod p) Es c = x)
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot) :
    Function.Bijective (invariantComparison p E Es M V₁ φTot ν) := by
  let j := invariantInclusion p E Es M V₁ φTot ν
  let C := invariantComparison p E Es M V₁ φTot ν
  let b := Module.Free.chooseBasis (ZMod p) V₁
  have hjLI : LinearIndependent Es (fun i => j (b i)) := by
    apply NT0137InvariantRankAndFirstIso.fixed_linearIndependent
      (k := ZMod p) (K := Es) (V := Es ⊗[E] M)
      (frobenius Es p)
      (NT0137InvariantRankAndFirstIso.totalSemilinear p E Es M T φTot hφTot)
      hfix
    · exact b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr (by
        intro x y hxy
        exact ν.injective (Subtype.ext hxy)))
    · intro i
      change φTot (j (b i)) = j (b i)
      have hi := (ν (b i)).property
      change φTot (j (b i)) - j (b i) = 0 at hi
      exact sub_eq_zero.mp hi
  letI : IsSepClosed Es := IsSepClosure.sep_closed E
  have hspan : Submodule.span Es (Set.range j) = ⊤ := by
    rw [show Set.range j = {x : Es ⊗[E] M | φTot x = x} by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        have hv := (ν v).property
        change φTot (j v) - j v = 0 at hv
        exact sub_eq_zero.mp hv
      · intro hx
        let z : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot := ⟨x, by
            change φTot x - x = 0
            exact sub_eq_zero.mpr hx⟩
        exact ⟨ν.symm z, by
          change (ν (ν.symm z) : Es ⊗[E] M) = x
          simp [z]⟩]
    exact NT0137EtaleMatrixIntegration.fixedSpan_eq_top p Es (Es ⊗[E] M)
      (NT0137InvariantRankAndFirstIso.totalSemilinear p E Es M T φTot hφTot)
      (NT0137InvariantRankAndFirstIso.totalSemilinear_span p E Es M T hT φTot hφTot)
  have hCsurj : Function.Surjective C := by
    intro x
    have hx : x ∈ Submodule.span Es (Set.range j) := by rw [hspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        exact ⟨(1 : Es) ⊗ₜ[ZMod p] v, by simp [C, j, invariantComparison, invariantInclusion]⟩
    | zero => exact ⟨0, map_zero C⟩
    | add x y hx hy ihx ihy =>
        obtain ⟨x', rfl⟩ := ihx
        obtain ⟨y', rfl⟩ := ihy
        exact ⟨x' + y', map_add C x' y'⟩
    | smul a x hx ih =>
        obtain ⟨x', rfl⟩ := ih
        exact ⟨a • x', map_smul C a x'⟩
  have hCLI : LinearIndependent Es (fun i => C ((b.baseChange Es) i)) := by
    simpa [C, j, invariantComparison, invariantInclusion] using hjLI
  have hCinj : Function.Injective C := by
    intro x y hxy
    let bEs := b.baseChange Es
    apply bEs.repr.injective
    apply hCLI.finsuppLinearCombination_injective
    change Finsupp.linearCombination Es (fun i => C (bEs i)) (bEs.repr x) =
      Finsupp.linearCombination Es (fun i => C (bEs i)) (bEs.repr y)
    rw [show (fun i => C (bEs i)) = C ∘ bEs by rfl]
    rw [Finsupp.linearCombination_linear_comp]
    simp only [LinearMap.comp_apply, bEs.linearCombination_repr]
    exact hxy
  exact ⟨hCinj, hCsurj⟩

noncomputable def invariantComparisonEquiv
    (T : SemilinearEnd E (frobE p E) M)
    (hT : IsEtaleSemilinear E (frobE p E) M T)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m)
    (hfix : ∀ x : Es, frobEs p Es x = x →
      ∃ c : ZMod p, algebraMap (ZMod p) Es c = x)
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot) :
    (Es ⊗[ZMod p] V₁) ≃ₗ[Es] (Es ⊗[E] M) :=
  LinearEquiv.ofBijective (invariantComparison p E Es M V₁ φTot ν)
    (invariantComparison_bijective p E Es M V₁ T hT φTot hφTot hfix ν)

end NT0137FirstFrobeniusIsoComplete

namespace NT0137FirstFrobeniusIsoComplete
open BrinonConrad_Thm_3_1_8.PAdicHodge.Section03

variable (p : ℕ) [Fact p.Prime]
variable (E Es M V₁ : Type*) [Field E] [CharP E p] [Field Es] [CharP Es p]
  [Algebra E Es] [Algebra (ZMod p) Es] [IsSepClosure E Es]
  [AddCommGroup M] [Module E M] [Module.Finite E M]
  [AddCommGroup V₁] [Module (ZMod p) V₁]
local notation "G₁" => Gal(Es/E)

lemma invariantComparison_galois
    [DistribMulAction G₁ (Es ⊗[E] M)]
    (hGdiag : ∀ (g : G₁) (a : Es) (m : M),
      (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) (a ⊗ₜ[E] m) = (g • a) ⊗ₜ[E] m)
    [DistribMulAction G₁ V₁]
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot)
    (hν : ∀ (g : G₁) (v : V₁),
      (↑(ν (g • v)) : Es ⊗[E] M) =
        (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) (↑(ν v) : Es ⊗[E] M))
    [DistribMulAction G₁ (Es ⊗[ZMod p] V₁)]
    (hGdiagV : ∀ (g : G₁) (a : Es) (v : V₁),
      (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V₁) g) (a ⊗ₜ[ZMod p] v) =
        (g • a) ⊗ₜ[ZMod p] (g • v))
    (g : G₁) (x : Es ⊗[ZMod p] V₁) :
    invariantComparison p E Es M V₁ φTot ν
        ((DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V₁) g) x) =
      (DistribMulAction.toAddEquiv (Es ⊗[E] M) g)
        (invariantComparison p E Es M V₁ φTot ν x) := by
  let A := DistribMulAction.toAddEquiv (Es ⊗[E] M) g
  have hsemi (a : Es) (y : Es ⊗[E] M) : A (a • y) = (g • a) • A y := by
    induction y using TensorProduct.induction_on with
    | zero => simp [A]
    | tmul b m =>
        rw [TensorProduct.smul_tmul']
        change A ((a * b) ⊗ₜ[E] m) = (g • a) • A (b ⊗ₜ[E] m)
        rw [show A ((a * b) ⊗ₜ[E] m) = (g • (a * b)) ⊗ₜ[E] m from hGdiag g _ _]
        rw [show A (b ⊗ₜ[E] m) = (g • b) ⊗ₜ[E] m from hGdiag g _ _]
        rw [TensorProduct.smul_tmul']
        congr 1
        exact map_mul g a b
    | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      rw [hGdiagV, invariantComparison_tmul, invariantComparison_tmul]
      rw [hν]
      exact (hsemi a (ν v : Es ⊗[E] M)).symm
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      exact (map_add (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) _ _).symm

lemma galois_fixed_tensor_exists
    [DistribMulAction G₁ (Es ⊗[E] M)]
    (hGdiag : ∀ (g : G₁) (a : Es) (m : M),
      (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) (a ⊗ₜ[E] m) = (g • a) ⊗ₜ[E] m)
    (x : Es ⊗[E] M)
    (hx : ∀ g : G₁, (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) x = x) :
    ∃ m : M, (1 : Es) ⊗ₜ[E] m = x := by
  classical
  let b := Module.Free.chooseBasis E M
  let bEs := b.baseChange Es
  let c := bEs.repr x
  have hact (g : G₁) :
      (DistribMulAction.toAddEquiv (Es ⊗[E] M) g) x = ∑ i, (g • c i) • bEs i := by
    let A := DistribMulAction.toAddEquiv (Es ⊗[E] M) g
    calc
      A x = A (∑ i, c i • bEs i) := by rw [bEs.sum_repr]
      _ = ∑ i, A (c i • bEs i) := map_sum A _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show bEs i = (1 : Es) ⊗ₜ[E] b i by simp [bEs]]
        rw [TensorProduct.smul_tmul']
        change A ((c i * 1) ⊗ₜ[E] b i) = _
        rw [show A ((c i * 1) ⊗ₜ[E] b i) = (g • (c i * 1)) ⊗ₜ[E] b i from hGdiag g _ _]
        rw [TensorProduct.smul_tmul']
        simp
  have hcoeff (i) (g : G₁) : g • c i = c i := by
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp bEs.linearIndependent (fun j => g • c j - c j)
    calc
      ∑ j, (g • c j - c j) • bEs j =
          (∑ j, (g • c j) • bEs j) - ∑ j, c j • bEs j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            exact (sub_smul (g • c j) (c j) (bEs j))
      _ = 0 := by rw [← hact g, hx g, bEs.sum_repr, sub_self]
  choose a ha using fun i =>
    (Set.mem_range.mp ((InfiniteGalois.mem_range_algebraMap_iff_fixed (c i)).mpr (hcoeff i)))
  refine ⟨∑ i, a i • b i, ?_⟩
  rw [TensorProduct.tmul_sum]
  calc
    ∑ i, (1 : Es) ⊗ₜ[E] (a i • b i) = ∑ i, c i • bEs i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [TensorProduct.tmul_smul]
      rw [show (1 : Es) ⊗ₜ[E] b i = bEs i by simp [bEs]]
      rw [← ha i]
      exact (IsScalarTower.algebraMap_smul Es (a i) (bEs i)).symm
    _ = x := by simpa [c] using bEs.sum_repr x

lemma invariantComparison_frobenius
    (T : SemilinearEnd E (frobE p E) M)
    (φTot : (Es ⊗[E] M) →ₗ[ZMod p] (Es ⊗[E] M))
    (hφTot : ∀ (a : Es) (m : M),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] T.toFun m)
    (ν : V₁ ≃ₗ[ZMod p] phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M) φTot)
    (φTotV : (Es ⊗[ZMod p] V₁) →ₗ[ZMod p] (Es ⊗[ZMod p] V₁))
    (hφTotV : ∀ (a : Es) (v : V₁),
      φTotV (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v)
    (x : Es ⊗[ZMod p] V₁) :
    invariantComparison p E Es M V₁ φTot ν (φTotV x) =
      φTot (invariantComparison p E Es M V₁ φTot ν x) := by
  let S := NT0137InvariantRankAndFirstIso.totalSemilinear p E Es M T φTot hφTot
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      rw [hφTotV, invariantComparison_tmul, invariantComparison_tmul]
      change frobenius Es p a • (ν v : Es ⊗[E] M) = S (a • (ν v : Es ⊗[E] M))
      rw [S.map_smulₛₗ]
      congr 1
      have hv := (ν v).property
      change φTot (ν v : Es ⊗[E] M) - (ν v : Es ⊗[E] M) = 0 at hv
      exact (sub_eq_zero.mp hv).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end NT0137FirstFrobeniusIsoComplete






/-- The symmetric quasi-inverse block of Theorem 3.1.8. -/
theorem symmetric_quasi_inverse
    (hφfix : ∀ x : Es, frobEs p Es x = x → ∃ c : ZMod p, algebraMap (ZMod p) Es c = x)
    (V₀ : Type*) [AddCommGroup V₀] [Module (ZMod p) V₀] [Module.Finite (ZMod p) V₀]
    [DistribMulAction G_E V₀] [TopologicalSpace V₀] [DiscreteTopology V₀]
    [ContinuousSMul G_E V₀]
    [instGV0Tensor : DistribMulAction G_E (Es ⊗[ZMod p] V₀)]
    (hGdiagV0 : ∀ (g : G_E) (a : Es) (v : V₀),
      instGV0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[ZMod p] v) =
        (g • a) ⊗ₜ[ZMod p] (g • v))
    (φTotV0 : (Es ⊗[ZMod p] V₀) →ₗ[ZMod p] (Es ⊗[ZMod p] V₀))
    (hφTotV0 : ∀ (a : Es) (v : V₀),
      φTotV0 (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v)
    (DV0 : Type*) [AddCommGroup DV0] [Module E DV0]
    (ιDV0 : DV0 →ₗ[E] (Es ⊗[ZMod p] V₀)) (hιinj : Function.Injective ιDV0)
    (hιfixed : ∀ d, ιDV0 d ∈
      @MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀) _ instGV0Tensor.toMulAction)
    (hιonto : ∀ t ∈
      @MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀) _ instGV0Tensor.toMulAction,
      ∃ d, ιDV0 d = t)
    (φDV0 : SemilinearEnd E (frobE p E) DV0)
    (hιφ : ∀ d : DV0, ιDV0 (φDV0.toFun d) = φTotV0 (ιDV0 d))
    (_hφetale : IsEtaleSemilinear E (frobE p E) DV0 φDV0)
    [instGD0Tensor : DistribMulAction G_E (Es ⊗[E] DV0)]
    (hGdiagD0 : ∀ (g : G_E) (a : Es) (d : DV0),
      instGD0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[E] d) = (g • a) ⊗ₜ[E] d)
    (φTotD0 : (Es ⊗[E] DV0) →ₗ[ZMod p] (Es ⊗[E] DV0))
    (hφTotD0 : ∀ (a : Es) (d : DV0),
      φTotD0 (a ⊗ₜ[E] d) = frobEs p Es a ⊗ₜ[E] φDV0.toFun d)
    [instGInv : DistribMulAction G_E
      (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0)]
    (hGinv : ∀ (g : G_E)
      (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
      ((instGInv.toDistribSMul.toSMul.smul g x :
          phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) : Es ⊗[E] DV0)
        = instGD0Tensor.toDistribSMul.toSMul.smul g
          (x : Es ⊗[E] DV0)) :
    ∃ ε : (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) ≃ₗ[ZMod p] V₀,
      ∀ (g : G_E) (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
        ε (g • x) = g • ε x := by
  classical
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  haveI : IsScalarTower (ZMod p) E Es := IsScalarTower.of_algebraMap_eq fun x => by
    have h := RingHom.ext_zmod (algebraMap (ZMod p) Es)
      ((algebraMap E Es).comp (algebraMap (ZMod p) E))
    exact RingHom.congr_fun h x
  let q : (Es ⊗[E] DV0) ≃ₗ[Es] (Es ⊗[ZMod p] V₀) :=
    NT0137DescentIso.comparisonEquiv p E Es V₀ hGdiagV0 DV0 ιDV0 hιinj hιfixed hιonto
  have q_tmul (a : Es) (d : DV0) : q (a ⊗ₜ[E] d) = a • ιDV0 d := by
    rfl
  have φV_smul (a : Es) (y : Es ⊗[ZMod p] V₀) :
      φTotV0 (a • y) = frobEs p Es a • φTotV0 y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        rw [TensorProduct.smul_tmul', hφTotV0, hφTotV0]
        simp only [smul_eq_mul, map_mul, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have q_φ (x : Es ⊗[E] DV0) : q (φTotD0 x) = φTotV0 (q x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
        rw [hφTotD0, q_tmul, q_tmul, φV_smul, hιφ]
    | add x y hx hy => simp only [map_add, hx, hy]
  let W := phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0
  let U := phiInvariantsSubmodule (ZMod p) (Es ⊗[ZMod p] V₀) φTotV0
  let qW : W →ₗ[ZMod p] U :=
    { toFun := fun x => ⟨q (x : Es ⊗[E] DV0), by
        change φTotV0 (q (x : Es ⊗[E] DV0)) - q (x : Es ⊗[E] DV0) = 0
        apply sub_eq_zero.mpr
        rw [← q_φ]
        have hx : φTotD0 (x : Es ⊗[E] DV0) = x := by
          exact sub_eq_zero.mp x.property
        rw [hx]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add q (x : Es ⊗[E] DV0) y
      map_smul' := fun c x => by
        apply Subtype.ext
        exact q.toLinearMap.map_smul_of_tower c (x : Es ⊗[E] DV0) }
  have qW_bij : Function.Bijective qW := by
    dsimp only [qW]
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply q.injective
      change q (x : Es ⊗[E] DV0) = q (y : Es ⊗[E] DV0)
      simpa only using congrArg Subtype.val hxy
    · intro y
      let x0 : Es ⊗[E] DV0 := q.symm (y : Es ⊗[ZMod p] V₀)
      have hx0 : φTotD0 x0 = x0 := by
        apply q.injective
        rw [q_φ]
        rw [q.apply_symm_apply]
        exact sub_eq_zero.mp y.property
      refine ⟨⟨x0, sub_eq_zero.mpr hx0⟩, ?_⟩
      apply Subtype.ext
      exact q.apply_symm_apply (y : Es ⊗[ZMod p] V₀)
  let qEquiv : W ≃ₗ[ZMod p] U := LinearEquiv.ofBijective qW qW_bij
  let j : V₀ →ₗ[ZMod p] U :=
    { toFun := fun v => ⟨(1 : Es) ⊗ₜ[ZMod p] v, by
        change φTotV0 ((1 : Es) ⊗ₜ[ZMod p] v) - ((1 : Es) ⊗ₜ[ZMod p] v) = 0
        apply sub_eq_zero.mpr
        rw [hφTotV0, map_one]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact TensorProduct.tmul_add 1 x y
      map_smul' := fun c x => by
        apply Subtype.ext
        exact TensorProduct.tmul_smul c (1 : Es) x }
  let b := Module.Free.chooseBasis (ZMod p) V₀
  have j_inj : Function.Injective j := by
    intro v w hvw
    have hcoord := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z)
      (congrArg Subtype.val hvw)
    apply b.repr.injective
    ext i
    have hi := DFunLike.congr_fun hcoord i
    dsimp only [j] at hi
    simpa [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using hi
  have j_surj : Function.Surjective j := by
    intro y
    let cy := TensorProduct.equivFinsuppOfBasisRight b (y : Es ⊗[ZMod p] V₀)
    have hfrob_alg (c : ZMod p) :
        frobEs p Es (algebraMap (ZMod p) Es c) = algebraMap (ZMod p) Es c := by
      have heq := RingHom.ext_zmod ((frobEs p Es).comp (algebraMap (ZMod p) Es))
        (algebraMap (ZMod p) Es)
      exact RingHom.congr_fun heq c
    have hcy (i : Module.Free.ChooseBasisIndex (ZMod p) V₀) :
        frobEs p Es (cy i) = cy i := by
      have hy : φTotV0 (y : Es ⊗[ZMod p] V₀) = y := sub_eq_zero.mp y.property
      have hφcoord (z : Es ⊗[ZMod p] V₀) :
          TensorProduct.equivFinsuppOfBasisRight b (φTotV0 z) i =
            frobEs p Es (TensorProduct.equivFinsuppOfBasisRight b z i) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a v =>
            rw [hφTotV0]
            simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
            simp only [Algebra.smul_def]
            rw [map_mul, hfrob_alg]
        | add x z hx hz =>
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hz, map_add]
      rw [← hφcoord (y : Es ⊗[ZMod p] V₀), hy]
    choose c hc using fun i => hφfix (cy i) (hcy i)
    let cfs : Module.Free.ChooseBasisIndex (ZMod p) V₀ →₀ ZMod p :=
      Finsupp.onFinset cy.support c (fun i hci => by
        rw [Finsupp.mem_support_iff]
        intro hcy
        apply hci
        apply (algebraMap (ZMod p) Es).injective
        rw [hc i, hcy, map_zero])
    let v : V₀ := b.repr.symm cfs
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext i
    change TensorProduct.equivFinsuppOfBasisRight b ((1 : Es) ⊗ₜ[ZMod p] v) i = cy i
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    simp only [Algebra.smul_def, mul_one]
    change algebraMap (ZMod p) Es (b.repr v i) = cy i
    rw [show b.repr v = cfs from b.repr.apply_symm_apply cfs]
    rw [Finsupp.onFinset_apply, hc]

  let jEquiv : V₀ ≃ₗ[ZMod p] U := LinearEquiv.ofBijective j ⟨j_inj, j_surj⟩
  let ε : W ≃ₗ[ZMod p] V₀ := qEquiv.trans jEquiv.symm
  refine ⟨ε, ?_⟩
  intro g x
  apply j_inj
  change j (ε (g • x)) = j (g • ε x)
  rw [show j (ε (g • x)) = qW (g • x) from jEquiv.apply_symm_apply (qEquiv (g • x))]
  let actV (g : G_E) : (Es ⊗[ZMod p] V₀) →+ (Es ⊗[ZMod p] V₀) :=
    (@DistribMulAction.toAddEquiv G_E (Es ⊗[ZMod p] V₀) _ _ instGV0Tensor g).toAddMonoidHom
  have haction (g : G_E) (y : Es ⊗[ZMod p] V₀) :
      actV g y = NT0137InfiniteDescent.diag p E Es V₀ g y := by
    induction y using TensorProduct.induction_on with
    | zero =>
        exact (map_zero (actV g)).trans
          (map_zero (NT0137InfiniteDescent.diag p E Es V₀ g)).symm
    | tmul a v =>
        exact (show actV g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v) from
          hGdiagV0 g a v).trans
          (NT0137InfiniteDescent.diag_tmul p E Es V₀ g a v).symm
    | add y z hy hz =>
        calc
          actV g (y + z) = actV g y + actV g z := map_add _ y z
          _ = NT0137InfiniteDescent.diag p E Es V₀ g y +
              NT0137InfiniteDescent.diag p E Es V₀ g z := congrArg₂ (· + ·) hy hz
          _ = NT0137InfiniteDescent.diag p E Es V₀ g (y + z) := (map_add _ y z).symm
  have hsemi (a : Es) (y : Es ⊗[ZMod p] V₀) :
      actV g (a • y) = (g • a) • actV g y := by
    rw [haction g (a • y), NT0137InfiniteDescent.diag_smul,
      ← haction g y]
  let actD : (Es ⊗[E] DV0) →+ (Es ⊗[E] DV0) :=
    (@DistribMulAction.toAddEquiv G_E (Es ⊗[E] DV0) _ _ instGD0Tensor g).toAddMonoidHom
  have actD_tmul (a : Es) (d : DV0) : actD (a ⊗ₜ[E] d) = (g • a) ⊗ₜ[E] d := by
    exact (@DistribMulAction.toAddEquiv_apply G_E (Es ⊗[E] DV0) _ _ instGD0Tensor
      g (a ⊗ₜ[E] d)).trans (hGdiagD0 g a d)
  have q_action (z : Es ⊗[E] DV0) :
      q (actD z) = actV g (q z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a d =>
        rw [actD_tmul, q_tmul, q_tmul]
        calc
          (g • a) • ιDV0 d = (g • a) •
              actV g (ιDV0 d) := by
                congr 1
                exact (hιfixed d g).symm
          _ = actV g (a • ιDV0 d) :=
            (hsemi a (ιDV0 d)).symm
    | add y z hy hz =>
        rw [map_add, map_add, map_add, hy, hz]
        exact (map_add (actV g) (q y) (q z)).symm
  apply Subtype.ext
  dsimp only [qW]
  change q (((@SMul.smul G_E _ instGInv.toDistribSMul.toSMul) g x : W) :
      Es ⊗[E] DV0) = (j (g • ε x) : U)
  have hxaction : (((@SMul.smul G_E _ instGInv.toDistribSMul.toSMul) g x : W) :
      Es ⊗[E] DV0) = actD (x : Es ⊗[E] DV0) := by
    exact hGinv g x
  calc
    q (((@SMul.smul G_E _ instGInv.toDistribSMul.toSMul) g x : W) :
        Es ⊗[E] DV0) = q (actD (x : Es ⊗[E] DV0)) := congrArg q hxaction
    _ = actV g (q x) := by
      exact q_action (x : Es ⊗[E] DV0)
    _ = (j (g • ε x) : U) := by
      change actV g (qW x : U) =
        (j (g • ε x) : U)
      rw [show qW x = j (ε x) from (jEquiv.apply_symm_apply (qEquiv x)).symm]
      change actV g ((1 : Es) ⊗ₜ[ZMod p] ε x) = (1 : Es) ⊗ₜ[ZMod p] (g • ε x)
      rw [show actV g ((1 : Es) ⊗ₜ[ZMod p] ε x) =
        (g • (1 : Es)) ⊗ₜ[ZMod p] (g • ε x) from hGdiagV0 g 1 (ε x)]
      simp


universe uM

/-- [thm:3.1.8] Via `V_E ∘ D_E ≃ id` and `D_E ∘ V_E ↪ id`, the covariant functors
`D_E` and `V_E` are exact rank-preserving quasi-inverse equivalences between
`Rep_{F_p}(G_E)` and `ΦM_E^ét`, each naturally compatible with tensor products and
duality.

Source-correct parameterization: `E_s` is a separable closure of `E`, and `G_E`
is definitionally its full group of `E`-algebra automorphisms with the Krull topology.
The representations quantified below have discrete continuous action, expressed exactly
as in the source by requiring every vector stabilizer to be open.  The Frobenius fixed
field axiom `E_s^{φ=1} = F_p` is retained as `hφfix`. The diagonal `G_E`-actions on
`E_s ⊗_E M₀` and `E_s ⊗_{F_p} V₁`, the total Frobenius `φTot = φ_{E_s} ⊗ φ_{M₀}`,
and the presentation `ν` of `V₁ = V_E(M₀)` as the `φ`-invariants (with its
`G`-equivariance) are all pinned on elementary tensors. We state:

* the numerical core upgrading Lemma 3.1.7's inequality to the equality
  `dim_{F_p} V_E(M₀) = dim_E M₀`;
* the quasi-inverse natural isomorphism `D_E(V_E(M₀)) ≃ M₀` in `ΦM_E^ét`, with
  `D_E(V_E(M₀))` presented as the `G`-invariants of `E_s ⊗_{F_p} V₁` (injective
  `ιDV` onto the fixed points, étale φ-structure `φDV` pinned through the total
  Frobenius `φTotV = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₁` by `ιDV ∘ φDV = φTotV ∘ ιDV`,
  and a Frobenius-compatible `E`-linear isomorphism `θ` onto `M₀`);
* the SYMMETRIC quasi-inverse natural isomorphism `V_E(D_E(V₀)) ≃ V₀` in
  `Rep_{F_p}(G_E)`, for an arbitrary `V₀ ∈ Rep_{F_p}(G_E)`: `D_E(V₀)` is presented
  as the `G`-invariants of `E_s ⊗_{F_p} V₀` (injective `ιDV0` onto the fixed points,
  étale φ-structure `φDV0` pinned through `φTotV0 = φ_{E_s} ⊗ 1`), and then
  `V_E(D_E(V₀)) = (E_s ⊗_E D_E(V₀))^{φ=1}` (`φ = φ_{E_s} ⊗ φDV0` pinned by `φTotD0`,
  with its restricted `G`-action) is asserted `G`-equivariantly `F_p`-linearly
  isomorphic to `V₀`. Together with the previous block, this is the genuine pair of
  natural isos `D_E ∘ V_E ≅ id` and `V_E ∘ D_E ≅ id` of the quasi-inverse equivalence;
* tensor-compatibility and duality-compatibility as `F_p`-rank identities, the
  numerical shadows of `V_E(M₀) ⊗ V_E(M₀') ≃ V_E(M₀ ⊗ M₀')` and
  `V_E(M₀^∨) ≃ V_E(M₀)^∨` (deviation: the isomorphisms themselves are not carried). -/
theorem thm_3_1_8
    (hφfix : ∀ x : Es, frobEs p Es x = x → ∃ c : ZMod p, algebraMap (ZMod p) Es c = x)
    (M₀ : Type uM) [AddCommGroup M₀] [Module E M₀] [Module.Finite E M₀]
    (φM : SemilinearEnd E (frobE p E) M₀) (hM : IsEtaleSemilinear E (frobE p E) M₀ φM)
    -- the diagonal `G`-action on `E_s ⊗_E M₀` (trivial on `M₀`), pinned.
    [instGMTensor : DistribMulAction G_E (Es ⊗[E] M₀)]
    (hGdiag : ∀ (g : G_E) (a : Es) (m : M₀),
      instGMTensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[E] m) = (g • a) ⊗ₜ[E] m)
    -- the genuine total Frobenius `φTot = φ_{E_s} ⊗ φ_{M₀}`, pinned.
    (φTot : (Es ⊗[E] M₀) →ₗ[ZMod p] (Es ⊗[E] M₀))
    (hφTot : ∀ (a : Es) (m : M₀),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] φM.toFun m)
    -- `V₁ := V_E(M₀)` with its `G_E`-action, presented by a pinned `G`-equivariant
    -- equivalence onto the `φ`-invariants of `E_s ⊗_E M₀`.
    (V₁ : Type*) [AddCommGroup V₁] [Module (ZMod p) V₁] [DistribMulAction G_E V₁]
    (ν : V₁ ≃ₗ[ZMod p] (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot))
    (hν : ∀ (g : G_E) (v : V₁),
      (↑(ν (g • v)) : Es ⊗[E] M₀) = instGMTensor.toDistribSMul.toSMul.smul g (↑(ν v) : Es ⊗[E] M₀))
    -- the diagonal `G`-action on `E_s ⊗_{F_p} V₁`, pinned.
    [instGV1Tensor : DistribMulAction G_E (Es ⊗[ZMod p] V₁)]
    (hGdiagV : ∀ (g : G_E) (a : Es) (v : V₁),
      instGV1Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
    -- the total Frobenius `φTotV = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₁`, pinned.
    (φTotV : (Es ⊗[ZMod p] V₁) →ₗ[ZMod p] (Es ⊗[ZMod p] V₁))
    (hφTotV : ∀ (a : Es) (v : V₁),
      φTotV (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v) :
    Module.finrank (ZMod p) (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot) =
      Module.finrank E M₀ ∧
    -- quasi-inverse natural iso `D_E(V_E(M₀)) ≃ M₀` in `ΦM_E^ét`.
    (∃ (DV : Type uM) (_ : AddCommGroup DV) (_ : Module E DV),
      ∃ (ιDV : DV →ₗ[E] (Es ⊗[ZMod p] V₁)), Function.Injective ιDV ∧
        (∀ d, ιDV d ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₁)) ∧
        (∀ t ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₁), ∃ d, ιDV d = t) ∧
        (∃ φDV : SemilinearEnd E (frobE p E) DV,
          (∀ d : DV, ιDV (φDV.toFun d) = φTotV (ιDV d)) ∧
          IsEtaleSemilinear E (frobE p E) DV φDV ∧
          ∃ θ : DV ≃ₗ[E] M₀, ∀ x, θ (φDV.toFun x) = φM.toFun (θ x))) ∧
    -- SYMMETRIC quasi-inverse natural iso `V_E(D_E(V₀)) ≃ V₀` in `Rep_{F_p}(G_E)`: for an
    -- arbitrary `V₀ ∈ Rep_{F_p}(G_E)` (a finite `F_p`-module with a `G`-action), present
    -- `D_E(V₀) = (E_s ⊗_{F_p} V₀)^{G}` (injective `ιDV0` onto the `G`-fixed points, with
    -- its étale φ-structure `φDV0` pinned through the total Frobenius `φTotV0 = φ_{E_s} ⊗ 1`
    -- on `E_s ⊗_{F_p} V₀`), then `V_E(D_E(V₀)) = (E_s ⊗_E D_E(V₀))^{φ=1}` (the φ-invariants
    -- of `E_s ⊗_E DV0`, with `φ = φ_{E_s} ⊗ φDV0` pinned by `φTotD0`, and the `G`-action
    -- restricting the diagonal action on `E_s ⊗_E DV0`) is `G`-equivariantly `F_p`-linearly
    -- isomorphic to `V₀`. This is the second of the two natural isos of the quasi-inverse
    -- equivalence (`V_E ∘ D_E ≃ id`).
    (∀ (V₀ : Type*) [AddCommGroup V₀] [Module (ZMod p) V₀] [Module.Finite (ZMod p) V₀]
        [DistribMulAction G_E V₀] [TopologicalSpace V₀] [DiscreteTopology V₀]
        -- Continuity of the representation for the discrete topology.  By
        -- `continuousSMul_iff_stabilizer_isOpen`, this is precisely the source's
        -- condition that every vector has open stabilizer.
        [ContinuousSMul G_E V₀]
        -- the diagonal `G`-action on `E_s ⊗_{F_p} V₀`, pinned on elementary tensors.
        [instGV0Tensor : DistribMulAction G_E (Es ⊗[ZMod p] V₀)]
        (hGdiagV0 : ∀ (g : G_E) (a : Es) (v : V₀),
          instGV0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
        -- the total Frobenius `φTotV0 = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₀`, pinned.
        (φTotV0 : (Es ⊗[ZMod p] V₀) →ₗ[ZMod p] (Es ⊗[ZMod p] V₀))
        (_ : ∀ (a : Es) (v : V₀), φTotV0 (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v)
        -- `DV0 = D_E(V₀) = (E_s ⊗_{F_p} V₀)^{G}`, injective `ιDV0` onto the `G`-fixed
        -- points, with its étale φ-structure `φDV0` pinned through `φTotV0`.
        (DV0 : Type*) [AddCommGroup DV0] [Module E DV0]
        (ιDV0 : DV0 →ₗ[E] (Es ⊗[ZMod p] V₀)) (_ : Function.Injective ιDV0)
        (_ : ∀ d, ιDV0 d ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀))
        (_ : ∀ t ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀), ∃ d, ιDV0 d = t)
        (φDV0 : SemilinearEnd E (frobE p E) DV0)
        (_ : ∀ d : DV0, ιDV0 (φDV0.toFun d) = φTotV0 (ιDV0 d))
        (_ : IsEtaleSemilinear E (frobE p E) DV0 φDV0)
        -- the diagonal `G`-action on `E_s ⊗_E D_E(V₀)` (trivial on `DV0`), pinned.
        [instGD0Tensor : DistribMulAction G_E (Es ⊗[E] DV0)]
        (hGdiagD0 : ∀ (g : G_E) (a : Es) (d : DV0),
          instGD0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[E] d) = (g • a) ⊗ₜ[E] d)
        -- the total Frobenius `φTotD0 = φ_{E_s} ⊗ φDV0` on `E_s ⊗_E D_E(V₀)`, pinned;
        -- `V_E(D_E(V₀))` is its `φ=1` invariants, carrying the restricted `G`-action.
        (φTotD0 : (Es ⊗[E] DV0) →ₗ[ZMod p] (Es ⊗[E] DV0))
        (_ : ∀ (a : Es) (d : DV0), φTotD0 (a ⊗ₜ[E] d) = frobEs p Es a ⊗ₜ[E] φDV0.toFun d)
        [instGInv : DistribMulAction G_E (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0)]
        (hGinv : ∀ (g : G_E) (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
          ((instGInv.toDistribSMul.toSMul.smul g x :
              phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) : Es ⊗[E] DV0)
            = instGD0Tensor.toDistribSMul.toSMul.smul g (x : Es ⊗[E] DV0)),
        -- the `G`-equivariant `F_p`-linear isomorphism `V_E(D_E(V₀)) ≃ V₀`.
        ∃ ε : (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) ≃ₗ[ZMod p] V₀,
          ∀ (g : G_E) (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
            ε (g • x) = g • ε x) ∧
    -- tensor-compatibility (binary case): for a second étale `M₀'`, with total
    -- Frobenius `φTot'`, the `F_p`-rank of `V_E(M₀ ⊗_E M₀')` equals that of
    -- `V_E(M₀) ⊗_{F_p} V_E(M₀')`, i.e. `rk V_E(M₀ ⊗ M₀') = rk V_E(M₀) · rk V_E(M₀')`.
    (∀ (M₀' : Type*) [AddCommGroup M₀'] [Module E M₀'] [Module.Finite E M₀']
        (φM' : SemilinearEnd E (frobE p E) M₀')
        (_ : IsEtaleSemilinear E (frobE p E) M₀' φM')
        (φTot' : (Es ⊗[E] M₀') →ₗ[ZMod p] (Es ⊗[E] M₀'))
        (_ : ∀ (a : Es) (m : M₀'),
          φTot' (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] φM'.toFun m)
        (φTotT : (Es ⊗[E] (M₀ ⊗[E] M₀')) →ₗ[ZMod p] (Es ⊗[E] (M₀ ⊗[E] M₀')))
        -- `φTotT = φ_{E_s} ⊗ (φ_{M₀} ⊗ φ_{M₀'})` is the genuine total Frobenius on
        -- `E_s ⊗ (M₀ ⊗ M₀')`, pinned on elementary tensors.
        (_ : ∀ (a : Es) (m : M₀) (m' : M₀'),
          φTotT (a ⊗ₜ[E] (m ⊗ₜ[E] m')) =
            frobEs p Es a ⊗ₜ[E] (φM.toFun m ⊗ₜ[E] φM'.toFun m')),
        Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] (M₀ ⊗[E] M₀')) φTotT) =
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot) *
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀') φTot')) ∧
    -- duality-compatibility: `dim_{F_p} V_E(M₀^∨) = dim_{F_p} V_E(M₀)`, with
    -- `φTotD = φ_{E_s} ⊗ φ_{M₀^∨}` pinned against an étale dual Frobenius `φDdual` on `M₀^∨`.
    (∀ (φDdual : SemilinearEnd E (frobE p E) (Module.Dual E M₀))
        (_ : IsEtaleSemilinear E (frobE p E) (Module.Dual E M₀) φDdual)
        (φTotD : (Es ⊗[E] Module.Dual E M₀) →ₗ[ZMod p] (Es ⊗[E] Module.Dual E M₀))
        (_ : ∀ (a : Es) (d : Module.Dual E M₀),
          φTotD (a ⊗ₜ[E] d) = frobEs p Es a ⊗ₜ[E] φDdual.toFun d),
        Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] Module.Dual E M₀) φTotD) =
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot)) := by
  classical
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  have hnum := NT0137InvariantRankAndFirstIso.numerical
    p E Es M₀ φM hM φTot hφTot hφfix
  refine ⟨hnum, ?_, ?_, ?_, ?_⟩
  · have hGdiag' : ∀ (g : G_E) (a : Es) (m : M₀),
        (DistribMulAction.toAddEquiv (Es ⊗[E] M₀) g) (a ⊗ₜ[E] m) =
          (g • a) ⊗ₜ[E] m := by
        intro g a m
        rw [DistribMulAction.toAddEquiv_apply]
        exact hGdiag g a m
    have hGdiagV' : ∀ (g : G_E) (a : Es) (v : V₁),
        (DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V₁) g) (a ⊗ₜ[ZMod p] v) =
          (g • a) ⊗ₜ[ZMod p] (g • v) := by
        intro g a v
        rw [DistribMulAction.toAddEquiv_apply]
        exact hGdiagV g a v

    let C := NT0137FirstFrobeniusIsoComplete.invariantComparisonEquiv p E Es M₀ V₁ φM hM φTot hφTot hφfix ν
    let u : M₀ →ₗ[E] Es ⊗[E] M₀ := {
      toFun := fun m => (1 : Es) ⊗ₜ[E] m
      map_add' := fun x y => by rw [TensorProduct.tmul_add]
      map_smul' := fun a m => by
        rw [TensorProduct.tmul_smul]
        rfl }
    let iota : M₀ →ₗ[E] Es ⊗[ZMod p] V₁ :=
      (C.symm.toLinearMap.restrictScalars E).comp u
    have hCiota (m : M₀) : C (iota m) = u m := by
      simp [C, iota]
    have hCg (g : G_E) (x : Es ⊗[ZMod p] V₁) :
        C ((DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V₁) g) x) =
          (DistribMulAction.toAddEquiv (Es ⊗[E] M₀) g) (C x) := by
      simpa only [C] using
        NT0137FirstFrobeniusIsoComplete.invariantComparison_galois p E Es M₀ V₁ hGdiag' φTot ν hν hGdiagV' g x
    have hCφ (x : Es ⊗[ZMod p] V₁) : C (φTotV x) = φTot (C x) := by
      simpa only [C] using
        NT0137FirstFrobeniusIsoComplete.invariantComparison_frobenius p E Es M₀ V₁ φM φTot hφTot ν φTotV hφTotV x
    refine ⟨M₀, inferInstance, inferInstance, iota, ?_, ?_, ?_,
      ⟨φM, ?_, hM, ⟨LinearEquiv.refl E M₀, ?_⟩⟩⟩
    · have hu : Function.Injective u := by
        let b := Module.Free.chooseBasis E M₀
        let bEs := b.baseChange Es
        intro x y h
        apply b.repr.injective
        ext j
        apply (algebraMap E Es).injective
        have h' := congrArg bEs.repr h
        have hj := DFunLike.congr_fun h' j
        simpa [u, bEs] using hj
      intro x y hxy
      apply hu
      have h := congrArg C hxy
      simpa only [hCiota] using h
    · intro m g
      apply C.injective
      calc
        C ((DistribMulAction.toAddEquiv (Es ⊗[ZMod p] V₁) g) (iota m)) =
            (DistribMulAction.toAddEquiv (Es ⊗[E] M₀) g) (C (iota m)) := hCg g _
        _ = (DistribMulAction.toAddEquiv (Es ⊗[E] M₀) g) (u m) := by rw [hCiota]
        _ = (g • (1 : Es)) ⊗ₜ[E] m := hGdiag' g 1 m
        _ = C (iota m) := by rw [hCiota]; simp [u]
    · intro t ht
      have hCt : ∀ g : G_E,
          (DistribMulAction.toAddEquiv (Es ⊗[E] M₀) g) (C t) = C t := by
        intro g
        rw [← hCg]
        exact congrArg C (ht g)
      obtain ⟨m, hm⟩ := NT0137FirstFrobeniusIsoComplete.galois_fixed_tensor_exists
        E Es M₀ hGdiag' (C t) hCt
      refine ⟨m, ?_⟩
      apply C.injective
      simpa only [hCiota] using hm
    · intro m
      apply C.injective
      rw [hCiota, hCφ, hCiota]
      simpa using (hφTot 1 m).symm
    · intro x
      rfl
  · intro V₀ _ _ _ _ _ _ _ _ hGdiagV0 φTotV0 hφTotV0
      DV0 _ _ ιDV0 hιinj hιfixed hιonto φDV0 hιφ hφetale
      _ hGdiagD0 φTotD0 hφTotD0 _ hGinv
    exact symmetric_quasi_inverse p E Es hφfix V₀
      (instGV0Tensor := inferInstance) (hGdiagV0 := hGdiagV0)
      (φTotV0 := φTotV0) (hφTotV0 := hφTotV0)
      (DV0 := DV0) (ιDV0 := ιDV0) (hιinj := hιinj) (hιfixed := hιfixed)
      (hιonto := hιonto) (φDV0 := φDV0) (hιφ := hιφ) (_hφetale := hφetale)
      (instGD0Tensor := inferInstance) (hGdiagD0 := hGdiagD0)
      (φTotD0 := φTotD0) (hφTotD0 := hφTotD0)
      (instGInv := inferInstance) (hGinv := hGinv)
  · intro M₀' _ _ _ φM' hM' φTot' hφTot' φTotT hφTotT
    let φTensor : SemilinearEnd E (frobE p E) (M₀ ⊗[E] M₀') := by
      let f : M₀ →ₛₗ[frobE p E] M₀' →ₛₗ[frobE p E] (M₀ ⊗[E] M₀') :=
        { toFun := fun m =>
            { toFun := fun m' => φM.toFun m ⊗ₜ[E] φM'.toFun m'
              map_add' := fun x y => by rw [φM'.map_add', TensorProduct.tmul_add]
              map_smul' := fun c x => by
                rw [φM'.map_smul', TensorProduct.tmul_smul] }
          map_add' := fun x y => by
            ext z
            change (φM.toFun (x + y)) ⊗ₜ[E] φM'.toFun z = _
            rw [φM.map_add', TensorProduct.add_tmul]
            rfl
          map_smul' := fun c x => by
            ext z
            change (φM.toFun (c • x)) ⊗ₜ[E] φM'.toFun z = _
            rw [φM.map_smul']
            change ((frobE p E) c • φM.toFun x) ⊗ₜ[E] φM'.toFun z =
              (frobE p E) c • (φM.toFun x ⊗ₜ[E] φM'.toFun z)
            exact TensorProduct.smul_tmul' _ _ _ }
      let F := TensorProduct.lift f
      exact { toFun := F
              map_add' := F.map_add
              map_smul' := F.map_smulₛₗ }
    have φTensor_tmul (m : M₀) (m' : M₀') :
        φTensor.toFun (m ⊗ₜ[E] m') = φM.toFun m ⊗ₜ[E] φM'.toFun m' := by rfl
    have hTensorEtale : IsEtaleSemilinear E (frobE p E) (M₀ ⊗[E] M₀') φTensor := by
      let P := Submodule.span E (Set.range φTensor.toFun)
      have hpure (x : M₀) (y : M₀') : x ⊗ₜ[E] y ∈ P := by
        have hx : x ∈ Submodule.span E (Set.range φM.toFun) := by rw [hM.span_range]; trivial
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨x₀, rfl⟩ := hx
          have hy : y ∈ Submodule.span E (Set.range φM'.toFun) := by
            rw [hM'.span_range]; trivial
          induction hy using Submodule.span_induction with
          | mem y hy =>
              obtain ⟨y₀, rfl⟩ := hy
              exact Submodule.subset_span ⟨x₀ ⊗ₜ[E] y₀, φTensor_tmul x₀ y₀⟩
          | zero => simpa using P.zero_mem
          | add y z _ _ iy iz => simpa [TensorProduct.tmul_add] using P.add_mem iy iz
          | smul c y _ iy => simpa [TensorProduct.tmul_smul] using P.smul_mem c iy
        | zero => simpa using P.zero_mem
        | add x z _ _ ix iz => simpa [TensorProduct.add_tmul] using P.add_mem ix iz
        | smul c x _ ix => simpa [TensorProduct.smul_tmul'] using P.smul_mem c ix
      constructor
      apply top_unique
      intro z _
      have hAll (z : M₀ ⊗[E] M₀') : z ∈ P := by
        induction z using TensorProduct.induction_on with
        | zero => exact P.zero_mem
        | tmul x y => exact hpure x y
        | add x y ix iy => exact P.add_mem ix iy
      exact hAll z
    have φTensor_zero : φTensor.toFun 0 = 0 := by
      have h := φTensor.map_add' 0 0
      simpa only [zero_add] using h
    have hTensorPin (a : Es) (z : M₀ ⊗[E] M₀') :
        φTotT (a ⊗ₜ[E] z) = frobEs p Es a ⊗ₜ[E] φTensor.toFun z := by
      induction z using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, φTensor_zero, TensorProduct.tmul_zero]
      | tmul m m' => exact hφTotT a m m'
      | add x y hx hy =>
          rw [TensorProduct.tmul_add, map_add, hx, hy, φTensor.map_add', TensorProduct.tmul_add]
    rw [NT0137InvariantRankAndFirstIso.numerical p E Es (M₀ ⊗[E] M₀')
      φTensor hTensorEtale φTotT hTensorPin hφfix]
    rw [NT0137InvariantRankAndFirstIso.numerical p E Es M₀ φM hM φTot hφTot hφfix]
    rw [NT0137InvariantRankAndFirstIso.numerical p E Es M₀' φM' hM' φTot' hφTot' hφfix]
    exact Module.finrank_tensorProduct (R := E) (S := E) (M := M₀) (M' := M₀')
  · intro φDdual hD φTotD hφTotD
    rw [NT0137InvariantRankAndFirstIso.numerical p E Es (Module.Dual E M₀)
      φDdual hD φTotD hφTotD hφfix]
    rw [NT0137InvariantRankAndFirstIso.numerical p E Es M₀ φM hM φTot hφTot hφfix]
    exact Subspace.dual_finrank_eq

end BrinonConrad_3_1_8
end pTorsion
end PAdicHodge.Section03
end BrinonConrad_Thm_3_1_8
