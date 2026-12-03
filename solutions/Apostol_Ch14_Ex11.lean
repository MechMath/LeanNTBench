import Mathlib

open scoped BigOperators

namespace Apostol_Ch14_Ex11

private theorem prod_Icc_eq_range (k : ℕ) (f : ℕ → ℂ) :
    (∏ h ∈ Finset.Icc 1 k, f h) = ∏ i ∈ Finset.range k, f (i + 1) := by
  classical
  have hIcc : Finset.Icc 1 k = (Finset.range k).image (fun i => i + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hj, hjk⟩
      refine ⟨j - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hIcc, Finset.prod_image]
  intro i hi j hj hij
  exact Nat.add_right_cancel hij

private theorem prod_range_mul_periodic (f : ℕ → ℂ) (m d : ℕ)
    (hper : ∀ i, f (i + m) = f i) :
    (∏ i ∈ Finset.range (m * d), f i) = (∏ i ∈ Finset.range m, f i) ^ d := by
  classical
  have hshift : ∀ r j, f (m * r + j) = f j := by
    intro r
    induction r with
    | zero => intro j; simp
    | succ r hr =>
        intro j
        have hidx : m * (r + 1) + j = (m * r + j) + m := by
          rw [Nat.mul_succ]
          omega
        rw [hidx, hper, hr]
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.mul_succ]
      have hle : m * d ≤ m * d + m := Nat.le_add_right _ _
      rw [← Finset.prod_range_mul_prod_Ico f hle, ih]
      have hchunk :
          (∏ i ∈ Finset.Ico (m * d) (m * d + m), f i) =
            ∏ j ∈ Finset.range m, f j := by
        rw [Finset.prod_Ico_eq_prod_range]
        have hlen : m * d + m - m * d = m := Nat.add_sub_cancel_left _ _
        rw [hlen]
        apply Finset.prod_congr rfl
        intro j hj
        exact hshift d j
      rw [hchunk, pow_succ]

private theorem primitive_product {k : ℕ} {ζ : ℂ} (hk : 0 < k)
    (hζ : IsPrimitiveRoot ζ k) (x : ℂ) :
    (∏ h ∈ Finset.Icc 1 k, (1 - x * ζ ^ h)) = 1 - x ^ k := by
  classical
  have hIcc : Finset.Icc 1 k = (Finset.range k).image (fun i => i + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hj, hjk⟩
      refine ⟨j - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      omega
  have hroots : Polynomial.nthRootsFinset k (1 : ℂ) =
      (Finset.range k).image (fun i => ζ ^ i) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hk, Finset.mem_image]
    constructor
    · intro hz
      have hz' : z ∈ Polynomial.nthRoots k (1 : ℂ) :=
        (Polynomial.mem_nthRoots hk).2 hz
      rw [hζ.nthRoots_eq (one_pow k)] at hz'
      simp only [Multiset.mem_map, Multiset.mem_range] at hz'
      rcases hz' with ⟨i, hi, heq⟩
      exact ⟨i, Finset.mem_range.mpr hi, by simpa using heq⟩
    · rintro ⟨i, hi, rfl⟩
      calc
        (ζ ^ i) ^ k = (ζ ^ k) ^ i := by rw [← pow_mul, Nat.mul_comm i k, pow_mul]
        _ = 1 := by rw [hζ.pow_eq_one, one_pow]
  have hfac := hζ.pow_sub_pow_eq_prod_sub_mul (x := (1 : ℂ))
    (y := x * ζ) hk
  have hIccprod :
      (∏ h ∈ Finset.Icc 1 k, (1 - x * ζ ^ h)) =
        ∏ i ∈ Finset.range k, (1 - x * ζ ^ (i + 1)) := by
    rw [hIcc, Finset.prod_image]
    intro i hi j hj hij
    exact Nat.add_right_cancel hij
  have hrest :
      (∏ i ∈ Finset.range k, (1 - x * ζ ^ (i + 1))) = 1 - x ^ k := by
    calc
      (∏ i ∈ Finset.range k, (1 - x * ζ ^ (i + 1))) =
          ∏ i ∈ Finset.range k, (1 - ζ ^ i * (x * ζ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [pow_succ]
        ring
      _ = ∏ r ∈ Polynomial.nthRootsFinset k (1 : ℂ), (1 - r * (x * ζ)) := by
        rw [hroots, Finset.prod_image]
        intro i hi j hj hij
        exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      _ = 1 - x ^ k := by
        rw [← hfac]
        simp [hζ.pow_eq_one, mul_pow]
  exact hIccprod.trans hrest

theorem statement_a (k : ℕ) (hk : 1 ≤ k) (x : ℂ) :
    (∏ h ∈ Finset.Icc 1 k, (1 - x * Complex.exp (2 * Real.pi * Complex.I * h / k))) =
      1 - x ^ k := by
  have hk0 : k ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := by
    dsimp [ζ]
    exact Complex.isPrimitiveRoot_exp k hk0
  calc
    (∏ h ∈ Finset.Icc 1 k, (1 - x * Complex.exp (2 * Real.pi * Complex.I * h / k))) =
        ∏ h ∈ Finset.Icc 1 k, (1 - x * ζ ^ h) := by
      apply Finset.prod_congr rfl
      intro h hh
      apply congrArg (fun z : ℂ => 1 - x * z)
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      field_simp
    _ = 1 - x ^ k := primitive_product hk hζ x

theorem statement_b (n k : ℕ) (hk : 1 ≤ k) (x : ℂ) (d : ℕ) (hd : d = Nat.gcd n k) :
    (∏ h ∈ Finset.Icc 1 k, (1 - x * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
      (1 - x ^ (k / d)) ^ d := by
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := by rw [hd]; exact Nat.gcd_ne_zero_right hk0
  have hdvdn : d ∣ n := by rw [hd]; exact Nat.gcd_dvd_left n k
  have hdvdk : d ∣ k := by rw [hd]; exact Nat.gcd_dvd_right n k
  let m := k / d
  let q := n / d
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvdk) (Nat.pos_of_ne_zero hd0)
  have hcop : q.Coprime m := by
    simpa [q, m, hd] using
      (Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hk0)))
  have hnfac : n = q * d := by
    dsimp [q]
    exact (Nat.div_mul_cancel hdvdn).symm
  have hkfac : k = m * d := by
    dsimp [m]
    exact (Nat.div_mul_cancel hdvdk).symm
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * q / m)
  have hω : IsPrimitiveRoot ω m := by
    dsimp [ω]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmpos)
    have harg :
        2 * Real.pi * Complex.I * (q : ℂ) / m =
          2 * Real.pi * Complex.I * ((q : ℂ) / m) := by
      field_simp [hmC]
    rw [harg]
    exact Complex.isPrimitiveRoot_exp_of_coprime q m (by omega) hcop
  have hphase (h : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (n * h) / k) = ω ^ h := by
    have harg :
        (2 * Real.pi * Complex.I * (n * h) / k : ℂ) =
          (h : ℂ) * (2 * Real.pi * Complex.I * q / m) := by
      rw [hnfac, hkfac]
      field_simp [Nat.cast_ne_zero.mpr hd0, Nat.cast_ne_zero.mpr (ne_of_gt hmpos)]
      simp only [Nat.cast_mul]
      ring
    rw [harg, ← Complex.exp_nat_mul]
  let f : ℕ → ℂ := fun i => 1 - x * ω ^ (i + 1)
  have hper : ∀ i, f (i + m) = f i := by
    intro i
    dsimp [f]
    have hexp : i + m + 1 = (i + 1) + m := by omega
    rw [hexp, pow_add, hω.pow_eq_one, mul_one]
  have hcore : (∏ i ∈ Finset.range m, f i) = 1 - x ^ m := by
    calc
      (∏ i ∈ Finset.range m, f i) = ∏ h ∈ Finset.Icc 1 m, (1 - x * ω ^ h) := by
        exact (prod_Icc_eq_range m (fun h => 1 - x * ω ^ h)).symm
      _ = 1 - x ^ m := primitive_product hmpos hω x
  have hprod :
      (∏ h ∈ Finset.Icc 1 k, (1 - x * ω ^ h)) = (1 - x ^ m) ^ d := by
    rw [prod_Icc_eq_range, hkfac]
    rw [prod_range_mul_periodic f m d hper, hcore]
  calc
    (∏ h ∈ Finset.Icc 1 k,
        (1 - x * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
        ∏ h ∈ Finset.Icc 1 k, (1 - x * ω ^ h) := by
      apply Finset.prod_congr rfl
      intro h hh
      rw [hphase]
    _ = (1 - x ^ (k / d)) ^ d := by simpa [m] using hprod

theorem statement_b_cases (n k : ℕ) (hk : 1 ≤ k) (x : ℂ) :
    (Nat.Coprime n k →
        (∏ h ∈ Finset.Icc 1 k,
            (1 - x ^ n * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
          1 - x ^ (n * k)) ∧
    (k ∣ n →
        (∏ h ∈ Finset.Icc 1 k,
            (1 - x ^ n * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
          (1 - x ^ n) ^ k) := by
  constructor
  · intro hcop
    have hmain := statement_b n k hk (x ^ n) (Nat.gcd n k) rfl
    rw [Nat.Coprime.gcd_eq_one hcop] at hmain
    simpa [pow_mul] using hmain
  · intro hdiv
    have hmain := statement_b n k hk (x ^ n) (Nat.gcd n k) rfl
    rw [Nat.gcd_eq_right hdiv] at hmain
    simpa [Nat.div_self (by omega : 0 < k)] using hmain

end Apostol_Ch14_Ex11
