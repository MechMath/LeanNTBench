/- @problem
id:          NT-0346
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 4.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_4_Ex3.lean
status:      in-review
targets:     exercise_4_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/355
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_4_Ex3


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- One–dimensional formal group law over `R`: a two–variable power series `F(X,Y)`
with `F(X,Y) ≡ X + Y (mod deg 2)`, zero constant term, and formal associativity. -/
structure FormalGroupLaw (R : Type*) [CommRing R] where
  /-- The series `F(X, Y)`. -/
  toPowerSeries : MvPowerSeries (Fin 2) R
  /-- Zero constant coefficient. -/
  zero_constantCoeff : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) toPowerSeries = 0
  /-- Coefficient of `X` is `1`. -/
  lin_coeff_X : MvPowerSeries.coeff (Finsupp.single 0 1) toPowerSeries = 1
  /-- Coefficient of `Y` is `1`. -/
  lin_coeff_Y : MvPowerSeries.coeff (Finsupp.single 1 1) toPowerSeries = 1
  /-- Formal associativity `F(F(X,Y),Z) = F(X,F(Y,Z))`. -/
  assoc :
    (MvPowerSeries.subst
        ![MvPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1] toPowerSeries,
          MvPowerSeries.X 2] toPowerSeries : MvPowerSeries (Fin 3) R)
      = MvPowerSeries.subst
        ![MvPowerSeries.X 0,
          MvPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2] toPowerSeries]
        toPowerSeries

private noncomputable def index (n k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 k

private theorem index_succ_left (n k : ℕ) :
    index (n+1) k = Finsupp.single 0 1 + index n k := by
  ext i
  fin_cases i <;> simp [index, add_comm]

private theorem index_succ_right (n k : ℕ) :
    index n (k+1) = Finsupp.single 1 1 + index n k := by
  ext i
  fin_cases i <;> simp [index, add_comm]

private theorem index_eq_zero (n k : ℕ) : index n k = 0 ↔ n = 0 ∧ k = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [index] using congrArg (fun e => e 0) h,
      by simpa [index] using congrArg (fun e => e 1) h⟩
  · rintro ⟨rfl,rfl⟩
    simp [index]

private theorem coeff_X_left {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (n k : ℕ) :
    MvPowerSeries.coeff (index (n+1) k) (MvPowerSeries.X 0 * f) =
      MvPowerSeries.coeff (index n k) f := by
  rw [index_succ_left, MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul]

private theorem coeff_X_right {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (n k : ℕ) :
    MvPowerSeries.coeff (index n (k+1)) (MvPowerSeries.X 1 * f) =
      MvPowerSeries.coeff (index n k) f := by
  rw [index_succ_right, MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul]

private theorem coeff_X_left_zero {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (k : ℕ) :
    MvPowerSeries.coeff (index 0 k) (MvPowerSeries.X 0 * f) = 0 := by
  apply MvPowerSeries.X_dvd_iff.mp (dvd_mul_right _ _) _
  simp [index]

private theorem coeff_X_right_zero {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (n : ℕ) :
    MvPowerSeries.coeff (index n 0) (MvPowerSeries.X 1 * f) = 0 := by
  apply MvPowerSeries.X_dvd_iff.mp (dvd_mul_right _ _) _
  simp [index]

private noncomputable def F (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1

private theorem coeff_F_mul {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (n k : ℕ) :
    MvPowerSeries.coeff (index (n+1) (k+1)) (F R * f) =
      MvPowerSeries.coeff (index n (k+1)) f +
      MvPowerSeries.coeff (index (n+1) k) f + MvPowerSeries.coeff (index n k) f := by
  simp only [F, add_mul, map_add, mul_assoc, coeff_X_left, coeff_X_right]

private theorem coeff_F_mul_zero {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (n : ℕ) :
    MvPowerSeries.coeff (index (n+1) 0) (F R * f) = MvPowerSeries.coeff (index n 0) f := by
  simp only [F, add_mul, map_add, mul_assoc, coeff_X_left, coeff_X_right_zero, add_zero]

private theorem coeff_F_mul_zero_left {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (k : ℕ) :
    MvPowerSeries.coeff (index 0 (k+1)) (F R * f) = MvPowerSeries.coeff (index 0 k) f := by
  simp only [F, add_mul, map_add, mul_assoc, coeff_X_left_zero, coeff_X_right, zero_add, add_zero]

private theorem coeff_F_mul_zero_zero {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.coeff (index 0 0) (F R * f) = 0 := by
  simp only [F, add_mul, map_add, mul_assoc, coeff_X_left_zero, coeff_X_right_zero, zero_add]

private theorem coeff_F_pow_zero {R : Type*} [CommRing R] (m n : ℕ) :
    MvPowerSeries.coeff (index n 0) (F R ^ m) = if m = n then 1 else 0 := by
  classical
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n; simp [index]
    · have hne : index n 0 ≠ 0 := by simpa [index_eq_zero] using hn
      simp [MvPowerSeries.coeff_one, hne, Ne.symm hn]
  | succ m ih =>
    rw [pow_succ']
    cases n with
    | zero => simp [coeff_F_mul_zero_zero]
    | succ n => simpa [coeff_F_mul_zero] using ih n

private theorem coeff_F_pow_one {R : Type*} [CommRing R] (m n : ℕ) :
    MvPowerSeries.coeff (index n 1) (F R ^ m) =
      (if m = n+1 then (m : R) else 0) + (if m = n then (m : R) else 0) := by
  classical
  induction m generalizing n with
  | zero => simp [MvPowerSeries.coeff_one, index_eq_zero]
  | succ m ih =>
    rw [pow_succ']
    cases n with
    | zero =>
      rw [show 1 = 0+1 from rfl, coeff_F_mul_zero_left, coeff_F_pow_zero]
      by_cases hm : m = 0 <;> simp [hm]
    | succ n =>
      rw [show 1 = 0+1 from rfl, coeff_F_mul, ih, coeff_F_pow_zero, coeff_F_pow_zero]
      by_cases h1 : m = n+1
      · subst m
        simp only [Nat.add_one_ne_self, if_false,
          Nat.cast_add, Nat.cast_one, add_zero, zero_add]
        split_ifs <;> ring
      · by_cases h0 : m = n
        · subst m
          simp [Nat.cast_add, Nat.cast_one]
        · simp [h1,h0]

private theorem coeff_subst_F {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    MvPowerSeries.coeff (index n 1) (f.subst (F R)) =
      (n+1 : R) * PowerSeries.coeff (n+1) f + (n : R) * PowerSeries.coeff n f := by
  classical
  have hF : PowerSeries.HasSubst (F R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [F])
  rw [PowerSeries.coeff_subst hF]
  simp_rw [coeff_F_pow_one, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := {n, n+1}) (by
    intro m hm
    by_contra hmem
    have hmn : m ≠ n := by simpa using fun h => hmem (by simp [h])
    have hmn1 : m ≠ n+1 := by simpa using fun h => hmem (by simp [h])
    exact hm (by simp [hmn, hmn1]))]
  simp [Nat.cast_add, Nat.cast_one, add_comm, mul_comm]

private theorem coeff_subst_X_zero {R : Type*} [CommRing R]
    (f : PowerSeries R) (n : ℕ) (hn : 0 < n) (i : Fin 2) :
    MvPowerSeries.coeff (index n 1) (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = 0 := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  have he : index n 1 ≠ Finsupp.single i m := by
    intro h
    fin_cases i
    · have hh := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
      simp [index] at hh
    · have hh := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
      simp [index] at hh
      omega
  simp [MvPowerSeries.coeff_X_pow, he]

/-- §4 Exercise 3: `log_{𝔾_m}(X) = ∑_{n=1}^∞ (-1)^{n+1} Xⁿ/n = log(1 + X)`, the
logarithm of the multiplicative formal group `𝔾_m(X,Y) = X + Y + XY`. We state the
coefficientwise identity: the `n`-th coefficient of `log_{𝔾_m}` is `(-1)^{n+1}/n`. -/
theorem exercise_4_3
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (logGm : PowerSeries R)
    -- `logGm` is the logarithm of the multiplicative formal group `𝔾_m`:
    (Gm : FormalGroupLaw R)
    (hGm : Gm.toPowerSeries
      = MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (hlog : PowerSeries.subst Gm.toPowerSeries logGm
      = (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) logGm)
        + (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) logGm))
    (hnorm : PowerSeries.coeff 1 logGm = 1) :
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n logGm = (-1) ^ (n + 1) * (algebraMap ℚ R) (1 / n) := by
  have hrec (n : ℕ) (hn : 0 < n) :
      (n+1 : R) * PowerSeries.coeff (n+1) logGm +
        (n : R) * PowerSeries.coeff n logGm = 0 := by
    have h := congrArg (MvPowerSeries.coeff (index n 1)) hlog
    rw [hGm] at h
    change MvPowerSeries.coeff (index n 1) (logGm.subst (F R)) = _ at h
    simpa only [coeff_subst_F, map_add, coeff_subst_X_zero logGm n hn, add_zero] using h
  have hw (n : ℕ) (hn : 0 < n) :
      (n : R) * PowerSeries.coeff n logGm = (-1 : R)^(n+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · subst n
        simp [hnorm]
      · have hn0 : 0 < n := by omega
        have he := hrec n hn0
        rw [ih hn0] at he
        rw [Nat.cast_add, Nat.cast_one]
        calc
          (↑n + 1) * PowerSeries.coeff (n+1) logGm = -((-1 : R)^(n+1)) :=
            eq_neg_of_add_eq_zero_left he
          _ = (-1 : R)^(n+1+1) := by rw [pow_succ]; ring
  intro n hn
  have hi : (n : R) * (algebraMap ℚ R) (1 / n) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n, ← map_mul]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hnq]
  calc
    PowerSeries.coeff n logGm = ((n : R) * PowerSeries.coeff n logGm) *
        (algebraMap ℚ R) (1 / n) := by rw [mul_comm (n : R), mul_assoc, hi, mul_one]
    _ = (-1)^(n+1) * (algebraMap ℚ R) (1 / n) := by rw [hw n (by omega)]

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_4_Ex3
