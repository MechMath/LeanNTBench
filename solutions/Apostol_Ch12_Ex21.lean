/- @problem
id:          NT-0052
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex21
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch12_Ex21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/61
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Complex HurwitzZeta
open scoped Real BigOperators

/-! ## Exercise 21 (Apostol Ch. 12, Ex. 21) -/

namespace Apostol_Ch12_Ex21

noncomputable section

private def residueEquiv (k : ℕ) (hk : 0 < k) :
    {n // n ∈ Finset.Icc 1 k} ≃ ZMod k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine
   { toFun := fun n => (n.1 : ZMod k)
     invFun := fun z => ⟨if z.val = 0 then k else z.val, ?_⟩
     left_inv := ?_
     right_inv := ?_ }
  · simp only [Finset.mem_Icc]
    split_ifs with hz
    · exact ⟨hk, le_rfl⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hz, Nat.le_of_lt z.val_lt⟩
  · intro n
    apply Subtype.ext
    simp only
    have hn := (Finset.mem_Icc.mp n.2)
    split_ifs with hz
    · have hkn : k ∣ n.1 := Nat.dvd_of_mod_eq_zero (by simpa [ZMod.val_natCast] using hz)
      exact Nat.le_antisymm (Nat.le_of_dvd hn.1 hkn) hn.2
    · rw [ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (lt_of_le_of_ne hn.2 (by
        intro hnk
        apply hz
        simpa [hnk] using (ZMod.val_natCast (n := k) k)))
  · intro z
    apply ZMod.val_injective
    simp only
    split_ifs with hz
    · simp [hz]
    · simp

private lemma periodic_cast (k : ℕ) (hk : 0 < k) (f : ℤ → ℂ)
    (hper : ∀ n : ℤ, f (n + k) = f n) (n : ℤ) :
    f ((n : ZMod k).val : ℤ) = f n := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hp : Function.Periodic f (k : ℤ) := hper
  have he : (((n : ZMod k).val : ℤ) : ZMod k) = (n : ZMod k) := by simp
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he)
  have hx := hp.int_mul j ((n : ZMod k).val : ℤ)
  have hn : ((n : ZMod k).val : ℤ) + j * (k : ℤ) = n := by rw [mul_comm] at *; linarith
  simp only [Int.cast_id] at hx
  rw [hn] at hx
  exact hx.symm
private lemma sum_residues (k : ℕ) [NeZero k] (hk : 0 < k) (Φ : ZMod k → ℂ) :
    (∑ r ∈ Finset.Icc 1 k, Φ r) = ∑ j : ZMod k, Φ j := by
  letI : NeZero k := ⟨hk.ne'⟩
  rw [← Finset.sum_attach]
  exact (residueEquiv k hk).sum_comp Φ
private lemma sum_range_residues (k : ℕ) [NeZero k] (hk : 0 < k) (Φ : ZMod k → ℂ) :
    (∑ m ∈ Finset.range k, Φ m) = ∑ j : ZMod k, Φ j := by
  letI : NeZero k := ⟨hk.ne'⟩
  rw [Finset.sum_range]
  exact Fintype.sum_bijective (fun m : Fin k => (m.val : ZMod k))
    ⟨fun a b h => by apply Fin.ext; simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using congrArg ZMod.val h,
      fun j => ⟨⟨j.val,j.val_lt⟩,by simp⟩⟩ _ _ (fun _ => rfl)
private lemma fourier_coeff (k : ℕ) [NeZero k] (hk : 0 < k) (f g : ℤ → ℂ)
    (hper : ∀ n : ℤ, f (n + k) = f n)
    (hg : ∀ n : ℤ, g n = (1 / k) * ∑ m ∈ Finset.range k,
      f m * Complex.exp (-2 * π * I * m * n / k)) (n : ℤ) :
    g n = (1 / k) * ZMod.dft (fun j : ZMod k => f j.val) (n : ZMod k) := by
  rw [hg, ZMod.dft_apply]
  congr 1
  rw [← sum_range_residues k hk]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show f ((m : ZMod k).val : ℤ) = f (m : ℤ) by
    simpa using periodic_cast k hk f hper (m : ℤ)]
  rw [show -((m : ZMod k) * (n : ZMod k)) = ((-((m : ℤ) * n) : ℤ) : ZMod k) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  simp only [smul_eq_mul]
  push_cast
  rw [mul_comm (f _)]
  congr 2
  ring
private lemma lfun_sum (k : ℕ) [NeZero k] (hk : 0 < k) (Φ : ZMod k → ℂ) (s : ℂ) :
    ZMod.LFunction Φ s = (k : ℂ) ^ (-s) *
      ∑ r ∈ Finset.Icc 1 k, Φ r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
  rw [ZMod.LFunction, ← sum_residues k hk]
  simp only [ZMod.toAddCircle_natCast]


/-- **Apostol Ch. 12, Ex. 21.**
Let `f` be an arithmetical function which is periodic mod `k`, and let
`g(n) = (1/k) ∑_{m mod k} f(m) e^{-2πi m n / k}` denote the finite Fourier
coefficients of `f`.  If
`F(s) = k^{-s} ∑_{r=1}^{k} f(r) ζ(s, r/k)`,
then
`F(1-s) = Γ(s)/(2π)^s · { e^{πis/2} ∑_{r=1}^k g(r) ζ(s,r/k)
                          + e^{-πis/2} ∑_{r=1}^k g(-r) ζ(s,r/k) }`,
where `ζ(·,·)` is the Hurwitz zeta function.

The functions `f` and `g` are taken on `ℤ` (with `f` periodic mod `k`) so that the
book's `g(-r)` can be stated verbatim; `g` is fixed to be the finite Fourier
coefficient of `f` by hypothesis `hg`, and `F` is fixed by hypothesis `hF`.
The formula is asserted away from the poles of its pointwise factors;
Mathlib's totalized values at these points do not encode analytic limits. -/
theorem statement (k : ℕ) (hk : 0 < k) (f g : ℤ → ℂ)
    (hper : ∀ n : ℤ, f (n + k) = f n)
    (hg : ∀ n : ℤ, g n =
        (1 / k) * ∑ m ∈ Finset.range k, f m * Complex.exp (-2 * π * I * m * n / k))
    (F : ℂ → ℂ)
    (hF : ∀ s : ℂ, F s =
        (k : ℂ) ^ (-s) *
          ∑ r ∈ Finset.Icc 1 k, f r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s)
    (s : ℂ) (hsPole : ∀ n : ℕ, s ≠ 1 - (n : ℂ)) :
    F (1 - s) =
      Complex.Gamma s / (2 * π) ^ s *
        (Complex.exp (π * I * s / 2) *
            ∑ r ∈ Finset.Icc 1 k,
              g r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s +
         Complex.exp (-π * I * s / 2) *
            ∑ r ∈ Finset.Icc 1 k,
              g (-r) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) := by
  letI : NeZero k := ⟨hk.ne'⟩
  let Φ : ZMod k → ℂ := fun j => f j.val
  have hF' (t : ℂ) : F t = ZMod.LFunction Φ t := by
    rw [hF, lfun_sum k hk]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    congr 1
    symm
    change f (((r : ZMod k).val : ℕ) : ℤ) = f (r : ℤ)
    simpa only [Int.cast_natCast] using periodic_cast k hk f hper (r : ℤ)
  have hg' (n : ℤ) : g n = (1 / k) * ZMod.dft Φ (n : ZMod k) :=
    fourier_coeff k hk f g hper hg n
  have hs : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    apply hsPole (n + 1)
    rw [hn]
    push_cast
    ring
  have hs1 : s ≠ 1 := by simpa using hsPole 0
  rw [hF', ZMod.LFunction_one_sub Φ hs (Or.inr hs1),
    lfun_sum k hk, lfun_sum k hk, ZMod.dft_comp_neg]
  have hplus : (∑ r ∈ Finset.Icc 1 k,
      g r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) =
      (1 / k) * ∑ r ∈ Finset.Icc 1 k,
        ZMod.dft Φ r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
    simp_rw [hg', Int.cast_natCast, mul_assoc]
    rw [Finset.mul_sum]
  have hminus : (∑ r ∈ Finset.Icc 1 k,
      g (-r) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) =
      (1 / k) * ∑ r ∈ Finset.Icc 1 k,
        ZMod.dft Φ (-r) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
    simp_rw [hg', Int.cast_neg, Int.cast_natCast, mul_assoc]
    rw [Finset.mul_sum]
  rw [hplus, hminus]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpower : (k : ℂ) ^ (s - 1) * (k : ℂ) ^ (-s) = 1 / (k : ℂ) := by
    rw [← Complex.cpow_add _ _ hkC]
    have he : s - 1 + -s = (-1 : ℂ) := by ring
    rw [he, Complex.cpow_neg, Complex.cpow_one, one_div]
  rw [Complex.cpow_neg]
  linear_combination ((2 * π : ℂ) ^ s)⁻¹ * Complex.Gamma s *
    (Complex.exp (π * I * s / 2) *
      (∑ r ∈ Finset.Icc 1 k, ZMod.dft Φ r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) +
    Complex.exp (-π * I * s / 2) *
      (∑ r ∈ Finset.Icc 1 k, ZMod.dft Φ (-r) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s)) * hpower

end

end Apostol_Ch12_Ex21
