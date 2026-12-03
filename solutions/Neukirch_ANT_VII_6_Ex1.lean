import Mathlib

namespace Neukirch.Chapter7.Section6

open scoped Classical Real Complex nonZeroDivisors
open NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

noncomputable def def_6_3_gaussSum {m : Ideal R} [Fintype (R ⧸ m)ˣ]
    (χ_f : MulChar (R ⧸ m) ℂ)
    (traceXY : (R ⧸ m)ˣ → ℝ) : ℂ :=
  ∑ x : (R ⧸ m)ˣ, χ_f (x : R ⧸ m) * Complex.exp (2 * Real.pi * Complex.I * (traceXY x : ℂ))

theorem exercise_6_1 {r : ℕ} (mfac : Fin r → Ideal R)
    (m : Ideal R) [Fintype (R ⧸ m)ˣ] [∀ i, Fintype (R ⧸ mfac i)ˣ]
    (hm : m = ∏ i, mfac i)
    (hcop : ∀ i j, i ≠ j → IsCoprime (mfac i) (mfac j))
    (e : (R ⧸ m)ˣ ≃* ((i : Fin r) → (R ⧸ mfac i)ˣ))
    (χi : (i : Fin r) → MulChar (R ⧸ mfac i) ℂ)
    (tracerI : (i : Fin r) → (R ⧸ mfac i)ˣ → ℝ)
    (χ_f : MulChar (R ⧸ m) ℂ) (tracerY : (R ⧸ m)ˣ → ℝ)
    (hχ : ∀ x : (R ⧸ m)ˣ, χ_f (x : R ⧸ m) = ∏ i, χi i ((e x i : R ⧸ mfac i)))
    (htrace : ∀ x : (R ⧸ m)ˣ, tracerY x = ∑ i, tracerI i (e x i)) :
    def_6_3_gaussSum R χ_f tracerY =
      ∏ i, def_6_3_gaussSum R (χi i) (tracerI i) := by
  classical
  simp_rw [def_6_3_gaussSum]
  calc
    _ = ∑ x : ((i : Fin r) → (R ⧸ mfac i)ˣ),
          ∏ i, (χi i ((x i : R ⧸ mfac i)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (tracerI i (x i) : ℂ))) := by
      rw [← Equiv.sum_comp e.toEquiv.symm
        (fun x : (R ⧸ m)ˣ => χ_f (x : R ⧸ m) *
          Complex.exp (2 * Real.pi * Complex.I * (tracerY x : ℂ)))]
      apply Fintype.sum_congr
      intro x
      have hxχ := hχ (e.symm x)
      have hxtr := htrace (e.symm x)
      simp only [MulEquiv.apply_symm_apply] at hxχ hxtr
      have hExp : Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i, tracerI i (x i) : ℝ) : ℂ)) =
          ∏ i, Complex.exp (2 * Real.pi * Complex.I *
            (tracerI i (x i) : ℂ)) := by
        calc
          _ = Complex.exp (∑ i, 2 * Real.pi * Complex.I *
                (tracerI i (x i) : ℂ)) := by
              congr 1
              push_cast
              rw [← Finset.mul_sum]
          _ = _ := by rw [Complex.exp_sum]
      calc
        χ_f ((e.symm x : (R ⧸ m)ˣ) : R ⧸ m) *
            Complex.exp (2 * Real.pi * Complex.I *
              (tracerY (e.symm x) : ℂ)) =
            (∏ i, χi i (x i : R ⧸ mfac i)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ i, tracerI i (x i) : ℝ) : ℂ)) := by
          rw [hxχ, hxtr]
        _ = ∏ i, (χi i (x i : R ⧸ mfac i) *
              Complex.exp (2 * Real.pi * Complex.I *
                (tracerI i (x i) : ℂ))) := by
          rw [hExp, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x : (R ⧸ mfac i)ˣ,
          χi i (x : R ⧸ mfac i) *
            Complex.exp (2 * Real.pi * Complex.I * (tracerI i x : ℂ)) := by
      rw [Fintype.prod_sum]

end Neukirch.Chapter7.Section6
