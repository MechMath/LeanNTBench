import Mathlib

/- ═══════════════ II.§2 Exercise 7 — the algebraic closure of ℚ_p has infinite degree ═══════════════ -/

namespace II_2_ex7

open Polynomial

/-- II.§2 Exercise 7: The algebraic closure of `ℚ_p` has infinite degree over `ℚ_p`.
We use Mathlib's `AlgebraicClosure ℚ_[p]` as an algebraic closure of `ℚ_[p]`, and encode
"has infinite degree", i.e. `\overline{ℚ_p} : ℚ_p]` is not finite, as the failure of
`FiniteDimensional` (= `Module.Finite`) of the extension. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    ¬ FiniteDimensional ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  classical
  by_contra h
  letI : FiniteDimensional ℚ_[p] (AlgebraicClosure ℚ_[p]) := h
  let n := Module.finrank ℚ_[p] (AlgebraicClosure ℚ_[p]) + 1
  have hn : 0 < n := by dsimp [n]; omega
  let O := ℤ_[p]
  let P : Ideal O := Ideal.span {(p : O)}
  let f : O[X] := X ^ n - C (p : O)
  have hp0 : (p : O) ≠ 0 := by
    have hprime : p.Prime := Fact.out
    exact_mod_cast hprime.ne_zero
  have hirr : Irreducible (p : O) := PadicInt.irreducible_p
  have hPprime : P.IsPrime := by
    dsimp [P]
    exact (Ideal.span_singleton_prime hp0).2 PadicInt.prime_p
  have hPne : P ≠ ⊤ := hPprime.ne_top
  have hmon : f.Monic := by
    dsimp [f]
    exact monic_X_pow_sub_C _ hn.ne'
  have hnotmem : f.coeff 0 ∉ P ^ 2 := by
    have hcoeff : f.coeff 0 = -(p : O) := by
      dsimp [f]
      simp [coeff_sub, coeff_X_pow]
    rw [hcoeff]
    change -(p : O) ∉ Ideal.span {(p : O)} ^ 2
    rw [Ideal.span_singleton_pow]
    rw [Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    apply hirr.not_isUnit
    apply (isUnit_iff_dvd_one).2
    refine ⟨-a, ?_⟩
    have hpCancel : (-1 : O) = (p : O) * a := by
      apply mul_right_cancel₀ hp0
      calc
        (-1 : O) * p = -p := by ring
        _ = p ^ 2 * a := ha
        _ = (p * a) * p := by ring
    calc
      1 = -(-1) := by ring
      _ = -(p * a) := by rw [hpCancel]
      _ = p * -a := by ring
  have hmem : ∀ {i : ℕ}, i < f.natDegree → f.coeff i ∈ P := by
    intro i hi
    have hi' : i < n := by simpa [f] using hi
    have hin : i ≠ n := Nat.ne_of_lt hi'
    by_cases hi0 : i = 0
    · subst i
      have hcoeff : f.coeff 0 = -(p : O) := by
        dsimp [f]
        simp [coeff_sub, coeff_X_pow]
      rw [hcoeff]
      exact neg_mem (Ideal.subset_span (by simp))
    · have hcoeff : f.coeff i = 0 := by
        dsimp [f]
        simp [coeff_sub, coeff_X_pow, coeff_C, hin, hi0]
      rw [hcoeff]
      exact P.zero_mem
  have hE : f.IsEisensteinAt P := hmon.isEisensteinAt_of_mem_of_notMem hPne hmem hnotmem
  have hfIrr : Irreducible f := hE.irreducible hPprime hmon.isPrimitive (by
    rw [show f.natDegree = n by simp [f]]
    exact hn)
  have hgIrr : Irreducible (f.map (algebraMap O ℚ_[p])) :=
    (hmon.irreducible_iff_irreducible_map_fraction_map).mp hfIrr
  let g : ℚ_[p][X] := f.map (algebraMap O ℚ_[p])
  have hgmon : g.Monic := by
    dsimp [g]
    exact hmon.map _
  have hgform : g = X ^ n - C (p : ℚ_[p]) := by
    dsimp [g, f]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    congr 1
  have hExtform : g.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])) =
      X ^ n - C (p : AlgebraicClosure ℚ_[p]) := by
    calc
      _ = (X ^ n - C (p : ℚ_[p])).map
          (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])) := congrArg _ hgform
      _ = _ := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C]
        congr 1
  have hdeg : (g.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))).degree ≠ 0 := by
    rw [hExtform, degree_X_pow_sub_C hn]
    exact_mod_cast hn.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) hdeg
  have hroot : aeval x g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    simpa [g] using hx
  have hmin : g = minpoly ℚ_[p] x :=
    minpoly.eq_of_irreducible_of_monic hgIrr hroot hgmon
  have hbound : g.natDegree ≤ Module.finrank ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
    rw [hmin]
    exact minpoly.natDegree_le x
  have hndeg : g.natDegree = n := by
    rw [hgform]
    exact natDegree_X_pow_sub_C
  rw [hndeg] at hbound
  dsimp [n] at hbound
  omega

end II_2_ex7
