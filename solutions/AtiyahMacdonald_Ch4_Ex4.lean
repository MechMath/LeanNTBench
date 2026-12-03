/- @problem
id:          NT-0077
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch4_Ex4.lean
status:      staging
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/86
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════════ [AM 4.4] in ℤ[t]: (2,t) maximal, (4,t) primary, not a power ═══════════════ -/

namespace AM_4_ex4

private lemma mem_span_C_X_iff (n : ℤ) (p : Polynomial ℤ) :
    p ∈ Ideal.span {Polynomial.C n, Polynomial.X} ↔ n ∣ p.coeff 0 := by
  constructor
  · intro hp
    have hle : Ideal.span {Polynomial.C n, Polynomial.X} ≤
        Ideal.comap Polynomial.constantCoeff (Ideal.span {n}) := by
      apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · subst x
        change Polynomial.constantCoeff (Polynomial.C n) ∈ Ideal.span {n}
        simpa [Polynomial.constantCoeff] using (Ideal.subset_span (by simp : n ∈ ({n} : Set ℤ)))
      · subst x
        simp [Polynomial.constantCoeff]
    have hc := hle hp
    simpa [Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.constantCoeff] using hc
  · intro hn
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.C n, Polynomial.X}
    have hC : Polynomial.C (p.coeff 0) ∈ I := by
      obtain ⟨z, hz⟩ := hn
      rw [hz, Polynomial.C_mul]
      have hgen : Polynomial.C n ∈ I := by
        change Polynomial.C n ∈ Ideal.span {Polynomial.C n, Polynomial.X}
        exact Ideal.subset_span (by simp)
      exact I.mul_mem_right (Polynomial.C z) hgen
    have hrest : p - Polynomial.C (p.coeff 0) ∈ I := by
      have hdvd : Polynomial.X ∣ p - Polynomial.C (p.coeff 0) := by
        apply Polynomial.X_dvd_iff.mpr
        simp [Polynomial.coeff_sub]
      rcases hdvd with ⟨r, hr⟩
      rw [hr]
      have hgen : Polynomial.X ∈ I := by
        change Polynomial.X ∈ Ideal.span {Polynomial.C n, Polynomial.X}
        exact Ideal.subset_span (by simp)
      exact I.mul_mem_right r hgen
    have heq : p = Polynomial.C (p.coeff 0) + (p - Polynomial.C (p.coeff 0)) := by ring
    rw [heq]
    exact Ideal.add_mem I hC hrest

/-- The ideal `𝔪 = (2, t)` of `ℤ[t]`. -/
noncomputable def 𝔪 : Ideal (Polynomial ℤ) := Ideal.span {2, Polynomial.X}

/-- The ideal `𝔮 = (4, t)` of `ℤ[t]`. -/
noncomputable def 𝔮 : Ideal (Polynomial ℤ) := Ideal.span {4, Polynomial.X}

/-- **A&M Ch 4, Ex 4 (first claim).** "In the polynomial ring `ℤ[t]`, the ideal
`𝔪 = (2, t)` is maximal." -/
theorem statement_a : 𝔪.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h
    have hc : (2 : ℤ) ∣ (1 : Polynomial ℤ).coeff 0 := by
      apply (mem_span_C_X_iff 2 1).mp
      simpa [𝔪] using h
    norm_num at hc
  · intro J x hmJ hxJ hx
    have hxnot : ¬ (2 : ℤ) ∣ x.coeff 0 := by
      intro he
      apply hxJ
      apply (mem_span_C_X_iff 2 x).mpr he
    have hnotEven : ¬ Even (x.coeff 0) := by
      intro he
      apply hxnot
      rcases he with ⟨z, hz⟩
      exact ⟨z, by omega⟩
    have hodd : Odd (x.coeff 0) := Int.not_even_iff_odd.mp hnotEven
    have hmod : x.coeff 0 % 2 = 1 := Int.odd_iff.mp hodd
    have hdiv : (2 : ℤ) ∣ x.coeff 0 - 1 := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      omega
    obtain ⟨z, hz⟩ := hdiv
    have hX : Polynomial.X ∈ J := hmJ (Ideal.subset_span (by simp [𝔪]))
    have h2 : (2 : Polynomial ℤ) ∈ J := hmJ (Ideal.subset_span (by simp [𝔪]))
    have hrest : x - Polynomial.C (x.coeff 0) ∈ J := by
      have hdvd : Polynomial.X ∣ x - Polynomial.C (x.coeff 0) := by
        apply Polynomial.X_dvd_iff.mpr
        simp [Polynomial.coeff_sub]
      rcases hdvd with ⟨r, hr⟩
      rw [hr]
      simpa [mul_comm] using Ideal.mul_mem_left J r hX
    have hconst : Polynomial.C (x.coeff 0) ∈ J := by
      have := Ideal.sub_mem J hx hrest
      simpa using this
    have hprod : (2 : Polynomial ℤ) * Polynomial.C z ∈ J := by
      simpa [mul_comm] using Ideal.mul_mem_left J (Polynomial.C z) h2
    have hrel : Polynomial.C (x.coeff 0) = (2 : Polynomial ℤ) * Polynomial.C z + 1 := by
      have heq : x.coeff 0 = 2 * z + 1 := by omega
      rw [heq, Polynomial.C_add, Polynomial.C_mul]
      norm_num
    have hone : (1 : Polynomial ℤ) ∈ J := by
      have := Ideal.sub_mem J hconst hprod
      rw [hrel] at this
      simpa using this
    exact hone

private lemma radical_q_eq_m : 𝔮.radical = 𝔪 := by
  apply le_antisymm
  · rw [← statement_a.isPrime.radical]
    apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      have : (4 : Polynomial ℤ) = (2 : Polynomial ℤ) * 2 := by norm_num
      rw [this]
      exact Ideal.mul_mem_left 𝔪 2 (Ideal.subset_span (by simp [𝔪]))
    · subst x
      exact Ideal.subset_span (by simp [𝔪])
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      apply (Ideal.mem_radical_iff).mpr
      refine ⟨2, ?_⟩
      norm_num
      exact Ideal.subset_span (by simp [𝔮])
    · subst x
      apply (Ideal.mem_radical_iff).mpr
      refine ⟨1, ?_⟩
      simpa [𝔮] using (Ideal.subset_span (by simp : Polynomial.X ∈ ({(4 : Polynomial ℤ), Polynomial.X} : Set (Polynomial ℤ))))

private lemma coeff0_pow_dvd {p : Polynomial ℤ} {k : ℕ} (hp : p ∈ 𝔪 ^ k) :
    (2 : ℤ) ^ k ∣ p.coeff 0 := by
  let f : Polynomial ℤ →+* ℤ := Polynomial.constantCoeff
  have hmap : Ideal.map f 𝔪 = Ideal.span {(2 : ℤ)} := by
    rw [𝔪, Ideal.map_span]
    rw [Set.image_insert_eq, Set.image_singleton]
    have h2 : f (2 : Polynomial ℤ) = (2 : ℤ) := by norm_num [f, Polynomial.constantCoeff_apply]
    have hX : f Polynomial.X = (0 : ℤ) := by simp [f, Polynomial.constantCoeff_apply]
    rw [h2, hX]
    simp
  have hmem : f p ∈ Ideal.map f (𝔪 ^ k) := Ideal.mem_map_of_mem f hp
  rw [Ideal.map_pow, hmap, Ideal.span_singleton_pow, Polynomial.constantCoeff_apply] at hmem
  exact Ideal.mem_span_singleton.mp hmem

private lemma not_X_mem_m_sq : (Polynomial.X : Polynomial ℤ) ∉ 𝔪 ^ 2 := by
  let f : Polynomial ℤ →+* Polynomial (ZMod 2) :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have hmap : Ideal.map f 𝔪 = Ideal.span {Polynomial.X} := by
    rw [𝔪, Ideal.map_span]
    rw [Set.image_insert_eq, Set.image_singleton]
    have h2 : f (2 : Polynomial ℤ) = (0 : Polynomial (ZMod 2)) := by
      calc
        f (2 : Polynomial ℤ) = f (Polynomial.C (2 : ℤ)) := by
          rw [← Polynomial.C_ofNat (R := ℤ) 2]
        _ = Polynomial.C (2 : ZMod 2) := by
          simp [f]
          exact (Polynomial.C_ofNat (R := ZMod 2) 2).symm
        _ = 0 := by
          rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]
          simp
    have hX : f Polynomial.X = (Polynomial.X : Polynomial (ZMod 2)) := by simp [f]
    rw [h2, hX]
    simp
  intro hX
  have hmem : f Polynomial.X ∈ Ideal.map f (𝔪 ^ 2) := Ideal.mem_map_of_mem f hX
  rw [Ideal.map_pow, hmap, Ideal.span_singleton_pow] at hmem
  have hdiv : (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ∣ Polynomial.X := by
    simpa [f] using (Ideal.mem_span_singleton.mp hmem)
  have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdiv) 1 (by omega)
  norm_num at hcoeff

/-- **A&M Ch 4, Ex 4 (second claim).** "… and the ideal `𝔮 = (4, t)` is `𝔪`-primary"
(i.e. `𝔮` is primary with radical `𝔪`, A&M p. 51). -/
theorem statement_b : 𝔮.IsPrimary ∧ 𝔮.radical = 𝔪 := by
  constructor
  · apply Ideal.isPrimary_of_isMaximal_radical
    rw [radical_q_eq_m]
    exact statement_a
  · exact radical_q_eq_m

/-- **A&M Ch 4, Ex 4 (third claim).** "… but is not a power of `𝔪`." -/
theorem statement_c : ∀ k : ℕ, 𝔮 ≠ 𝔪 ^ k := by
  intro k
  by_cases hk0 : k = 0
  · subst k
    intro heq
    have h1q : (1 : Polynomial ℤ) ∈ 𝔮 := by
      have h1 : (1 : Polynomial ℤ) ∈ 𝔪 ^ 0 := by simp
      simpa [heq] using h1
    have hdiv : (4 : ℤ) ∣ (1 : Polynomial ℤ).coeff 0 := by
      apply (mem_span_C_X_iff 4 1).mp
      simpa [𝔮] using h1q
    norm_num at hdiv
  · by_cases hk1 : k = 1
    · subst k
      intro heq
      have h2q : (2 : Polynomial ℤ) ∈ 𝔮 := by
        have h2 : (2 : Polynomial ℤ) ∈ 𝔪 ^ 1 := by
          simpa using (Ideal.subset_span (by simp [𝔪]) : (2 : Polynomial ℤ) ∈ 𝔪)
        simpa [heq] using h2
      have hdiv : (4 : ℤ) ∣ (2 : Polynomial ℤ).coeff 0 := by
        apply (mem_span_C_X_iff 4 2).mp
        simpa [𝔮] using h2q
      norm_num at hdiv
    · by_cases hk2 : k = 2
      · subst k
        intro heq
        have hXq : Polynomial.X ∈ 𝔮 := Ideal.subset_span (by simp [𝔮])
        have hXm2 : Polynomial.X ∈ 𝔪 ^ 2 := by simpa [heq] using hXq
        exact not_X_mem_m_sq hXm2
      · have hk3 : 3 ≤ k := by omega
        intro heq
        have h4q : (4 : Polynomial ℤ) ∈ 𝔮 := Ideal.subset_span (by simp [𝔮])
        have h4m : (4 : Polynomial ℤ) ∈ 𝔪 ^ k := by simpa [heq] using h4q
        have hdiv : (2 : ℤ) ^ k ∣ (4 : ℤ) := by
          simpa using coeff0_pow_dvd h4m
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk3
        have h8 : (8 : ℤ) ∣ (2 : ℤ) ^ k := by
          rw [hj, pow_add]
          refine ⟨(2 : ℤ) ^ j, ?_⟩
          norm_num
        have h8four : (8 : ℤ) ∣ (4 : ℤ) := Int.dvd_trans h8 hdiv
        norm_num at h8four

end AM_4_ex4
