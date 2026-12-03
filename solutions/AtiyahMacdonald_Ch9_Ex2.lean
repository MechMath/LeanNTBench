import Mathlib

namespace AtiyahMacdonald_Ch9_Ex2

universe u

namespace AM_9_ex2

open Polynomial

private lemma contentIdeal_eq_span_range {R : Type*} [Semiring R] (p : Polynomial R) :
    p.contentIdeal = Ideal.span (Set.range p.coeff) := by
  apply le_antisymm
  · rw [Polynomial.contentIdeal_def, Ideal.span_le]
    intro x hx
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact Ideal.subset_span ⟨n, rfl⟩
  · rw [Ideal.span_le]
    rintro x ⟨n, rfl⟩
    exact p.coeff_mem_contentIdeal n

private lemma contentIdeal_C_mul {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    (C a * p).contentIdeal = Ideal.span {a} * p.contentIdeal := by
  rw [contentIdeal_eq_span_range, contentIdeal_eq_span_range]
  rw [Ideal.span_mul_span']
  congr 1
  ext x
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨a, rfl, p.coeff n, ⟨n, rfl⟩, ?_⟩
    simp
  · rintro ⟨r, hr, s, ⟨n, rfl⟩, rfl⟩
    subst r
    exact ⟨n, by simp⟩

private lemma pid_content_mul (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p q : Polynomial R) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal := by
  classical
  let a := (IsPrincipalIdealRing.principal p.contentIdeal).generator
  let b := (IsPrincipalIdealRing.principal q.contentIdeal).generator
  have hp : p.contentIdeal = Ideal.span {a} :=
    (IsPrincipalIdealRing.principal p.contentIdeal).principal.choose_spec
  have hq : q.contentIdeal = Ideal.span {b} :=
    (IsPrincipalIdealRing.principal q.contentIdeal).principal.choose_spec
  by_cases ha : a = 0
  · have pz : p = 0 :=
      (p.contentIdeal_eq_bot_iff).mp (by simp [hp, ha])
    simp [pz]
  by_cases hb : b = 0
  · have qz : q = 0 :=
      (q.contentIdeal_eq_bot_iff).mp (by simp [hq, hb])
    simp [qz]
  obtain ⟨p', hpp⟩ := (IsPrincipalIdealRing.principal p.contentIdeal).contentIdeal_generator_dvd
  obtain ⟨q', hqq⟩ := (IsPrincipalIdealRing.principal q.contentIdeal).contentIdeal_generator_dvd
  change p = C a * p' at hpp
  change q = C b * q' at hqq
  have hpt : p'.contentIdeal = ⊤ := by
    apply (Ideal.span_singleton_mul_right_inj ha).mp
    rw [← contentIdeal_C_mul, ← hpp, hp]
    simp
  have hqt : q'.contentIdeal = ⊤ := by
    apply (Ideal.span_singleton_mul_right_inj hb).mp
    rw [← contentIdeal_C_mul, ← hqq, hq]
    simp
  have hpqt : (p' * q').contentIdeal = ⊤ :=
    Polynomial.contentIdeal_mul_eq_top_of_contentIdeal_eq_top hpt hqt
  calc
    (p * q).contentIdeal = (C (a * b) * (p' * q')).contentIdeal := by
      rw [hpp, hqq, map_mul]
      congr 1
      ring
    _ = Ideal.span {a * b} := by rw [contentIdeal_C_mul, hpqt, Ideal.mul_top]
    _ = Ideal.span {a} * Ideal.span {b} :=
      (Ideal.span_singleton_mul_span_singleton a b).symm
    _ = p.contentIdeal * q.contentIdeal := by rw [hp, hq]

theorem statement (A : Type u) [CommRing A] [IsDedekindDomain A]
    (f g : Polynomial A) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  classical
  by_cases hA : IsField A
  · letI : IsPrincipalIdealRing A := hA.isPrincipalIdealRing
    exact pid_content_mul A f g
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP hA
  letI : P.IsPrime := hP.isPrime
  letI : IsPrincipalIdealRing (Localization.AtPrime P) :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime A P hP0
  let F : A →+* Localization.AtPrime P := algebraMap A _
  have hloc := pid_content_mul (Localization.AtPrime P) (f.map F) (g.map F)
  simpa only [← Polynomial.map_mul, Polynomial.contentIdeal_map_eq_map_contentIdeal,
    Ideal.map_mul] using hloc

end AM_9_ex2

end AtiyahMacdonald_Ch9_Ex2
