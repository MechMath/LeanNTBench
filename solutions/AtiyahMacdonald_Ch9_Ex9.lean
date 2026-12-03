import Mathlib

namespace AtiyahMacdonald_Ch9_Ex9

universe u

namespace AM_9_ex9

private lemma dedekind_inf_sup_distrib (A : Type*) [CommRing A] [IsDedekindDomain A]
    (I J K : Ideal A) :
    (I ⊓ J) ⊔ K = (I ⊔ K) ⊓ (J ⊔ K) := by
  classical
  by_cases hA : IsField A
  · letI : Field A := hA.toField
    letI : ValuationRing A := ValuationRing.iff_local_bezout_domain.mpr
      ⟨inferInstance, inferInstance⟩
    rcases le_total I J with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (sup_le_sup_right h K)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (sup_le_sup_right h K)]
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP hA
  letI : P.IsPrime := hP.isPrime
  letI : IsPrincipalIdealRing (Localization.AtPrime P) :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime A P hP0
  letI : ValuationRing (Localization.AtPrime P) :=
    ValuationRing.iff_local_bezout_domain.mpr ⟨inferInstance, inferInstance⟩
  let F : A →+* Localization.AtPrime P := algebraMap A _
  simp only [Ideal.map_sup, IsLocalization.map_inf P.primeCompl (Localization.AtPrime P)]
  rcases le_total (Ideal.map F I) (Ideal.map F J) with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (sup_le_sup_right h (Ideal.map F K))]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (sup_le_sup_right h (Ideal.map F K))]

private lemma finset_inf_sup_distrib (A : Type*) [CommRing A] [IsDedekindDomain A]
    {ι : Type*} (s : Finset ι) (a : ι → Ideal A) (K : Ideal A) :
    (s.inf a) ⊔ K = s.inf (fun i => a i ⊔ K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.inf_insert]
    rw [dedekind_inf_sup_distrib A, ih]

private lemma exists_two {A : Type*} [CommRing A] (I J : Ideal A) (u v : A)
    (h : u - v ∈ I ⊔ J) :
    ∃ z, z - u ∈ I ∧ z - v ∈ J := by
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp h
  refine ⟨u - r, ?_, ?_⟩
  · simpa using I.neg_mem hr
  · have heq : (u - r) - v = s := by
      calc
        (u - r) - v = (u - v) - r := by abel
        _ = (r + s) - r := by rw [hrs]
        _ = s := by abel
    rwa [heq]

private lemma exists_finset {A : Type*} [CommRing A] [IsDedekindDomain A]
    {ι : Type*} (s : Finset ι) (a : ι → Ideal A) (x : ι → A)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i - x j ∈ a i ⊔ a j) :
    ∃ z, ∀ i ∈ s, z - x i ∈ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → x j - x k ∈ a j ⊔ a k := by
      intro j hj k hk hne
      exact h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    obtain ⟨z, hz⟩ := ih hs
    have hcomp : z - x i ∈ (s.inf a) ⊔ a i := by
      rw [finset_inf_sup_distrib A]
      rw [Finset.inf_eq_iInf]
      apply Ideal.mem_iInf.mpr
      intro j
      apply Ideal.mem_iInf.mpr
      intro hj
      have hji : x j - x i ∈ a j ⊔ a i :=
        h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s) (by
          intro heq; exact hi (heq ▸ hj))
      have hzj : z - x j ∈ a j ⊔ a i := Ideal.mem_sup_left (hz j hj)
      have hh : z - x i = (z - x j) + (x j - x i) := by abel
      rw [hh]
      exact add_mem hzj hji
    obtain ⟨w, hwz, hwi⟩ := exists_two (s.inf a) (a i) z (x i) hcomp
    refine ⟨w, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hwi
    have hwzj : w - z ∈ a j := (SetLike.le_def.mp (Finset.inf_le hj)) hwz
    have hh : w - x j = (w - z) + (z - x j) := by abel
    rw [hh]
    exact add_mem hwzj (hz j hj)

theorem statement (A : Type u) [CommRing A] [IsDedekindDomain A]
    (n : ℕ) (a : Fin n → Ideal A) (x : Fin n → A) :
    (∃ z : A, ∀ i, z - x i ∈ a i) ↔
      ∀ i j, i ≠ j → x i - x j ∈ a i + a j := by
  constructor
  · rintro ⟨z, hz⟩ i j hij
    rw [Ideal.add_eq_sup]
    have hh : x i - x j = -(z - x i) + (z - x j) := by abel
    rw [hh]
    exact add_mem (Ideal.mem_sup_left (neg_mem (hz i)))
      (Ideal.mem_sup_right (hz j))
  · intro h
    have hh : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ Finset.univ,
        i ≠ j → x i - x j ∈ a i ⊔ a j := by
      simpa [Ideal.add_eq_sup] using h
    obtain ⟨z, hz⟩ := exists_finset Finset.univ a x hh
    exact ⟨z, fun i => hz i (Finset.mem_univ _)⟩

end AM_9_ex9

end AtiyahMacdonald_Ch9_Ex9
