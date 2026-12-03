import Mathlib

namespace AtiyahMacdonald_Ch9_Ex7

universe u

namespace AM_9_ex7

theorem statement_a (A : Type u) [CommRing A] [IsDedekindDomain A]
    (a : Ideal A) (ha : a ≠ ⊥) :
    IsPrincipalIdealRing (A ⧸ a) := by
  classical
  refine ⟨fun Q => ?_⟩
  let J : Ideal A := Q.comap (Ideal.Quotient.mk a)
  have haJ : a ≤ J := by
    intro x hx
    change Ideal.Quotient.mk a x ∈ Q
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq haJ (by simpa using ha)
  have hQ : J.map (Ideal.Quotient.mk a) = Q := by
    simpa [J] using Ideal.map_comap_of_surjective (Ideal.Quotient.mk a)
      (Ideal.Quotient.mk_surjective) Q
  have hbot : a.map (Ideal.Quotient.mk a) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro y hy
    rcases (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective).mp hy with ⟨z, hz, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  refine ⟨Ideal.Quotient.mk a x, ?_⟩
  calc
    Q = J.map (Ideal.Quotient.mk a) := hQ.symm
    _ = (a ⊔ Ideal.span {x}).map (Ideal.Quotient.mk a) := by rw [hx]
    _ = Ideal.span {Ideal.Quotient.mk a x} := by simp [Ideal.map_sup, Ideal.map_span, hbot]

theorem statement_b (A : Type u) [CommRing A] [IsDedekindDomain A]
    (I : Ideal A) :
    ∃ x y : A, I = Ideal.span {x, y} := by
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, 0, by simp [hI]⟩
  obtain ⟨x, hxI, hx⟩ : ∃ x ∈ I, x ≠ 0 := by
    contrapose! hI
    exact (Submodule.eq_bot_iff I).mpr fun x hx => hI x hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_eq_span_pair hxI hx
  exact ⟨x, y, hy⟩

end AM_9_ex7

end AtiyahMacdonald_Ch9_Ex7
