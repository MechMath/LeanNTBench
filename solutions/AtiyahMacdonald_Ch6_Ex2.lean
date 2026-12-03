import Mathlib



/- ═══════════ [AM 6.2] maximal condition on f.g. submodules ⟹ Noetherian
   (Ch 6, Ex 2) ═══════════ -/

namespace AM_6_ex2

/-- **A&M, Ch 6, Ex 2.** "Let `M` be an `A`-module. If every non-empty set of
finitely generated submodules of `M` has a maximal element, then `M` is
Noetherian." -/
theorem statement {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ S : Set (Submodule A M), S.Nonempty → (∀ N ∈ S, N.FG) →
      ∃ N ∈ S, ∀ N' ∈ S, N ≤ N' → N' = N) :
    IsNoetherian A M := by
  apply isNoetherian_def.mpr
  intro S
  let T : Set (Submodule A M) := {N | N.FG ∧ N ≤ S}
  have hne : T.Nonempty := by
    refine ⟨⊥, ?_⟩
    exact ⟨Submodule.fg_bot, bot_le⟩
  have hfg : ∀ N ∈ T, N.FG := by
    intro N hN
    exact hN.1
  obtain ⟨N, hNT, hmax⟩ := h T hne hfg
  have hNS : N ≤ S := hNT.2
  have hSN : S ≤ N := by
    intro x hx
    by_contra hxN
    let N' := N ⊔ Submodule.span A ({x} : Set M)
    have hN'fg : N'.FG :=
      Submodule.FG.sup hNT.1 (Submodule.fg_span (Set.finite_singleton x))
    have hN'le : N' ≤ S := by
      apply sup_le hNS
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hN'T : N' ∈ T := ⟨hN'fg, hN'le⟩
    have hEq := hmax N' hN'T le_sup_left
    apply hxN
    rw [← hEq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
  have hEq : N = S := le_antisymm hNS hSN
  rw [← hEq]
  exact hNT.1
end AM_6_ex2
