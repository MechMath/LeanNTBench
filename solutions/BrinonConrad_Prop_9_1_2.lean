import Mathlib

namespace PAdicHodge.Section09

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Bcris
section BrinonConrad_9_1_2

theorem prop_9_1_2 {p : ℕ} [Fact p.Prime]
    (Acris : Type*) [CommRing Acris]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (act : G →* (Acris ≃+* Acris))
    [TopologicalSpace Acris]
    (htop : ∀ s : Set Acris, IsOpen s ↔
      ∀ x ∈ s, ∃ r : ℕ, 1 ≤ r ∧
        {y : Acris | y - x ∈ Ideal.span {(p : Acris) ^ r}} ⊆ s)
    (actQuot : ∀ r : ℕ, G →* ((Acris ⧸ Ideal.span {(p : Acris) ^ r}) ≃+*
        (Acris ⧸ Ideal.span {(p : Acris) ^ r})))
    (hcompat : ∀ (r : ℕ) (g : G) (a : Acris),
      actQuot r g (Ideal.Quotient.mk (Ideal.span {(p : Acris) ^ r}) a) =
        Ideal.Quotient.mk (Ideal.span {(p : Acris) ^ r}) (act g a)) :
      Continuous (fun gx : G × Acris => act gx.1 gx.2) ↔
        (∀ r : ℕ, 1 ≤ r → ∀ x : Acris ⧸ Ideal.span {(p : Acris) ^ r},
          IsOpen {g : G | actQuot r g x = x}) := by
  let I (r : ℕ) : Ideal Acris := Ideal.span {(p : Acris) ^ r}
  have hball (r : ℕ) (hr : 1 ≤ r) (a : Acris) :
      IsOpen {y : Acris | y - a ∈ I r} := by
    apply (htop _).2
    intro y hy
    refine ⟨r, hr, ?_⟩
    intro z hz
    change z - a ∈ I r
    have := (I r).add_mem hz hy
    convert this using 1 <;> abel
  constructor
  · intro hcont r hr x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have horbit : Continuous (fun g : G => act g a) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    have heq :
        {g : G | actQuot r g (Ideal.Quotient.mk (I r) a) =
            Ideal.Quotient.mk (I r) a} =
          {g : G | act g a - a ∈ I r} := by
      ext g
      change actQuot r g (Ideal.Quotient.mk (I r) a) =
          Ideal.Quotient.mk (I r) a ↔ act g a - a ∈ I r
      rw [hcompat r g a, Ideal.Quotient.eq]
    rw [heq]
    exact horbit.isOpen_preimage _ (hball r hr a)
  · intro hopen
    rw [continuous_def]
    intro s hs
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    let g₀ := x.1
    let a₀ := x.2
    let y₀ := act g₀ a₀
    obtain ⟨r, hr, hsub⟩ := (htop s).mp hs y₀ hx
    let π : Acris →+* Acris ⧸ I r := Ideal.Quotient.mk (I r)
    let H : Set G := {g | actQuot r g (π y₀) = π y₀}
    have hH : IsOpen H := hopen r hr (π y₀)
    let V : Set G := {g | g * g₀⁻¹ ∈ H}
    have hV : IsOpen V := by
      exact (continuous_id.mul continuous_const).isOpen_preimage H hH
    have hg₀ : g₀ ∈ V := by
      change actQuot r (g₀ * g₀⁻¹) (π y₀) = π y₀
      simp [H]
    have hW : IsOpen {a : Acris | a - a₀ ∈ I r} := hball r hr a₀
    have ha₀ : a₀ ∈ {a : Acris | a - a₀ ∈ I r} := by simp
    have hprod : IsOpen (V ×ˢ {a : Acris | a - a₀ ∈ I r}) := hV.prod hW
    have hprodmem : (V ×ˢ {a : Acris | a - a₀ ∈ I r}) ∈ nhds x :=
      IsOpen.mem_nhds hprod ⟨hg₀, ha₀⟩
    have hsubprod : V ×ˢ {a : Acris | a - a₀ ∈ I r} ⊆
        (fun gx : G × Acris => act gx.1 gx.2) ⁻¹' s := by
      rintro ⟨g, a⟩ ⟨hg, ha⟩
      have haI : a - a₀ ∈ I r := ha
      have hnear : act g a - act g a₀ ∈ I r := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp haI
        rw [← map_sub, hc, map_mul]
        convert (Ideal.mem_span_singleton.mpr ⟨act g c, by simp⟩ :
          (p : Acris) ^ r * act g c ∈ I r) using 1
        simp
      have hstab : act g a₀ - y₀ ∈ I r := by
        have hq := hg
        change actQuot r (g * g₀⁻¹) (π y₀) = π y₀ at hq
        rw [hcompat r (g * g₀⁻¹) y₀] at hq
        rw [Ideal.Quotient.eq] at hq
        have haction : act (g * g₀⁻¹) y₀ = act g a₀ := by
          calc
            act (g * g₀⁻¹) y₀ = (act g) ((act g₀)⁻¹ y₀) := by
              rw [map_mul, map_inv]
              rfl
            _ = act g a₀ := by simp [y₀]
        rw [← haction]
        exact hq
      have htotal : act g a - y₀ ∈ I r := by
        have := (I r).add_mem hnear hstab
        convert this using 1 <;> dsimp [y₀] <;> abel
      apply hsub
      exact htotal
    exact Filter.mem_of_superset hprodmem hsubprod

end BrinonConrad_9_1_2
end Bcris
end PAdicHodge.Section09
