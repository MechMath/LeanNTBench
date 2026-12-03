import Mathlib


universe u


/- ═══════════════ AM 9.4 — local domain, 𝔪 principal, ⋂𝔪ⁿ = 0 ⇒ DVR ═══════════════ -/

namespace AM_9_ex4

/-- **A&M, Chapter 9, Exercise 4.** "Let `A` be a local domain which is not a
field and in which the maximal ideal `𝔪` is principal and `⋂_{n=1}^∞ 𝔪ⁿ = 0`.
Prove that `A` is a discrete valuation ring." -/
theorem statement (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
    (hA : ¬IsField A)
    (hprin : (IsLocalRing.maximalIdeal A).IsPrincipal)
    (hsep : (⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ (n + 1)) = ⊥) :
    IsDiscreteValuationRing A := by
  classical
  let m := IsLocalRing.maximalIdeal A
  obtain ⟨π, hgen : m = Ideal.span {π}⟩ := hprin
  have hmne : m ≠ ⊥ := by
    intro hm
    exact hA (IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by simpa [m] using hm))
  have hπne : π ≠ 0 := by
    intro hπ
    apply hmne
    rw [hgen, hπ, Ideal.span_singleton_eq_bot]
  have hπirr : Irreducible π :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπne (by simpa [m] using hgen)
  have hfact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization A := by
    refine ⟨π, hπirr, ?_⟩
    intro x hx
    have hex : ∃ j : ℕ, x ∉ m ^ j := by
      by_contra hn
      have hall : ∀ j : ℕ, x ∈ m ^ j := by
        intro j
        by_contra hj
        exact hn ⟨j, hj⟩
      have hinf : x ∈ ⨅ i : ℕ, m ^ (i + 1) := by
        rw [Ideal.mem_iInf]
        intro i
        exact hall (i + 1)
      have hbot : x ∈ (⊥ : Ideal A) := by
        rw [← hsep]
        simpa [m] using hinf
      exact hx (Ideal.mem_bot.mp hbot)
    let n := Nat.find hex
    have hnmem : x ∉ m ^ n := Nat.find_spec hex
    have hnpos : 0 < n := by
      by_contra hn0
      have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
      rw [hn0', pow_zero] at hnmem
      exact hnmem (by simp)
    have hprev : x ∈ m ^ (n - 1) := by
      by_contra hbad
      exact (Nat.find_min hex (by omega)) hbad
    have hprev' : x ∈ Ideal.span {π} ^ (n - 1) := by
      simpa [m, hgen] using hprev
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hprev'
    obtain ⟨y, hy⟩ := hprev'
    have hyout : y ∉ m := by
      intro hym
      have hyspan : y ∈ Ideal.span {π} := by simpa [m, hgen] using hym
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hyspan
      have hxin : x ∈ m ^ n := by
        rw [hgen, Ideal.span_singleton_pow]
        apply Ideal.mem_span_singleton'.mpr
        refine ⟨c, ?_⟩
        calc
          c * π ^ n = c * (π ^ (n - 1) * π) := by
            calc
              c * π ^ n = c * π ^ (n - 1 + 1) := by congr 2; omega
              _ = c * (π ^ (n - 1) * π) := by rw [pow_succ]
          _ = (c * π) * π ^ (n - 1) := by ring
          _ = y * π ^ (n - 1) := by rw [hc]
          _ = x := hy
      exact hnmem hxin
    have hyunit : IsUnit y := by
      by_contra hyu
      apply hyout
      apply (IsLocalRing.mem_maximalIdeal y).2
      simpa [nonunits] using hyu
    refine ⟨n - 1, ⟨hyunit.unit, ?_⟩⟩
    change π ^ (n - 1) * ↑hyunit.unit = x
    rw [hyunit.unit_spec, mul_comm]
    exact hy
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfact
end AM_9_ex4
