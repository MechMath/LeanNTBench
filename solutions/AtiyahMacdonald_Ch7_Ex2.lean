import Mathlib



/- ═══════════ [AM 7.2] nilpotency in A[[x]] over a Noetherian ring
   (Ch 7, Ex 2) ═══════════ -/
namespace AM_7_ex2

/-- **A&M, Ch 7, Ex 2.** "Let `A` be a Noetherian ring and let
`f = Σ_{n=0}^∞ aₙ xⁿ ∈ A[[x]]`. Prove that `f` is nilpotent if and only if each
`aₙ` is nilpotent." -/
theorem statement {A : Type*} [CommRing A] [IsNoetherianRing A]
    (f : PowerSeries A) :
    IsNilpotent f ↔ ∀ n : ℕ, IsNilpotent (PowerSeries.coeff n f) := by
  classical
  constructor
  · intro hf n
    rw [nilpotent_iff_mem_prime]
    intro P hP
    letI : P.IsPrime := hP
    letI : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
    have hmap : IsNilpotent (PowerSeries.map (Ideal.Quotient.mk P) f) :=
      IsNilpotent.map hf (PowerSeries.map (Ideal.Quotient.mk P))
    have hz : PowerSeries.map (Ideal.Quotient.mk P) f = 0 := by
      exact (isNilpotent_iff_eq_zero).mp hmap
    have hc : Ideal.Quotient.mk P (PowerSeries.coeff n f) = 0 := by
      calc
        Ideal.Quotient.mk P (PowerSeries.coeff n f) =
            PowerSeries.coeff n (PowerSeries.map (Ideal.Quotient.mk P) f) := by simp
        _ = 0 := congrArg (PowerSeries.coeff n) hz
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hc
  · intro h
    obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical A
    let N : Ideal A := nilradical A
    have hcoeffN : ∀ m, PowerSeries.coeff m f ∈ N := fun m => h m
    have hcoeff : ∀ m, PowerSeries.coeff m (f ^ k) ∈ N ^ k := by
      intro m
      rw [PowerSeries.coeff_pow]
      apply Ideal.sum_mem (N ^ k)
      intro l hl
      have hp : (∏ i ∈ Finset.range k, PowerSeries.coeff (l i) f) ∈
          ∏ i ∈ Finset.range k, N := by
        apply Ideal.prod_mem_prod
        intro i hi
        exact hcoeffN (l i)
      simpa [Finset.prod_const, Finset.card_range] using hp
    have hpow : f ^ k = 0 := by
      apply PowerSeries.ext
      intro m
      have hm := hcoeff m
      rw [hk] at hm
      exact Ideal.mem_bot.mp hm
    exact ⟨k, hpow⟩
end AM_7_ex2
