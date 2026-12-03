/- @problem
id:          NT-0081
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex13
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex13.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/90
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════ [AM 5.13] transitivity of G on the fiber over 𝔭 (Ch 5, Ex 13) ═══════════ -/

namespace AM_5_ex13

/-- The set `P` of prime ideals of `A` whose contraction to `A^G` is `𝔭`. -/
def P (G A : Type*) [Group G] [CommRing A] [MulSemiringAction G A]
    (p : Ideal (FixedPoints.subring A G)) : Set (Ideal A) :=
  {q | q.IsPrime ∧ q.comap (FixedPoints.subring A G).subtype = p}

/-- **A&M, Ch 5, Ex 13, first part.** "In the situation of Exercise 12 [`G` a
finite group of automorphisms of a ring `A`, `A^G` the subring of
`G`-invariants], let `𝔭` be a prime ideal of `A^G`, and let `P` be the set of
prime ideals of `A` whose contraction is `𝔭`. Show that `G` acts transitively
on `P`."

`σ • q` is realized as the image ideal `q.map (MulSemiringAction.toRingHom G A σ)`. -/
theorem statement_a (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (p : Ideal (FixedPoints.subring A G))
    (hp : p.IsPrime) (q₁ q₂ : Ideal A) (h₁ : q₁ ∈ P G A p) (h₂ : q₂ ∈ P G A p) :
    ∃ σ : G, q₁.map (MulSemiringAction.toRingHom G A σ) = q₂ := by
  letI : Algebra (FixedPoints.subring A G) A := inferInstance
  letI : SMulCommClass G (FixedPoints.subring A G) A :=
    ⟨fun g x a => by
      change g • (x.1 * a) = x.1 * (g • a)
      rw [smul_mul', x.2 g]⟩
  letI : Algebra.IsInvariant (FixedPoints.subring A G) A G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hcontract : q₁.under (FixedPoints.subring A G) =
      q₂.under (FixedPoints.subring A G) := by
    change q₁.comap (FixedPoints.subring A G).subtype =
      q₂.comap (FixedPoints.subring A G).subtype
    exact h₁.2.trans h₂.2.symm
  letI : q₁.IsPrime := h₁.1
  letI : q₂.IsPrime := h₂.1
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (FixedPoints.subring A G) A G q₁ q₂ hcontract
  refine ⟨σ, ?_⟩
  simpa only [Ideal.pointwise_smul_def] using hσ.symm

/-- **A&M, Ch 5, Ex 13, second part.** "In particular, `P` is finite." -/
theorem statement_b (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (p : Ideal (FixedPoints.subring A G))
    (hp : p.IsPrime) :
    (P G A p).Finite := by
  classical
  letI : Algebra (FixedPoints.subring A G) A := inferInstance
  letI : SMulCommClass G (FixedPoints.subring A G) A :=
    ⟨fun g x a => by
      change g • (x.1 * a) = x.1 * (g • a)
      rw [smul_mul', x.2 g]⟩
  letI : Algebra.IsInvariant (FixedPoints.subring A G) A G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  letI : Algebra.IsIntegral (FixedPoints.subring A G) A :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subring A G) A G
  have hbot : (⊥ : Ideal A).comap (algebraMap (FixedPoints.subring A G) A) ≤ p := by
    rw [Algebra.algebraMap_ofSubring, Ideal.comap_bot_of_injective
      (f := (FixedPoints.subring A G).subtype)
      (FixedPoints.subring A G).subtype_injective]
    exact bot_le
  obtain ⟨q, hqbot, hqprime, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (R := FixedPoints.subring A G) (S := A) p (⊥ : Ideal A) hbot
  have hqP : q ∈ P G A p := by
    exact ⟨hqprime, hq⟩
  have hsub : P G A p ⊆ Set.range (fun σ : G =>
      q.map (MulSemiringAction.toRingHom G A σ)) := by
    intro r hr
    obtain ⟨σ, hσ⟩ := statement_a G A p hp q r hqP hr
    exact ⟨σ, hσ⟩
  exact (Set.finite_range fun σ : G =>
    q.map (MulSemiringAction.toRingHom G A σ)).subset hsub

end AM_5_ex13
