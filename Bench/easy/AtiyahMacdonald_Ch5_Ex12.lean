/- @problem
id:          NT-0080
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex12
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex12.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/89
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex12




/- ═══════════ [AM 5.12] invariants of a finite group action (Ch 5, Ex 12) ═══════════ -/

namespace AM_5_ex12

/-- **A&M, Ch 5, Ex 12, first part.** "Let `G` be a finite group of
automorphisms of a ring `A`, and let `A^G` denote the subring of
`G`-invariants, that is, of all `x ∈ A` such that `σ(x) = x` for all `σ ∈ G`.
Prove that `A` is integral over `A^G`."

`A^G` is `FixedPoints.subring A G`. -/
theorem statement_a (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] :
    Algebra.IsIntegral (FixedPoints.subring A G) A := by
  sorry

/-- `S^G = S ∩ A^G`, as a submonoid of the invariant subring `A^G`. -/
def SG (G A : Type*) [Group G] [CommRing A] [MulSemiringAction G A]
    (S : Submonoid A) : Submonoid (FixedPoints.subring A G) :=
  S.comap (FixedPoints.subring A G).subtype.toMonoidHom

/-- Given an action of `G` on `S⁻¹A` by ring automorphisms (presented as a
monoid homomorphism `act : G →* RingAut (S⁻¹A)`), the subring `(S⁻¹A)^G` of
`G`-invariants. -/
def fixedLoc {G A : Type*} [Group G] [CommRing A] (S : Submonoid A)
    (act : G →* RingAut (Localization S)) : Subring (Localization S) :=
  ⨅ σ : G, RingHom.eqLocus (act σ : Localization S →+* Localization S)
    (RingHom.id (Localization S))

/-- **A&M, Ch 5, Ex 12, second part.** "Let `S` be a multiplicatively closed
subset of `A` such that `σ(S) ⊆ S` for all `σ ∈ G`, and let `S^G = S ∩ A^G`.
Show that the action of `G` on `A` extends to an action on `S⁻¹A`, and that
`(S^G)⁻¹A^G ≅ (S⁻¹A)^G`."

The extension is an `act : G →* RingAut (S⁻¹A)` compatible with the canonical
map `A → S⁻¹A` (this pins `act` uniquely); the isomorphism
`(S^G)⁻¹A^G ≅ (S⁻¹A)^G` is required to commute with the canonical maps from
`A^G`, i.e. it is the canonical one. -/
theorem statement_b (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    ∃ act : G →* RingAut (Localization S),
      (∀ (σ : G) (a : A),
          act σ (algebraMap A (Localization S) a)
            = algebraMap A (Localization S) (σ • a)) ∧
      ∃ e : Localization (SG G A S) ≃+* fixedLoc S act,
        ∀ a : FixedPoints.subring A G,
          (fixedLoc S act).subtype
              (e (algebraMap (FixedPoints.subring A G)
                (Localization (SG G A S)) a))
            = algebraMap A (Localization S) (a : A) := by
  sorry

end AM_5_ex12

end AtiyahMacdonald_Ch5_Ex12
