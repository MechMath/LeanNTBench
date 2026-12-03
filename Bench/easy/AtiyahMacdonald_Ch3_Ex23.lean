/- @problem
id:          NT-0075
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex23.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/84
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch3_Ex23




/- ═══════════════ [AM 3.23] the presheaf A(U) = A_f on basic open sets ═══════════════ -/

namespace AM_3_ex23

open PrimeSpectrum

variable {A : Type*} [CommRing A]

/-- **A&M Ch 3, Ex 23(a).** "If `U = X_f`, show that the ring `A(U) = A_f` depends only
on `U` and not on `f`": if `X_f = X_g` then `A_f` and `A_g` are canonically isomorphic
`A`-algebras. -/
theorem statement_a (f g : A)
    (h : PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen g) :
    Nonempty (Localization.Away f ≃ₐ[A] Localization.Away g) := by
  sorry

/-- **A&M Ch 3, Ex 23(b).** "Let `U' = X_g` be another basic open set such that
`U' ⊆ U`.  Show that there is an equation of the form `gⁿ = uf` for some integer `n > 0`
and some `u ∈ A`, and use this to define a homomorphism `ρ : A(U) → A(U')` (i.e.
`A_f → A_g`) by mapping `a/fᵐ` to `auᵐ/gᵐⁿ`.  Show that `ρ` depends only on `U` and
`U'`."

Formalized as: (i) the equation `gⁿ = uf` exists; (ii) there is a (restriction)
homomorphism `ρ : A_f → A_g` compatible with the canonical maps from `A`, it is the
unique such homomorphism ("depends only on `U` and `U'`"), and it satisfies the book's
formula `ρ(a/fᵐ) = auᵐ/gᵐⁿ` for every equation `gⁿ = uf`. -/
theorem statement_b (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    (∃ (n : ℕ) (u : A), 0 < n ∧ g ^ n = u * f) ∧
    ∃ ρ : Localization.Away f →+* Localization.Away g,
      ρ.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) ∧
      (∀ ρ' : Localization.Away f →+* Localization.Away g,
        ρ'.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) → ρ' = ρ) ∧
      ∀ (n : ℕ) (u : A), g ^ n = u * f →
        ∀ (a : A) (m : ℕ),
          ρ (Localization.mk a ⟨f ^ m, pow_mem (Submonoid.mem_powers f) m⟩) =
            Localization.mk (a * u ^ m)
              ⟨g ^ (m * n), pow_mem (Submonoid.mem_powers g) (m * n)⟩ := by
  sorry

/-- **A&M Ch 3, Ex 23(c).** "If `U = U'`, then `ρ` is the identity map."  With
`U = U' = X_f` (same presentation), any restriction homomorphism — i.e. any ring
homomorphism `A_f → A_f` compatible with the canonical maps from `A` — is the
identity. -/
theorem statement_c (f : A) (ρ : Localization.Away f →+* Localization.Away f)
    (hρ : ρ.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away f)) :
    ρ = RingHom.id (Localization.Away f) := by
  sorry

/-- **A&M Ch 3, Ex 23(d).** "If `U ⊇ U' ⊇ U''` are basic open sets in `X`, show that
the diagram `A(U) → A(U'')`, factoring through `A(U')` (in which the arrows are
restriction homomorphisms), is commutative": with `U = X_f ⊇ U' = X_g ⊇ U'' = X_k`,
the composite of the restriction homomorphisms `A_f → A_g → A_k` equals the restriction
homomorphism `A_f → A_k`. -/
theorem statement_d (f g k : A)
    (hgf : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (hkg : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen g)
    (ρ₁ : Localization.Away f →+* Localization.Away g)
    (ρ₂ : Localization.Away g →+* Localization.Away k)
    (ρ₃ : Localization.Away f →+* Localization.Away k)
    (h₁ : ρ₁.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away g))
    (h₂ : ρ₂.comp (algebraMap A (Localization.Away g)) =
      algebraMap A (Localization.Away k))
    (h₃ : ρ₃.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away k)) :
    ρ₂.comp ρ₁ = ρ₃ := by
  sorry

/-- The canonical map `A(U) = A_f → A_𝔭` for a point `x = 𝔭 ∈ U = X_f` (i.e. `f ∉ 𝔭`);
this is the cocone map to the stalk in Ex 23(e). -/
noncomputable def toStalk (𝔭 : Ideal A) [𝔭.IsPrime] (f : A) (hf : f ∉ 𝔭) :
    Localization.Away f →+* Localization.AtPrime 𝔭 :=
  Localization.awayLift (algebraMap A (Localization.AtPrime 𝔭)) f
    (IsLocalization.map_units (M := 𝔭.primeCompl) (Localization.AtPrime 𝔭) ⟨f, hf⟩)

/-- **A&M Ch 3, Ex 23(e).** "Let `x (= 𝔭)` be a point of `X`.  Show that
`lim_{U ∋ x} A(U) ≅ A_𝔭`."

Formalized by the concrete universal property of the direct limit of the rings
`A(U) = A_f` over the basic open sets `U = X_f ∋ x` (i.e. `f ∉ 𝔭`), with cocone maps
`toStalk 𝔭 f hf : A_f → A_𝔭`:
1. (cocone compatibility) the maps `toStalk` commute with all restriction
   homomorphisms `A_f → A_g`;
2. (joint surjectivity) every element of `A_𝔭` comes from some `A_f` with `f ∉ 𝔭`;
3. (eventual equality) two elements of `A_f` with the same image in `A_𝔭` are
   identified by some restriction homomorphism `A_f → A_g` with `𝔭 ∈ X_g ⊆ X_f`.
Together these say precisely that `A_𝔭` is the direct limit `lim_{U ∋ x} A(U)`. -/
theorem statement_e (𝔭 : Ideal A) [𝔭.IsPrime] :
    (∀ (f g : A) (hf : f ∉ 𝔭) (hg : g ∉ 𝔭)
        (ρ : Localization.Away f →+* Localization.Away g),
        ρ.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) →
        (toStalk 𝔭 g hg).comp ρ = toStalk 𝔭 f hf) ∧
    (∀ y : Localization.AtPrime 𝔭,
        ∃ (f : A) (hf : f ∉ 𝔭) (z : Localization.Away f), toStalk 𝔭 f hf z = y) ∧
    ∀ (f : A) (hf : f ∉ 𝔭) (z w : Localization.Away f),
      toStalk 𝔭 f hf z = toStalk 𝔭 f hf w →
      ∃ (g : A) (hg : g ∉ 𝔭) (ρ : Localization.Away f →+* Localization.Away g),
        PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f ∧
        ρ.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) ∧
        ρ z = ρ w := by
  sorry

end AM_3_ex23

end AtiyahMacdonald_Ch3_Ex23
