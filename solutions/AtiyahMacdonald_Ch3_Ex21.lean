/- @problem
id:          NT-0074
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex21
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex21.lean
status:      staging
targets:     statement_a, statement_a', statement_b, statement_b', statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/83
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════════ [AM 3.21] Spec(S⁻¹A) ↪ Spec A; compatibilities; fibres ═══════════════ -/

namespace AM_3_ex21

open PrimeSpectrum TensorProduct Topology

variable {A B : Type*} [CommRing A] [CommRing B]

/-- **A&M Ch 3, Ex 21(a) (first claim).** "Let `A` be a ring, `S` a multiplicatively
closed subset of `A`, and `φ : A → S⁻¹A` the canonical homomorphism.  Show that
`φ* : Spec(S⁻¹A) → Spec(A)` is a homeomorphism of `Spec(S⁻¹A)` onto its image in
`X = Spec(A)`."  (A continuous injection which is a homeomorphism onto its image is
exactly a topological embedding.) -/
theorem statement_a (S : Submonoid A) :
    IsEmbedding (PrimeSpectrum.comap (algebraMap A (Localization S))) := by
  exact PrimeSpectrum.localization_comap_isEmbedding (Localization S) S

/-- **A&M Ch 3, Ex 21(a) (second claim).** "In particular, if `f ∈ A`, the image of
`Spec(A_f)` in `X` is the basic open set `X_f`." -/
theorem statement_a' (f : A) :
    Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away f))) =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
  simpa using (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f)

/-- The induced homomorphism `S⁻¹f : S⁻¹A → S⁻¹B = f(S)⁻¹B` of A&M Ch 3, Ex 21(b). -/
noncomputable def inducedMap (S : Submonoid A) (f : A →+* B) :
    Localization S →+* Localization (S.map f) :=
  IsLocalization.map _ f S.le_comap_map

/-- **A&M Ch 3, Ex 21(b) (first claim).** "Let `f : A → B` be a ring homomorphism,
`X = Spec(A)`, `Y = Spec(B)`, `f* : Y → X` the associated mapping.  Identifying
`Spec(S⁻¹A)` with its canonical image `S⁻¹X` in `X`, and `Spec(S⁻¹B) (= Spec(f(S)⁻¹B))`
with its canonical image `S⁻¹Y` in `Y`, show that
`S⁻¹f* : Spec(S⁻¹B) → Spec(S⁻¹A)` is the restriction of `f*` to `S⁻¹Y`" —
i.e. the square of spectral maps commutes. -/
theorem statement_b (S : Submonoid A) (f : A →+* B) :
    PrimeSpectrum.comap (algebraMap A (Localization S)) ∘
        PrimeSpectrum.comap (inducedMap S f) =
      PrimeSpectrum.comap f ∘
        PrimeSpectrum.comap (algebraMap B (Localization (S.map f))) := by
  rw [← PrimeSpectrum.comap_comp, ← PrimeSpectrum.comap_comp]
  congr 1
  exact IsLocalization.map_comp (Q := Localization (S.map f)) (g := f) S.le_comap_map

/-- **A&M Ch 3, Ex 21(b) (second claim).** "… and that `S⁻¹Y = f*⁻¹(S⁻¹X)`." -/
theorem statement_b' (S : Submonoid A) (f : A →+* B) :
    Set.range (PrimeSpectrum.comap (algebraMap B (Localization (S.map f)))) =
      PrimeSpectrum.comap f ⁻¹'
        Set.range (PrimeSpectrum.comap (algebraMap A (Localization S))) := by
  rw [PrimeSpectrum.localization_comap_range (Localization (S.map f)) (S.map f),
    PrimeSpectrum.localization_comap_range (Localization S) S]
  ext q
  change Disjoint (S.map f : Set B) q.asIdeal ↔
    Disjoint (S : Set A) (q.comap f).asIdeal
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h a ha hqa
    exact h (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩) hqa
  · intro h b hb hqb
    rcases Submonoid.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact h ha hqb

/-- **A&M Ch 3, Ex 21(c).** "Let `𝔞` be an ideal of `A` and let `𝔟 = 𝔞ᵉ` be its
extension in `B`.  Let `f̄ : A/𝔞 → B/𝔟` be the homomorphism induced by `f`.  If
`Spec(A/𝔞)` is identified with its canonical image `V(𝔞)` in `X`, and `Spec(B/𝔟)`
with its image `V(𝔟)` in `Y`, show that `f̄*` is the restriction of `f*` to `V(𝔟)`" —
i.e. the square of spectral maps commutes.  Here `𝔟 = 𝔞.map f` and
`f̄ = Ideal.quotientMap (𝔞.map f) f`. -/
theorem statement_c (f : A →+* B) (𝔞 : Ideal A) :
    PrimeSpectrum.comap (Ideal.Quotient.mk 𝔞) ∘
        PrimeSpectrum.comap (Ideal.quotientMap (𝔞.map f) f Ideal.le_comap_map) =
      PrimeSpectrum.comap f ∘
        PrimeSpectrum.comap (Ideal.Quotient.mk (𝔞.map f)) := by
  rw [← PrimeSpectrum.comap_comp, ← PrimeSpectrum.comap_comp]
  congr 1

/-- **A&M Ch 3, Ex 21(d).** "Let `𝔭` be a prime ideal of `A`. … Deduce that the subspace
`f*⁻¹(𝔭)` of `Y` is naturally homeomorphic to
`Spec(B_𝔭/𝔭B_𝔭) = Spec(k(𝔭) ⊗_A B)`, where `k(𝔭)` is the residue field of the local
ring `A_𝔭`.  `Spec(k(𝔭) ⊗_A B)` is called the fiber of `f*` over `𝔭`."

Formalized with the tensor description of the fiber (`k(𝔭) = 𝔭.ResidueField`): the
natural map `Spec(k(𝔭) ⊗_A B) → Y` (spectral map of `B → k(𝔭) ⊗_A B`) is a topological
embedding whose range is exactly `f*⁻¹({𝔭})`; hence it is a homeomorphism onto the
fiber. -/
theorem statement_d [Algebra A B] (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsEmbedding (PrimeSpectrum.comap
        ((Algebra.TensorProduct.includeRight :
          B →ₐ[A] 𝔭.ResidueField ⊗[A] B) : B →+* 𝔭.ResidueField ⊗[A] B)) ∧
      Set.range (PrimeSpectrum.comap
          ((Algebra.TensorProduct.includeRight :
            B →ₐ[A] 𝔭.ResidueField ⊗[A] B) : B →+* 𝔭.ResidueField ⊗[A] B)) =
        PrimeSpectrum.comap (algebraMap A B) ⁻¹' {⟨𝔭, ‹_›⟩} := by
  let pSpec : PrimeSpectrum A := ⟨𝔭, inferInstance⟩
  let fiberHomeo := PrimeSpectrum.preimageHomeomorphFiber A B pSpec
  let g : B →+* 𝔭.ResidueField ⊗[A] B :=
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] 𝔭.ResidueField ⊗[A] B) : B →+* _)
  have hfun : PrimeSpectrum.comap g = fun q => (fiberHomeo.symm q).1 := by
    funext q
    rfl
  constructor
  · rw [hfun]
    exact IsEmbedding.subtypeVal.comp fiberHomeo.symm.isEmbedding
  · rw [hfun]
    ext q
    constructor
    · rintro ⟨r, rfl⟩
      exact (fiberHomeo.symm r).2
    · intro hq
      refine ⟨fiberHomeo ⟨q, ?_⟩, ?_⟩
      · simpa [pSpec] using hq
      · simp

end AM_3_ex21
