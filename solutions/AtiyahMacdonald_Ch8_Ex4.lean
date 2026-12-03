/- @problem
id:          NT-0105
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch8_Ex4.lean
status:      staging
targets:     statement_ab, statement_bc, statement_cd, statement_question
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/114
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Topology TensorProduct

universe u


/- ═══════════════ AM 8.4 — finite type f: finite ⇒ discrete fibres ⟺ finite fibre algebras ⇒ finite fibres ═══════════════ -/

namespace AM_8_ex4

/-!
"Let `f : A → B` be a ring homomorphism of finite type. [Here
`f* : Spec(B) → Spec(A)` denotes the induced map on prime spectra.] Consider
the following statements: (a) `f` is finite; (b) the fibres of `f*` are
discrete subspaces of `Spec(B)`; (c) for each prime ideal `𝔭` of `A`, the ring
`B ⊗_A k(𝔭)` is a finite `k(𝔭)`-algebra (`k(𝔭)` is the residue field of
`A_𝔭`); (d) the fibres of `f*` are finite. Prove that
(a) ⇒ (b) ⟺ (c) ⇒ (d)."

Rendering: the ring homomorphism `f` is carried by an `Algebra A B` instance,
`f = algebraMap A B` (no loss of generality: any ring homomorphism `f` induces
`f.toAlgebra`). Then `f` finite is `Module.Finite A B`, `f` of finite type is
`Algebra.FiniteType A B`, `f*` is `PrimeSpectrum.comap (algebraMap A B)`,
`k(𝔭)` is `Ideal.ResidueField 𝔭` (the residue field of `Localization.AtPrime 𝔭`),
and `B ⊗_A k(𝔭)` is Mathlib's fiber `𝔭.Fiber B = 𝔭.ResidueField ⊗[A] B`
(tensor commuted; `k(𝔭) ⊗_A B ≅ B ⊗_A k(𝔭)`).
-/

/-- **A&M, Chapter 8, Exercise 4, (a) ⇒ (b).** If `f` is finite (and of finite
type), then the fibres of `f* : Spec(B) → Spec(A)` are discrete subspaces of
`Spec(B)`. -/
theorem statement_ab (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [Module.Finite A B] :
    ∀ p : PrimeSpectrum A,
      DiscreteTopology
        (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} : Set (PrimeSpectrum B)) := by
  intro p
  have : Algebra.QuasiFinite A B := inferInstance
  exact (isDiscrete_iff_discreteTopology).mp
    (Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton (R := A) (S := B) p)

/-- **A&M, Chapter 8, Exercise 4, (b) ⟺ (c).** The fibres of `f*` are discrete
subspaces of `Spec(B)` if and only if, for each prime ideal `𝔭` of `A`, the
ring `B ⊗_A k(𝔭)` is a finite `k(𝔭)`-algebra. -/
theorem statement_bc (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] :
    (∀ p : PrimeSpectrum A,
        DiscreteTopology
          (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} : Set (PrimeSpectrum B))) ↔
      ∀ (p : Ideal A) [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B) := by
  constructor
  · intro h
    have hfinite : ∀ p : PrimeSpectrum A,
        (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite := by
      intro p
      letI : DiscreteTopology
          (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} : Set (PrimeSpectrum B)) := h p
      letI : DiscreteTopology (PrimeSpectrum (p.asIdeal.Fiber B)) :=
        (PrimeSpectrum.preimageHomeomorphFiber A B p).discreteTopology
      have hfin : Finite (PrimeSpectrum (p.asIdeal.Fiber B)) := finite_of_compact_of_discrete
      exact (PrimeSpectrum.preimageEquivFiber A B p).finite_iff.mpr hfin
    letI : Algebra.QuasiFinite A B :=
      (Algebra.QuasiFinite.iff_finite_comap_preimage_singleton (R := A) (S := B)).2 hfinite
    intro p hp
    letI : p.IsPrime := hp
    exact Algebra.QuasiFinite.finite_fiber (R := A) (S := B) p
  · intro h p
    letI : Algebra.QuasiFinite A B := ⟨h⟩
    exact (isDiscrete_iff_discreteTopology).mp
      (Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton (R := A) (S := B) p)

/-- **A&M, Chapter 8, Exercise 4, (c) ⇒ (d).** If, for each prime ideal `𝔭` of
`A`, the ring `B ⊗_A k(𝔭)` is a finite `k(𝔭)`-algebra, then the fibres of `f*`
are finite. -/
theorem statement_cd (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B]
    (hc : ∀ (p : Ideal A) [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B)) :
    ∀ p : PrimeSpectrum A,
      (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite := by
  intro p
  letI : Algebra.QuasiFinite A B := ⟨fun q _ => hc q⟩
  exact Algebra.QuasiFinite.finite_comap_preimage_singleton (R := A) (S := B) p

/-- **A&M, Chapter 8, Exercise 4, final question.** "If `f` is integral and the
fibres of `f*` are finite, is `f` necessarily finite?"

The answer is NO, encoded as the negation of the universal statement (a
counterexample: `A = k[x]`, `B = A[y₁, y₂, …]/(yᵢyⱼ, x·yᵢ)` is integral over
`A` with `Spec(B) ≅ Spec(A)`, hence singleton fibres, but is not a finite
`A`-module). Note that finite type is *dropped* here (with it, integral would
trivially imply finite). -/
theorem statement_question :
    ¬ ∀ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B),
        Algebra.IsIntegral A B →
        (∀ p : PrimeSpectrum A,
          (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite) →
        Module.Finite A B := by
  intro h
  let A := ℚ
  let M := Polynomial ℚ
  let B := TrivSqZeroExt A M
  have hIntegral : Algebra.IsIntegral A B := by
    refine ⟨fun x => ?_⟩
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
    apply IsIntegral.add
    · simpa only [← TrivSqZeroExt.algebraMap_eq_inl] using
        (isIntegral_algebraMap (R := A) (A := B) (x := x.fst))
    · apply IsIntegral.of_pow (n := 2) (by decide)
      have hz : (TrivSqZeroExt.inr x.snd : B) ^ 2 = 0 := by
        rw [pow_two, TrivSqZeroExt.inr_mul_inr]
      rw [hz]
      simpa using isIntegral_algebraMap (R := A) (A := B) (x := (0 : A))
  have hSpec : Subsingleton (PrimeSpectrum B) := by
    let f : B →+* A := (TrivSqZeroExt.fstHom A A M).toRingHom
    let I : Ideal B := RingHom.ker f
    have hI : I.IsPrime := RingHom.ker_isPrime f
    have hq (q : PrimeSpectrum B) : q.asIdeal = I := by
      apply Ideal.ext
      intro x
      change x ∈ q.asIdeal ↔ x ∈ RingHom.ker f
      rw [RingHom.mem_ker]
      dsimp [f]
      change x ∈ q.asIdeal ↔ x.fst = 0
      constructor
      · intro hx
        by_contra hne
        have hn : (TrivSqZeroExt.inr x.snd : B) ∈ q.asIdeal := by
          apply q.2.mem_of_pow_mem 2
          rw [pow_two, TrivSqZeroExt.inr_mul_inr]
          exact q.asIdeal.zero_mem
        have hi : (TrivSqZeroExt.inl x.fst : B) ∈ q.asIdeal := by
          have hs := q.asIdeal.sub_mem hx hn
          rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x] at hs
          simpa using hs
        have hu : IsUnit (TrivSqZeroExt.inl x.fst : B) :=
          (TrivSqZeroExt.isUnit_inl_iff).2 (isUnit_iff_ne_zero.mpr hne)
        exact q.2.ne_top (q.asIdeal.eq_top_of_isUnit_mem hi hu)
      · intro hx
        have heq : x = (TrivSqZeroExt.inr x.snd : B) := by
          apply TrivSqZeroExt.ext
          · exact hx
          · rfl
        rw [heq]
        apply q.2.mem_of_pow_mem 2
        rw [pow_two, TrivSqZeroExt.inr_mul_inr]
        exact q.asIdeal.zero_mem
    refine ⟨fun q r => ?_⟩
    apply PrimeSpectrum.ext
    rw [hq q, hq r]
  have hne : Nonempty (PrimeSpectrum B) := by
    let f : B →+* A := (TrivSqZeroExt.fstHom A A M).toRingHom
    exact ⟨⟨RingHom.ker f, RingHom.ker_isPrime f⟩⟩
  letI : Subsingleton (PrimeSpectrum B) := hSpec
  letI : Nonempty (PrimeSpectrum B) := hne
  letI : Finite (PrimeSpectrum B) := Finite.of_subsingleton
  have hfib : ∀ p : PrimeSpectrum A,
      (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite := by
    intro p
    exact (Set.finite_univ : (Set.univ : Set (PrimeSpectrum B)).Finite).subset
      (Set.subset_univ _)
  have hnot : ¬ Module.Finite A B := by
    intro hfin
    haveI : Module.Finite A B := hfin
    have hm : Module.Finite A M :=
      Module.Finite.of_injective (TrivSqZeroExt.inrHom A M) TrivSqZeroExt.inr_injective
    exact Polynomial.not_finite hm
  exact hnot (h A B inferInstance inferInstance inferInstance hIntegral hfib)

end AM_8_ex4
