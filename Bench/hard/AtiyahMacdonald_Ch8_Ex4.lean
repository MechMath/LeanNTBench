/- @problem
id:          NT-0105
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch8_Ex4.lean
status:      in-review
targets:     statement_ab, statement_bc, statement_cd, statement_question
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/114
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch8_Ex4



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
  sorry

/-- **A&M, Chapter 8, Exercise 4, (b) ⟺ (c).** The fibres of `f*` are discrete
subspaces of `Spec(B)` if and only if, for each prime ideal `𝔭` of `A`, the
ring `B ⊗_A k(𝔭)` is a finite `k(𝔭)`-algebra. -/
theorem statement_bc (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] :
    (∀ p : PrimeSpectrum A,
        DiscreteTopology
          (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} : Set (PrimeSpectrum B))) ↔
      ∀ (p : Ideal A) [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B) := by
  sorry

/-- **A&M, Chapter 8, Exercise 4, (c) ⇒ (d).** If, for each prime ideal `𝔭` of
`A`, the ring `B ⊗_A k(𝔭)` is a finite `k(𝔭)`-algebra, then the fibres of `f*`
are finite. -/
theorem statement_cd (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B]
    (hc : ∀ (p : Ideal A) [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B)) :
    ∀ p : PrimeSpectrum A,
      (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite := by
  sorry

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
  sorry

end AM_8_ex4

end AtiyahMacdonald_Ch8_Ex4
