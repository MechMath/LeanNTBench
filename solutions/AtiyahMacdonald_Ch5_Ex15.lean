/- @problem
id:          NT-0102
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch5_Ex15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/111
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

namespace AtiyahMacdonald_Ch5_Ex15




/- ═══════════ [AM 5.15] finiteness of the fibers of Spec(B) → Spec(A)
   (Ch 5, Ex 15) ═══════════ -/

namespace AM_5_ex15

open scoped Pointwise

section Helpers
variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra A L] [IsScalarTower A K L]

private lemma finite_galois_fiber [IsGalois K L] (p : Ideal A) [p.IsPrime] :
    (p.primesOver (integralClosure A L)).Finite := by
  classical
  let B := integralClosure A L
  letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  letI := IsIntegralClosure.MulSemiringAction A K L B
  letI := Algebra.isInvariant_of_isGalois A K L B
  letI : SMulCommClass (L ≃ₐ[K] L) A B := ⟨fun σ a b => by
    change (galRestrict A K L B σ) (a • b) = a • (galRestrict A K L B σ) b
    exact (galRestrict A K L B σ).toLinearMap.map_smul a b⟩
  have hinj : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap B L) hab
  obtain ⟨Q, _, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  haveI : Q.IsPrime := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  rw [← Algebra.IsInvariant.orbit_eq_primesOver A B (L ≃ₐ[K] L) p Q]
  exact Set.finite_range (fun σ : L ≃ₐ[K] L => σ • Q)

private lemma finite_fiber_descent {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    [Algebra.IsIntegral B C] (hinj : Function.Injective (algebraMap B C))
    (p : Ideal R) (hc : (p.primesOver C).Finite) : (p.primesOver B).Finite := by
  apply (hc.image (Ideal.comap (algebraMap B C))).subset
  intro q hq
  haveI : q.IsPrime := hq.1
  obtain ⟨t, _, ht, htq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal C)
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  refine ⟨t, ⟨ht, ?_⟩, htq⟩
  constructor
  calc
    p = q.under R := hq.2.over
    _ = (t.under B).under R := congrArg (Ideal.under R) htq.symm
    _ = t.under R := Ideal.under_under t

private lemma finite_separable_fiber [Algebra.IsSeparable K L] (p : Ideal A) [p.IsPrime] :
    (p.primesOver (integralClosure A L)).Finite := by
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  letI : Algebra A N := ((algebraMap K N).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A L N := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K N (algebraMap A K a) = algebraMap L N (algebraMap A L a)
    rw [IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply K L N]
  haveI : Algebra.IsSeparable K N := by
    rw [← le_separableClosure_iff]
    change (⨆ f : L →ₐ[K] AlgebraicClosure L, f.fieldRange) ≤ _
    refine iSup_le fun f x hx => ?_
    obtain ⟨y, rfl⟩ := hx
    exact mem_separableClosure_iff.mpr
      ((Algebra.IsSeparable.isSeparable K y).map f f.injective)
  haveI : IsGalois K N := ⟨⟩
  let f : integralClosure A L →ₐ[A] integralClosure A N :=
    (IsScalarTower.toAlgHom A L N).mapIntegralClosure
  letI : Algebra (integralClosure A L) (integralClosure A N) := f.toRingHom.toAlgebra
  letI : IsScalarTower A (integralClosure A L) (integralClosure A N) :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  letI : Algebra.IsIntegral (integralClosure A L) (integralClosure A N) :=
    Algebra.IsIntegral.tower_top A
  apply finite_fiber_descent (C := integralClosure A N) _ p (finite_galois_fiber A K N p)
  intro x y h
  apply Subtype.ext
  exact (algebraMap L N).injective (congrArg Subtype.val h)

end Helpers


/-- **A&M, Ch 5, Ex 15.** "Let `A`, `K` be as in Exercise 14 [`A` an integrally
closed domain and `K` its field of fractions], let `L` be any finite extension
field of `K`, and let `B` be the integral closure of `A` in `L`. Show that, if
`𝔭` is any prime ideal of `A`, then the set of prime ideals `𝔮` of `B` which
contract to `𝔭` is finite (in other words, that `Spec(B) → Spec(A)` has finite
fibers)." -/
theorem statement (A K L : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra A L] [IsScalarTower A K L]
    (p : Ideal A) (hp : p.IsPrime) :
    {q : Ideal (integralClosure A L) |
      q.IsPrime ∧ q.comap (algebraMap A (integralClosure A L)) = p}.Finite := by
  classical
  let S := separableClosure K L
  letI : Algebra A S := ((algebraMap K S).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A L a = algebraMap S L (algebraMap K S (algebraMap A K a))
    rw [← IsScalarTower.algebraMap_apply K S L, ← IsScalarTower.algebraMap_apply A K L]
  let f : integralClosure A S →ₐ[A] integralClosure A L :=
    (IsScalarTower.toAlgHom A S L).mapIntegralClosure
  letI : Algebra (integralClosure A S) (integralClosure A L) := f.toRingHom.toAlgebra
  letI : IsScalarTower A (integralClosure A S) (integralClosure A L) :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : p.IsPrime := hp
  have hfinite := finite_separable_fiber A K S p
  let T : Set (Ideal (integralClosure A L)) := p.primesOver (integralClosure A L)
  have himage : (Ideal.comap f.toRingHom '' T).Finite := by
    apply hfinite.subset
    rintro _ ⟨q, hq, rfl⟩
    haveI : q.IsPrime := hq.1
    refine ⟨Ideal.IsPrime.comap f.toRingHom, ?_⟩
    constructor
    exact hq.2.over.trans (Ideal.under_under q).symm
  have hinj : Set.InjOn (Ideal.comap f.toRingHom) T := by
    intro q hq q' hq' heq
    ext x
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S (ringExpChar S) (x : L)
    have hyint : IsIntegral A y := by
      apply (isIntegral_algebraMap_iff (algebraMap S L).injective).mp
      rw [hy]
      exact x.property.pow _
    let y' : integralClosure A S := ⟨y, hyint⟩
    have hy' : f y' = x ^ (ringExpChar S ^ n) := Subtype.ext hy
    rw [← hq.1.pow_mem_iff_mem (ringExpChar S ^ n) (pow_pos (expChar_pos S _) _),
      ← hq'.1.pow_mem_iff_mem (ringExpChar S ^ n) (pow_pos (expChar_pos S _) _), ← hy']
    change y' ∈ Ideal.comap f.toRingHom q ↔ y' ∈ Ideal.comap f.toRingHom q'
    rw [heq]
  have hf := himage.of_finite_image hinj
  apply hf.subset
  intro q hq
  exact ⟨hq.1, ⟨hq.2.symm⟩⟩

end AM_5_ex15

end AtiyahMacdonald_Ch5_Ex15
