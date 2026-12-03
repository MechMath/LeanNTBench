import Mathlib

namespace NT9030ProofSupport

open NumberField
open scoped TensorProduct

theorem unramified_of_surjective_tensor
    (R A B C : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra.Unramified R A] [Algebra.Unramified R B]
    (f : A ⊗[R] B →ₐ[R] C) (hf : Function.Surjective f) :
    Algebra.Unramified R C := by
  letI : Algebra.Unramified R (A ⊗[R] B) :=
    Algebra.Unramified.comp R A (A ⊗[R] B)
  exact ⟨Algebra.FormallyUnramified.of_surjective f hf,
    Algebra.FiniteType.of_surjective f hf⟩

theorem unramified_sup
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (A B : Subalgebra R S)
    [Algebra.Unramified R A] [Algebra.Unramified R B] :
    Algebra.Unramified R ↥(A ⊔ B) := by
  exact unramified_of_surjective_tensor R A B ↥(A ⊔ B)
    (Subalgebra.mulMap' A B) (Subalgebra.mulMap'_surjective A B)

theorem unramified_finset_sup
    (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (A : ι → Subalgebra R S) (s : Finset ι)
    [∀ i, Algebra.Unramified R ↥(A i)] :
    Algebra.Unramified R ↥(s.sup A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hf : Function.Surjective (Algebra.ofId R ↥(⊥ : Subalgebra R S)) := by
        intro x
        obtain ⟨r, hr⟩ := Algebra.mem_bot.mp x.property
        exact ⟨r, Subtype.ext hr⟩
      have h : Algebra.Unramified R ↥(⊥ : Subalgebra R S) :=
        ⟨Algebra.FormallyUnramified.of_surjective (Algebra.ofId R _) hf,
          Algebra.FiniteType.of_surjective (Algebra.ofId R _) hf⟩
      simpa using h
  | @insert i s hi ih =>
      rw [Finset.sup_insert]
      exact unramified_sup R S (A i) (s.sup A)

theorem integrallyClosed_of_finite_unramified
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDomain S] [Module.Finite R S]
    [Algebra.Unramified R S] :
    IsIntegrallyClosed S := by
  letI : IsDedekindDomain S :=
    isDedekindDomain.of_formallyUnramified R S
  infer_instance

theorem isIntegralClosure_of_finite_unramified
    (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    [IsDedekindDomain R] [IsDomain S] [Module.Finite R S]
    [Algebra.Unramified R S] [IsFractionRing S K] :
    IsIntegralClosure S R K := by
  letI : IsIntegrallyClosed S := integrallyClosed_of_finite_unramified R S
  infer_instance

theorem dedekind_sup_of_finite_unramified
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDomain S]
    (A B : Subalgebra R S)
    [Module.Finite R A] [Module.Finite R B]
    [Algebra.Unramified R A] [Algebra.Unramified R B] :
    IsDedekindDomain ↥(A ⊔ B) := by
  letI : Module.Finite R ↥(A ⊔ B) := Subalgebra.finite_sup A B
  letI : Algebra.Unramified R ↥(A ⊔ B) := unramified_sup R S A B
  exact isDedekindDomain.of_formallyUnramified R ↥(A ⊔ B)

theorem unramified_sup_over_left
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (A B : Subalgebra R S) [Algebra.Unramified R B] :
    (letI : Algebra A ↥(A ⊔ B) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    Algebra.Unramified A ↥(A ⊔ B)) := by
  letI : Algebra A ↥(A ⊔ B) := (Subalgebra.inclusion le_sup_left).toAlgebra
  letI : IsScalarTower R A ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  let f : A ⊗[R] B →ₐ[A] ↥(A ⊔ B) :=
    { Subalgebra.mulMap' A B with
      commutes' := by
        intro a
        apply Subtype.ext
        simp [Algebra.TensorProduct.algebraMap_apply,
          Subalgebra.val_mulMap'_tmul]
        rfl }
  exact ⟨Algebra.FormallyUnramified.of_surjective f
      (Subalgebra.mulMap'_surjective A B),
    Algebra.FiniteType.of_surjective f (Subalgebra.mulMap'_surjective A B)⟩

theorem finite_sup_over_left
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (A B : Subalgebra R S) [Module.Finite R B] :
    (letI : Algebra A ↥(A ⊔ B) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    Module.Finite A ↥(A ⊔ B)) := by
  letI : Algebra A ↥(A ⊔ B) := (Subalgebra.inclusion le_sup_left).toAlgebra
  letI : IsScalarTower R A ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  let f : A ⊗[R] B →ₐ[A] ↥(A ⊔ B) :=
    { Subalgebra.mulMap' A B with
      commutes' := by
        intro a
        apply Subtype.ext
        simp [Algebra.TensorProduct.algebraMap_apply,
          Subalgebra.val_mulMap'_tmul]
        rfl }
  exact Module.Finite.of_surjective f.toLinearMap
    (Subalgebra.mulMap'_surjective A B)

theorem dedekind_sup_over_left
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] (A B : Subalgebra R S)
    [IsDedekindDomain A] [Module.Finite R B]
    [Algebra.Unramified R B] :
    IsDedekindDomain ↥(A ⊔ B) := by
  letI : Algebra A ↥(A ⊔ B) := (Subalgebra.inclusion le_sup_left).toAlgebra
  letI : Module.Finite A ↥(A ⊔ B) := finite_sup_over_left R S A B
  letI : Algebra.Unramified A ↥(A ⊔ B) := unramified_sup_over_left R S A B
  exact isDedekindDomain.of_formallyUnramified A ↥(A ⊔ B)

theorem integralClosure_sup_over_left
    (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [IsDomain S]
    (A B : Subalgebra R S)
    [IsDedekindDomain A] [Module.Finite R A] [Module.Finite R B]
    [Algebra.Unramified R B]
    [Algebra ↥(A ⊔ B) K] [Algebra R K]
    [IsScalarTower R ↥(A ⊔ B) K]
    [IsFractionRing ↥(A ⊔ B) K] :
    IsIntegralClosure ↥(A ⊔ B) R K := by
  letI : IsDedekindDomain ↥(A ⊔ B) := dedekind_sup_over_left R S A B
  letI : Module.Finite R ↥(A ⊔ B) := Subalgebra.finite_sup A B
  infer_instance

theorem isUnramifiedAt_of_discr_not_mem
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime]
    (h : (discr K : 𝓞 K) ∉ P) :
    Algebra.IsUnramifiedAt ℤ P := by
  apply not_dvd_differentIdeal_iff.mp
  intro hdvd
  apply h
  exact Ideal.dvd_iff_le.mp hdvd
    (NumberField.discr_mem_differentIdeal (K := K) (𝒪 := 𝓞 K))

theorem unramified_away_discr
    (K : Type*) [Field K] [NumberField K] :
    Algebra.Unramified ℤ (Localization.Away (discr K : 𝓞 K)) := by
  have hU : ↑(PrimeSpectrum.basicOpen (discr K : 𝓞 K)) ⊆
      Algebra.unramifiedLocus ℤ (𝓞 K) := by
    intro P hP
    exact isUnramifiedAt_of_discr_not_mem K P.asIdeal
      ((PrimeSpectrum.mem_basicOpen _ _).mp hP)
  have hformal : Algebra.FormallyUnramified ℤ
      (Localization.Away (discr K : 𝓞 K)) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp hU
  exact ⟨hformal, inferInstance⟩

theorem isUnramifiedAt_of_discr_not_mem_under
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime]
    (h : discr K ∉ P.under ℤ) :
    Algebra.IsUnramifiedAt ℤ P := by
  apply isUnramifiedAt_of_discr_not_mem K P
  intro hmem
  exact h (by simpa [Ideal.under_def] using hmem)

theorem isUnramifiedAt_of_prime_not_dvd_discr
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (P : Ideal (𝓞 K)) [P.IsPrime]
    (hP : P.under ℤ = Ideal.span {(p : ℤ)})
    (hp : ¬ (p : ℤ) ∣ discr K) :
    Algebra.IsUnramifiedAt ℤ P := by
  apply isUnramifiedAt_of_discr_not_mem_under K P
  intro hmem
  apply hp
  exact Ideal.mem_span_singleton.mp (by simpa [hP] using hmem)

theorem isUnramifiedAt_conjugate_of_prime_not_dvd_discr
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃ₐ[ℚ] L) (p : ℕ) (P : Ideal (𝓞 L)) [P.IsPrime]
    (hP : P.under ℤ = Ideal.span {(p : ℤ)})
    (hp : ¬ (p : ℤ) ∣ discr K) :
    Algebra.IsUnramifiedAt ℤ P := by
  apply isUnramifiedAt_of_prime_not_dvd_discr L p P hP
  rw [← NumberField.discr_eq_discr_of_algEquiv K e]
  exact hp

theorem prime_not_dvd_one_discr
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (h : Int.gcd (discr K) (discr L) = 1)
    (p : ℕ) (hp : p.Prime) :
    (¬ (p : ℤ) ∣ discr K) ∨ (¬ (p : ℤ) ∣ discr L) := by
  have hc : IsCoprime (discr K) (discr L) :=
    Int.isCoprime_iff_gcd_eq_one.mpr h
  by_contra hboth
  push Not at hboth
  have hu : IsUnit (p : ℤ) := hc.isUnit_of_dvd' hboth.1 hboth.2
  have hpone : p = 1 := by
    have hi := Int.isUnit_iff_abs_eq.mp hu
    simpa using hi
  exact hp.ne_one hpone

end NT9030ProofSupport
