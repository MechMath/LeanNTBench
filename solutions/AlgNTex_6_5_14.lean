/- @problem
id:          NT-9030
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.14
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_14.lean
status:      accepted
targets:     algNTex_6_5_14
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/27 https://github.com/ahhwuhu/LeanANT/pull/145
reviewed_by: @Multramate @jjaassoonn
defects:
-/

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

theorem unramified_range_of_injective
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    [Algebra.Unramified R A]
    (f : A →ₐ[R] B) (hf : Function.Injective f) :
    Algebra.Unramified R f.range := by
  exact Algebra.Unramified.of_equiv (AlgEquiv.ofInjective f hf)

theorem finite_range_of_finite
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    [Module.Finite R A]
    (f : A →ₐ[R] B) : Module.Finite R f.range := by
  exact Module.Finite.range f.toLinearMap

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

theorem finite_finset_sup
    (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (A : ι → Subalgebra R S) (s : Finset ι)
    [∀ i, Module.Finite R ↥(A i)] :
    Module.Finite R ↥(s.sup A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inferInstance : Module.Finite R ↥(⊥ : Subalgebra R S))
  | @insert i s hi ih =>
      rw [Finset.sup_insert]
      exact Subalgebra.finite_sup (A i) (s.sup A)

theorem dedekind_finset_sup
    (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDomain S]
    (A : ι → Subalgebra R S) (s : Finset ι)
    [∀ i, Module.Finite R ↥(A i)]
    [∀ i, Algebra.Unramified R ↥(A i)] :
    IsDedekindDomain ↥(s.sup A) := by
  letI : Module.Finite R ↥(s.sup A) := finite_finset_sup R S ι A s
  letI : Algebra.Unramified R ↥(s.sup A) := unramified_finset_sup R S ι A s
  exact isDedekindDomain.of_formallyUnramified R ↥(s.sup A)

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

theorem unramified_of_localized_finite
    (R S R' S' : Type*) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R S']
    [Algebra R' S'] [Algebra S S']
    [IsScalarTower R R' S'] [IsScalarTower R S S']
    (M : Submonoid R)
    [IsLocalization M R']
    [IsLocalization (Algebra.algebraMapSubmonoid S M) S']
    [Module.Finite R S] [Algebra.Unramified R S'] :
    Algebra.Unramified R' S' := by
  letI : Module.Finite R' S' := Module.Finite.of_isLocalization R S M
  exact ⟨Algebra.FormallyUnramified.of_restrictScalars R R' S',
    inferInstance⟩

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

theorem unramified_over_localized_integer_away_discr
    (K : Type*) [Field K] [NumberField K] :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    Algebra.Unramified (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K))) := by
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  let hTower : @IsScalarTower ℤ (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := Localization.Away (discr K : ℤ))
      (A := Localization.Away (discr K : 𝓞 K)) (by ext; simp)
  let hTower' : @IsScalarTower ℤ (𝓞 K)
      (Localization.Away (discr K : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := 𝓞 K)
      (A := Localization.Away (discr K : 𝓞 K)) (by ext; simp)
  haveI : IsLocalization
      (Algebra.algebraMapSubmonoid (𝓞 K) (Submonoid.powers (discr K : ℤ)))
      (Localization.Away (discr K : 𝓞 K)) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    change IsLocalization (Submonoid.powers (discr K : 𝓞 K)) _
    infer_instance
  exact @unramified_of_localized_finite ℤ (𝓞 K)
    (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K))
    _ _ _ _ _ _ _ _ _ hTower hTower'
    (Submonoid.powers (discr K : ℤ)) _ _ _ (unramified_away_discr K)

theorem dedekind_localized_integer_away_discr
    (K : Type*) [Field K] [NumberField K] :
    IsDedekindDomain (Localization.Away (discr K : ℤ)) := by
  have hM : Submonoid.powers (discr K : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (NumberField.discr_ne_zero K)
  letI : IsDomain (Localization.Away (discr K : ℤ)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  exact IsLocalization.isDedekindDomain ℤ
    hM
    (Localization.Away (discr K : ℤ))

theorem finite_over_localized_integer_away_discr
    (K : Type*) [Field K] [NumberField K] :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    Module.Finite (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K))) := by
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  let hTower : @IsScalarTower ℤ (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := Localization.Away (discr K : ℤ))
      (A := Localization.Away (discr K : 𝓞 K)) (by ext; simp)
  let hTower' : @IsScalarTower ℤ (𝓞 K)
      (Localization.Away (discr K : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := 𝓞 K)
      (A := Localization.Away (discr K : 𝓞 K)) (by ext; simp)
  haveI : IsLocalization
      (Algebra.algebraMapSubmonoid (𝓞 K) (Submonoid.powers (discr K : ℤ)))
      (Localization.Away (discr K : 𝓞 K)) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    change IsLocalization (Submonoid.powers (discr K : 𝓞 K)) _
    infer_instance
  exact @Module.Finite.of_isLocalization ℤ (𝓞 K)
    (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K))
    _ _ _ _ _ _ _ _ _ hTower' hTower
    (Submonoid.powers (discr K : ℤ)) _ _ _

theorem fractionRing_localized_away_discr
    (K : Type*) [Field K] [NumberField K] :
    (letI : Algebra (Localization.Away (discr K : 𝓞 K)) K :=
      (Localization.awayLift (algebraMap (𝓞 K) K) (discr K : 𝓞 K)
        (IsUnit.mk0 _ (by
          rw [← RingOfIntegers.coe_eq_algebraMap]
          exact_mod_cast NumberField.discr_ne_zero K))).toAlgebra
    IsFractionRing (Localization.Away (discr K : 𝓞 K)) K) := by
  have hd : (discr K : 𝓞 K) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  have hu : IsUnit ((algebraMap (𝓞 K) K) (discr K : 𝓞 K)) :=
    IsUnit.mk0 _ (by
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact_mod_cast NumberField.discr_ne_zero K)
  letI : Algebra (Localization.Away (discr K : 𝓞 K)) K :=
    (Localization.awayLift (algebraMap (𝓞 K) K) (discr K : 𝓞 K) hu).toAlgebra
  letI : IsScalarTower (𝓞 K) (Localization.Away (discr K : 𝓞 K)) K :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap (𝓞 K) K) x =
        Localization.awayLift (algebraMap (𝓞 K) K) (discr K : 𝓞 K) hu
          (algebraMap (𝓞 K) (Localization.Away (discr K : 𝓞 K)) x)
      simp [Localization.awayLift])
  exact IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers (discr K : 𝓞 K))
    (Localization.Away (discr K : 𝓞 K)) K
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)

noncomputable def awayIntegersToField
    (E : Type*) [Field E] [NumberField E]
    (d : ℤ) (hd : d ≠ 0) : Localization.Away (d : 𝓞 E) →+* E := by
  have hu : IsUnit ((algebraMap (𝓞 E) E) (d : 𝓞 E)) :=
    IsUnit.mk0 _ (by
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact_mod_cast hd)
  exact Localization.awayLift (algebraMap (𝓞 E) E) (d : 𝓞 E) hu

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

theorem discr_fieldRange_algHom
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    discr f.fieldRange = discr K :=
  (NumberField.discr_eq_discr_of_algEquiv K
    (AlgEquiv.ofInjectiveField f)).symm

noncomputable def conjugateAwayMap
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    Localization.Away (discr K : 𝓞 K) →+*
      Localization.Away (discr K : 𝓞 E) := by
  let g : (𝓞 K) →+* (𝓞 E) := RingOfIntegers.mapRingHom f.toRingHom
  have hgd : g (discr K : 𝓞 K) = (discr K : 𝓞 E) := by
    apply RingOfIntegers.ext
    simp [g]
  haveI : IsLocalization.Away (g (discr K : 𝓞 K))
      (Localization.Away (discr K : 𝓞 E)) := by
    rw [hgd]
    infer_instance
  exact IsLocalization.Away.map
    (Localization.Away (discr K : 𝓞 K))
    (Localization.Away (discr K : 𝓞 E)) g (discr K : 𝓞 K)

theorem awayMap_injective_of_injective
    (R S : Type*) [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hf : Function.Injective f) :
    Function.Injective (Localization.awayMap f r) := by
  apply Localization.awayMap_injective_iff.mpr
  intro a ha
  exact ⟨0, by simpa using hf (by simpa using ha)⟩

theorem conjugateAwayMap_injective
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    Function.Injective (conjugateAwayMap K E f) := by
  let g : (𝓞 K) →+* (𝓞 E) := RingOfIntegers.mapRingHom f.toRingHom
  have hgd : g (discr K : 𝓞 K) = (discr K : 𝓞 E) := by
    apply RingOfIntegers.ext
    simp [g]
  have hg : Function.Injective g := by
    intro x y h
    apply RingOfIntegers.ext
    apply f.injective
    have hh := congrArg Subtype.val h
    exact hh
  haveI : IsLocalization.Away (g (discr K : 𝓞 K))
      (Localization.Away (discr K : 𝓞 E)) := by
    rw [hgd]
    infer_instance
  apply (IsLocalization.Away.map_injective_iff
    (Localization.Away (discr K : 𝓞 E)) g (discr K : 𝓞 K)).mpr
  intro a ha
  exact ⟨0, by simpa using hg (by simpa using ha)⟩

theorem conjugateAwayMap_commutes
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    (conjugateAwayMap K E f).comp
        (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)) =
      Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (discr K : ℤ))
  ext z
  simp [conjugateAwayMap, Localization.awayMap]

theorem awayIntegersToField_comp_conjugateAwayMap
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    ((awayIntegersToField E (discr K) (NumberField.discr_ne_zero K)).comp
      (conjugateAwayMap K E f)) =
      f.toRingHom.comp
        (awayIntegersToField K (discr K) (NumberField.discr_ne_zero K)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (discr K : 𝓞 K))
  ext x
  simp only [conjugateAwayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    awayIntegersToField, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, RingOfIntegers.mapRingHom_apply]

theorem conjugate_fieldRange_eq_closure_awayRange
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    f.toRingHom.fieldRange =
      Subfield.closure
        (((awayIntegersToField E (discr K) (NumberField.discr_ne_zero K)).comp
          (conjugateAwayMap K E f)).range) := by
  letI : Algebra (Localization.Away (discr K : 𝓞 K)) K :=
    (awayIntegersToField K (discr K) (NumberField.discr_ne_zero K)).toAlgebra
  haveI : IsFractionRing (Localization.Away (discr K : 𝓞 K)) K :=
    fractionRing_localized_away_discr K
  apply IsFractionRing.ringHom_fieldRange_eq_of_comp_eq
  exact (awayIntegersToField_comp_conjugateAwayMap K E f).symm

noncomputable def conjugateAwayAlgHom
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
    Localization.Away (discr K : 𝓞 K) →ₐ[Localization.Away (discr K : ℤ)]
      Localization.Away (discr K : 𝓞 E)) := by
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  exact { conjugateAwayMap K E f with
    commutes' := fun x =>
      RingHom.congr_fun (conjugateAwayMap_commutes K E f) x }

theorem conjugateAwayRange_finite_unramified
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f : K →ₐ[ℚ] E) :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
    Module.Finite (Localization.Away (discr K : ℤ))
      (conjugateAwayAlgHom K E f).range ∧
    Algebra.Unramified (Localization.Away (discr K : ℤ))
      (conjugateAwayAlgHom K E f).range) := by
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  letI : Module.Finite (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    finite_over_localized_integer_away_discr K
  letI : Algebra.Unramified (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    unramified_over_localized_integer_away_discr K
  exact ⟨finite_range_of_finite _ _ _ (conjugateAwayAlgHom K E f),
    unramified_range_of_injective _ _ _ (conjugateAwayAlgHom K E f)
      (conjugateAwayMap_injective K E f)⟩

theorem conjugateAwaySup_dedekind
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
    IsDedekindDomain ↥((Finset.univ : Finset (K →ₐ[ℚ] E)).sup
      (fun f => (conjugateAwayAlgHom K E f).range))) := by
  classical
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  letI : IsDedekindDomain (Localization.Away (discr K : ℤ)) :=
    dedekind_localized_integer_away_discr K
  have hd : (discr K : 𝓞 E) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  letI : IsDomain (Localization.Away (discr K : 𝓞 E)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  haveI (f : K →ₐ[ℚ] E) : Module.Finite
      (Localization.Away (discr K : ℤ))
      (conjugateAwayAlgHom K E f).range :=
    (conjugateAwayRange_finite_unramified K E f).1
  haveI (f : K →ₐ[ℚ] E) : Algebra.Unramified
      (Localization.Away (discr K : ℤ))
      (conjugateAwayAlgHom K E f).range :=
    (conjugateAwayRange_finite_unramified K E f).2
  exact dedekind_finset_sup
    (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E))
    (K →ₐ[ℚ] E)
    (fun f => (conjugateAwayAlgHom K E f).range) Finset.univ

theorem normalClosure_eq_closure_conjugateAwaySup
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] (f₀ : K →ₐ[ℚ] E) :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
    let S : Subalgebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Finset.univ : Finset (K →ₐ[ℚ] E)).sup
      (fun f => (conjugateAwayAlgHom K E f).range)
    (IntermediateField.normalClosure ℚ K E).toSubfield = Subfield.closure
      (Set.range (fun x : S =>
        awayIntegersToField E (discr K) (NumberField.discr_ne_zero K) x.val))) := by
  classical
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  let g := awayIntegersToField E (discr K) (NumberField.discr_ne_zero K)
  let S : Subalgebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Finset.univ : Finset (K →ₐ[ℚ] E)).sup
      (fun f => (conjugateAwayAlgHom K E f).range)
  have hbase (r : Localization.Away (discr K : ℤ)) :
      g (algebraMap (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) r) ∈
        (IntermediateField.normalClosure ℚ K E).toSubfield := by
    have hcomm := RingHom.congr_fun (conjugateAwayMap_commutes K E f₀) r
    change (conjugateAwayMap K E f₀)
      (algebraMap (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) r) =
      algebraMap (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) r at hcomm
    rw [← hcomm]
    have heq := RingHom.congr_fun
      (awayIntegersToField_comp_conjugateAwayMap K E f₀)
      (algebraMap (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) r)
    change g ((conjugateAwayMap K E f₀) _) = f₀ _ at heq
    rw [heq]
    exact f₀.fieldRange_le_normalClosure ⟨_, rfl⟩
  let T : Subalgebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    { carrier := {x | g x ∈ (IntermediateField.normalClosure ℚ K E).toSubfield}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change g x ∈ (IntermediateField.normalClosure ℚ K E).toSubfield at hx
        change g y ∈ (IntermediateField.normalClosure ℚ K E).toSubfield at hy
        change g (x + y) ∈ (IntermediateField.normalClosure ℚ K E).toSubfield
        simpa only [map_add] using add_mem hx hy
      mul_mem' := by
        intro x y hx hy
        change g x ∈ (IntermediateField.normalClosure ℚ K E).toSubfield at hx
        change g y ∈ (IntermediateField.normalClosure ℚ K E).toSubfield at hy
        change g (x * y) ∈ (IntermediateField.normalClosure ℚ K E).toSubfield
        simpa only [map_mul] using mul_mem hx hy
      algebraMap_mem' := hbase }
  have hS : S ≤ T := by
    unfold S
    apply Finset.sup_le
    intro f hf
    rintro x ⟨y, rfl⟩
    change g ((conjugateAwayMap K E f) y) ∈
      (IntermediateField.normalClosure ℚ K E).toSubfield
    have heq := RingHom.congr_fun
      (awayIntegersToField_comp_conjugateAwayMap K E f) y
    change g ((conjugateAwayMap K E f) y) = f _ at heq
    rw [heq]
    exact f.fieldRange_le_normalClosure ⟨_, rfl⟩
  apply le_antisymm
  · haveI : Nonempty (K →ₐ[ℚ] E) := ⟨f₀⟩
    rw [normalClosure_def,
      IntermediateField.iSup_toSubfield]
    apply iSup_le
    intro f
    change f.fieldRange.toSubfield ≤ _
    rw [AlgHom.fieldRange_toSubfield]
    change f.toRingHom.fieldRange ≤ _
    rw [conjugate_fieldRange_eq_closure_awayRange K E f]
    apply Subfield.closure_le.mpr
    rintro x ⟨y, rfl⟩
    apply Subfield.subset_closure
    have hle : (conjugateAwayAlgHom K E f).range ≤ S :=
      by
        change (conjugateAwayAlgHom K E f).range ≤
          (Finset.univ : Finset (K →ₐ[ℚ] E)).sup
            (fun f => (conjugateAwayAlgHom K E f).range)
        exact Finset.le_sup (f := fun f =>
          (conjugateAwayAlgHom K E f).range) (Finset.mem_univ f)
    have hmem : (conjugateAwayAlgHom K E f) y ∈ S := hle ⟨y, rfl⟩
    exact ⟨⟨_, hmem⟩, rfl⟩
  · apply Subfield.closure_le.mpr
    rintro x ⟨y, rfl⟩
    exact hS y.property

theorem finset_sup_isIntegral
    (R A ι : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (F : Finset ι) (S : ι → Subalgebra R A)
    (hS : ∀ i, Algebra.IsIntegral R (S i)) :
    Algebra.IsIntegral R (F.sup S : Subalgebra R A) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simpa using (inferInstance : Algebra.IsIntegral R (⊥ : Subalgebra R A))
  | @insert a F ha ih =>
      rw [Finset.sup_insert]
      exact Algebra.isIntegral_sup.mpr ⟨hS a, ih⟩

theorem conjugateAwaySup_isIntegral
    (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] :
    (letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ))
        (Localization.Away (discr K : 𝓞 E)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
    Algebra.IsIntegral (Localization.Away (discr K : ℤ))
      ((Finset.univ : Finset (K →ₐ[ℚ] E)).sup
        (fun f => (conjugateAwayAlgHom K E f).range) :
          Subalgebra (Localization.Away (discr K : ℤ))
            (Localization.Away (discr K : 𝓞 E)))) := by
  classical
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra (Localization.Away (discr K : ℤ))
      (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  apply finset_sup_isIntegral
  intro f
  letI : Module.Finite (Localization.Away (discr K : ℤ))
      (conjugateAwayAlgHom K E f).range :=
    (conjugateAwayRange_finite_unramified K E f).1
  exact Algebra.IsIntegral.of_finite _ _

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

theorem isFractionRing_subfield_of_closure_range
    (A F : Type*) [CommRing A] [Field F]
    (g : A →+* F) (hg : Function.Injective g)
    (T : Subfield F) (hclosure : Subfield.closure (g.range : Set F) = T) :
    (let hmem : ∀ a : A, g a ∈ T := fun a => by
      rw [← hclosure]
      exact Subfield.subset_closure ⟨a, rfl⟩
    let gT : A →+* T :=
      { toFun := fun a => ⟨g a, hmem a⟩
        map_one' := Subtype.ext g.map_one
        map_mul' := fun _ _ => Subtype.ext (g.map_mul _ _)
        map_zero' := Subtype.ext g.map_zero
        map_add' := fun _ _ => Subtype.ext (g.map_add _ _) }
    letI : Algebra A T := gT.toAlgebra
    IsFractionRing A T) := by
  let hmem : ∀ a : A, g a ∈ T := fun a => by
    rw [← hclosure]
    exact Subfield.subset_closure ⟨a, rfl⟩
  let gT : A →+* T :=
    { toFun := fun a => ⟨g a, hmem a⟩
      map_one' := Subtype.ext g.map_one
      map_mul' := fun _ _ => Subtype.ext (g.map_mul _ _)
      map_zero' := Subtype.ext g.map_zero
      map_add' := fun _ _ => Subtype.ext (g.map_add _ _) }
  letI : Algebra A T := gT.toAlgebra
  have hgT : Function.Injective gT := by
    intro a b h
    apply hg
    exact congrArg Subtype.val h
  letI : FaithfulSMul A T :=
    (faithfulSMul_iff_algebraMap_injective A T).mpr hgT
  apply IsFractionRing.of_field A T
  intro z
  have hz : (z : F) ∈ Subfield.closure (g.range : Set F) := by
    rw [hclosure]
    exact z.property
  obtain ⟨y, hy, w, hw, heq⟩ := Subfield.mem_closure_iff.mp hz
  have hle : Subring.closure (g.range : Set F) ≤ g.range :=
    Subring.closure_le.mpr (Set.Subset.refl _)
  obtain ⟨a, rfl⟩ := hle hy
  obtain ⟨b, rfl⟩ := hle hw
  refine ⟨a, b, Subtype.ext ?_⟩
  exact heq.symm

theorem fractionRing_localized_away_nonzero
    (E : Type*) [Field E] [NumberField E]
    (d : ℤ) (hd : d ≠ 0) :
    (letI : Algebra (Localization.Away (d : 𝓞 E)) E :=
      (awayIntegersToField E d hd).toAlgebra
    IsFractionRing (Localization.Away (d : 𝓞 E)) E) := by
  have hd' : (d : 𝓞 E) ≠ 0 := by exact_mod_cast hd
  have hu : IsUnit ((algebraMap (𝓞 E) E) (d : 𝓞 E)) :=
    IsUnit.mk0 _ (by
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact_mod_cast hd)
  letI : Algebra (Localization.Away (d : 𝓞 E)) E :=
    (awayIntegersToField E d hd).toAlgebra
  letI : IsScalarTower (𝓞 E) (Localization.Away (d : 𝓞 E)) E :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap (𝓞 E) E) x =
        Localization.awayLift (algebraMap (𝓞 E) E) (d : 𝓞 E) hu
          (algebraMap (𝓞 E) (Localization.Away (d : 𝓞 E)) x)
      simp [Localization.awayLift])
  exact IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers (d : 𝓞 E))
    (Localization.Away (d : 𝓞 E)) E
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd')


namespace NormalClosureTransport

noncomputable section

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]

local instance awayAlgebraK : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra

local instance awayAlgebraE : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra

noncomputable def awaySup : Subalgebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Finset.univ : Finset (K →ₐ[ℚ] E)).sup
    (fun f => (conjugateAwayAlgHom K E f).range)

end
end NormalClosureTransport

end NT9030ProofSupport

namespace NT9030ProofSupport.NormalClosureTransport
open NumberField
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
local instance awayAlgebraK' : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
local instance awayAlgebraE' : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra

def awaySupToField : awaySup K E →+* E :=
  (awayIntegersToField E (discr K) (NumberField.discr_ne_zero K)).comp (awaySup K E).val

theorem awaySupToField_injective : Function.Injective (awaySupToField K E) := by
  letI : Algebra (Localization.Away (discr K : 𝓞 E)) E :=
    (awayIntegersToField E (discr K) (NumberField.discr_ne_zero K)).toAlgebra
  letI : IsFractionRing (Localization.Away (discr K : 𝓞 E)) E :=
    fractionRing_localized_away_nonzero E (discr K) (NumberField.discr_ne_zero K)
  exact (IsFractionRing.injective _ E).comp Subtype.val_injective

theorem awaySupToField_closure (f₀ : K →ₐ[ℚ] E) :
    Subfield.closure (Set.range (awaySupToField K E)) =
      (IntermediateField.normalClosure ℚ K E).toSubfield := by
  exact (normalClosure_eq_closure_conjugateAwaySup K E f₀).symm

def awaySupToNormal (f₀ : K →ₐ[ℚ] E) :
    awaySup K E →+* (IntermediateField.normalClosure ℚ K E).toSubfield :=
  (awaySupToField K E).codRestrict _ (fun a => by
    rw [← awaySupToField_closure K E f₀]
    exact Subfield.subset_closure ⟨a, rfl⟩)

theorem awaySup_fractionRing (f₀ : K →ₐ[ℚ] E) :
    (letI : Algebra (awaySup K E) (IntermediateField.normalClosure ℚ K E).toSubfield :=
      (awaySupToNormal K E f₀).toAlgebra
    IsFractionRing (awaySup K E) (IntermediateField.normalClosure ℚ K E).toSubfield) := by
  letI : CommRing (awaySup K E) := inferInstance
  letI : Algebra (awaySup K E) (IntermediateField.normalClosure ℚ K E).toSubfield :=
    (awaySupToNormal K E f₀).toAlgebra
  have hg : Function.Injective (awaySupToNormal K E f₀) := by
    intro a b h
    apply awaySupToField_injective K E
    exact congrArg Subtype.val h
  letI : FaithfulSMul (awaySup K E) (IntermediateField.normalClosure ℚ K E).toSubfield :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  apply IsFractionRing.of_field (awaySup K E) (IntermediateField.normalClosure ℚ K E).toSubfield
  intro z
  have hz : (z : E) ∈ Subfield.closure (Set.range (awaySupToField K E)) := by
    rw [awaySupToField_closure K E f₀]
    exact z.property
  obtain ⟨y, hy, w, hw, heq⟩ := Subfield.mem_closure_iff.mp hz
  have hle : Subring.closure (Set.range (awaySupToField K E)) ≤
      ((awaySupToField K E).range : Subring E) := by
    apply Subring.closure_le.mpr
    intro x hx
    exact hx
  obtain ⟨a, ha⟩ := hle hy
  obtain ⟨b, hb⟩ := hle hw
  change awaySupToField K E a = y at ha
  change awaySupToField K E b = w at hb
  rw [← ha, ← hb] at heq
  refine ⟨a, b, Subtype.ext ?_⟩
  change (z : E) = awaySupToField K E a / awaySupToField K E b
  exact heq.symm
end
end NT9030ProofSupport.NormalClosureTransport

namespace NT9030ProofSupport.NormalClosureTransport
open NumberField
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
local instance awayAlgebraK2 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
local instance awayAlgebraE2 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra

theorem awaySup_integralClosure (f₀ : K →ₐ[ℚ] E) :
    (let S := awaySup K E
    let N := (IntermediateField.normalClosure ℚ K E).toSubfield
    letI : Algebra S N := (awaySupToNormal K E f₀).toAlgebra
    letI : Algebra (Localization.Away (discr K : ℤ)) N :=
      ((awaySupToNormal K E f₀).comp (algebraMap _ S)).toAlgebra
    IsIntegralClosure S (Localization.Away (discr K : ℤ)) N) := by
  classical
  let R := Localization.Away (discr K : ℤ)
  let S := awaySup K E
  let N := (IntermediateField.normalClosure ℚ K E).toSubfield
  letI : CommRing S := inferInstance
  letI : Algebra S N := (awaySupToNormal K E f₀).toAlgebra
  letI : Algebra R N :=
    ((awaySupToNormal K E f₀).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsFractionRing S N := awaySup_fractionRing K E f₀
  letI : IsDedekindDomain S := conjugateAwaySup_dedekind K E
  haveI (f : K →ₐ[ℚ] E) : Module.Finite R (conjugateAwayAlgHom K E f).range :=
    (conjugateAwayRange_finite_unramified K E f).1
  letI : Module.Finite R S := finite_finset_sup R _ _
    (fun f : K →ₐ[ℚ] E => (conjugateAwayAlgHom K E f).range) Finset.univ
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  exact IsIntegralClosure.of_isIntegrallyClosed S R N
end
end NT9030ProofSupport.NormalClosureTransport

namespace NT9030ProofSupport.NormalClosureTransport
open NumberField
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
local instance awayAlgebraK3 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
local instance awayAlgebraE3 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra

private theorem base_to_field :
    (awaySupToField K E).comp (algebraMap _ (awaySup K E)) =
      Localization.awayLift (algebraMap ℤ E) (discr K)
        (IsUnit.mk0 _ (by simpa using (NumberField.discr_ne_zero K : discr K ≠ 0))) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (discr K : ℤ))
  ext z
  simp [awaySupToField, awaySup, awayIntegersToField,
    Localization.awayLift]
end
end NT9030ProofSupport.NormalClosureTransport

namespace NT9030ProofSupport.NormalClosureTransport
open NumberField
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
local instance awayAlgebraK4 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 K)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
local instance awayAlgebraE4 : Algebra (Localization.Away (discr K : ℤ))
    (Localization.Away (discr K : 𝓞 E)) :=
  (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra

theorem base_to_normal_compatible (f₀ : K →ₐ[ℚ] E) :
    (awaySupToNormal K E f₀).comp
        (algebraMap (Localization.Away (discr K : ℤ)) (awaySup K E)) =
      ((awayIntegersToField
          (IntermediateField.normalClosure ℚ K E).toSubfield
          (discr K) (NumberField.discr_ne_zero K)).comp
        (Localization.awayMap
          (algebraMap ℤ (𝓞 (IntermediateField.normalClosure ℚ K E).toSubfield))
          (discr K))) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (discr K : ℤ))
  ext z
  simp [awaySupToNormal, awaySupToField, awaySup, awayIntegersToField,
    Localization.awayLift]
end
end NT9030ProofSupport.NormalClosureTransport

namespace NT9030LocalizedIntegers

open NumberField
theorem finite_over_localized_integer_away
    (K : Type*) [Field K] [NumberField K] (d : ℤ) :
    (letI : Algebra (Localization.Away (d : ℤ))
        (Localization.Away (d : 𝓞 K)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 K)) (d)).toAlgebra
    Module.Finite (Localization.Away (d : ℤ))
      (Localization.Away (d : 𝓞 K))) := by
  letI : Algebra (Localization.Away (d : ℤ))
      (Localization.Away (d : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (d)).toAlgebra
  let hTower : @IsScalarTower ℤ (Localization.Away (d : ℤ))
      (Localization.Away (d : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := Localization.Away (d : ℤ))
      (A := Localization.Away (d : 𝓞 K)) (by ext; simp)
  let hTower' : @IsScalarTower ℤ (𝓞 K)
      (Localization.Away (d : 𝓞 K))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℤ) (S := 𝓞 K)
      (A := Localization.Away (d : 𝓞 K)) (by ext; simp)
  haveI : IsLocalization
      (Algebra.algebraMapSubmonoid (𝓞 K) (Submonoid.powers (d : ℤ)))
      (Localization.Away (d : 𝓞 K)) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    change IsLocalization (Submonoid.powers (d : 𝓞 K)) _
    infer_instance
  exact @Module.Finite.of_isLocalization ℤ (𝓞 K)
    (Localization.Away (d : ℤ))
    (Localization.Away (d : 𝓞 K))
    _ _ _ _ _ _ _ _ _ hTower' hTower
    (Submonoid.powers (d : ℤ)) _ _ _

theorem dedekind_localized_integers
    (N : Type*) [Field N] [NumberField N] (d : ℤ) (hd : d ≠ 0) :
    IsDedekindDomain (Localization.Away (d : 𝓞 N)) := by
  have hd' : (d : 𝓞 N) ≠ 0 := by exact_mod_cast hd
  have hM : Submonoid.powers (d : 𝓞 N) ≤ nonZeroDivisors (𝓞 N) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hd'
  letI : IsDomain (Localization.Away (d : 𝓞 N)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  exact IsLocalization.isDedekindDomain (𝓞 N) hM _

theorem unramified_over_int_of_unramified_over_away
    (N : Type*) [Field N] [NumberField N] (d : ℤ) :
    (letI : Algebra (Localization.Away d) (Localization.Away (d : 𝓞 N)) :=
      (Localization.awayMap (algebraMap ℤ (𝓞 N)) d).toAlgebra
    Algebra.FormallyUnramified (Localization.Away d) (Localization.Away (d : 𝓞 N))) →
    Algebra.FormallyUnramified ℤ (Localization.Away (d : 𝓞 N)) := by
  intro hu
  letI : Algebra (Localization.Away d) (Localization.Away (d : 𝓞 N)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 N)) d).toAlgebra
  letI : IsScalarTower ℤ (Localization.Away d) (Localization.Away (d : 𝓞 N)) :=
    ⟨fun z a x => by
      simp only [zsmul_eq_mul, Algebra.smul_def, map_mul]
      have hz : (algebraMap (Localization.Away d) (Localization.Away (d : 𝓞 N)))
          (z : Localization.Away d) = (z : Localization.Away (d : 𝓞 N)) := by simp
      rw [hz, mul_assoc]⟩
  let hTower : @IsScalarTower ℤ (Localization.Away d) (Localization.Away (d : 𝓞 N))
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away d)
      (A := Localization.Away (d : 𝓞 N)) (by ext; simp)
  letI := hu
  letI : Algebra.FormallyUnramified ℤ (Localization.Away d) :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers d)
  exact @Algebra.FormallyUnramified.comp ℤ _ (Localization.Away d) _ _
    (Localization.Away (d : 𝓞 N)) _ _ _ hTower _ _

end NT9030LocalizedIntegers

namespace NT9030DiscrSupport

open NumberField

theorem discr_dvd_pow_of_unramified_away
    (N : Type*) [Field N] [NumberField N] (d : ℤ)
    [Algebra.FormallyUnramified ℤ (Localization.Away (d : 𝓞 N))] :
    ∃ n : ℕ, discr N ∣ d ^ n := by
  have hU : ↑(PrimeSpectrum.basicOpen (d : 𝓞 N)) ⊆
      Algebra.unramifiedLocus ℤ (𝓞 N) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mpr inferInstance
  have hrad : (d : 𝓞 N) ∈ (differentIdeal ℤ (𝓞 N)).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro P hP
    letI : P.IsPrime := hP.2
    by_contra hd
    have hu : Algebra.IsUnramifiedAt ℤ P :=
      @hU ⟨P, hP.2⟩ ((PrimeSpectrum.mem_basicOpen _ _).mpr hd)
    exact (not_dvd_differentIdeal_iff.mpr hu)
      (Ideal.dvd_iff_le.mpr hP.1)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  have hnorm := Ideal.absNorm_dvd_norm_of_mem hn
  rw [NumberField.absNorm_differentIdeal N (𝓞 N)] at hnorm
  refine ⟨n * Module.finrank ℤ (𝓞 N), ?_⟩
  have hnormeq : Algebra.norm ℤ ((d : 𝓞 N) ^ n) =
      d ^ (n * Module.finrank ℤ (𝓞 N)) := by
    rw [map_pow]
    rw [← map_intCast (algebraMap ℤ (𝓞 N)),
      Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis N),
      ← pow_mul, ← Module.finrank_eq_card_basis (RingOfIntegers.basis N), Nat.mul_comm]
    rfl
  rw [hnormeq] at hnorm
  exact Int.natAbs_dvd.mp hnorm

end NT9030DiscrSupport

namespace NT9030TransportAssembly

open NumberField NT9030ProofSupport.NormalClosureTransport

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem normalClosure_localized_unramified
    (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    (f₀ : K →ₐ[ℚ] E) :
    (let N := (IntermediateField.normalClosure ℚ K E).toSubfield
    let R := Localization.Away (discr K : ℤ)
    let T := Localization.Away (discr K : 𝓞 N)
    letI : Algebra R T :=
      (Localization.awayMap (algebraMap ℤ (𝓞 N)) (discr K)).toAlgebra
    Algebra.Unramified R T) := by
  classical
  let N := (IntermediateField.normalClosure ℚ K E).toSubfield
  let R := Localization.Away (discr K : ℤ)
  let T := Localization.Away (discr K : 𝓞 N)
  letI : CommRing (awaySup K E) := inferInstance
  letI : Algebra R (Localization.Away (discr K : 𝓞 K)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 K)) (discr K)).toAlgebra
  letI : Algebra R (Localization.Away (discr K : 𝓞 E)) :=
    (Localization.awayMap (algebraMap ℤ (𝓞 E)) (discr K)).toAlgebra
  letI : Algebra R (awaySup K E) := inferInstance
  letI : Algebra R T :=
    (Localization.awayMap (algebraMap ℤ (𝓞 N)) (discr K)).toAlgebra
  letI : Algebra T N :=
    (NT9030ProofSupport.awayIntegersToField N (discr K)
      (NumberField.discr_ne_zero K)).toAlgebra
  letI : Algebra (awaySup K E) N := (awaySupToNormal K E f₀).toAlgebra
  letI : Algebra R N :=
    ((awaySupToNormal K E f₀).comp (algebraMap R (awaySup K E))).toAlgebra
  have hcompat := base_to_normal_compatible K E f₀
  letI : IsScalarTower R (awaySup K E) N :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsIntegralClosure (awaySup K E) R N := by
    exact awaySup_integralClosure K E f₀
  letI : IsScalarTower R T N := by
    apply IsScalarTower.of_algebraMap_eq'
    change ((awaySupToNormal K E f₀).comp
      (algebraMap R (awaySup K E))) =
      ((NT9030ProofSupport.awayIntegersToField N (discr K)
        (NumberField.discr_ne_zero K)).comp
        (Localization.awayMap (algebraMap ℤ (𝓞 N)) (discr K)))
    exact hcompat
  letI : IsFractionRing T N :=
    NT9030ProofSupport.fractionRing_localized_away_nonzero N (discr K)
      (NumberField.discr_ne_zero K)
  letI : IsDedekindDomain T :=
    NT9030LocalizedIntegers.dedekind_localized_integers N (discr K)
      (NumberField.discr_ne_zero K)
  letI : Module.Finite R T := NT9030LocalizedIntegers.finite_over_localized_integer_away N (discr K)
  letI : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  letI : IsIntegralClosure T R N := IsIntegralClosure.of_isIntegrallyClosed T R N
  letI : Algebra.Unramified R (awaySup K E) := by
    haveI (f : K →ₐ[ℚ] E) : Module.Finite R (NT9030ProofSupport.conjugateAwayAlgHom K E f).range :=
      (NT9030ProofSupport.conjugateAwayRange_finite_unramified K E f).1
    haveI (f : K →ₐ[ℚ] E) : Algebra.Unramified R (NT9030ProofSupport.conjugateAwayAlgHom K E f).range :=
      (NT9030ProofSupport.conjugateAwayRange_finite_unramified K E f).2
    exact NT9030ProofSupport.unramified_finset_sup R _ _
      (fun f : K →ₐ[ℚ] E => (NT9030ProofSupport.conjugateAwayAlgHom K E f).range) Finset.univ
  change Algebra.Unramified R T
  exact Algebra.Unramified.of_equiv (A := awaySup K E)
    (IsIntegralClosure.equiv R (awaySup K E) N T)


theorem normalClosure_discr_dvd_pow
    (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    (f₀ : K →ₐ[ℚ] E) :
    ∃ n : ℕ, discr (IntermediateField.normalClosure ℚ K E) ∣ discr K ^ n := by
  let N := (IntermediateField.normalClosure ℚ K E).toSubfield
  let R := Localization.Away (discr K : ℤ)
  let T := Localization.Away (discr K : 𝓞 N)
  letI : Algebra R T :=
    (Localization.awayMap (algebraMap ℤ (𝓞 N)) (discr K)).toAlgebra
  letI : Algebra.Unramified R T := normalClosure_localized_unramified K E f₀
  letI : Algebra.FormallyUnramified ℤ T :=
    NT9030LocalizedIntegers.unramified_over_int_of_unramified_over_away N (discr K)
      inferInstance
  exact NT9030DiscrSupport.discr_dvd_pow_of_unramified_away N (discr K)


end NT9030TransportAssembly

namespace NT9030ConditionalLD
open NumberField IntermediateField
 theorem linearDisjoint_of_normalClosure_discr_dvd_pow
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (K L : IntermediateField ℚ E)
    (hcop : IsCoprime (discr K) (discr L))
    (hsupport : ∃ n : ℕ, discr (IntermediateField.normalClosure ℚ K E) ∣ discr K ^ n) :
    K.LinearDisjoint L := by
  letI : Algebra K E := IntermediateField.toAlgebra K
  letI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  letI : IsGalois ℚ (IntermediateField.normalClosure ℚ K E) := IsGalois.normalClosure ℚ K E
  obtain ⟨n, hn⟩ := hsupport
  have hc : IsCoprime (discr (IntermediateField.normalClosure ℚ K E)) (discr L) :=
    (hcop.pow_left (m := n)).of_isCoprime_of_dvd_left hn
  exact (NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := E)
    (IntermediateField.normalClosure ℚ K E) L hc).of_le_left K.le_normalClosure
end NT9030ConditionalLD

namespace NT9030Descent

theorem discr_map
    (E T : Type*) [Field E] [NumberField E] [Field T] [NumberField T]
    (f : E →ₐ[ℚ] T) (K : IntermediateField ℚ E) :
    NumberField.discr (K.map f) = NumberField.discr K := by
  exact (NumberField.discr_eq_discr_of_algEquiv K (K.equivMap f)).symm

theorem linearDisjoint_of_map
    (F E T : Type*) [Field F] [Field E] [Field T]
    [Algebra F E] [Algebra F T] [FiniteDimensional F E]
    (f : E →ₐ[F] T) (K L : IntermediateField F E)
    (h : (K.map f).LinearDisjoint (L.map f)) :
    K.LinearDisjoint L := by
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  have hsup : (K ⊔ L).map f = K.map f ⊔ L.map f :=
    IntermediateField.map_sup K L f
  have hdim (A : IntermediateField F E) :
      Module.finrank F (A.map f) = Module.finrank F A := by
    rw [← IntermediateField.relfinrank_bot_left,
      ← IntermediateField.relfinrank_bot_left,
      ← IntermediateField.relfinrank_map_map (⊥ : IntermediateField F E) A f]
    simp
  have hdegree := h.finrank_sup
  rw [← hsup, hdim, hdim, hdim] at hdegree
  exact hdegree

end NT9030Descent


namespace NT9030Ambient

open NumberField
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem linearDisjoint_of_coprime_discr
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E)
    (hcop : IsCoprime (discr K) (discr L)) :
    K.LinearDisjoint L := by
  let A := AlgebraicClosure E
  let N := IntermediateField.normalClosure ℚ E A
  letI : IsAlgClosure ℚ A := IsAlgClosure.ofAlgebraic ℚ E A
  letI : IsGalois ℚ A := IsAlgClosure.isGalois ℚ A
  letI : NumberField N := NumberField.of_module_finite ℚ N
  letI : IsGalois ℚ N := IsGalois.normalClosure ℚ E A
  let f : E →ₐ[ℚ] N :=
    (normalClosure.algHomEquiv ℚ E A).symm
      (IsScalarTower.toAlgHom ℚ E A)
  have hcop' : IsCoprime (discr (K.map f)) (discr (L.map f)) := by
    simpa only [NT9030Descent.discr_map] using hcop
  have hsupport : ∃ n : ℕ,
      discr (IntermediateField.normalClosure ℚ (K.map f) N) ∣ discr (K.map f) ^ n :=
    NT9030TransportAssembly.normalClosure_discr_dvd_pow
      (K.map f) N (K.map f).val
  have hld : (K.map f).LinearDisjoint (L.map f) :=
    NT9030ConditionalLD.linearDisjoint_of_normalClosure_discr_dvd_pow
      N (K.map f) (L.map f) hcop' hsupport
  exact NT9030Descent.linearDisjoint_of_map ℚ E N f K L hld


end NT9030Ambient

namespace AlgNTex_6_5_14

open NumberField

/--
If $K$ and $L$ are algebraic number fields such that $d_K$ and $d_L$ are coprime,
where $d_K$ denotes the discriminant of K,
show that $K \\cap L = \\mathbb{Q}$.
Deduce that $$[KL : \\mathbb{Q}] = [K : \\mathbb{Q}][L : \\mathbb{Q}].$$
-/
theorem algNTex_6_5_14
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E) (h_gcd : gcd (discr K) (discr L) = 1) :
    K ⊓ L = ⊥ ∧ Module.finrank ℚ (K ⊔ L :) = Module.finrank ℚ K * Module.finrank ℚ L := by
  have hcop : IsCoprime (discr K) (discr L) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact_mod_cast (Int.coe_gcd _ _).trans h_gcd
  have hld := NT9030Ambient.linearDisjoint_of_coprime_discr E K L hcop
  exact ⟨hld.inf_eq_bot, hld.finrank_sup⟩


end AlgNTex_6_5_14

#print axioms AlgNTex_6_5_14.algNTex_6_5_14
