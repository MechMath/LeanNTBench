import Mathlib
namespace NT9027PrincipalPower
open NumberField
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
lemma principal_of_principal_power (n : ℕ) (hcop : Nat.Coprime (classNumber K) n)
    (I : (Ideal (𝓞 K))⁰) (hI : Submodule.IsPrincipal ((I : Ideal (𝓞 K))^n)) :
    Submodule.IsPrincipal (I : Ideal (𝓞 K)) := by
  have hcard : Nat.Coprime (Nat.card (ClassGroup (𝓞 K))) n := by
    simpa only [Nat.card_eq_fintype_card] using hcop
  have hpow : ClassGroup.mk0 (I^n) = 1 :=
    (ClassGroup.mk0_eq_one_iff (I^n).property).mpr hI
  have hclass : ClassGroup.mk0 I = 1 := by
    apply hcard.pow_left_bijective.injective
    simpa only [map_pow,one_pow] using hpow
  exact (ClassGroup.mk0_eq_one_iff I.property).mp hclass
lemma principal_of_principal_cube (hclass : ¬3∣classNumber K)
    (I : (Ideal (𝓞 K))⁰) (hI : Submodule.IsPrincipal ((I : Ideal (𝓞 K))^3)) :
    Submodule.IsPrincipal (I : Ideal (𝓞 K)) := by
  apply principal_of_principal_power 3 _ I hI
  exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr hclass).symm

lemma cube_of_coprime_product (hclass : ¬3∣classNumber K)
    (hunit : ∀ u : 𝓞 K, IsUnit u → u^3=u)
    {a b c : 𝓞 K} (hab : IsCoprime a b) (hprod : a*b=c^3) :
    ∃ z : 𝓞 K, z^3=a := by
  by_cases ha : a=0
  · exact ⟨0,by simp [ha]⟩
  have hi : IsCoprime (Ideal.span {a}) (Ideal.span {b}) :=
    (Ideal.isCoprime_span_singleton_iff a b).mpr hab
  have hgcd : IsUnit (gcd (Ideal.span {a}) (Ideal.span {b})) := by
    rw [Ideal.isCoprime_iff_gcd.mp hi]
    exact isUnit_one
  have hp : Ideal.span {a} * Ideal.span {b} = (Ideal.span {c})^3 := by
    rw [Ideal.span_singleton_mul_span_singleton,hprod,Ideal.span_singleton_pow]
  obtain ⟨I,hI⟩ := exists_associated_pow_of_mul_eq_pow hgcd hp
  have hIeq : I^3=Ideal.span {a} := associated_iff_eq.mp hI
  have hIne : I ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3≠0)] at hIeq
    exact ha (Ideal.span_singleton_eq_bot.mp hIeq.symm)
  let Inz : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hIne⟩
  have hprincipal : Submodule.IsPrincipal I :=
    principal_of_principal_cube hclass Inz (by rw [show (Inz : Ideal (𝓞 K))=I from rfl,hIeq]; infer_instance)
  obtain ⟨z,hz⟩ := hprincipal.principal
  change I=Ideal.span {z} at hz
  rw [hz,Ideal.span_singleton_pow] at hIeq
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hIeq
  refine ⟨z*u,?_⟩
  rw [mul_pow,hunit u u.isUnit]
  exact hu

end NT9027PrincipalPower
