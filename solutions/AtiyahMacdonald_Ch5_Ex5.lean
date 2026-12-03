/- @problem
id:          NT-0094
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/AtiyahMacdonald_Ch5_Ex5.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/103
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════ [AM 5.5] units descend; Jacobson radical contracts
   (Ch 5, Ex 5) ═══════════ -/

namespace AM_5_ex5

/-- **A&M, Ch 5, Ex 5(a).** "Let `A ⊆ B` be rings, `B` integral over `A`.
If `x ∈ A` is a unit in `B` then it is a unit in `A`." -/
theorem statement_a {B : Type*} [CommRing B] (A : Subring B)
    [Algebra.IsIntegral A B] (x : A) (hx : IsUnit (x : B)) :
    IsUnit x := by
  classical
  let u : Units B := hx.unit
  let y : B := (u⁻¹ : Units B)
  have hyint : IsIntegral A y := Algebra.IsIntegral.isIntegral y
  obtain ⟨p, hp, hpy⟩ := hyint
  letI : Invertible y := (u⁻¹ : Units B).invertible
  have hrev : Polynomial.eval₂ (algebraMap A B) (⅟y) (Polynomial.reverse p) = 0 :=
    (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap A B) y p).2 hpy
  have hcoeff : (Polynomial.reverse p).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse, hp.leadingCoeff]
  have hrev0 := hrev
  rw [← Polynomial.X_mul_divX_add (Polynomial.reverse p), Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, hcoeff] at hrev0
  have hrev1 :
      Polynomial.eval₂ (algebraMap A B) (⅟y) (Polynomial.reverse p).divX * (⅟y) + 1 = 0 := by
    simpa [mul_comm] using hrev0
  have hunit : IsUnit (x : A) := by
    let z : A := (Polynomial.reverse p).divX.eval x
    apply IsUnit.of_mul_eq_one (-z)
    apply Subtype.ext
    have hxy : (⅟y : B) = (x : B) := by
      change (u : B) = (x : B)
      exact hx.unit_spec
    rw [hxy] at hrev1
    have hxalg : (x : B) = algebraMap A B x := rfl
    rw [hxalg, Polynomial.eval₂_at_apply] at hrev1
    have heq : (x : B) * (algebraMap A B z) + 1 = 0 := by
      simpa [z, mul_comm] using hrev1
    have hprod : (x : B) * algebraMap A B (-z) = 1 := by
      rw [map_neg]
      linear_combination -heq
    simpa using hprod
  exact hunit

/-- **A&M, Ch 5, Ex 5(b).** "Let `A ⊆ B` be rings, `B` integral over `A`.
The Jacobson radical of `A` is the contraction of the Jacobson radical of `B`."

The Jacobson radical of a ring `R` is `(⊥ : Ideal R).jacobson`, the
intersection of all maximal ideals. -/
theorem statement_b {B : Type*} [CommRing B] (A : Subring B)
    [Algebra.IsIntegral A B] :
    ((⊥ : Ideal B).jacobson).comap A.subtype = (⊥ : Ideal A).jacobson := by
  classical
  apply Ideal.ext
  intro x
  change (A.subtype x ∈ (⊥ : Ideal B).jacobson) ↔ x ∈ (⊥ : Ideal A).jacobson
  rw [Ideal.jacobson_bot, Ideal.jacobson_bot]
  constructor
  · intro hx
    have hspan : Ideal.span ({x} : Set A) ≤ Ring.jacobson A := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      apply le_sInf
      intro P hP
      letI : P.IsMaximal := hP
      have hinj : Function.Injective (algebraMap A B) := by
        rw [Algebra.algebraMap_ofSubring]
        exact Subtype.val_injective
      have hker : RingHom.ker (algebraMap A B) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp hinj
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
        (P := P) (by rw [hker]; exact bot_le)
      letI : Ideal.IsMaximal Q := hQ
      have hxQ : A.subtype x ∈ Q := (Ring.jacobson_le_of_isMaximal Q) hx
      have hxP : x ∈ P := by
        have hxcomap : x ∈ Q.comap A.subtype := Ideal.mem_comap.mpr hxQ
        have hQcomap : Q.comap A.subtype = P := by
          simpa [Algebra.algebraMap_ofSubring] using hQP
        rw [← hQcomap]
        exact hxcomap
      exact Ideal.span_le.mpr (by rintro y rfl; exact hxP)
    exact hspan (Ideal.subset_span (by simp))
  · intro hx
    have hspan : Ideal.span ({(A.subtype x)} : Set B) ≤ Ring.jacobson B := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      apply le_sInf
      intro Q hQ
      letI : Ideal.IsMaximal Q := hQ
      have hmax : (Q.comap A.subtype).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (S := B) Q
      have hxP : x ∈ Q.comap A.subtype := Ring.jacobson_le_of_isMaximal _ hx
      have hxQ : A.subtype x ∈ Q := Ideal.mem_comap.mp hxP
      exact Ideal.span_le.mpr (by rintro y rfl; exact hxQ)
    exact hspan (Ideal.subset_span (by simp))


end AM_5_ex5
