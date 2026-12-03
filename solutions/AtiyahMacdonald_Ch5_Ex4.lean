/- @problem
id:          NT-0082
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/91
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-!
A reference solution to A&M 5.4 using the inclusion Q[X² - 1] ⊆ Q[X].
The fraction 1/(X+1) lies in the localization at (X-1). If it were integral
at the contracted prime, clearing denominators would make a multiple integral
already over Q[X²-1]. Its monic equation forces X+1 to divide a power of the
cleared numerator. Evaluation at -1 then puts the denominator in the contracted
prime, a contradiction.
-/
set_option maxHeartbeats 1000000

namespace AtiyahMacdonald_Ch5_Ex4.AM_5_ex4

open Polynomial

variable (K : Type*) [Field K]

noncomputable def extensionMap : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2 - 1)

private theorem extensionMap_X :
    extensionMap K Polynomial.X = Polynomial.X ^ 2 - 1 := by
  simp [extensionMap]

private theorem x_integral :
    (extensionMap K).IsIntegralElem Polynomial.X := by
  let f : K[X][X] :=
    Polynomial.X ^ 2 - Polynomial.C (Polynomial.X + 1)
  have hmon : f.Monic := by
    change (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X + 1) : K[X][X]).Monic
    exact Polynomial.monic_X_pow_sub_C (Polynomial.X + 1) (by decide : (2 : ℕ) ≠ 0)
  refine ⟨f, hmon, ?_⟩
  change Polynomial.eval₂ (extensionMap K) Polynomial.X
    (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X + 1)) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_add, map_one, extensionMap_X]
  ring

private theorem extensionMap_integral : (extensionMap K).IsIntegral := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add _ hq
  | monomial n a =>
      letI : Algebra K[X] K[X] := (extensionMap K).toAlgebra
      have hx : (extensionMap K).IsIntegralElem (Polynomial.X ^ n) :=
        (IsIntegral.pow (x_integral K) n)
      have ha : (extensionMap K).IsIntegralElem (Polynomial.C a) := by
        simpa [extensionMap] using (extensionMap K).isIntegralElem_map (x := Polynomial.C a)
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using ha.mul (extensionMap K) hx

private theorem extensionMap_eq_comp (p : K[X]) :
    extensionMap K p = p.comp (Polynomial.X ^ 2 - 1) := by
  rfl

private theorem extensionMap_injective : Function.Injective (extensionMap K) := by
  intro p q hpq
  apply sub_eq_zero.mp
  have hzero : extensionMap K (p - q) = 0 := by
    simpa [map_sub] using sub_eq_zero.mpr hpq
  rw [extensionMap_eq_comp] at hzero
  have hq : Polynomial.X ^ 2 - (1 : K[X]) ≠
      Polynomial.C ((Polynomial.X ^ 2 - (1 : K[X])).coeff 0) := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    have hmon : (Polynomial.X ^ 2 - (1 : K[X])).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : K) (by decide : (2 : ℕ) ≠ 0)
    have hd2 : (Polynomial.X ^ 2 - (1 : K[X])).natDegree = 2 := by
      simpa using (Polynomial.natDegree_X_pow_sub_C (R := K) (n := 2) (r := (1 : K)))
    simp [hd2] at hd
  exact (Polynomial.comp_eq_zero_iff.mp hzero).elim id (fun h => False.elim (hq h.2))

private noncomputable def plusIdeal : Ideal K[X] := RingHom.ker (Polynomial.evalRingHom (1 : K))
private noncomputable def minusIdeal : Ideal K[X] := RingHom.ker (Polynomial.evalRingHom (-1 : K))

private theorem plusIdeal_maximal : (plusIdeal K).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨Polynomial.C a, by simp⟩

private theorem minusIdeal_maximal : (minusIdeal K).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨Polynomial.C a, by simp⟩

private theorem comap_plus_eq_minus :
    (plusIdeal K).comap (extensionMap K) =
    (minusIdeal K).comap (extensionMap K) := by
  rw [plusIdeal, minusIdeal, RingHom.comap_ker, RingHom.comap_ker]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [extensionMap]
  · simp [extensionMap, eval₂RingHom]

private theorem comap_plus_eq_zeroEval :
    (plusIdeal ℚ).comap (extensionMap ℚ) =
    RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) := by
  rw [plusIdeal, RingHom.comap_ker]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [extensionMap]
  · simp [extensionMap, eval₂RingHom]

private theorem xplus_not_mem_plus :
    Polynomial.X + (1 : ℚ[X]) ∉ plusIdeal ℚ := by
  simp [plusIdeal]

private theorem xplus_mem_minus :
    Polynomial.X + (1 : ℚ[X]) ∈ minusIdeal ℚ := by
  simp [minusIdeal]

private theorem xplus_unit_at_plus
    [hprime : (plusIdeal ℚ).IsPrime] :
    IsUnit (algebraMap ℚ[X] (Localization.AtPrime (plusIdeal ℚ))
      (Polynomial.X + 1)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime (plusIdeal ℚ)) (plusIdeal ℚ) _).2
  exact xplus_not_mem_plus

private noncomputable def baseIdeal : Ideal ℚ[X] :=
  (plusIdeal ℚ).comap (extensionMap ℚ)

private noncomputable def localExtension
    [hplus : (plusIdeal ℚ).IsPrime]
    [hbase : (baseIdeal).IsPrime] :
    Localization.AtPrime baseIdeal →+*
      Localization.AtPrime (plusIdeal ℚ) :=
  Localization.localRingHom baseIdeal (plusIdeal ℚ) (extensionMap ℚ) rfl

private theorem baseIdeal_prime : baseIdeal.IsPrime := by
  rw [baseIdeal]
  letI : (plusIdeal ℚ).IsPrime := (plusIdeal_maximal ℚ).isPrime
  infer_instance

private theorem plusIdeal_prime : (plusIdeal ℚ).IsPrime :=
  (plusIdeal_maximal ℚ).isPrime

local instance : (plusIdeal ℚ).IsPrime := plusIdeal_prime

private noncomputable def bMap : ℚ[X] →+* Localization.AtPrime (plusIdeal ℚ) :=
  algebraMap ℚ[X] (Localization.AtPrime (plusIdeal ℚ))

private theorem bMap_injective : Function.Injective (bMap) := by
  exact @IsLocalization.injective ℚ[X] _ (plusIdeal ℚ).primeCompl
    (Localization.AtPrime (plusIdeal ℚ)) _ _
    (Localization.isLocalization) (Ideal.primeCompl_le_nonZeroDivisors (plusIdeal ℚ))

private noncomputable def badFraction : Localization.AtPrime (plusIdeal ℚ) :=
  IsLocalization.mk' _ 1
    (⟨Polynomial.X + 1, xplus_not_mem_plus⟩ : (plusIdeal ℚ).primeCompl)

private theorem badFraction_mul :
    algebraMap ℚ[X] (Localization.AtPrime (plusIdeal ℚ))
      (Polynomial.X + 1) * badFraction = 1 := by
  simpa [badFraction, mul_comm] using
    (IsLocalization.mk'_spec (Localization.AtPrime (plusIdeal ℚ)) (1 : ℚ[X])
      (⟨Polynomial.X + 1, xplus_not_mem_plus⟩ : (plusIdeal ℚ).primeCompl))

private theorem localExtension_not_integral :
    ¬ (localExtension (hplus := plusIdeal_prime) (hbase := baseIdeal_prime)).IsIntegral := by
  letI : baseIdeal.IsPrime := baseIdeal_prime
  intro hInt
  letI : Algebra (Localization.AtPrime baseIdeal)
      (Localization.AtPrime (plusIdeal ℚ)) :=
    (localExtension (hplus := plusIdeal_prime) (hbase := baseIdeal_prime)).toAlgebra
  letI : Algebra ℚ[X] (Localization.AtPrime (plusIdeal ℚ)) :=
    (bMap.comp (extensionMap ℚ)).toAlgebra
  have htower : @IsScalarTower ℚ[X] (Localization.AtPrime baseIdeal)
      (Localization.AtPrime (plusIdeal ℚ))
      (Algebra.toSMul : SMul ℚ[X] (Localization.AtPrime baseIdeal))
      (Algebra.toSMul : SMul (Localization.AtPrime baseIdeal)
        (Localization.AtPrime (plusIdeal ℚ)))
      (Algebra.toSMul : SMul ℚ[X] (Localization.AtPrime (plusIdeal ℚ))) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change bMap (extensionMap ℚ x) =
      (localExtension (hplus := plusIdeal_prime) (hbase := baseIdeal_prime))
        (algebraMap ℚ[X] (Localization.AtPrime baseIdeal) x)
    simpa [bMap, localExtension] using
      (Localization.localRingHom_to_map baseIdeal (plusIdeal ℚ)
        (extensionMap ℚ) rfl x).symm
  letI : @IsScalarTower ℚ[X] (Localization.AtPrime baseIdeal)
      (Localization.AtPrime (plusIdeal ℚ))
      (Algebra.toSMul : SMul ℚ[X] (Localization.AtPrime baseIdeal))
      (Algebra.toSMul : SMul (Localization.AtPrime baseIdeal)
        (Localization.AtPrime (plusIdeal ℚ)))
      (Algebra.toSMul : SMul ℚ[X] (Localization.AtPrime (plusIdeal ℚ))) := htower
  letI : SMul ℚ[X] (Localization.AtPrime (plusIdeal ℚ)) := Algebra.toSMul
  letI : SMul baseIdeal.primeCompl (Localization.AtPrime (plusIdeal ℚ)) :=
    ⟨fun d x => bMap (extensionMap ℚ (d : ℚ[X])) * x⟩
  have hb : IsIntegral (Localization.AtPrime baseIdeal) badFraction := hInt badFraction
  letI : IsLocalization baseIdeal.primeCompl (Localization.AtPrime baseIdeal) := by infer_instance
  obtain ⟨d, hd⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization
      (M := baseIdeal.primeCompl) badFraction hb
  obtain ⟨p, hpmon, hpzero⟩ := hd
  have hmap_ext (r : ℚ[X]) :
      (localExtension (hplus := plusIdeal_prime) (hbase := baseIdeal_prime))
          (algebraMap ℚ[X] (Localization.AtPrime baseIdeal) r) =
        bMap (extensionMap ℚ r) :=
    Localization.localRingHom_to_map baseIdeal (plusIdeal ℚ)
      (extensionMap ℚ) rfl r
  have hsmul : d • badFraction =
      bMap (extensionMap ℚ (d : ℚ[X])) * badFraction := by
    rfl
  have hrel :
      bMap (Polynomial.X + 1) *
          (bMap (extensionMap ℚ (d : ℚ[X])) * badFraction) =
        bMap (extensionMap ℚ (d : ℚ[X])) := by
    calc
      bMap (Polynomial.X + 1) *
          (bMap (extensionMap ℚ (d : ℚ[X])) * badFraction) =
          bMap (extensionMap ℚ (d : ℚ[X])) *
            (bMap (Polynomial.X + 1) * badFraction) := by ac_rfl
      _ = bMap (extensionMap ℚ (d : ℚ[X])) * 1 := by
        rw [show bMap (Polynomial.X + 1) * badFraction = 1 by
          simpa [bMap] using badFraction_mul]
      _ = bMap (extensionMap ℚ (d : ℚ[X])) := by simp
  let q : ℚ[X][X] := p.map (extensionMap ℚ)
  have hqmon : q.Monic := by
    exact hpmon.map _
  have hcomp : bMap.comp (extensionMap ℚ) =
      algebraMap ℚ[X] (Localization.AtPrime (plusIdeal ℚ)) := by
    apply RingHom.ext
    intro r
    rfl
  have hqzero : Polynomial.eval₂ bMap (d • badFraction) q = 0 := by
    rw [hsmul]
    rw [Polynomial.eval₂_map, hcomp]
    exact hpzero
  have hdiv : (Polynomial.X + 1 : ℚ[X]) ∣
      (extensionMap ℚ (d : ℚ[X])) ^ q.natDegree :=
    Polynomial.dvd_pow_natDegree_of_eval₂_eq_zero bMap_injective hqmon
      (Polynomial.X + 1) (extensionMap ℚ (d : ℚ[X]))
      (bMap (extensionMap ℚ (d : ℚ[X])) * badFraction)
      (by simpa [hsmul] using hqzero) (by
        simpa [mul_assoc] using hrel)
  have hval : (extensionMap ℚ (d : ℚ[X])).eval (-1) = 0 := by
    have he := map_dvd (Polynomial.evalRingHom (-1 : ℚ)) hdiv
    have he0 : (extensionMap ℚ (d : ℚ[X])).eval (-1) ^ q.natDegree = 0 := by
      simpa using he
    exact eq_zero_of_pow_eq_zero he0
  have hd0 : (d : ℚ[X]).eval 0 = 0 := by
    simpa [extensionMap_eq_comp, Polynomial.eval_comp] using hval
  exact d.property (by
    change (d : ℚ[X]) ∈ (plusIdeal ℚ).comap (extensionMap ℚ)
    rw [comap_plus_eq_zeroEval]
    exact hd0)



theorem statement :
    ¬ ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
        Function.Injective (algebraMap A B) → Algebra.IsIntegral A B →
        ∀ (n : Ideal B), n.IsMaximal →
          ∀ (_ : n.IsPrime) (_ : (n.comap (algebraMap A B)).IsPrime),
            RingHom.IsIntegral
              (Localization.localRingHom (n.comap (algebraMap A B)) n
                (algebraMap A B) rfl) := by
  intro h
  letI : Algebra ℚ[X] ℚ[X] := (extensionMap ℚ).toAlgebra
  have hInt : Algebra.IsIntegral ℚ[X] ℚ[X] := ⟨extensionMap_integral ℚ⟩
  have hx := h ℚ[X] ℚ[X] (extensionMap_injective ℚ) hInt
    (plusIdeal ℚ) (plusIdeal_maximal ℚ) plusIdeal_prime baseIdeal_prime
  exact localExtension_not_integral hx

end AtiyahMacdonald_Ch5_Ex4.AM_5_ex4
