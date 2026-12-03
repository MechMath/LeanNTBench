import solutions.ProofSupport.FltRegular.CaseI.Statement
import Mathlib.RingTheory.PicardGroup

open NumberField

namespace NT9042Bridge

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

noncomputable def classNumberEquiv (e : K ≃+* L) :
    ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 L) := by
  let eO := RingOfIntegers.mapRingEquiv e
  let forward : CommRing.Pic (𝓞 K) → CommRing.Pic (𝓞 L) :=
    CommRing.Pic.mapRingHom eO.toRingHom
  let backward : CommRing.Pic (𝓞 L) → CommRing.Pic (𝓞 K) :=
    CommRing.Pic.mapRingHom eO.symm.toRingHom
  have hleft : Function.LeftInverse backward forward := by
    intro x
    change CommRing.Pic.mapRingHom eO.symm.toRingHom
      (CommRing.Pic.mapRingHom eO.toRingHom x) = x
    rw [CommRing.Pic.mapRingHom_mapRingHom]
    have he : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id (𝓞 K) := by
      apply RingHom.ext
      intro y
      exact eO.symm_apply_apply y
    rw [he, CommRing.Pic.mapRingHom_id_apply]
  have hright : Function.RightInverse backward forward := by
    intro x
    change CommRing.Pic.mapRingHom eO.toRingHom
      (CommRing.Pic.mapRingHom eO.symm.toRingHom x) = x
    rw [CommRing.Pic.mapRingHom_mapRingHom]
    have he : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id (𝓞 L) := by
      apply RingHom.ext
      intro y
      exact eO.apply_symm_apply y
    rw [he, CommRing.Pic.mapRingHom_id_apply]
  exact (ClassGroup.equivPic (𝓞 K)).toEquiv.trans
    ((Equiv.mk forward backward hleft hright).trans
      (ClassGroup.equivPic (𝓞 L)).toEquiv.symm)

theorem classNumber_congr (e : K ≃+* L) : classNumber K = classNumber L := by
  exact Fintype.card_congr (classNumberEquiv e)

end NT9042Bridge

namespace NT9042Bridge

theorem regular_of_classNumber (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (h : ¬ p ∣ classNumber K) : IsRegularPrime p := by
  letI : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hc : classNumber (CyclotomicField p ℚ) = classNumber K :=
    classNumber_congr (IsCyclotomicExtension.algEquiv {p} ℚ
      (CyclotomicField p ℚ) K).toRingEquiv
  change p.Coprime (classNumber (CyclotomicField p ℚ))
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by simpa [hc] using h)

end NT9042Bridge
