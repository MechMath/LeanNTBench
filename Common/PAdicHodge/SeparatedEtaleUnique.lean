import Common.PAdicHodge.AdicEtaleLift

/-! Formal unramifiedness gives uniqueness of lifts into any adically separated
ring; completeness is needed only for existence. -/
namespace LeanNTBench.PAdicHodge
noncomputable section

/-- Two algebra maps agreeing modulo I agree in an I-adically separated target. -/
theorem separatedEtale_unique
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallyUnramified R A]
    (I : Ideal B) [IsHausdorff I B] (f g : A →ₐ[R] B)
    (h : (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g) : f = g := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' I
  intro n a
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (B ⧸ I ^ 0) := by simp
    exact Subsingleton.elim _ _
  let q := Ideal.Quotient.factorₐ R (I.pow_le_self hn)
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := by
    change IsNilpotent (RingHom.ker (Ideal.Quotient.factor (I.pow_le_self hn)))
    rw [Ideal.Quotient.factor_ker]
    exact ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  have he : (Ideal.Quotient.mkₐ R (I ^ n)).comp f =
      (Ideal.Quotient.mkₐ R (I ^ n)).comp g := by
    apply Algebra.FormallyUnramified.lift_unique' q hnil
    apply AlgHom.ext
    intro x
    exact AlgHom.congr_fun h x
  exact AlgHom.congr_fun he a

/-- Semilinear version obtained by twisting only the target scalar structure. -/
theorem separatedEtale_semilinear_unique
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallyUnramified R A]
    (I : Ideal B) [IsHausdorff I B] (φ : R →+* R) (f g : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap R B (φ r))
    (hg : ∀ r, g (algebraMap R A r) = algebraMap R B (φ r))
    (h : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp g) : f = g := by
  let b : R →+* B := (algebraMap R B).comp φ
  letI : Algebra R B := b.toAlgebra
  let f' : A →ₐ[R] B := { f with commutes' := hf }
  let g' : A →ₐ[R] B := { g with commutes' := hg }
  have he : (Ideal.Quotient.mkₐ R I).comp f' = (Ideal.Quotient.mkₐ R I).comp g' := by
    apply AlgHom.ext
    exact RingHom.congr_fun h
  exact congrArg AlgHom.toRingHom (separatedEtale_unique I f' g' he)

end
end LeanNTBench.PAdicHodge
