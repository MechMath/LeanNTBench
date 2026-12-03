import solutions.ProofSupport.NT0123TwistDirectSum

open scoped DirectSum

namespace NT0123ProofSupport

variable (p : ℕ)
  (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (φ : O →+* O) (E : Type*) [Field E]
  (π : O →+* E) (hπsurj : Function.Surjective π)
  (hπker : RingHom.ker π = Ideal.span {(p : O)})

include p π hπsurj hπker in
theorem finiteTwistEquiv (M : Type*) [AddCommGroup M] [Module O M]
    [Module.Finite O M] :
    Nonempty (((ModuleCat.extendScalars φ).obj (ModuleCat.of O M)) ≃ₗ[O] M) := by
  classical
  have hpmax : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)} := by
    rw [← IsLocalRing.ker_eq_maximalIdeal π hπsurj, hπker]
  have hpirr : Irreducible (p : O) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : O)).mpr hpmax
  obtain ⟨n, ι, hι, a, ha, e, ⟨q⟩⟩ := Module.equiv_free_prod_directSum (R := O) (M := M)
  letI : Fintype ι := hι
  have hI (i : ι) : (Ideal.span {(a i) ^ e i}).map φ =
      Ideal.span {(a i) ^ e i} := by
    have hass : Associated (a i) (p : O) :=
      IsDiscreteValuationRing.associated_of_irreducible O (ha i) hpirr
    have hpowe : Ideal.span {(a i) ^ e i} = Ideal.span {(p : O) ^ e i} :=
      Ideal.span_singleton_eq_span_singleton.mpr (Associated.pow_pow hass)
    rw [hpowe, map_p_power_ideal O φ p (e i), ← hpowe]
  let eSum := (twistDirectSum O φ (fun i : ι => O ⧸ O ∙ a i ^ e i)).trans
    (DirectSum.congrLinearEquiv fun i =>
      cyclicTwistEquiv O φ (O ∙ a i ^ e i) (hI i))
  let eFree := freeTwistEquiv φ (Finsupp.basisSingleOne (R := O) (ι := Fin n))
  exact ⟨(twistLinearEquiv O φ q).trans
    ((twistProd O φ (Fin n →₀ O) (⨁ i : ι, O ⧸ O ∙ a i ^ e i)).trans
      ((eFree.prodCongr eSum).trans q.symm))⟩

end NT0123ProofSupport
