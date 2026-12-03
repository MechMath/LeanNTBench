import Mathlib

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace AlgNTex_4_5_13

open NumberField IntermediateField

theorem algNTex_4_5_13
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E) (h : gcd (discr K) (discr L) = 1)
    (m n : ℕ)
    (dim_sup : Module.finrank ℚ (K ⊔ L :) = m * n)
    (a : Module.Basis (Fin m) ℤ (𝓞 K))
    (b : Module.Basis (Fin n) ℤ (𝓞 L)) :
    Function.Bijective <|
      Finsupp.linearCombination ℤ
        fun ((i, j) : Fin m × Fin n) =>
          RingOfIntegers.mapAlgHom (K.inclusion le_sup_left) (a i) *
          RingOfIntegers.mapAlgHom (L.inclusion le_sup_right) (b j) := by
  let M := K ⊔ L
  let f : M →ₐ[ℚ] E := M.val
  let K' : IntermediateField ℚ M := K.comap f
  let L' : IntermediateField ℚ M := L.comap f
  have hf : f.fieldRange = M := M.fieldRange_val
  have hK : K ≤ f.fieldRange := by
    rw [hf]
    exact le_sup_left
  have hL : L ≤ f.fieldRange := by
    rw [hf]
    exact le_sup_right
  let eK : K' ≃ₐ[ℚ] K :=
    (K'.equivMap f).trans (IntermediateField.equivOfEq (map_comap_eq_self hK))
  let eL : L' ≃ₐ[ℚ] L :=
    (L'.equivMap f).trans (IntermediateField.equivOfEq (map_comap_eq_self hL))
  have hsup : K' ⊔ L' = ⊤ := by
    apply IntermediateField.map_injective f
    rw [IntermediateField.map_sup, map_comap_eq_self hK, map_comap_eq_self hL]
    rw [← AlgHom.fieldRange_eq_map, hf]
  have hcop : IsCoprime (discr K') (discr L') := by
    rw [NumberField.discr_eq_discr_of_algEquiv K' eK,
      NumberField.discr_eq_discr_of_algEquiv L' eL]
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact_mod_cast (Int.coe_gcd _ _).trans h
  letI : Algebra (K' :) M := K'.val.toAlgebra
  letI : Algebra (L' :) M := L'.val.toAlgebra
  letI : IsScalarTower (𝓞 K') (K' :) M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (𝓞 L') (L' :) M := IsScalarTower.of_algebraMap_eq' rfl
  have hdiff := NumberField.isCoprime_differentIdeal_of_isCoprime_discr M hcop
  let a' : Module.Basis (Fin m) ℤ (𝓞 K') :=
    a.map (RingOfIntegers.mapAlgEquiv eK.symm).toAddEquiv.toIntLinearEquiv
  let b' : Module.Basis (Fin n) ℤ (𝓞 L') :=
    b.map (RingOfIntegers.mapAlgEquiv eL.symm).toAddEquiv.toIntLinearEquiv
  have hdisj : K'.LinearDisjoint L' := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    have hm : Module.finrank ℚ K' = m := by
      rw [← NumberField.RingOfIntegers.rank (K := K')]
      simpa using Module.finrank_eq_nat_card_basis a'
    have hn : Module.finrank ℚ L' = n := by
      rw [← NumberField.RingOfIntegers.rank (K := L')]
      simpa using Module.finrank_eq_nat_card_basis b'
    rw [hsup, IntermediateField.finrank_top', hm, hn]
    exact dim_sup
  let c := b'.ofIsCoprimeDifferentIdeal ℤ (𝓞 M) (𝓞 K') (𝓞 L')
    hdisj (by rw [← IntermediateField.sup_toSubalgebra_of_left, hsup]; rfl) hdiff
  let d := a'.smulTower c
  have heK (y : K') : ((eK y : K) : E) = f (y : M) := by
    rfl
  have heL (y : L') : ((eL y : L) : E) = f (y : M) := by
    rfl
  have hmapK (x : 𝓞 K) :
      (algebraMap (𝓞 K') (𝓞 M)) ((RingOfIntegers.mapAlgEquiv eK.symm) x) =
        RingOfIntegers.mapAlgHom (K.inclusion le_sup_left) x := by
    apply RingOfIntegers.ext
    change ((eK.symm (x : K) : K') : M) = (K.inclusion le_sup_left (x : K) : M)
    apply Subtype.ext
    change f ((eK.symm (x : K) : K') : M) = (x : K)
    rw [← heK, eK.apply_symm_apply]
  have hmapL (x : 𝓞 L) :
      (algebraMap (𝓞 L') (𝓞 M)) ((RingOfIntegers.mapAlgEquiv eL.symm) x) =
        RingOfIntegers.mapAlgHom (L.inclusion le_sup_right) x := by
    apply RingOfIntegers.ext
    change ((eL.symm (x : L) : L') : M) = (L.inclusion le_sup_right (x : L) : M)
    apply Subtype.ext
    change f ((eL.symm (x : L) : L') : M) = (x : L)
    rw [← heL, eL.apply_symm_apply]
  have hd : ∀ ij : Fin m × Fin n,
      d ij = RingOfIntegers.mapAlgHom (K.inclusion le_sup_left) (a ij.1) *
        RingOfIntegers.mapAlgHom (L.inclusion le_sup_right) (b ij.2) := by
    intro ij
    simp [d, c, a', b', Module.Basis.smulTower_apply,
      Module.Basis.ofIsCoprimeDifferentIdeal_apply, Algebra.smul_def,
      hmapK, hmapL]
  have heq : (Finsupp.linearCombination ℤ fun ((i, j) : Fin m × Fin n) =>
        RingOfIntegers.mapAlgHom (K.inclusion le_sup_left) (a i) *
        RingOfIntegers.mapAlgHom (L.inclusion le_sup_right) (b j)) = d.repr.symm := by
    rw [d.coe_repr_symm]
    congr 1
    funext ij
    exact (hd ij).symm
  rw [heq]
  exact d.repr.symm.bijective

end AlgNTex_4_5_13
