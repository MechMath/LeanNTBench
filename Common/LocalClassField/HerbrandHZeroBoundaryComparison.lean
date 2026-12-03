/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.HerbrandBoundaryComparison

set_option autoImplicit false

/-! Comparisons between arithmetic Herbrand quotient presentations and mathlib Tate cohomology. -/

open CategoryTheory

namespace CyclicCohomology.ProfiniteCohomology.Herbrand

noncomputable section

variable {G A : Type} [CommGroup G] [Fintype G] [CommGroup A]
  [MulDistribMulAction G A]


private def fixedCyclesAddEquiv (σ : G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    LinearMap.ker
        ((Rep.ofMulDistribMulAction G A).applyAsHom σ -
          𝟙 (Rep.ofMulDistribMulAction G A)).toModuleCatHom.hom ≃+
      Additive (fixedSubgroup G A) where
  toFun x :=
    Additive.ofMul
      ⟨x.1.toMul, by
        intro g
        have hσ := repSigmaMinusOne_toMul (G := G) (A := A) σ x.1
        have hx := x.property
        change ((Rep.toAdditive (M := G) (G := A))
          (((Rep.ofMulDistribMulAction G A).applyAsHom σ -
            𝟙 (Rep.ofMulDistribMulAction G A)).hom x.1)) = 0 at hx
        rw [hx] at hσ
        exact (fixed_of_forall_mem_zpowers_of_sigmaMinusOne_eq_one hgen hσ.symm) g⟩
  invFun x :=
    ⟨Additive.ofMul x.toMul.1, by
      apply Additive.toMul.injective
      have h := repSigmaMinusOne_toMul (G := G) (A := A) σ
        (Additive.ofMul x.toMul.1)
      simpa [sigmaMinusOne, x.toMul.2 σ] using h⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Additive.ofMul.injective
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Additive.ofMul.injective
    apply Subtype.ext
    rfl

/-- Mathlib's degree-zero Tate cohomology is the arithmetic fixed-point
quotient by the norm image used by `HerbrandH0`. -/
noncomputable def finiteCyclicHZeroIsoHerbrandHZero
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (Rep.FiniteCyclicGroup.normHomCompSub
        (Rep.ofMulDistribMulAction G A) σ).homology ≅
      ModuleCat.of ℤ (Additive (HerbrandH0 G A)) := by
  let M := Rep.ofMulDistribMulAction G A
  let S := Rep.FiniteCyclicGroup.normHomCompSub M σ
  let eKOwner :
      S.moduleCatLeftHomologyData.K ≅
        ModuleCat.of ℤ
          (LinearMap.ker
            ((Rep.ofMulDistribMulAction G A).applyAsHom σ -
              𝟙 (Rep.ofMulDistribMulAction G A)).toModuleCatHom.hom) :=
    eqToIso (by rfl)
  let eK :=
    (eKOwner ≪≫
      ((fixedCyclesAddEquiv (G := G) (A := A) σ hgen).toIntLinearEquiv
        (modM := inferInstance) (modM₂ := inferInstance)).toModuleIso).toLinearEquiv
  let q : Additive (fixedSubgroup G A) →+ Additive (HerbrandH0 G A) :=
    MonoidHom.toAdditive (HerbrandH0.mk (G := G) (A := A))
  have hboundary :
      (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
        q.ker.toIntSubmodule := by
    ext x
    constructor
    · rintro ⟨y, ⟨a, ha⟩, rfl⟩
      subst y
      change Additive A at a
      change q (eK (S.moduleCatToCycles a)) = 0
      apply Additive.ofMul.injective
      change HerbrandH0.mk _ = 1
      apply (HerbrandH0.mk_eq_one_iff _).2
      refine ⟨a.toMul, ?_⟩
      dsimp [eK, fixedCyclesAddEquiv, S, M]
      exact (repNorm_toMul (G := G) (A := A) a).symm
    · intro hx
      change q x = 0 at hx
      have hx' : HerbrandH0.mk x.toMul = 1 := by
        apply Additive.ofMul.injective
        exact hx
      rcases (HerbrandH0.mk_eq_one_iff x.toMul).1 hx' with ⟨a, ha⟩
      refine ⟨eK.symm x, ?_, eK.apply_symm_apply x⟩
      refine ⟨Additive.ofMul a, ?_⟩
      apply eK.injective
      rw [eK.apply_symm_apply]
      apply Additive.toMul.injective
      apply Subtype.ext
      have hnorm :
          Additive.toMul
              ((Representation.ofMulDistribMulAction G A).norm
                (Additive.ofMul a)) =
            x.toMul.1 :=
        (Representation.norm_ofMulDistribMulAction_eq
          (G := G) (M := A) (Additive.ofMul a)).trans <| by
            rw [show Additive.toMul (Additive.ofMul a) = a by rfl]
            simpa only [tateNormHom_apply, tateNorm] using ha
      dsimp [eK, fixedCyclesAddEquiv, S, M]
      unfold Rep.ofMulDistribMulAction
      exact hnorm
  let eQ :=
    (Submodule.Quotient.equiv (LinearMap.range S.moduleCatToCycles)
      q.ker.toIntSubmodule eK hboundary).trans
      ((QuotientAddGroup.quotientKerEquivOfSurjective q
        (HerbrandH0.mk_surjective (G := G) (A := A))).toIntLinearEquiv
          (modM₂ := inferInstance))
  exact S.moduleCatHomologyIso ≪≫ eQ.toModuleIso

end
end CyclicCohomology.ProfiniteCohomology.Herbrand
