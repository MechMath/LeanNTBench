import Common.PAdicHodge.FractionModuleTorsion
import Common.PAdicHodge.IntegralRepresentationTensor
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Finiteness of the literal torsion dual `Hom_R(M, Frac(R)/R)`. -/

namespace LeanNTBench.PAdicHodge
noncomputable section

variable (R : Type*) [CommRing R] [IsDomain R]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- A finite torsion module has one nonzero scalar annihilating every
element. -/
theorem finiteTorsion_exists_annihilator [Module.Finite R M]
    (hM : Module.IsTorsion R M) :
    ∃ a : R, a ≠ 0 ∧ ∀ x : M, a • x = 0 := by
  obtain ⟨a, ha, hanz⟩ :=
    Submodule.annihilator_top_inter_nonZeroDivisors hM
  refine ⟨a, ?_, ?_⟩
  · exact nonZeroDivisors.ne_zero hanz
  · intro x
    exact (Submodule.mem_annihilator.mp ha) x Submodule.mem_top

omit [IsDomain R] in
/-- Hom from a finite module into a finite module is finite over a
Noetherian base, using a finite free presentation of the source. -/
theorem finiteLinearHom [IsNoetherianRing R] [Module.Finite R M]
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite R (M →ₗ[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let c : (M →ₗ[R] N) →ₗ[R] ((Fin n → R) →ₗ[R] N) := {
    toFun g := g.comp f
    map_add' g h := by ext x; rfl
    map_smul' a g := by ext x; rfl }
  have hc : Function.Injective c := by
    intro g h he
    ext x
    obtain ⟨y, rfl⟩ := hf x
    exact LinearMap.congr_fun he y
  exact Module.Finite.of_injective c hc

/-- The torsion dual of a finite torsion module is finite. -/
theorem integralTorsionDual_finite [IsNoetherianRing R] [Module.Finite R M]
    (hM : Module.IsTorsion R M) :
    Module.Finite R (IntegralTorsionDual R M) := by
  obtain ⟨a, ha, hkill⟩ := finiteTorsion_exists_annihilator R M hM
  let T := Submodule.torsionBy R (FractionModule R) a
  letI : Module.Finite R T := fractionModule_torsionBy_finite R a ha
  letI : Module.Finite R (M →ₗ[R] T) := finiteLinearHom R M T
  let c : IntegralTorsionDual R M →ₗ[R] (M →ₗ[R] T) := {
    toFun g := g.codRestrict T (fun x => by
      change a • g x = 0
      rw [← g.map_smul, hkill x, map_zero])
    map_add' g h := by ext x; rfl
    map_smul' b g := by ext x; rfl }
  have hc : Function.Injective c := by
    intro g h he
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun he x)
  exact Module.Finite.of_injective c hc

variable (p : ℕ) [Fact p.Prime]

/-- The common nonzero annihilator of a finite torsion `ℤₚ`-module can be
replaced by a power of `p`. -/
theorem finitePadicTorsion_exists_power
    (N : Type*) [AddCommGroup N] [Module ℤ_[p] N]
    [Module.Finite ℤ_[p] N] (hN : Module.IsTorsion ℤ_[p] N) :
    ∃ n : ℕ, ∀ x : N, (p : ℤ_[p]) ^ n • x = 0 := by
  obtain ⟨a, ha, hkill⟩ := finiteTorsion_exists_annihilator ℤ_[p] N hN
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha PadicInt.irreducible_p
  refine ⟨n, fun x => ?_⟩
  have h := congrArg (fun y : N => (↑u⁻¹ : ℤ_[p]) • y) (hkill x)
  simpa [hu, mul_smul] using h

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A continuous action on a finite `p`-power torsion module has an open
kernel. -/
theorem finitePadicTorsion_action_openKernel
    (V : IntegralRepresentation p G)
    (hV : Module.IsTorsion ℤ_[p] V.carrier) :
    IsOpen (V.action.ker : Set G) := by
  classical
  obtain ⟨n, hkill⟩ := finitePadicTorsion_exists_power p V.carrier hV
  let I : Ideal ℤ_[p] := (Ideal.span {(p : ℤ_[p])}) ^ n
  have hI : I • (⊤ : Submodule ℤ_[p] V.carrier) = ⊥ := by
    change (Ideal.span {(p : ℤ_[p])}) ^ n • _ = _
    rw [Ideal.span_singleton_pow]
    apply le_antisymm _ bot_le
    apply Submodule.smul_le.mpr
    intro a ha x hx
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_singleton.mp ha)
    simpa only [mul_smul, hkill, smul_zero] using
      (Submodule.zero_mem (⊥ : Submodule ℤ_[p] V.carrier))
  have hopen (x : V.carrier) : IsOpen {g : G | V.action g x = x} := by
    have h := V.continuous x n
    change IsOpen {g : G | V.action g x - x ∈ I • ⊤} at h
    rw [hI] at h
    simpa only [Submodule.mem_bot, sub_eq_zero] using h
  obtain ⟨S, hS⟩ := (V.finite).fg_top
  have hker_eq : (V.action.ker : Set G) =
      ⋂ x ∈ S, {g : G | V.action g x = x} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    change (V.action g = 1) ↔ ∀ x ∈ S, V.action g x = x
    constructor
    · intro hg x hx
      rw [hg]
      rfl
    · intro hg
      apply LinearEquiv.ext
      intro x
      let T : Submodule ℤ_[p] V.carrier :=
        LinearMap.ker ((V.action g).toLinearMap - LinearMap.id)
      have hT : Submodule.span ℤ_[p] (S : Set V.carrier) ≤ T := by
        apply Submodule.span_le.mpr
        intro y hy
        change (V.action g).toLinearMap y - y = 0
        exact sub_eq_zero.mpr (hg y hy)
      have hx : x ∈ T := by
        apply hT
        rw [hS]
        trivial
      simpa only [T, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, sub_eq_zero] using hx
  rw [hker_eq]
  exact isOpen_biInter_finset (fun x _ => hopen x)

/-- The literal Hom torsion dual carries a finite continuous contragredient
representation. -/
def integralRepresentationTorsionDual
    (V : IntegralRepresentation p G)
    (hV : Module.IsTorsion ℤ_[p] V.carrier) : IntegralRepresentation p G where
  carrier := ModuleCat.of ℤ_[p] (IntegralTorsionDual ℤ_[p] V.carrier)
  finite := integralTorsionDual_finite ℤ_[p] V.carrier hV
  action := contragredientAction V.action (FractionModule ℤ_[p])
  continuous := by
    intro f n
    let I : Ideal ℤ_[p] := (Ideal.span {(p : ℤ_[p])}) ^ n
    let K : Subgroup G := V.action.ker
    have hK : IsOpen (K : Set G) :=
      finitePadicTorsion_action_openKernel p G V hV
    change IsOpen (representationModStabilizer
      (contragredientAction V.action (FractionModule ℤ_[p])) I f : Set G)
    apply Subgroup.isOpen_mono (H₁ := K) _ hK
    intro g hg
    have hσ : V.action g = 1 := hg
    have hσinv : V.action g⁻¹ = 1 := by rw [map_inv, hσ, inv_one]
    have hd : contragredientAction V.action (FractionModule ℤ_[p]) g f = f := by
      apply LinearMap.ext
      intro x
      rw [contragredientAction_apply, hσinv]
      rfl
    change contragredientAction V.action (FractionModule ℤ_[p]) g f - f ∈
      I • (⊤ : Submodule ℤ_[p] (IntegralTorsionDual ℤ_[p] V.carrier))
    rw [hd, sub_self]
    exact Submodule.zero_mem _

/-- Precomposition induces the contravariant map on continuous torsion
duals. -/
def integralRepresentationTorsionDualMap
    {V W : IntegralRepresentation p G}
    (hV : Module.IsTorsion ℤ_[p] V.carrier)
    (hW : Module.IsTorsion ℤ_[p] W.carrier)
    (f : V ⟶ W) :
    integralRepresentationTorsionDual p G W hW ⟶
      integralRepresentationTorsionDual p G V hV := by
  let t : (W.carrier →ₗ[ℤ_[p]] FractionModule ℤ_[p]) →ₗ[ℤ_[p]]
      (V.carrier →ₗ[ℤ_[p]] FractionModule ℤ_[p]) := {
    toFun := fun l => l.comp f.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨t, ?_⟩
  intro g l
  apply LinearMap.ext
  intro x
  change contragredientAction W.action (FractionModule ℤ_[p]) g l (f.1 x) =
    contragredientAction V.action (FractionModule ℤ_[p]) g (l.comp f.1) x
  rw [contragredientAction_apply, contragredientAction_apply]
  let l' : W.carrier →ₗ[ℤ_[p]] FractionModule ℤ_[p] := l
  exact congrArg (fun y : W.carrier => l' y) (f.2 g⁻¹ x).symm

end
end LeanNTBench.PAdicHodge
