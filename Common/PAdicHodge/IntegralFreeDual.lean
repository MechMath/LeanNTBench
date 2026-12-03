import Common.PAdicHodge.IntegralDualObjects
import Common.PAdicHodge.IntegralRepresentationTensor

/-! The actual finite free contragredient representation. Continuity is
proved from finitely many basis vectors and the actual p-adic neighborhoods. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (V : IntegralRepresentation p G) [Module.Free ℤ_[p] V.carrier]

private theorem integralFreeDual_continuous
    (f : V.carrier →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) :
    IsOpen {g : G | contragredientAction V.action ℤ_[p] g f - f ∈
      ((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ :
        Submodule ℤ_[p] (V.carrier →ₗ[ℤ_[p]] ℤ_[p]))} := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] V.carrier
  let I : Ideal ℤ_[p] := (Ideal.span {(p : ℤ_[p])}) ^ n
  let H : Subgroup G := ⨅ i, representationModStabilizer V.action I (b i)
  have hH : IsOpen (H : Set G) := by
    simpa only [H, Subgroup.coe_iInf] using
      isOpen_iInter_of_finite (fun i => V.continuous (b i) n)
  change IsOpen (representationModStabilizer (contragredientAction V.action ℤ_[p]) I f : Set G)
  apply Subgroup.isOpen_mono (H₁ := H) _ hH
  intro g hg
  let d : V.carrier →ₗ[ℤ_[p]] ℤ_[p] := contragredientAction V.action ℤ_[p] g f - f
  have hd (i) : d (b i) ∈ I := by
    have hi : V.action g⁻¹ (b i) - b i ∈ I • (⊤ : Submodule ℤ_[p] V.carrier) :=
      (Subgroup.mem_iInf.mp (H.inv_mem hg)) i
    have hm := Submodule.mem_map_of_mem (f := f) hi
    rw [Submodule.map_smul''] at hm
    have hm' : f (V.action g⁻¹ (b i) - b i) ∈ I • (⊤ : Ideal ℤ_[p]) :=
      (show I • (⊤ : Submodule ℤ_[p] V.carrier).map f ≤ I • (⊤ : Ideal ℤ_[p]) from
        smul_mono_right I le_top) hm
    simpa [d, map_sub, Ideal.smul_eq_mul, Ideal.mul_top] using hm'
  have hdiv : ∀ i, ∃ c : ℤ_[p], d (b i) = (p : ℤ_[p]) ^ n * c := by
    intro i
    have hi := hd i
    dsimp only [I] at hi
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
    exact hi
  choose c hc using hdiv
  let h : V.carrier →ₗ[ℤ_[p]] ℤ_[p] := b.constr ℤ_[p] c
  have he : d = (p : ℤ_[p]) ^ n • h := by
    apply b.ext
    intro i
    simpa [h] using hc i
  change d ∈ I • (⊤ : Submodule ℤ_[p] (V.carrier →ₗ[ℤ_[p]] ℤ_[p]))
  rw [he]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : ℤ_[p])) n) (by trivial)

/-- The free dual has the literal Hom carrier and contragredient action. -/
abbrev integralRepresentationFreeDual : IntegralRepresentation p G where
  carrier := ModuleCat.of ℤ_[p] (IntegralFreeDual ℤ_[p] V.carrier)
  finite := inferInstance
  action := contragredientAction V.action ℤ_[p]
  continuous := integralFreeDual_continuous p G V

/-- Actual pullback of linear functionals, as an equivariant dual morphism. -/
def integralRepresentationFreeDualMap
    {V W : IntegralRepresentation p G} [Module.Free ℤ_[p] V.carrier]
    [Module.Free ℤ_[p] W.carrier] (f : V ⟶ W) :
    integralRepresentationFreeDual p G W ⟶ integralRepresentationFreeDual p G V := by
  let t : (W.carrier →ₗ[ℤ_[p]] ℤ_[p]) →ₗ[ℤ_[p]] (V.carrier →ₗ[ℤ_[p]] ℤ_[p]) :=
    { toFun := fun l => l.comp f.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨t, ?_⟩
  intro g l
  apply LinearMap.ext
  intro x
  change contragredientAction W.action ℤ_[p] g l (f.1 x) =
    contragredientAction V.action ℤ_[p] g (l.comp f.1) x
  rw [contragredientAction_apply, contragredientAction_apply]
  exact congrArg l (f.2 g⁻¹ x).symm

end
end LeanNTBench.PAdicHodge
