import Common.PAdicHodge.CyclicSemilinearDual
import Common.PAdicHodge.SemilinearTransport
import Common.PAdicHodge.CohenTorsionCoefficient
import Common.PAdicHodge.IntegralTorsionDualFinite

/-! The actual torsion dual Hom_O(M,Frac(O)/O), with its uniquely determined
étale semilinear operator. No Fontaine comparison is used in this construction. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)
variable (M : EtalePhiModule O D.frobeniusLift) (hM : Module.IsTorsion O M.carrier)

include hM in
/-- Cyclic coordinates construct the contragredient operator with the
required pairing rule and spanning property. -/
theorem exists_torsionDualFrobenius :
    ∃ T : IntegralTorsionDual O M.carrier →ₛₗ[D.frobeniusLift]
        IntegralTorsionDual O M.carrier,
      (∀ f x, T f (M.frobenius x) = cohenFractionModuleFrobenius p E O D (f x)) ∧
        Submodule.span O (Set.range T) = ⊤ := by
  classical
  have hp : Irreducible (p : O) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr D.maximalIdeal_eq
  obtain ⟨ι, hi, e, ⟨c⟩⟩ := exists_powerCoordinates_equiv O (p : O) hp M.carrier hM
  letI := hi
  let φ := D.frobeniusLift
  have ha : φ (p : O) = p := map_natCast _ _
  let ψ := cohenFractionModuleFrobenius p E O D
  let t := semilinearTransport c M.frobenius
  have ht : Submodule.span O (Set.range t) = ⊤ :=
    semilinearTransport_etale c M.frobenius M.etale
  let td := cyclicSemilinearDual O (p : O) φ ha e t ht ψ
  have htd : Submodule.span O (Set.range td) = ⊤ :=
    cyclicSemilinearDual_etale O (p : O) φ ha e t ht ψ
      (fun i => cohenTorsionCoefficient p O (e i))
      (fun i => cohenTorsionCoefficient_annihilated p O (e i))
      (fun i => cohenTorsionCoefficient_frobenius p E O D (e i))
      (fun i x hx => cohenTorsionCoefficient_generates p O (e i) x hx)
  let d : IntegralTorsionDual O M.carrier ≃ₗ[O]
      (PowerCoordinates O (p : O) e →ₗ[O] FractionModule O) :=
    LinearEquiv.arrowCongr c (LinearEquiv.refl O (FractionModule O))
  refine ⟨semilinearTransport d.symm td, ?_, semilinearTransport_etale d.symm td htd⟩
  intro f x
  have hx : t (c x) = c (M.frobenius x) := by simp [t]
  change td (d f) (c (M.frobenius x)) = ψ (f x)
  rw [← hx]
  change cyclicSemilinearDual O (p : O) φ ha e t ht ψ (d f) (t (c x)) = _
  rw [cyclicSemilinearDual_pairing]
  simp [d]

/-- The unique contragredient operator on the literal torsion Hom module. -/
def torsionDualFrobenius : IntegralTorsionDual O M.carrier →ₛₗ[D.frobeniusLift]
    IntegralTorsionDual O M.carrier :=
  (exists_torsionDualFrobenius p E O D M hM).choose

theorem torsionDualFrobenius_pairing (f : IntegralTorsionDual O M.carrier)
    (x : M.carrier) :
    torsionDualFrobenius p E O D M hM f (M.frobenius x) =
      cohenFractionModuleFrobenius p E O D (f x) :=
  (exists_torsionDualFrobenius p E O D M hM).choose_spec.1 f x

theorem torsionDualFrobenius_etale :
    Submodule.span O (Set.range (torsionDualFrobenius p E O D M hM)) = ⊤ :=
  (exists_torsionDualFrobenius p E O D M hM).choose_spec.2

/-- The concrete torsion dual in the category of étale φ-modules. -/
abbrev etalePhiTorsionDual : EtalePhiModule O D.frobeniusLift where
  carrier := ModuleCat.of O (IntegralTorsionDual O M.carrier)
  finite := integralTorsionDual_finite O M.carrier hM
  frobenius := torsionDualFrobenius p E O D M hM
  etale := torsionDualFrobenius_etale p E O D M hM

/-- The pairing rule uniquely specifies the torsion-dual operator, so its
construction is independent of the chosen cyclic decomposition. -/
theorem torsionDualFrobenius_unique
    (T : IntegralTorsionDual O M.carrier →ₛₗ[D.frobeniusLift]
      IntegralTorsionDual O M.carrier)
    (h : ∀ f x, T f (M.frobenius x) = cohenFractionModuleFrobenius p E O D (f x)) :
    T = torsionDualFrobenius p E O D M hM := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext_on_range M.etale
  intro x
  rw [h, torsionDualFrobenius_pairing]

/-- Pullback of functionals commutes with the actual torsion-dual Frobenius. -/
theorem torsionDualFrobenius_comp
    (N : EtalePhiModule O D.frobeniusLift) (hN : Module.IsTorsion O N.carrier)
    (f : M.carrier →ₗ[O] N.carrier)
    (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (l : IntegralTorsionDual O N.carrier) :
    (torsionDualFrobenius p E O D N hN l).comp f =
      torsionDualFrobenius p E O D M hM (l.comp f) := by
  apply LinearMap.ext_on_range M.etale
  intro x
  change torsionDualFrobenius p E O D N hN l (f (M.frobenius x)) =
    torsionDualFrobenius p E O D M hM (l.comp f) (M.frobenius x)
  rw [hf, torsionDualFrobenius_pairing, torsionDualFrobenius_pairing]
  rfl

/-- The actual contravariant map between torsion φ-duals. -/
def etalePhiTorsionDualMap
    {M N : EtalePhiModule O D.frobeniusLift}
    (hM : Module.IsTorsion O M.carrier) (hN : Module.IsTorsion O N.carrier)
    (f : M ⟶ N) : etalePhiTorsionDual p E O D N hN ⟶ etalePhiTorsionDual p E O D M hM :=
  ⟨{ toFun := fun l => l.comp f.1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
    torsionDualFrobenius_comp p E O D M hM N hN f.1 f.2⟩

end
end LeanNTBench.PAdicHodge
