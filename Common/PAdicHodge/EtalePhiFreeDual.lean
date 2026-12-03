import Common.PAdicHodge.EtalePhiModule

/-! Concrete free-dual Frobenius. Its construction uses only the spanning
criterion for étaleness and finite free linear algebra. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section Basis
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] (b : Module.Basis ι R M) (φ : R →+* R)

/-- Apply φ to the coordinates in a fixed finite basis. -/
def basisSemilinearMap : M →ₛₗ[φ] M := by
  let c : (ι → R) →ₛₗ[φ] (ι → R) := {
    toFun := fun x i => φ (x i)
    map_add' := fun x y => by ext i; simp
    map_smul' := fun r x => by ext i; simp }
  exact b.equivFun.symm.toLinearMap.comp (c.comp b.equivFun.toLinearMap)

@[simp] theorem basisSemilinearMap_basis (i : ι) : basisSemilinearMap b φ (b i) = b i := by
  classical
  apply b.equivFun.injective
  ext j
  simp [basisSemilinearMap]

/-- Apply φ to the values of a functional on the chosen basis. -/
def basisDualSemilinearMap : (M →ₗ[R] R) →ₛₗ[φ] (M →ₗ[R] R) where
  toFun f := b.constr R (fun i => φ (f (b i)))
  map_add' f g := by apply b.ext; intro i; simp only [Module.Basis.constr_basis, LinearMap.add_apply, map_add]
  map_smul' r f := by apply b.ext; intro i; simp only [Module.Basis.constr_basis, LinearMap.smul_apply, map_mul, smul_eq_mul]

@[simp] theorem basisDualSemilinearMap_apply_basis (f : M →ₗ[R] R) (i : ι) :
    basisDualSemilinearMap b φ f (b i) = φ (f (b i)) := by
  exact b.constr_basis R _ i

theorem basisDualSemilinearMap_pairing (f : M →ₗ[R] R) (x : M) :
    basisDualSemilinearMap b φ f (basisSemilinearMap b φ x) = φ (f x) := by
  have h : (basisDualSemilinearMap b φ f).comp (basisSemilinearMap b φ) =
      φ.toSemilinearMap.comp f := by
    apply b.ext
    intro i
    simp
  exact LinearMap.congr_fun h x
end Basis

section Free
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {φ : R →+* R}
variable (M : EtalePhiModule R φ) {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R M.carrier)

/-- The linear map with the same basis images as Frobenius. -/
def frobeniusBasisLinear : M.carrier →ₗ[R] M.carrier :=
  b.constr R (fun i => M.frobenius (b i))

theorem frobeniusBasisLinear_factor :
    (frobeniusBasisLinear M b).comp (basisSemilinearMap b φ) = M.frobenius := by
  apply b.ext
  intro i
  simp only [LinearMap.comp_apply, basisSemilinearMap_basis, frobeniusBasisLinear,
    Module.Basis.constr_basis]

theorem frobeniusBasisLinear_surjective : Function.Surjective (frobeniusBasisLinear M b) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← M.etale]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact ⟨basisSemilinearMap b φ x,
    LinearMap.congr_fun (frobeniusBasisLinear_factor M b) x⟩

/-- Étaleness makes the matrix of Frobenius invertible. -/
def frobeniusBasisEquiv : M.carrier ≃ₗ[R] M.carrier :=
  LinearEquiv.ofBijective (frobeniusBasisLinear M b)
    (IsNoetherian.bijective_of_surjective_endomorphism _
      (frobeniusBasisLinear_surjective M b))

/-- The actual contragredient semilinear operator on the free dual. -/
def freeDualFrobenius : (M.carrier →ₗ[R] R) →ₛₗ[φ] (M.carrier →ₗ[R] R) where
  toFun f := (basisDualSemilinearMap b φ f).comp (frobeniusBasisEquiv M b).symm.toLinearMap
  map_add' f g := by ext x; simp
  map_smul' r f := by ext x; simp

theorem freeDualFrobenius_pairing (f : M.carrier →ₗ[R] R) (x : M.carrier) :
    freeDualFrobenius M b f (M.frobenius x) = φ (f x) := by
  have hx : M.frobenius x = frobeniusBasisEquiv M b (basisSemilinearMap b φ x) :=
    (LinearMap.congr_fun (frobeniusBasisLinear_factor M b) x).symm
  change basisDualSemilinearMap b φ f ((frobeniusBasisEquiv M b).symm (M.frobenius x)) = _
  rw [hx, LinearEquiv.symm_apply_apply]
  exact basisDualSemilinearMap_pairing b φ f x

@[simp] theorem basisDualSemilinearMap_dualBasis [DecidableEq ι] (i : ι) :
    basisDualSemilinearMap b φ (b.dualBasis i) = b.dualBasis i := by
  classical
  apply b.ext
  intro j
  simp only [basisDualSemilinearMap_apply_basis, Module.Basis.dualBasis_apply_self]
  split_ifs <;> simp

theorem freeDualFrobenius_etale :
    Submodule.span R (Set.range (freeDualFrobenius M b)) = ⊤ := by
  classical
  let e : (M.carrier →ₗ[R] R) ≃ₗ[R] (M.carrier →ₗ[R] R) :=
    LinearEquiv.arrowCongr (frobeniusBasisEquiv M b) (LinearEquiv.refl R R)
  have hi (i : ι) : freeDualFrobenius M b (b.dualBasis i) = e (b.dualBasis i) := by
    ext x
    change basisDualSemilinearMap b φ (b.dualBasis i)
      ((frobeniusBasisEquiv M b).symm x) = b.dualBasis i ((frobeniusBasisEquiv M b).symm x)
    rw [basisDualSemilinearMap_dualBasis M b i]
  apply top_unique
  rw [← (b.dualBasis.map e).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  exact ⟨b.dualBasis i, hi i⟩

/-- The concrete étale free-dual object. The chosen basis is used only to
construct the uniquely specified contragredient Frobenius. -/
abbrev etalePhiFreeDual [Module.Free R M.carrier] : EtalePhiModule R φ where
  carrier := ModuleCat.of R (M.carrier →ₗ[R] R)
  finite := inferInstance
  frobenius := freeDualFrobenius M (Module.Free.chooseBasis R M.carrier)
  etale := freeDualFrobenius_etale M (Module.Free.chooseBasis R M.carrier)

/-- The pairing rule determines the operator, so it does not depend on the
basis used in its construction. -/
theorem freeDualFrobenius_unique
    (T : (M.carrier →ₗ[R] R) →ₛₗ[φ] (M.carrier →ₗ[R] R))
    (h : ∀ f x, T f (M.frobenius x) = φ (f x)) :
    T = freeDualFrobenius M b := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext_on_range M.etale
  intro x
  rw [h, freeDualFrobenius_pairing]

/-- Pullback commutes with the canonical dual operators. -/
theorem freeDualFrobenius_comp {N : EtalePhiModule R φ}
    {κ : Type*} [Fintype κ] (c : Module.Basis κ R N.carrier)
    (f : M.carrier →ₗ[R] N.carrier)
    (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (l : N.carrier →ₗ[R] R) :
    (freeDualFrobenius N c l).comp f = freeDualFrobenius M b (l.comp f) := by
  apply LinearMap.ext_on_range M.etale
  intro x
  change freeDualFrobenius N c l (f (M.frobenius x)) =
    freeDualFrobenius M b (l.comp f) (M.frobenius x)
  rw [hf, freeDualFrobenius_pairing, freeDualFrobenius_pairing]
  rfl

/-- Actual precomposition on the free dual carriers. -/
def freeDualPullback {N : Type*} [AddCommGroup N] [Module R N]
    (f : M.carrier →ₗ[R] N) : (N →ₗ[R] R) →ₗ[R] (M.carrier →ₗ[R] R) where
  toFun l := l.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback as a morphism of the actual free-dual φ-modules. -/
def etalePhiFreeDualMap
    {M N : EtalePhiModule R φ} [Module.Free R M.carrier] [Module.Free R N.carrier]
    (f : M ⟶ N) : etalePhiFreeDual (φ := φ) N ⟶ etalePhiFreeDual (φ := φ) M :=
  ⟨freeDualPullback M f.1,
    freeDualFrobenius_comp M (Module.Free.chooseBasis R M.carrier)
      (Module.Free.chooseBasis R N.carrier) f.1 f.2⟩
end Free

end
end LeanNTBench.PAdicHodge
