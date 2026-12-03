import Mathlib
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Free

namespace NT0123ProofSupport

variable {R M' M : Type*} [CommRing R]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T' : M' → M') (T : M → M)
  (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
  (hT'zero : T' 0 = 0)
  (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
  (hTadd : ∀ x y, T (x + y) = T x + T y)
  (hTzero : T 0 = 0)
  (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
  (f : M' →ₗ[R] M) (hcomm : ∀ x, f (T' x) = T (f x))

def imageT : LinearMap.range f → LinearMap.range f := fun y =>
  ⟨T y.val, by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨T' x, by rw [hcomm, hx]⟩⟩

include hTadd in
theorem imageT_add (x y : LinearMap.range f) :
    imageT T' T f hcomm (x + y) =
    imageT T' T f hcomm x + imageT T' T f hcomm y := by
  apply Subtype.ext
  exact hTadd x y

include hTsmul in
theorem imageT_smul (r : R) (x : LinearMap.range f) :
    imageT T' T f hcomm (r • x) =
    φ r • imageT T' T f hcomm x := by
  apply Subtype.ext
  exact hTsmul r x

theorem imageT_span (hspan : Submodule.span R (Set.range T') = ⊤) :
    Submodule.span R (Set.range (imageT T' T f hcomm)) = ⊤ := by
  let F := f.rangeRestrict
  have hsurj : Function.Surjective F := f.surjective_rangeRestrict
  have hset : Set.range (imageT T' T f hcomm) = F '' Set.range T' := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj z
      exact ⟨T' x, ⟨x, rfl⟩, Subtype.ext (hcomm x)⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨F x, Subtype.ext (hcomm x).symm⟩
  rw [hset, ← Submodule.map_span, hspan, Submodule.map_top]
  exact F.range_eq_top.mpr hsurj

end NT0123ProofSupport

namespace NT0123ProofSupport

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (φ : R →+* R) {ι : Type*} (b : Module.Basis ι R M)

noncomputable def freeTwistEquiv :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) ≃ₗ[R] M := by
  let e : (ι →₀ R) ≃ₗ[R] M := b.repr.symm
  letI : Algebra R R := φ.toAlgebra
  letI : Module R R := Module.compHom R φ
  exact (Algebra.TensorProduct.equivFinsuppOfBasis R b).trans e

end NT0123ProofSupport

namespace NT0123ProofSupport

variable (R : Type*) [CommRing R] (φ : R →+* R)

theorem map_p_power_ideal (p n : ℕ) :
    (Ideal.span {(p : R) ^ n}).map φ = Ideal.span {(p : R) ^ n} := by
  rw [Ideal.map_span]
  simp

noncomputable def cyclicTwistEquiv (I : Ideal R) (hI : I.map φ = I) :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (R ⧸ I))) ≃ₗ[R] (R ⧸ I) := by
  let q : (R ⧸ I.map φ) ≃ₗ[R] (R ⧸ I) := Submodule.quotEquivOfEq _ _ hI
  letI : Algebra R R := φ.toAlgebra
  letI : Module R R := Module.compHom R φ
  let e := (Ideal.qoutMapEquivTensorQout R (I := I)).symm
  exact e.trans q

end NT0123ProofSupport

namespace NT0123ProofSupport

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T : M → M)
  (hadd : ∀ x y, T (x + y) = T x + T y)
  (hsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)

def semilinearMap : M →ₛₗ[φ] M where
  toFun := T
  map_add' := hadd
  map_smul' := hsmul

noncomputable def linearization :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) →ₗ[R] M :=
  (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars φ
    (ModuleCat.semilinearMapAddEquiv φ (ModuleCat.of R M) (ModuleCat.of R M)
      (semilinearMap φ T hadd hsmul))).hom

theorem linearization_tmul (r : R) (x : M) :
    linearization φ T hadd hsmul
      (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x) = r • T x := by
  rfl

theorem linearization_range :
    (linearization φ T hadd hsmul).range =
      Submodule.span R (Set.range T) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨z, rfl⟩ := hy
    induction z using TensorProduct.induction_on with
    | zero =>
      change (linearization φ T hadd hsmul) 0 ∈ Submodule.span R (Set.range T)
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul r x =>
      change R at r
      change M at x
      change (linearization φ T hadd hsmul)
        (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x) ∈ _
      rw [linearization_tmul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x, rfl⟩)
    | add x y hx hy =>
      change (linearization φ T hadd hsmul) (x + y) ∈ _
      have hmap := (linearization φ T hadd hsmul).map_add x y
      change (linearization φ T hadd hsmul) (x + y) =
        (linearization φ T hadd hsmul) x +
          (linearization φ T hadd hsmul) y at hmap
      rw [hmap]
      exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_le]
    rintro y ⟨x, rfl⟩
    apply LinearMap.mem_range.mpr
    refine ⟨@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ 1 x, ?_⟩
    simp only [linearization_tmul, one_smul]

theorem linearization_surjective_iff :
    Function.Surjective (linearization φ T hadd hsmul) ↔
      Submodule.span R (Set.range T) = ⊤ := by
  rw [← LinearMap.range_eq_top, linearization_range]

end NT0123ProofSupport

namespace NT0123ProofSupport

universe u
variable {R M' M : Type u} [CommRing R]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T' : M' → M') (T : M → M)
  (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
  (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
  (hTadd : ∀ x y, T (x + y) = T x + T y)
  (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
  (f : M' →ₗ[R] M) (hcomm : ∀ x, f (T' x) = T (f x))

noncomputable def baseChangeMap :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M')) →ₗ[R]
      ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) :=
  ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom f)).hom

theorem baseChangeMap_tmul (r : R) (x : M') :
    baseChangeMap φ f
      (@TensorProduct.tmul R _ R M' _ _ (Module.compHom R φ) _ r x) =
      (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r (f x)) := by
  rfl

include hcomm in
theorem linearization_natural :
    f.comp (linearization φ T' hT'add hT'smul) =
      (linearization φ T hTadd hTsmul).comp (baseChangeMap φ f) := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero =>
    change f ((linearization φ T' hT'add hT'smul) 0) =
      (linearization φ T hTadd hTsmul) ((baseChangeMap φ f) 0)
    rw [(linearization φ T' hT'add hT'smul).map_zero,
      (baseChangeMap φ f).map_zero, f.map_zero,
      (linearization φ T hTadd hTsmul).map_zero]
  | tmul r x =>
    change R at r
    change M' at x
    change f ((linearization φ T' hT'add hT'smul)
        (@TensorProduct.tmul R _ R M' _ _ (Module.compHom R φ) _ r x)) =
      (linearization φ T hTadd hTsmul)
        (baseChangeMap φ f
          (@TensorProduct.tmul R _ R M' _ _ (Module.compHom R φ) _ r x))
    rw [baseChangeMap_tmul, linearization_tmul, linearization_tmul, f.map_smul, hcomm]
  | add x y hx hy =>
    change f ((linearization φ T' hT'add hT'smul) (x + y)) =
      (linearization φ T hTadd hTsmul) ((baseChangeMap φ f) (x + y))
    have hmap' := (linearization φ T' hT'add hT'smul).map_add x y
    have hbase := (baseChangeMap φ f).map_add x y
    change (linearization φ T' hT'add hT'smul) (x + y) =
      (linearization φ T' hT'add hT'smul) x +
        (linearization φ T' hT'add hT'smul) y at hmap'
    change (baseChangeMap φ f) (x + y) =
      (baseChangeMap φ f) x + (baseChangeMap φ f) y at hbase
    change f ((linearization φ T' hT'add hT'smul) x) =
      (linearization φ T hTadd hTsmul) ((baseChangeMap φ f) x) at hx
    change f ((linearization φ T' hT'add hT'smul) y) =
      (linearization φ T hTadd hTsmul) ((baseChangeMap φ f) y) at hy
    rw [hmap', hbase, f.map_add,
      (linearization φ T hTadd hTsmul).map_add, hx, hy]

end NT0123ProofSupport

namespace NT0123ProofSupport

open scoped TensorProduct

universe u
variable {R M' M : Type u} [CommRing R]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (f : M' →ₗ[R] M)

theorem baseChangeMap_apply_eq_lTensor :
    letI : Module R R := Module.compHom R φ
    ∀ z : ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M')),
      baseChangeMap φ f z = f.lTensor R z := by
  intro z
  rfl

theorem baseChangeMap_kernel_lifts
    (hflat : letI : Module R R := Module.compHom R φ; Module.Flat R R)
    (z : ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M')))
    (hz : baseChangeMap φ f z = 0) :
    letI : Module R R := Module.compHom R φ;
    ∃ w : R ⊗[R] LinearMap.ker f, (LinearMap.ker f).subtype.lTensor R w = z := by
  letI : Module R R := Module.compHom R φ
  letI : Module.Flat R R := hflat
  have hz' : f.lTensor R z = 0 := by
    rw [← baseChangeMap_apply_eq_lTensor φ f]
    exact hz
  have he := Module.Flat.lTensor_exact R (LinearMap.exact_subtype_ker_map f)
  exact ((he z).mp hz')

end NT0123ProofSupport

namespace NT0123ProofSupport

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T : M → M)
  (hTadd : ∀ x y, T (x + y) = T x + T y)
  (hTzero : T 0 = 0)
  (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
  (N : Submodule R M) (hTN : ∀ x ∈ N, T x ∈ N)

def quotientT : (M ⧸ N) → (M ⧸ N) := fun y =>
  Quotient.liftOn' y (fun x => Submodule.Quotient.mk (T x)) (by
    intro x x' h
    apply (Submodule.Quotient.eq N).mpr
    have hneg : T (-x') = -T x' := by
      apply add_left_cancel (a := T x')
      rw [← hTadd, add_neg_cancel, hTzero, add_neg_cancel]
    rw [sub_eq_add_neg, ← hneg, ← hTadd]
    simpa only [sub_eq_add_neg] using hTN (x - x') (N.quotientRel_def.mp h))

theorem quotientT_mk (x : M) :
    quotientT T hTadd hTzero N hTN (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (T x) := rfl

include hTadd in
theorem quotientT_add (x y : M ⧸ N) :
    quotientT T hTadd hTzero N hTN (x + y) =
      quotientT T hTadd hTzero N hTN x +
        quotientT T hTadd hTzero N hTN y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N y
  simp only [← Submodule.Quotient.mk_add, quotientT_mk, hTadd]

include hTsmul in
theorem quotientT_smul (r : R) (x : M ⧸ N) :
    quotientT T hTadd hTzero N hTN (r • x) =
      φ r • quotientT T hTadd hTzero N hTN x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x
  simp only [← Submodule.Quotient.mk_smul, quotientT_mk, hTsmul]

theorem quotientT_span (hspan : Submodule.span R (Set.range T) = ⊤) :
    Submodule.span R (Set.range (quotientT T hTadd hTzero N hTN)) = ⊤ := by
  let F := Submodule.mkQ N
  have hset : Set.range (quotientT T hTadd hTzero N hTN) =
      F '' Set.range T := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective z
      exact ⟨T x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨F x, rfl⟩
  rw [hset, ← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr N.mkQ_surjective

end NT0123ProofSupport

namespace NT0123ProofSupport

variable (p : ℕ) [Fact p.Prime]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

theorem frobeniusLift_injective (φ : O →+* O)
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) : Function.Injective φ := by
  apply (RingHom.injective_iff_ker_eq_bot φ).mpr
  by_contra hker
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal O
    (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal O))
    (RingHom.ker φ) hker
  have hmem : (p : O) ^ n ∈ RingHom.ker φ := by
    rw [hn]
    exact Ideal.pow_mem_pow hp n
  have hzero : (p : O) ^ n = 0 := by
    have h := (RingHom.mem_ker).mp hmem
    simpa only [map_pow, map_natCast] using h
  have hpne : (p : O) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (pow_ne_zero n hpne) hzero

theorem frobeniusLift_flat (φ : O →+* O)
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    letI : Algebra O O := φ.toAlgebra
    Module.Flat O O := by
  letI : Algebra O O := φ.toAlgebra
  have hinj := frobeniusLift_injective p O φ hp
  have htf : Module.IsTorsionFree O O :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      change φ r * x = 0 at h
      rcases mul_eq_zero.mp h with hr | hx
      · exact Or.inl (hinj (by simpa using hr))
      · exact Or.inr hx)
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htf)

end NT0123ProofSupport

namespace NT0123ProofSupport

universe u
variable {R M' M : Type u} [CommRing R]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T' : M' → M') (T : M → M)
  (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
  (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
  (hTadd : ∀ x y, T (x + y) = T x + T y)
  (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
  (f : M' →ₗ[R] M) (hcomm : ∀ x, f (T' x) = T (f x))

def kernelT : LinearMap.ker f → LinearMap.ker f := fun x =>
  ⟨T' x, by
    change f (T' x) = 0
    rw [hcomm, (LinearMap.mem_ker).mp x.property]
    have hz : T 0 = 0 := by
      have h := hTadd 0 0
      simpa using h
    exact hz⟩

include hT'add in
theorem kernelT_add (x y : LinearMap.ker f) :
    kernelT T' T hTadd f hcomm (x + y) =
      kernelT T' T hTadd f hcomm x + kernelT T' T hTadd f hcomm y := by
  apply Subtype.ext
  exact hT'add x y

include hT'smul in
theorem kernelT_smul (r : R) (x : LinearMap.ker f) :
    kernelT T' T hTadd f hcomm (r • x) =
      φ r • kernelT T' T hTadd f hcomm x := by
  apply Subtype.ext
  exact hT'smul r x

include hcomm hT'add hT'smul hTadd hTsmul in
theorem kernelT_span_of_injective_linearization
    (hflat : letI : Module R R := Module.compHom R φ; Module.Flat R R)
    (hsource : Function.Surjective
      (linearization φ T' hT'add hT'smul))
    (htarget : Function.Injective
      (linearization φ T hTadd hTsmul)) :
    Submodule.span R (Set.range (kernelT T' T hTadd f hcomm)) = ⊤ := by
  let TK := kernelT T' T hTadd f hcomm
  have hTKadd : ∀ x y, TK (x + y) = TK x + TK y :=
    kernelT_add T' T hT'add hTadd f hcomm
  have hTKsmul : ∀ r x, TK (r • x) = φ r • TK x :=
    kernelT_smul φ T' T hT'smul hTadd f hcomm
  apply (linearization_surjective_iff φ TK hTKadd hTKsmul).mp
  intro y
  obtain ⟨z, hz⟩ := hsource y.val
  have hzker : baseChangeMap φ f z = 0 := by
    apply htarget
    have hnat := linearization_natural φ T' T
      hT'add hT'smul hTadd hTsmul f hcomm
    have hnat' := LinearMap.congr_fun hnat z
    change f (linearization φ T' hT'add hT'smul z) =
      linearization φ T hTadd hTsmul (baseChangeMap φ f z) at hnat'
    rw [← hnat', hz, (LinearMap.mem_ker).mp y.property]
    exact (linearization φ T hTadd hTsmul).map_zero.symm
  obtain ⟨w, hw⟩ := baseChangeMap_kernel_lifts φ f hflat z hzker
  refine ⟨w, ?_⟩
  have hcommKer : ∀ x : LinearMap.ker f, (f.ker.subtype) (TK x) = T' (f.ker.subtype x) :=
    fun _ => rfl
  have hnatKer := linearization_natural φ TK T'
    hTKadd hTKsmul hT'add hT'smul f.ker.subtype hcommKer
  have hnatKer' := LinearMap.congr_fun hnatKer w
  change (f.ker.subtype) (linearization φ TK hTKadd hTKsmul w) =
    linearization φ T' hT'add hT'smul
      (baseChangeMap φ f.ker.subtype w) at hnatKer'
  apply Subtype.ext
  change (f.ker.subtype) (linearization φ TK hTKadd hTKsmul w) = y.val
  calc
    _ = linearization φ T' hT'add hT'smul
          (baseChangeMap φ f.ker.subtype w) := hnatKer'
    _ = linearization φ T' hT'add hT'smul z := by
      rw [baseChangeMap_apply_eq_lTensor φ f.ker.subtype, hw]
    _ = y.val := hz

end NT0123ProofSupport
