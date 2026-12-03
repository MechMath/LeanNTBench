import solutions.ProofSupport.NT0123FiniteTwist

open scoped ChangeOfRings TensorProduct

namespace NT0123MixedUniverse

universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (T : M → M)
  (hadd : ∀ x y, T (x + y) = T x + T y)
  (hsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)

noncomputable def linearization :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) →ₗ[R] M := by
  let regular : Module R M := inferInstance
  letI tw : Module R R := Module.compHom R φ
  let bil : R →ₛₗ[φ] M →ₛₗ[φ] M := by
    refine { toFun := fun r => ?_, map_add' := ?_, map_smul' := ?_ }
    · refine { toFun := fun x => @SMul.smul R M regular.toSMul r (T x), map_add' := ?_, map_smul' := ?_ }
      · intro x y
        rw [hadd]
        letI : Module R M := regular
        exact smul_add r (T x) (T y)
      · intro c x
        letI : Module R M := regular
        change @SMul.smul R M regular.toSMul r (T (c • x)) =
          @SMul.smul R M regular.toSMul (φ c)
            (@SMul.smul R M regular.toSMul r (T x))
        rw [hsmul]
        exact smul_comm r (φ c) (T x)
    · intro r s
      ext x
      change @SMul.smul R M regular.toSMul (r + s) (T x) =
        @SMul.smul R M regular.toSMul r (T x) +
          @SMul.smul R M regular.toSMul s (T x)
      letI : Module R M := regular
      exact add_smul r s (T x)
    · intro c r
      ext x
      change @SMul.smul R M regular.toSMul (φ c * r) (T x) =
        @SMul.smul R M regular.toSMul (φ c)
          (@SMul.smul R M regular.toSMul r (T x))
      letI : Module R M := regular
      exact mul_smul (φ c) r (T x)
  let l := TensorProduct.lift bil
  let B := (ModuleCat.extendScalars φ).obj (@ModuleCat.of R _ M _ regular)
  refine @LinearMap.mk R R _ _ (RingHom.id R)
    B M _ _ B.isModule regular
    { toFun := l, map_add' := l.map_add } ?_
  intro c z
  induction z using TensorProduct.induction_on with
  | zero =>
    dsimp only
    have hz : @SMul.smul R B B.isModule.toSMul c (0 : B) = 0 := by
      letI : Module R B := B.isModule
      exact smul_zero c
    change l (@SMul.smul R B B.isModule.toSMul c (0 : B)) =
      @SMul.smul R M regular.toSMul c (l 0)
    rw [hz]
    have hl : l (0 : TensorProduct R R M) = 0 := l.map_zero
    change l 0 = c • l 0
    rw [hl, smul_zero]
  | tmul r x =>
    change R at r
    change M at x
    dsimp only
    change l (@SMul.smul R B B.isModule.toSMul c
        (@TensorProduct.tmul R _ R M _ _ tw _ r x)) =
      @SMul.smul R M regular.toSMul c
        (l (@TensorProduct.tmul R _ R M _ _ tw _ r x))
    have hs : @SMul.smul R B B.isModule.toSMul c
        (@TensorProduct.tmul R _ R M _ _ tw _ r x) =
        @TensorProduct.tmul R _ R M _ _ tw _ (c * r) x := by
      exact ModuleCat.ExtendScalars.smul_tmul
        (M := @ModuleCat.of R _ M _ regular) φ c r x
    rw [hs]
    change @SMul.smul R M regular.toSMul (c * r) (T x) =
      @SMul.smul R M regular.toSMul c
        (@SMul.smul R M regular.toSMul r (T x))
    change (c * r) • T x = c • r • T x
    exact mul_smul c r (T x)
  | add x y hx hy =>
    dsimp only
    change l (@SMul.smul R B B.isModule.toSMul c (x + y)) =
      @SMul.smul R M regular.toSMul c (l (x + y))
    letI : Module R B := B.isModule
    letI : Module R M := regular
    have hs : @SMul.smul R B B.isModule.toSMul c (x + y) =
        @SMul.smul R B B.isModule.toSMul c x +
          @SMul.smul R B B.isModule.toSMul c y := by
      exact B.isModule.smul_add c x y
    rw [hs]
    change l (@SMul.smul R B B.isModule.toSMul c x +
        @SMul.smul R B B.isModule.toSMul c y) =
      @SMul.smul R M regular.toSMul c (l (x + y))
    have ha := l.map_add
      (@SMul.smul R B B.isModule.toSMul c x)
      (@SMul.smul R B B.isModule.toSMul c y)
    have hb := l.map_add x y
    calc
      _ = l (@SMul.smul R B B.isModule.toSMul c x) +
            l (@SMul.smul R B B.isModule.toSMul c y) := ha
      _ = @SMul.smul R M regular.toSMul c (l x) +
            @SMul.smul R M regular.toSMul c (l y) := congrArg₂ (· + ·) hx hy
      _ = @SMul.smul R M regular.toSMul c (l x + l y) :=
        (regular.smul_add c (l x) (l y)).symm
      _ = _ := congrArg (@SMul.smul R M regular.toSMul c) hb.symm

end NT0123MixedUniverse

namespace NT0123MixedUniverse
universe u v w
variable {R : Type u} {M' : Type v} {M : Type w}
  [CommRing R] [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  (φ : R →+* R) (f : M' →ₗ[R] M)

noncomputable def baseChangeMap :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M')) →ₗ[R]
      ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) := by
  letI : Algebra R R := φ.toAlgebra
  letI : Module R R := Module.compHom R φ
  exact f.baseChange R

theorem baseChangeMap_tmul (r : R) (x : M') :
    baseChangeMap φ f
      (@TensorProduct.tmul R _ R M' _ _ (Module.compHom R φ) _ r x) =
      (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r (f x)) := by
  rfl

theorem linearization_tmul (T : M → M)
    (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
    (r : R) (x : M) :
    linearization φ T hadd hsmul
      (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x) = r • T x := by
  rfl

theorem linearization_range (T : M → M)
    (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x) :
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
    simpa only [linearization_tmul, one_smul]

theorem linearization_surjective_iff (T : M → M)
    (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x) :
    Function.Surjective (linearization φ T hadd hsmul) ↔
      Submodule.span R (Set.range T) = ⊤ := by
  rw [← LinearMap.range_eq_top, linearization_range]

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

theorem linearization_natural
    (T' : M' → M') (T : M → M)
    (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
    (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
    (hTadd : ∀ x y, T (x + y) = T x + T y)
    (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
    (hcomm : ∀ x, f (T' x) = T (f x)) :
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

def kernelT (T' : M' → M') (T : M → M)
    (hTadd : ∀ x y, T (x + y) = T x + T y)
    (hcomm : ∀ x, f (T' x) = T (f x)) :
    LinearMap.ker f → LinearMap.ker f := fun x =>
  ⟨T' x, by
    change f (T' x) = 0
    rw [hcomm, (LinearMap.mem_ker).mp x.property]
    have hz : T 0 = 0 := by
      have h := hTadd 0 0
      simpa using h
    exact hz⟩


theorem kernelT_add (T' : M' → M') (T : M → M)
    (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
    (hTadd : ∀ x y, T (x + y) = T x + T y)
    (hcomm : ∀ x, f (T' x) = T (f x))
    (x y : LinearMap.ker f) :
    kernelT f T' T hTadd hcomm (x + y) =
      kernelT f T' T hTadd hcomm x + kernelT f T' T hTadd hcomm y := by
  apply Subtype.ext
  exact hT'add x y

theorem kernelT_smul (T' : M' → M') (T : M → M)
    (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
    (hTadd : ∀ x y, T (x + y) = T x + T y)
    (hcomm : ∀ x, f (T' x) = T (f x))
    (r : R) (x : LinearMap.ker f) :
    kernelT f T' T hTadd hcomm (r • x) =
      φ r • kernelT f T' T hTadd hcomm x := by
  apply Subtype.ext
  exact hT'smul r x

theorem kernelT_span_of_injective_linearization
    (T' : M' → M') (T : M → M)
    (hT'add : ∀ x y, T' (x + y) = T' x + T' y)
    (hT'smul : ∀ (r : R) (x : M'), T' (r • x) = φ r • T' x)
    (hTadd : ∀ x y, T (x + y) = T x + T y)
    (hTsmul : ∀ (r : R) (x : M), T (r • x) = φ r • T x)
    (hcomm : ∀ x, f (T' x) = T (f x))
    (hflat : letI : Module R R := Module.compHom R φ; Module.Flat R R)
    (hsource : Function.Surjective (linearization φ T' hT'add hT'smul))
    (htarget : Function.Injective (linearization φ T hTadd hTsmul)) :
    Submodule.span R (Set.range (kernelT f T' T hTadd hcomm)) = ⊤ := by
  let TK := kernelT f T' T hTadd hcomm
  have hTKadd : ∀ x y, TK (x + y) = TK x + TK y :=
    kernelT_add f T' T hT'add hTadd hcomm
  have hTKsmul : ∀ r x, TK (r • x) = φ r • TK x :=
    kernelT_smul φ f T' T hT'smul hTadd hcomm
  apply (linearization_surjective_iff φ TK hTKadd hTKsmul).mp
  intro y
  obtain ⟨z, hz⟩ := hsource y.val
  have hzker : baseChangeMap φ f z = 0 := by
    apply htarget
    have hnat := linearization_natural φ f T' T
      hT'add hT'smul hTadd hTsmul hcomm
    have hnat' := LinearMap.congr_fun hnat z
    change f (linearization φ T' hT'add hT'smul z) =
      linearization φ T hTadd hTsmul (baseChangeMap φ f z) at hnat'
    rw [← hnat', hz, (LinearMap.mem_ker).mp y.property]
    exact (linearization φ T hTadd hTsmul).map_zero.symm
  obtain ⟨w, hw⟩ := baseChangeMap_kernel_lifts φ f hflat z hzker
  refine ⟨w, ?_⟩
  have hcommKer : ∀ x : LinearMap.ker f,
      (f.ker.subtype) (TK x) = T' (f.ker.subtype x) := fun _ => rfl
  have hnatKer := linearization_natural φ f.ker.subtype TK T'
    hTKadd hTKsmul hT'add hT'smul hcommKer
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

end NT0123MixedUniverse

namespace NT0123MixedUniverse

variable (p : ℕ)
  (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (φ : O →+* O) (E : Type*) [Field E]
  (π : O →+* E) (hπsurj : Function.Surjective π)
  (hπker : RingHom.ker π = Ideal.span {(p : O)})
  (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M]
  (T : M → M) (hadd : ∀ x y, T (x + y) = T x + T y)
  (hsmul : ∀ (r : O) (x : M), T (r • x) = φ r • T x)
  (hspan : Submodule.span O (Set.range T) = ⊤)

include p π hπsurj hπker hadd hsmul hspan in
theorem finite_linearization_injective :
    Function.Injective (linearization φ T hadd hsmul) := by
  obtain ⟨e⟩ := NT0123ProofSupport.finiteTwistEquiv p O φ E π hπsurj hπker M
  exact IsNoetherian.injective_of_surjective_of_injective e.toLinearMap
    (linearization φ T hadd hsmul) e.injective
    ((linearization_surjective_iff φ T hadd hsmul).mpr hspan)

end NT0123MixedUniverse
