import Mathlib

namespace GreenbergScratch
open scoped Classical TensorProduct WeierstrassCurve.Affine

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]
  (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
  [IsGalois ℚ K] [FiniteDimensional ℚ K]
  (H : Subgroup (K ≃ₐ[ℚ] K))

private noncomputable def pointInclusion :
    W⟮↥(IntermediateField.fixedField H)⟯ →+ W⟮K⟯ :=
  WeierstrassCurve.Affine.Point.baseChange ↥(IntermediateField.fixedField H) K

omit [W.IsElliptic] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K] in
private theorem pointInclusion_injective :
    Function.Injective (pointInclusion W K H) := by
  unfold pointInclusion
  exact WeierstrassCurve.Affine.Point.map_injective
    (W' := W.toAffine) (Algebra.ofId ↥(IntermediateField.fixedField H) K)

omit [W.IsElliptic] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K] in
private theorem fixed_point_descent (a : W⟮K⟯)
    (ha : ∀ h : H, WeierstrassCurve.Affine.Point.map
      ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a = a) :
    ∃ b : W⟮↥(IntermediateField.fixedField H)⟯,
      pointInclusion W K H b = a := by
  classical
  cases a with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hxy =>
    have hx : x ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro h hh
      have heq := ha ⟨h, hh⟩
      exact (WeierstrassCurve.Affine.Point.some.inj heq).1
    have hy : y ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro h hh
      have heq := ha ⟨h, hh⟩
      exact (WeierstrassCurve.Affine.Point.some.inj heq).2
    let x' : ↥(IntermediateField.fixedField H) := ⟨x, hx⟩
    let y' : ↥(IntermediateField.fixedField H) := ⟨y, hy⟩
    have hxy' : (W.baseChange ↥(IntermediateField.fixedField H)).toAffine.Nonsingular x' y' := by
      exact ((WeierstrassCurve.Affine.baseChange_nonsingular
        (W := W.toAffine) (f := Algebra.ofId ↥(IntermediateField.fixedField H) K)
        x' y' (Algebra.ofId ↥(IntermediateField.fixedField H) K).injective)).mp hxy
    exact ⟨.some x' y' hxy', rfl⟩

omit [W.IsElliptic] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K] in
private theorem pointInclusion_fixed
    (b : W⟮↥(IntermediateField.fixedField H)⟯) (h : H) :
    WeierstrassCurve.Affine.Point.map
      ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) (pointInclusion W K H b) =
        pointInclusion W K H b := by
  classical
  cases b with
  | zero => rfl
  | some x y hxy =>
    have hx : (h : K ≃ₐ[ℚ] K) (x : K) = x := by
      have hh := (IntermediateField.mem_fixedField_iff (H := H) (x : K)).mp x.property
      exact hh h.val h.property
    have hy : (h : K ≃ₐ[ℚ] K) (y : K) = y := by
      have hh := (IntermediateField.mem_fixedField_iff (H := H) (y : K)).mp y.property
      exact hh h.val h.property
    simp only [pointInclusion, WeierstrassCurve.Affine.Point.map_some]
    congr 1

private def fixedPointSubgroup : AddSubgroup W⟮K⟯ where
  carrier := {a | ∀ h : H, WeierstrassCurve.Affine.Point.map
    ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a = a}
  zero_mem' h := map_zero _
  add_mem' ha hb h := by
    rw [map_add, ha h, hb h]
  neg_mem' ha h := by
    rw [map_neg, ha h]

private noncomputable def pointFixedMap :
    W⟮↥(IntermediateField.fixedField H)⟯ →+
      ↥(fixedPointSubgroup W K H) :=
  (pointInclusion W K H).codRestrict _ (fun b => pointInclusion_fixed W K H b)

private noncomputable def pointFixedEquiv :
    W⟮↥(IntermediateField.fixedField H)⟯ ≃+
      ↥(fixedPointSubgroup W K H) := by
  apply AddEquiv.ofBijective (pointFixedMap W K H)
  constructor
  · intro a b h
    apply pointInclusion_injective W K H
    exact congrArg Subtype.val h
  · intro a
    obtain ⟨b, hb⟩ := fixed_point_descent W K H a.val a.property
    exact ⟨b, Subtype.ext hb⟩

end GreenbergScratch

namespace GreenbergHom

variable {G Q V A B : Type*} [Group G] [Group Q]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  (H : Subgroup G) [H.Normal] (r : G →* Q) (hr : Function.Surjective r)
  (σ : Representation ℂ G V) (σ' : Representation ℂ Q V)
  (hσ : ∀ g : G, σ g = σ' (r g))
  (ρ : Representation ℂ G A) (τ : Representation ℂ Q B)
  (e : B ≃ₗ[ℂ] Representation.invariants (ρ.comp H.subtype))
  (he : ∀ (g : G) (b : B), e (τ (r g) b) = (ρ.toInvariants H) g (e b))

include r hr hσ e he in
private noncomputable def intertwiner_equiv
    (hker : H ≤ σ.ker) :
    Representation.IntertwiningMap σ' τ ≃ₗ[ℂ]
      Representation.IntertwiningMap σ ρ := by
  let T : B →ₗ[ℂ] A := (Representation.invariants (ρ.comp H.subtype)).subtype.comp e.toLinearMap
  have hT : ∀ g : G, T ∘ₗ τ (r g) = ρ g ∘ₗ T := by
    intro g
    ext b
    exact congrArg Subtype.val (he g b)
  let toFun : Representation.IntertwiningMap σ' τ →ₗ[ℂ]
      Representation.IntertwiningMap σ ρ :=
    {
      toFun := fun f => ⟨T.comp f.toLinearMap, by
        intro g
        ext v
        change T (f (σ g v)) = ρ g (T (f v))
        rw [hσ g, f.isIntertwining]
        exact LinearMap.congr_fun (hT g) (f v)⟩
      map_add' := by intros; apply Representation.IntertwiningMap.ext; ext; simp [T]
      map_smul' := by intros; apply Representation.IntertwiningMap.ext; ext; simp [T]
    }
  apply LinearEquiv.ofBijective toFun
  constructor
  · intro f₁ f₂ hf
    apply Representation.IntertwiningMap.ext
    ext v
    have hv := congrArg (fun f : Representation.IntertwiningMap σ ρ => f v) hf
    change T (f₁ v) = T (f₂ v) at hv
    exact e.injective (Subtype.ext hv)
  · intro f
    let f' : Representation.IntertwiningMap σ' τ := ⟨e.symm.toLinearMap.comp
        (f.toLinearMap.codRestrict (Representation.invariants (ρ.comp H.subtype)) (by
          intro v h
          change ρ h (f v) = f v
          rw [← f.isIntertwining]
          have hh : σ h = LinearMap.id := by
            have hmem : h.val ∈ σ.ker := hker h.property
            exact hmem
          rw [hh]
          rfl)), by
        intro q
        obtain ⟨g, rfl⟩ := hr q
        ext v
        apply e.injective
        change e (e.symm ⟨f (σ' (r g) v), _⟩) =
          e (τ (r g) (e.symm ⟨f v, _⟩))
        rw [he]
        simp only [e.apply_symm_apply]
        apply Subtype.ext
        change f (σ' (r g) v) = ρ g (f v)
        rw [← hσ g, f.isIntertwining]⟩
    refine ⟨f', ?_⟩
    apply Representation.IntertwiningMap.ext
    ext v
    change T (f' v) = f v
    change (e (f' v)).val = f v
    simp [f']

end GreenbergHom

namespace GreenbergScratch
open scoped Classical WeierstrassCurve.Affine

@[reducible] private noncomputable def pointGaloisAction
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) : DistribMulAction H W⟮K⟯ where
  smul h a := WeierstrassCurve.Affine.Point.map
    ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a
  one_smul a := by simpa using (WeierstrassCurve.Affine.Point.map_id (W' := W.toAffine) a)
  mul_smul g h a := by
    simpa only using (WeierstrassCurve.Affine.Point.map_map
      (W' := W.toAffine) (f := ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K))
      (g := ((g : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K)) a).symm
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _

end GreenbergScratch

namespace GreenbergTensor
open scoped Classical TensorProduct

variable {H A : Type*} [Group H] [Fintype H] [AddCommGroup A]
  [DistribMulAction H A]

private def fixed : AddSubgroup A where
  carrier := {a | ∀ h : H, h • a = a}
  zero_mem' h := smul_zero h
  add_mem' ha hb h := by rw [smul_add, ha h, hb h]
  neg_mem' ha h := by rw [smul_neg, ha h]

private def norm : A →+ ↥(fixed (H := H) (A := A)) where
  toFun a := ⟨∑ h : H, h • a, by
    intro k
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact Function.Bijective.sum_comp (Group.mulLeft_bijective k) (fun h : H => h • a)⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [Finset.sum_add_distrib, smul_add]

private def incl : ↥(fixed (H := H) (A := A)) →+ A :=
  (fixed (H := H) (A := A)).subtype

private theorem incl_norm (a : ↥(fixed (H := H) (A := A))) :
    norm (H := H) (A := A) (incl a) = Fintype.card H • a := by
  ext
  change (∑ h : H, h • (a : A)) = (Fintype.card H • a : A)
  have ha : ∀ h : H, h • (a : A) = a := a.property
  simp_rw [ha]
  simp

private noncomputable def tincl : (ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) →ₗ[ℂ] (ℂ ⊗[ℤ] A) :=
  TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ (incl (H := H) (A := A)).toIntLinearMap

private noncomputable def tnorm : (ℂ ⊗[ℤ] A) →ₗ[ℂ] (ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) :=
  TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ (norm (H := H) (A := A)).toIntLinearMap

omit [Fintype H] in
private theorem tincl_tmul (c : ℂ) (a : ↥(fixed (H := H) (A := A))) :
    tincl (H := H) (A := A) (c ⊗ₜ a) = c ⊗ₜ (a : A) := rfl

private theorem tnorm_tmul (c : ℂ) (a : A) :
    tnorm (H := H) (A := A) (c ⊗ₜ a) = c ⊗ₜ (norm (H := H) (A := A) a) := rfl

private theorem tnorm_tincl (x : ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) :
    tnorm (H := H) (A := A) (tincl (H := H) (A := A) x) =
      (Fintype.card H : ℂ) • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [tincl_tmul, tnorm_tmul, show norm (H := H) (A := A) (a : A) =
      Fintype.card H • a from incl_norm (H := H) (A := A) a]
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

omit [Fintype H] in
private theorem rho_tmul (ρ : Representation ℂ H (ℂ ⊗[ℤ] A))
    (hρ : ∀ (h : H) (a : A), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a))
    (h : H) (c : ℂ) (a : A) : ρ h (c ⊗ₜ a) = c ⊗ₜ (h • a) := by
  calc
    ρ h (c ⊗ₜ a) = ρ h (c • (1 ⊗ₜ a)) := by simp [TensorProduct.smul_tmul']
    _ = c • (1 ⊗ₜ (h • a)) := by rw [map_smul, hρ]
    _ = c ⊗ₜ (h • a) := by simp [TensorProduct.smul_tmul']

private theorem tincl_tnorm (ρ : Representation ℂ H (ℂ ⊗[ℤ] A))
    (hρ : ∀ (h : H) (a : A), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a))
    (x : ℂ ⊗[ℤ] A) (hx : ∀ h : H, ρ h x = x) :
    tincl (H := H) (A := A) (tnorm (H := H) (A := A) x) =
      (Fintype.card H : ℂ) • x := by
  have hsum : ∀ y : ℂ ⊗[ℤ] A,
      tincl (H := H) (A := A) (tnorm (H := H) (A := A) y) = ∑ h : H, ρ h y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      rw [tnorm_tmul, tincl_tmul]
      change c ⊗ₜ[ℤ] (∑ h : H, h • a) = ∑ h : H, ρ h (c ⊗ₜ a)
      simp_rw [rho_tmul ρ hρ]
      exact TensorProduct.tmul_sum c Finset.univ (fun h : H => h • a)
    | add x y hx hy => simp [map_add, hx, hy, Finset.sum_add_distrib]
  rw [hsum x]
  simp_rw [hx]
  simp [Nat.cast_smul_eq_nsmul]

omit [Fintype H] in
private theorem tincl_fixed (ρ : Representation ℂ H (ℂ ⊗[ℤ] A))
    (hρ : ∀ (h : H) (a : A), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a))
    (x : ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) :
    tincl (H := H) (A := A) x ∈ ρ.invariants := by
  intro h
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [tincl_tmul, rho_tmul ρ hρ]
    have ha : h • (a : A) = a := a.property h
    rw [ha]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def toInv (ρ : Representation ℂ H (ℂ ⊗[ℤ] A))
    (hρ : ∀ (h : H) (a : A), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)) :
    (ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) →ₗ[ℂ] ρ.invariants :=
  (tincl (H := H) (A := A)).codRestrict ρ.invariants (tincl_fixed ρ hρ)

private noncomputable def fixedTensorEquiv (ρ : Representation ℂ H (ℂ ⊗[ℤ] A))
    (hρ : ∀ (h : H) (a : A), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)) :
    (ℂ ⊗[ℤ] ↥(fixed (H := H) (A := A))) ≃ₗ[ℂ] ρ.invariants := by
  let c : ℂ := Fintype.card H
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := H)))
  apply LinearEquiv.ofBijective (toInv ρ hρ)
  constructor
  · intro x y hxy
    have he : c • x = c • y := by
      change _ at hxy
      have h := congrArg (tnorm (H := H) (A := A)) (congrArg Subtype.val hxy)
      simpa [toInv, c, tnorm_tincl] using h
    have h := congrArg (c⁻¹ • ·) he
    simpa [smul_smul, inv_mul_cancel₀ hc] using h
  · intro y
    refine ⟨c⁻¹ • tnorm (H := H) (A := A) y.val, ?_⟩
    apply Subtype.ext
    change tincl (H := H) (A := A) (c⁻¹ • tnorm (H := H) (A := A) y.val) = y.val
    rw [map_smul, tincl_tnorm ρ hρ y.val y.property]
    simp [smul_smul, c]

end GreenbergTensor

namespace GreenbergScratch
open scoped Classical TensorProduct WeierstrassCurve.Affine

private noncomputable def pointActionEquiv
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [DistribMulAction H W⟮K⟯]
    (hact : ∀ (h : H) (a : W⟮K⟯),
      h • a = WeierstrassCurve.Affine.Point.map ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a) :
    W⟮↥(IntermediateField.fixedField H)⟯ ≃+
      ↥(GreenbergTensor.fixed (H := H) (A := W⟮K⟯)) := by
  apply AddEquiv.ofBijective
    ((pointInclusion W K H).codRestrict _ (fun b => by
      intro h
      change h • pointInclusion W K H b = pointInclusion W K H b
      rw [hact]
      exact pointInclusion_fixed W K H b h))
  constructor
  · intro a b hab
    exact pointInclusion_injective W K H (congrArg Subtype.val hab)
  · intro a
    have ha : ∀ h : H, WeierstrassCurve.Affine.Point.map
        ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a.val = a.val := by
      intro h
      rw [← hact]
      exact a.property h
    obtain ⟨b, hb⟩ := fixed_point_descent W K H a.val ha
    exact ⟨b, Subtype.ext hb⟩

private theorem pointInclusion_restrict
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K))
    [IsGalois ℚ ↥(IntermediateField.fixedField H)]
    (g : K ≃ₐ[ℚ] K) (a : W⟮↥(IntermediateField.fixedField H)⟯) :
    pointInclusion W K H
      (WeierstrassCurve.Affine.Point.map
        ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) :
          ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a) =
    WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K)
      (pointInclusion W K H a) := by
  cases a with
  | zero => rfl
  | some x y hxy =>
    simp only [pointInclusion, WeierstrassCurve.Affine.Point.map_some]
    congr 1
    · exact AlgEquiv.restrictNormal_commutes g ↥(IntermediateField.fixedField H) x
    · exact AlgEquiv.restrictNormal_commutes g ↥(IntermediateField.fixedField H) y

private theorem representation_tmul_of_one
    {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : Representation ℂ G (ℂ ⊗[ℤ] A)) (act : G → A → A)
    (hρ : ∀ (g : G) (a : A), ρ g (1 ⊗ₜ a) = 1 ⊗ₜ act g a)
    (g : G) (c : ℂ) (a : A) :
    ρ g (c ⊗ₜ a) = c ⊗ₜ act g a := by
  calc
    ρ g (c ⊗ₜ a) = ρ g (c • (1 ⊗ₜ a)) := by simp [TensorProduct.smul_tmul']
    _ = c • (1 ⊗ₜ act g a) := by rw [map_smul, hρ]
    _ = c ⊗ₜ act g a := by simp [TensorProduct.smul_tmul']

private noncomputable def pointTensorEquiv
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K))
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (ℂ ⊗[ℤ] W⟮K⟯))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : W⟮K⟯),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a)) :
    (ℂ ⊗[ℤ] W⟮↥(IntermediateField.fixedField H)⟯) ≃ₗ[ℂ]
      Representation.invariants (ρK.comp H.subtype) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : DistribMulAction H W⟮K⟯ := pointGaloisAction W K H
  let ρH : Representation ℂ H (ℂ ⊗[ℤ] W⟮K⟯) := ρK.comp H.subtype
  have hρH : ∀ (h : H) (a : W⟮K⟯), ρH h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a) := by
    intro h a
    exact hρK h a
  exact ((pointActionEquiv W K H (fun _ _ => rfl)).toIntLinearEquiv.baseChange ℤ ℂ).trans
    (GreenbergTensor.fixedTensorEquiv ρH hρH)

private theorem pointTensorEquiv_tmul
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K))
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (ℂ ⊗[ℤ] W⟮K⟯))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : W⟮K⟯),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a))
    (c : ℂ) (a : W⟮↥(IntermediateField.fixedField H)⟯) :
    ((pointTensorEquiv W K H ρK hρK) (c ⊗ₜ a)).val =
      c ⊗ₜ (pointInclusion W K H a) := by
  rfl

private theorem pointTensorEquiv_intertwines
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal]
    [IsGalois ℚ ↥(IntermediateField.fixedField H)]
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (ℂ ⊗[ℤ] W⟮K⟯))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : W⟮K⟯),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a))
    (ρL : Representation ℂ
      (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H))
      (ℂ ⊗[ℤ] W⟮↥(IntermediateField.fixedField H)⟯))
    (hρL : ∀ (τ : ↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
      ↥(IntermediateField.fixedField H))
      (a : W⟮↥(IntermediateField.fixedField H)⟯),
      ρL τ (1 ⊗ₜ a) = 1 ⊗ₜ
        (WeierstrassCurve.Affine.Point.map
          (τ : ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a))
    (g : K ≃ₐ[ℚ] K) (z : ℂ ⊗[ℤ] W⟮↥(IntermediateField.fixedField H)⟯) :
    (pointTensorEquiv W K H ρK hρK)
      (ρL (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) z) =
      (ρK.toInvariants H) g ((pointTensorEquiv W K H ρK hρK) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    apply Subtype.ext
    rw [representation_tmul_of_one ρL
      (fun τ b => WeierstrassCurve.Affine.Point.map
        (τ : ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) b)
      hρL]
    rw [pointTensorEquiv_tmul]
    change c ⊗ₜ[ℤ] pointInclusion W K H
        (WeierstrassCurve.Affine.Point.map
          ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) :
            ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a) =
      ρK g (((pointTensorEquiv W K H ρK hρK) (c ⊗ₜ a)).val)
    rw [pointTensorEquiv_tmul]
    rw [representation_tmul_of_one ρK
      (fun g b => WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) b) hρK]
    rw [pointInclusion_restrict W K H g a]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem ex_iso
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) (L : IntermediateField ℚ K)
    (hL : L = IntermediateField.fixedField H)
    [DistribMulAction H W⟮K⟯]
    (hact : ∀ (h : H) (a : W⟮K⟯),
      h • a = WeierstrassCurve.Affine.Point.map ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a)
    (ρ : Representation ℂ H (ℂ ⊗[ℤ] W⟮K⟯))
    (hρ : ∀ (h : H) (a : W⟮K⟯), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)) :
    Nonempty ((ℂ ⊗[ℤ] W⟮L⟯) ≃ₗ[ℂ] ρ.invariants) := by
  subst L
  letI : Fintype H := Fintype.ofFinite H
  exact ⟨((pointActionEquiv W K H hact).toIntLinearEquiv.baseChange ℤ ℂ).trans
    (GreenbergTensor.fixedTensorEquiv ρ hρ)⟩

private theorem ex_mult
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [Algebra ℚ K] [NumberField K]
    [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal]
    [IsGalois ℚ ↥(IntermediateField.fixedField H)]
    [NumberField ↥(IntermediateField.fixedField H)]
    (σ : Representation ℂ (K ≃ₐ[ℚ] K) V)
    (hirr : σ.IsIrreducible)
    (hker : H ≤ σ.ker)
    (σ' : Representation ℂ (↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
        ↥(IntermediateField.fixedField H)) V)
    (hinfl : ∀ g : K ≃ₐ[ℚ] K,
      σ g = σ' (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g))
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (ℂ ⊗[ℤ] W⟮K⟯))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : W⟮K⟯),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a))
    (ρL : Representation ℂ
        (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H))
        (ℂ ⊗[ℤ] W⟮↥(IntermediateField.fixedField H)⟯))
    (hρL : ∀ (τ : ↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
          ↥(IntermediateField.fixedField H))
        (a : W⟮↥(IntermediateField.fixedField H)⟯),
      ρL τ (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map
        (τ : ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a)) :
    Module.finrank ℂ (Representation.IntertwiningMap σ' ρL) =
      Module.finrank ℂ (Representation.IntertwiningMap σ ρK) := by
  have _ := hirr
  let r : (K ≃ₐ[ℚ] K) →*
      (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H)) :=
    AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)
  have hr : Function.Surjective r := by
    exact AlgEquiv.restrictNormalHom_surjective K
  let e := pointTensorEquiv W K H ρK hρK
  have he : ∀ (g : K ≃ₐ[ℚ] K)
      (b : ℂ ⊗[ℤ] W⟮↥(IntermediateField.fixedField H)⟯),
      e (ρL (r g) b) = (ρK.toInvariants H) g (e b) :=
    pointTensorEquiv_intertwines W K H ρK hρK ρL hρL
  exact (GreenbergHom.intertwiner_equiv H r hr σ σ' hinfl ρK ρL e he hker).finrank_eq

end GreenbergScratch

/- @problem
id:          NT-0208
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_3.lean
status:      in-review
targets:     ex_1_3_iso, ex_1_3_mult
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/218
upstream:
reviewed_by:
defects:
-/

namespace Greenberg_Ex_1_3


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- `E(K)` for `E = W` an elliptic curve over `ℚ` and `K` a field extension of `ℚ`:
the group of `K`-rational points of the base change `W.baseChange K`. -/
abbrev MW (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] : Type _ :=
  W⟮K⟯

/-- The multiplicity `m_σ(ρ)` of an irreducible representation `σ` of a group `G`
inside a `G`-representation `ρ`: the `ℂ`-dimension of the space
`Hom_G(V_σ, W_ρ)` of intertwining (equivariant) `ℂ`-linear maps, here Mathlib's
`Representation.IntertwiningMap σ ρ`.  For `G` finite and `ρ` semisimple — as is
the Mordell–Weil representation `E(K) ⊗ ℂ` of `G = Gal(K/ℚ)`, by Maschke's
theorem — Schur's lemma identifies `dim_ℂ Hom_G(V_σ, W_ρ)` with the multiplicity
`m_χ(E)` of the isotypic decomposition (1.15):
`E(K) ⊗ ℂ ≅ ⊕_χ V_χ^{m_χ(E)}`.  This is a genuine definition, not a
placeholder. -/
noncomputable def multiplicityIn {G V W : Type} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G V)
    (ρ : Representation ℂ G W) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap σ ρ)

section Greenberg_1_3

/-- **Exercise 1.3 (part 1).** Let `K/ℚ` be a finite Galois extension, `H ≤ G =
Gal(K/ℚ)`, `L = K^H`.  The inclusion `E(L) ⊆ E(K)` induces a `ℂ`-linear map
`E(L) ⊗_ℤ ℂ → (E(K) ⊗_ℤ ℂ)^H`.  Prove this map is an isomorphism.

`E(L) ⊗ ℂ` is `TensorProduct ℤ (W⟮L⟯) ℂ`; the `H`-invariants of `E(K) ⊗ ℂ` are
the fixed points `(ρ).invariants` of the induced `ℂ`-linear `H`-action `ρ` on
`E(K) ⊗ ℂ`.  We assert the existence of a `ℂ`-linear isomorphism between
`E(L) ⊗ ℂ` and that fixed submodule.

NOTE: the genuine Galois action of `H ≤ Gal(K/ℚ)` on `E(K)` is supplied as
explicit data (`[DistribMulAction H (MW W K)]` with `hact` pinning `h • a` to the
push-forward of the point through the field automorphism `h`, via
`WeierstrassCurve.Affine.Point.map`), since `Mathlib` does not assemble it for us.
The representation `ρ` is the `ℂ`-linear extension of this action, pinned by
`hρ : ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)`.  These two explicit hypotheses determine the
action completely (pure tensors `1 ⊗ₜ a` generate `E(K) ⊗ ℂ` as a `ℂ`-module);
the content is that `E(L) ⊗ ℂ ≅ (E(K) ⊗ ℂ)^H`. -/
theorem ex_1_3_iso (W : WeierstrassCurve ℚ) [W.IsElliptic] (K : Type) [Field K]
    [Algebra ℚ K] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) (L : IntermediateField ℚ K)
    (hL : L = IntermediateField.fixedField H)
    [DistribMulAction H (MW W K)]
    (hact : ∀ (h : H) (a : MW W K),
      (h • a : MW W K) = WeierstrassCurve.Affine.Point.map ((h : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) a)
    (ρ : Representation ℂ H (TensorProduct ℤ ℂ (MW W K)))
    (hρ : ∀ (h : H) (a : MW W K), ρ h (1 ⊗ₜ a) = 1 ⊗ₜ (h • a)) :
    Nonempty (TensorProduct ℤ ℂ (W⟮L⟯) ≃ₗ[ℂ] (ρ.invariants)) := by
  exact GreenbergScratch.ex_iso W K H L hL hact ρ hρ

/-- **Exercise 1.3 (part 2).** If moreover `H ◁ G` and `σ : G → GL_d(ℂ)` is an
irreducible representation with `H ⊆ ker σ`, regarded as an irreducible
representation `σ'` of `G/H = Gal(L/ℚ)`, then the multiplicity of `σ'` in
`E(L) ⊗ ℂ` equals the multiplicity of `σ` in `E(K) ⊗ ℂ`; i.e.
`m_{σ'}(E over L) = m_σ(E over K)`.

Here `L = K^H` is the fixed field of the normal subgroup `H ≤ G = Gal(K/ℚ)`, and
`σ'` is `σ` *inflated* through `G ↠ G/H ≅ Gal(L/ℚ)`: the hypothesis `hinfl`
states `σ g = σ' (restrictNormalHom L g)` for all `g ∈ G`, where
`AlgEquiv.restrictNormalHom L : Gal(K/ℚ) →* Gal(L/ℚ)` realises the composite
`G ↠ G/H ≅ Gal(L/ℚ)`.  This pins `σ'` to `σ`.

The Mordell–Weil representations are supplied as explicit data, exactly as in
part 1: `ρK` is the `Gal(K/ℚ)`-representation on `E(K) ⊗ ℂ` and `ρL` the
`Gal(L/ℚ)`-representation on `E(L) ⊗ ℂ`, each pinned on the generating pure
tensors (`hρK`, `hρL`) to the genuine Galois action on points via
`WeierstrassCurve.Affine.Point.map`.  The multiplicity is the genuine
`multiplicityIn` (`dim_ℂ` of the intertwiner space, which by Schur's lemma is
the isotypic multiplicity of (1.15) since `σ`, `σ'` are irreducible), so the
conclusion `multiplicityIn σ' ρL = multiplicityIn σ ρK` is a faithful rendering
of `m_{σ'}(E/L) = m_σ(E/K)`. -/
theorem ex_1_3_mult (W : WeierstrassCurve ℚ) [W.IsElliptic] (K : Type) [Field K]
    [Algebra ℚ K] [NumberField K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal]
    [IsGalois ℚ ↥(IntermediateField.fixedField H)]
    [NumberField ↥(IntermediateField.fixedField H)]
    (σ : Representation ℂ (K ≃ₐ[ℚ] K) V)
    (hirr : σ.IsIrreducible)
    (hker : H ≤ σ.ker)
    (σ' : Representation ℂ (↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
        ↥(IntermediateField.fixedField H)) V)
    (hinfl : ∀ g : K ≃ₐ[ℚ] K,
      σ g = σ' (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g))
    -- the Galois representation of `Gal(K/ℚ)` on `E(K) ⊗ ℂ`, pinned on pure tensors:
    (ρK : Representation ℂ (K ≃ₐ[ℚ] K) (TensorProduct ℤ ℂ (MW W K)))
    (hρK : ∀ (g : K ≃ₐ[ℚ] K) (a : MW W K),
      ρK g (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map (g : K →ₐ[ℚ] K) a))
    -- the Galois representation of `Gal(L/ℚ)` on `E(L) ⊗ ℂ`, `L = K^H`:
    (ρL : Representation ℂ
        (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H))
        (TensorProduct ℤ ℂ (MW W ↥(IntermediateField.fixedField H))))
    (hρL : ∀ (τ : ↥(IntermediateField.fixedField H) ≃ₐ[ℚ]
          ↥(IntermediateField.fixedField H))
        (a : MW W ↥(IntermediateField.fixedField H)),
      ρL τ (1 ⊗ₜ a) = 1 ⊗ₜ (WeierstrassCurve.Affine.Point.map
        (τ : ↥(IntermediateField.fixedField H) →ₐ[ℚ] ↥(IntermediateField.fixedField H)) a)) :
    multiplicityIn σ' ρL = multiplicityIn σ ρK := by
  exact GreenbergScratch.ex_mult W K V H σ hirr hker σ' hinfl ρK hρK ρL hρL

end Greenberg_1_3

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_3
