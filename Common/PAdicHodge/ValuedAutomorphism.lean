import Common.PAdicHodge.FontainePeriodObjects
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-! Valuation-preserving automorphisms act on the actual integer ring.
An identification with the source's absolute Galois group requires an
appropriate completed algebraic closure and its extended action. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0]
variable (p : ℕ)

/-- Automorphisms of the valued field that preserve its actual valuation. -/
def valuedAutomorphismGroup : Subgroup (C ≃+* C) where
  carrier := {σ | ∀ x : C, Valued.v (σ x) = Valued.v x}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    simp only [Set.mem_setOf_eq] at hσ hτ ⊢
    change Valued.v (σ (τ x)) = Valued.v x
    rw [hσ, hτ]
  inv_mem' := by
    intro σ hσ x
    simp only [Set.mem_setOf_eq] at hσ ⊢
    have := hσ (σ.symm x)
    simpa using this.symm

/-- The induced automorphism of the valuation integer ring. -/
def valuedAutomorphismIntegers (σ : valuedAutomorphismGroup C) :
    Integers C ≃+* Integers C where
  toFun x := ⟨σ.1 x.1, by change Valued.v (σ.1 x.1) ≤ 1; rw [σ.2]; exact x.2⟩
  invFun x := ⟨σ.1.symm x.1, by
    have h := σ.2 (σ.1.symm x.1)
    change Valued.v (σ.1.symm x.1) ≤ 1
    rw [← h, σ.1.apply_symm_apply]
    exact x.2⟩
  left_inv x := by apply Subtype.ext; exact σ.1.symm_apply_apply _
  right_inv x := by apply Subtype.ext; exact σ.1.apply_symm_apply _
  map_mul' x y := by apply Subtype.ext; exact map_mul σ.1 _ _
  map_add' x y := by apply Subtype.ext; exact map_add σ.1 _ _

@[simp]
theorem valuedAutomorphismIntegers_val (σ : valuedAutomorphismGroup C) (x : Integers C) :
    ((valuedAutomorphismIntegers C σ x : Integers C) : C) = σ.1 x := rfl

/-- This is the canonical group action, not a freely supplied action. -/
def valuedAutomorphismIntegersHom :
    valuedAutomorphismGroup C →* (Integers C ≃+* Integers C) where
  toFun := valuedAutomorphismIntegers C
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem valuedAutomorphismIntegers_map_pIdeal
    (σ : valuedAutomorphismGroup C) :
    (Ideal.span {(p : Integers C)}).map
      (valuedAutomorphismIntegers C σ).toRingHom =
      (Ideal.span {(p : Integers C)}) := by
  simp [Ideal.map_span]

/-- The action on the actual characteristic-p residue ring. -/
noncomputable def valuedAutomorphismModP (σ : valuedAutomorphismGroup C) :
    ModP (Integers C) p ≃+* ModP (Integers C) p :=
  Ideal.quotientEquiv _ _ (valuedAutomorphismIntegers C σ)
    (valuedAutomorphismIntegers_map_pIdeal C p σ).symm

@[simp]
theorem valuedAutomorphismModP_mk (σ : valuedAutomorphismGroup C) (x : Integers C) :
    valuedAutomorphismModP C p σ
      (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) x) =
    Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (valuedAutomorphismIntegers C σ x) := rfl

/-- The residue action preserves the group law on automorphisms. -/
noncomputable def valuedAutomorphismModPHom :
    valuedAutomorphismGroup C →* (ModP (Integers C) p ≃+* ModP (Integers C) p) where
  toFun := valuedAutomorphismModP C p
  map_one' := by
    apply RingEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (valuedAutomorphismIntegers C 1 a) =
      Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) a
    congr 1
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (valuedAutomorphismIntegers C (σ * τ) a) =
      Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
        (valuedAutomorphismIntegers C σ (valuedAutomorphismIntegers C τ a))
    congr 1

variable [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- The induced action on the actual tilt as a ring automorphism. -/
noncomputable def valuedAutomorphismTilt (σ : valuedAutomorphismGroup C) :
    Tilt C p ≃+* Tilt C p where
  toFun := Perfection.map p (valuedAutomorphismModP C p σ).toRingHom
  invFun := Perfection.map p (valuedAutomorphismModP C p σ).symm.toRingHom
  left_inv x := by
    apply Perfection.ext
    intro n
    simp
  right_inv x := by
    apply Perfection.ext
    intro n
    simp
  map_mul' := map_mul _
  map_add' := map_add _

noncomputable def valuedAutomorphismTiltHom :
    valuedAutomorphismGroup C →* (Tilt C p ≃+* Tilt C p) where
  toFun := valuedAutomorphismTilt C p
  map_one' := by
    apply RingEquiv.ext
    intro x
    apply Perfection.ext
    intro n
    simp only [valuedAutomorphismTilt]
    exact congrArg (fun e : ModP (Integers C) p ≃+* ModP (Integers C) p =>
      e (Perfection.coeff (ModP (Integers C) p) p n x))
      ((valuedAutomorphismModPHom C p).map_one)
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    apply Perfection.ext
    intro n
    simp only [valuedAutomorphismTilt]
    exact congrArg (fun e : ModP (Integers C) p ≃+* ModP (Integers C) p =>
      e (Perfection.coeff (ModP (Integers C) p) p n x))
      ((valuedAutomorphismModPHom C p).map_mul σ τ)

/-- The action on the actual Witt ring, coefficientwise through the tilt. -/
noncomputable def valuedAutomorphismAInf (σ : valuedAutomorphismGroup C) :
    AInf C p ≃+* AInf C p where
  toFun := WittVector.map (valuedAutomorphismTilt C p σ).toRingHom
  invFun := WittVector.map (valuedAutomorphismTilt C p σ).symm.toRingHom
  left_inv x := by
    apply WittVector.ext
    intro n
    simp [WittVector.map_coeff]
  right_inv x := by
    apply WittVector.ext
    intro n
    simp [WittVector.map_coeff]
  map_mul' := map_mul _
  map_add' := map_add _

noncomputable def valuedAutomorphismAInfHom :
    valuedAutomorphismGroup C →* (AInf C p ≃+* AInf C p) where
  toFun := valuedAutomorphismAInf C p
  map_one' := by
    apply RingEquiv.ext
    intro w
    apply WittVector.ext
    intro n
    simp [valuedAutomorphismAInf]
    exact congrArg (fun e : Tilt C p ≃+* Tilt C p => e (w.coeff n))
      ((valuedAutomorphismTiltHom C p).map_one)
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro w
    apply WittVector.ext
    intro n
    simp [valuedAutomorphismAInf]
    exact congrArg (fun e : Tilt C p ≃+* Tilt C p => e (w.coeff n))
      ((valuedAutomorphismTiltHom C p).map_mul σ τ)

omit [Fact (Valued.v (p : C) ≠ 0)] in
private theorem valuedAutomorphismAInf_map_powers (σ : valuedAutomorphismGroup C) :
    (Submonoid.powers (p : AInf C p)).map
      (valuedAutomorphismAInf C p σ).toMonoidHom =
      Submonoid.powers (p : AInf C p) := by
  rw [Submonoid.map_powers]
  simp

/-- The induced action on the actual rational Witt ring. -/
noncomputable def valuedAutomorphismAInfInvertP (σ : valuedAutomorphismGroup C) :
    AInfInvertP C p ≃+* AInfInvertP C p :=
  IsLocalization.ringEquivOfRingEquiv _ _ (valuedAutomorphismAInf C p σ)
    (valuedAutomorphismAInf_map_powers C p σ)

noncomputable def valuedAutomorphismAInfInvertPHom :
    valuedAutomorphismGroup C →* (AInfInvertP C p ≃+* AInfInvertP C p) where
  toFun := valuedAutomorphismAInfInvertP C p
  map_one' := by
    have heq : (valuedAutomorphismAInfInvertP C p 1).toRingHom =
        RingHom.id (AInfInvertP C p) := by
      apply (IsLocalization.ringHom_ext (Submonoid.powers (p : AInf C p)))
      ext a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change valuedAutomorphismAInfInvertP C p 1
        (algebraMap (AInf C p) (AInfInvertP C p) a) = _
      unfold valuedAutomorphismAInfInvertP
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      exact congrArg (fun e : AInf C p ≃+* AInf C p =>
        algebraMap (AInf C p) (AInfInvertP C p) (e a))
        ((valuedAutomorphismAInfHom C p).map_one)
    apply RingEquiv.ext
    intro x
    exact congrArg (fun f : AInfInvertP C p →+* AInfInvertP C p => f x) heq

  map_mul' σ τ := by
    have heq : (valuedAutomorphismAInfInvertP C p (σ * τ)).toRingHom =
        (valuedAutomorphismAInfInvertP C p σ *
          valuedAutomorphismAInfInvertP C p τ).toRingHom := by
      apply (IsLocalization.ringHom_ext (Submonoid.powers (p : AInf C p)))
      ext a
      simp only [RingHom.comp_apply]
      change valuedAutomorphismAInfInvertP C p (σ * τ)
          (algebraMap (AInf C p) (AInfInvertP C p) a) =
        (valuedAutomorphismAInfInvertP C p σ *
          valuedAutomorphismAInfInvertP C p τ)
          (algebraMap (AInf C p) (AInfInvertP C p) a)
      unfold valuedAutomorphismAInfInvertP
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap (AInf C p) (AInfInvertP C p)
          (valuedAutomorphismAInf C p (σ * τ) a) =
        valuedAutomorphismAInfInvertP C p σ
          (valuedAutomorphismAInfInvertP C p τ
            (algebraMap (AInf C p) (AInfInvertP C p) a))
      unfold valuedAutomorphismAInfInvertP
      rw [IsLocalization.ringEquivOfRingEquiv_eq,
        IsLocalization.ringEquivOfRingEquiv_eq]
      exact congrArg (fun e : AInf C p ≃+* AInf C p =>
        algebraMap (AInf C p) (AInfInvertP C p) (e a))
        ((valuedAutomorphismAInfHom C p).map_mul σ τ)
    apply RingEquiv.ext
    intro x
    exact congrArg (fun f : AInfInvertP C p →+* AInfInvertP C p => f x) heq

variable [CompleteSpace C]

/-- Multiplicative untilting commutes with the canonical valued action. -/
theorem sharp_valuedAutomorphismTilt (σ : valuedAutomorphismGroup C) (x : Tilt C p) :
    sharp C p (valuedAutomorphismTilt C p σ x) =
      valuedAutomorphismIntegers C σ (sharp C p x) := by
  apply Perfection.teichmuller₀_spec
  intro n
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (Perfection.coeff (ModP (Integers C) p) p n x)
  refine ⟨valuedAutomorphismIntegers C σ z, ?_, ?_⟩
  · change Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
        (valuedAutomorphismIntegers C σ z) =
      valuedAutomorphismModP C p σ
        (Perfection.coeff (ModP (Integers C) p) p n x)
    rw [← hz, valuedAutomorphismModP_mk]
  · have h0 : z ^ p ^ n ≡ (sharp C p x)
        [SMOD (Ideal.span {(p : Integers C)}) ^ (n + 1)] := by
      exact (Perfection.teichmuller₀_sModEq hz).symm
    have hI : ((Ideal.span {(p : Integers C)}) ^ (n + 1)).map
        (valuedAutomorphismIntegers C σ).toRingHom =
        (Ideal.span {(p : Integers C)}) ^ (n + 1) := by
      rw [Ideal.map_pow, valuedAutomorphismIntegers_map_pIdeal]
    apply SModEq.sub_mem.mpr
    have hm := Ideal.mem_map_of_mem (valuedAutomorphismIntegers C σ).toRingHom
      (SModEq.sub_mem.mp h0)
    rw [hI] at hm
    simpa only [map_sub, map_pow] using hm

/-- Fontaine theta is equivariant for the actual valued-field action. -/
theorem theta_valuedAutomorphismAInf (σ : valuedAutomorphismGroup C) :
    (theta C p).comp (valuedAutomorphismAInf C p σ).toRingHom =
      (valuedAutomorphismIntegers C σ).toRingHom.comp (theta C p) := by
  have ht (x : Tilt C p) :
      theta C p (valuedAutomorphismAInf C p σ (WittVector.teichmuller p x)) =
        valuedAutomorphismIntegers C σ (theta C p (WittVector.teichmuller p x)) := by
    change theta C p (WittVector.map (valuedAutomorphismTilt C p σ).toRingHom
      (WittVector.teichmuller p x)) = _
    rw [WittVector.map_teichmuller,
      theta_teichmuller, theta_teichmuller]
    exact sharp_valuedAutomorphismTilt C p σ x
  apply RingHom.ext
  intro w
  apply (IsHausdorff.eq_iff_smodEq
    (I := Ideal.span {(p : Integers C)})).mpr
  intro n
  rw [smul_eq_mul, Ideal.mul_top]
  have heq :
      (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)).comp
          ((theta C p).comp (valuedAutomorphismAInf C p σ).toRingHom) =
        (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)).comp
          ((valuedAutomorphismIntegers C σ).toRingHom.comp (theta C p)) := by
    apply WittVector.eq_of_apply_teichmuller_eq
    · refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)),
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : Integers C)) n
    · intro x
      simp only [RingHom.comp_apply]
      exact congrArg (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)) (ht x)
  exact (SModEq.idealQuotientMk).mpr (congrArg (fun f => f w) heq)

theorem thetaQ_valuedAutomorphismAInfInvertP
    (σ : valuedAutomorphismGroup C) :
    (thetaQ C p).comp (valuedAutomorphismAInfInvertP C p σ).toRingHom =
      σ.1.toRingHom.comp (thetaQ C p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : AInf C p))
  ext w
  simp only [RingHom.comp_apply]
  change thetaQ C p (valuedAutomorphismAInfInvertP C p σ
      (algebraMap (AInf C p) (AInfInvertP C p) w)) =
    σ.1 (thetaQ C p (algebraMap (AInf C p) (AInfInvertP C p) w))
  unfold valuedAutomorphismAInfInvertP
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  simp only [thetaQ, IsLocalization.Away.lift_eq]
  have h := congrArg Subtype.val
    (congrArg (fun f : AInf C p →+* Integers C => f w)
      (theta_valuedAutomorphismAInf C p σ))
  exact h

theorem valuedAutomorphismAInfInvertP_preservesThetaKer
    (σ : valuedAutomorphismGroup C) (x : AInfInvertP C p)
    (hx : x ∈ RingHom.ker (thetaQ C p)) :
    valuedAutomorphismAInfInvertP C p σ x ∈ RingHom.ker (thetaQ C p) := by
  rw [RingHom.mem_ker] at hx ⊢
  have h := congrArg (fun f : AInfInvertP C p →+* C => f x)
    (thetaQ_valuedAutomorphismAInfInvertP C p σ)
  simpa only [RingHom.comp_apply, hx, map_zero] using h

theorem valuedAutomorphismAInfInvertP_mapThetaKer
    (σ : valuedAutomorphismGroup C) :
    (RingHom.ker (thetaQ C p)).map
      (valuedAutomorphismAInfInvertP C p σ).toRingHom =
      RingHom.ker (thetaQ C p) := by
  let I := RingHom.ker (thetaQ C p)
  let e := valuedAutomorphismAInfInvertP C p σ
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_of_equiv e x).mp hx
    exact valuedAutomorphismAInfInvertP_preservesThetaKer C p σ y hy
  · intro hx
    have hσ : e.symm = valuedAutomorphismAInfInvertP C p σ⁻¹ := by
      exact congrArg (fun f : AInfInvertP C p ≃+* AInfInvertP C p => f)
        ((valuedAutomorphismAInfInvertPHom C p).map_inv σ).symm
    refine (Ideal.mem_map_of_equiv e x).mpr ⟨e.symm x, ?_, by simp⟩
    rw [hσ]
    exact valuedAutomorphismAInfInvertP_preservesThetaKer C p σ⁻¹ x hx

/-- Automorphism on each actual theta-kernel quotient. -/
noncomputable def valuedAutomorphismDeRhamLevel
    (σ : valuedAutomorphismGroup C) (n : ℕ) :
    AInfInvertP C p ⧸ (RingHom.ker (thetaQ C p)) ^ n ≃+*
      AInfInvertP C p ⧸ (RingHom.ker (thetaQ C p)) ^ n := by
  let I := RingHom.ker (thetaQ C p)
  have hI : (I ^ n).map (valuedAutomorphismAInfInvertP C p σ).toRingHom = I ^ n := by
    rw [Ideal.map_pow, valuedAutomorphismAInfInvertP_mapThetaKer]
  exact Ideal.quotientEquiv _ _ (valuedAutomorphismAInfInvertP C p σ) hI.symm

@[simp]
theorem valuedAutomorphismDeRhamLevel_mk
    (σ : valuedAutomorphismGroup C) (n : ℕ) (x : AInfInvertP C p) :
    valuedAutomorphismDeRhamLevel C p σ n
      (Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n) x) =
      Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n)
        (valuedAutomorphismAInfInvertP C p σ x) := by
  simp [valuedAutomorphismDeRhamLevel]

theorem valuedAutomorphismDeRhamLevel_factor
    (σ : valuedAutomorphismGroup C) {m n : ℕ} (h : m ≤ n)
    (x : AInfInvertP C p ⧸ (RingHom.ker (thetaQ C p)) ^ n) :
    Ideal.Quotient.factorPow (RingHom.ker (thetaQ C p)) h
        (valuedAutomorphismDeRhamLevel C p σ n x) =
      valuedAutomorphismDeRhamLevel C p σ m
        (Ideal.Quotient.factorPow (RingHom.ker (thetaQ C p)) h x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [valuedAutomorphismDeRhamLevel_mk, Ideal.Quotient.factorPow]

private noncomputable def valuedAutomorphismDeRhamLevelProjection
    (σ : valuedAutomorphismGroup C) (n : ℕ) :
    deRhamPlus C p →+* AInfInvertP C p ⧸ (RingHom.ker (thetaQ C p)) ^ n :=
  (valuedAutomorphismDeRhamLevel C p σ n).toRingHom.comp
    (deRhamProjection C p n)

private theorem valuedAutomorphismDeRhamLevelProjection_compatible
    (σ : valuedAutomorphismGroup C) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (RingHom.ker (thetaQ C p)) h).comp
        (valuedAutomorphismDeRhamLevelProjection C p σ n) =
      valuedAutomorphismDeRhamLevelProjection C p σ m := by
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, valuedAutomorphismDeRhamLevelProjection]
  change Ideal.Quotient.factorPow (RingHom.ker (thetaQ C p)) h
      (valuedAutomorphismDeRhamLevel C p σ n (deRhamProjection C p n x)) =
    valuedAutomorphismDeRhamLevel C p σ m (deRhamProjection C p m x)
  rw [valuedAutomorphismDeRhamLevel_factor]
  congr 1
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective
    (RingHom.ker (thetaQ C p)) (AInfInvertP C p) x
  simp only [deRhamProjection]
  exact AdicCompletion.Ideal.mk_eq_mk (RingHom.ker (thetaQ C p)) h r

/-- The induced endomorphism of the actual theta-adic completion. -/
noncomputable def valuedAutomorphismDeRhamPlusMap
    (σ : valuedAutomorphismGroup C) : deRhamPlus C p →+* deRhamPlus C p :=
  AdicCompletion.liftRingHom (RingHom.ker (thetaQ C p))
    (valuedAutomorphismDeRhamLevelProjection C p σ)
    (valuedAutomorphismDeRhamLevelProjection_compatible C p σ)

@[simp]
theorem valuedAutomorphismDeRhamPlusMap_projection
    (σ : valuedAutomorphismGroup C) (n : ℕ) (x : deRhamPlus C p) :
    deRhamProjection C p n (valuedAutomorphismDeRhamPlusMap C p σ x) =
      valuedAutomorphismDeRhamLevel C p σ n (deRhamProjection C p n x) := by
  exact AdicCompletion.evalₐ_liftRingHom _ _ _ n x

private theorem valuedAutomorphismDeRhamLevel_one (n : ℕ) :
    valuedAutomorphismDeRhamLevel C p 1 n = 1 := by
  apply RingEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n)
      (valuedAutomorphismAInfInvertP C p 1 a) =
    Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n) a
  exact congrArg (Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n))
    (congrArg (fun e : AInfInvertP C p ≃+* AInfInvertP C p => e a)
      ((valuedAutomorphismAInfInvertPHom C p).map_one))

private theorem valuedAutomorphismDeRhamLevel_mul
    (σ τ : valuedAutomorphismGroup C) (n : ℕ) :
    valuedAutomorphismDeRhamLevel C p (σ * τ) n =
      valuedAutomorphismDeRhamLevel C p σ n *
        valuedAutomorphismDeRhamLevel C p τ n := by
  apply RingEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n)
      (valuedAutomorphismAInfInvertP C p (σ * τ) a) =
    Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n)
      (valuedAutomorphismAInfInvertP C p σ
        (valuedAutomorphismAInfInvertP C p τ a))
  exact congrArg (Ideal.Quotient.mk ((RingHom.ker (thetaQ C p)) ^ n))
    (congrArg (fun e : AInfInvertP C p ≃+* AInfInvertP C p => e a)
      ((valuedAutomorphismAInfInvertPHom C p).map_mul σ τ))

/-- The actual action on the theta-adic completed ring. -/
noncomputable def valuedAutomorphismDeRhamPlus
    (σ : valuedAutomorphismGroup C) : deRhamPlus C p ≃+* deRhamPlus C p where
  toFun := valuedAutomorphismDeRhamPlusMap C p σ
  invFun := valuedAutomorphismDeRhamPlusMap C p σ⁻¹
  left_inv x := by
    apply AdicCompletion.ext_evalₐ
    intro n
    change deRhamProjection C p n
        (valuedAutomorphismDeRhamPlusMap C p σ⁻¹
          (valuedAutomorphismDeRhamPlusMap C p σ x)) =
      deRhamProjection C p n x
    rw [valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamPlusMap_projection]
    have h : valuedAutomorphismDeRhamLevel C p σ⁻¹ n *
        valuedAutomorphismDeRhamLevel C p σ n = 1 := by
      rw [← valuedAutomorphismDeRhamLevel_mul, inv_mul_cancel,
        valuedAutomorphismDeRhamLevel_one]
    exact congrArg (fun e : _ ≃+* _ => e (deRhamProjection C p n x)) h
  right_inv x := by
    apply AdicCompletion.ext_evalₐ
    intro n
    change deRhamProjection C p n
        (valuedAutomorphismDeRhamPlusMap C p σ
          (valuedAutomorphismDeRhamPlusMap C p σ⁻¹ x)) =
      deRhamProjection C p n x
    rw [valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamPlusMap_projection]
    have h : valuedAutomorphismDeRhamLevel C p σ n *
        valuedAutomorphismDeRhamLevel C p σ⁻¹ n = 1 := by
      rw [← valuedAutomorphismDeRhamLevel_mul, mul_inv_cancel,
        valuedAutomorphismDeRhamLevel_one]
    exact congrArg (fun e : _ ≃+* _ => e (deRhamProjection C p n x)) h
  map_mul' := map_mul _
  map_add' := map_add _

noncomputable def valuedAutomorphismDeRhamPlusHom :
    valuedAutomorphismGroup C →* (deRhamPlus C p ≃+* deRhamPlus C p) where
  toFun := valuedAutomorphismDeRhamPlus C p
  map_one' := by
    apply RingEquiv.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change deRhamProjection C p n (valuedAutomorphismDeRhamPlusMap C p 1 x) =
      deRhamProjection C p n x
    rw [valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamLevel_one]
    rfl
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change deRhamProjection C p n (valuedAutomorphismDeRhamPlusMap C p (σ * τ) x) =
      deRhamProjection C p n
        (valuedAutomorphismDeRhamPlusMap C p σ
          (valuedAutomorphismDeRhamPlusMap C p τ x))
    rw [valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamPlusMap_projection,
      valuedAutomorphismDeRhamLevel_mul]
    rfl

@[simp]
theorem valuedAutomorphismDeRhamPlus_toDeRhamPlus
    (σ : valuedAutomorphismGroup C) (x : AInfInvertP C p) :
    valuedAutomorphismDeRhamPlus C p σ (toDeRhamPlus C p x) =
      toDeRhamPlus C p (valuedAutomorphismAInfInvertP C p σ x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change deRhamProjection C p n
      (valuedAutomorphismDeRhamPlusMap C p σ (toDeRhamPlus C p x)) =
    deRhamProjection C p n
      (toDeRhamPlus C p (valuedAutomorphismAInfInvertP C p σ x))
  rw [valuedAutomorphismDeRhamPlusMap_projection]
  simp [deRhamProjection, toDeRhamPlus]

end LeanNTBench.PAdicHodge.ValuedFontaine
