import Common.PAdicHodge.CohenFiniteResidueEmbedding

/-! Reduction of automorphisms of the actual maximal unramified Cohen field
to automorphisms of its integral residue field. -/

namespace LeanNTBench.PAdicHodge

noncomputable section
open Algebra
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3000000

/-- Formal étaleness gives uniqueness over a separated target even when the
target itself is not complete. -/
theorem etaleReduction_injective_of_hausdorff
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [FormallyEtale R A]
    (J : Ideal B) [IsHausdorff J B]
    (f g : A →ₐ[R] B)
    (h : (Ideal.Quotient.mkₐ R J).comp f =
      (Ideal.Quotient.mkₐ R J).comp g) : f = g := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n a
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (B ⧸ J ^ 0) := by simp
    exact Subsingleton.elim _ _
  let q : B →ₐ[R] B ⧸ J ^ n := Ideal.Quotient.mkₐ R (J ^ n)
  have hf : q.comp f = etaleQuotientLift J
      ((Ideal.Quotient.mkₐ R J).comp f) n := by
    apply etaleQuotientLift_unique J _ n hn
    apply AlgHom.ext
    intro x
    rfl
  have hg : q.comp g = etaleQuotientLift J
      ((Ideal.Quotient.mkₐ R J).comp f) n := by
    apply etaleQuotientLift_unique J _ n hn
    apply AlgHom.ext
    intro x
    exact AlgHom.congr_fun h x |>.symm
  exact AlgHom.congr_fun (hf.trans hg.symm) a

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

private abbrev R := unramifiedCohenRing O
private abbrev I := Ideal.span {(p : R O)}
private abbrev k := R O ⧸ I p O

omit [CharZero O] in
/-- The integral closure in the actual maximal unramified field has that
field as its fraction field. -/
theorem unramifiedCohen_isFractionRing :
    IsFractionRing (R O) (maximalUnramifiedField O) := by
  haveI : Algebra.IsAlgebraic (CohenFractionField O)
      (maximalUnramifiedField O) := inferInstance
  haveI : Algebra.IsAlgebraic O (maximalUnramifiedField O) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic (CohenFractionField O)
        (maximalUnramifiedField O))
  exact integralClosure.isFractionRing_of_algebraic
    (fun a ha => (IsFractionRing.injective O (CohenFractionField O))
      ((algebraMap (CohenFractionField O)
        (maximalUnramifiedField O)).injective
        (by simpa only [IsScalarTower.algebraMap_apply, map_zero] using ha)))

/-- Reduction of an actual automorphism of the maximal unramified field. -/
def unramifiedGaloisResidueMap (σ : UnramifiedGaloisGroup O) :
    k p O →+* k p O := by
  have hmap : (I p O).map (unramifiedGaloisMap O σ).toRingHom = I p O := by
    simp [I, Ideal.map_span]
  exact Ideal.quotientMap (I p O) (unramifiedGaloisMap O σ).toRingHom
    (Ideal.map_le_iff_le_comap.mp hmap.le)

omit [Fact p.Prime] [CharZero O] in
theorem unramifiedGaloisResidueMap_mk
    (σ : UnramifiedGaloisGroup O) (a : R O) :
    unramifiedGaloisResidueMap p O σ (Ideal.Quotient.mk (I p O) a) =
      Ideal.Quotient.mk (I p O) (unramifiedGaloisMap O σ a) := rfl

/-- The reduction fixes the actual residue field of the base Cohen ring. -/
def unramifiedGaloisResidueAlgHom (σ : UnramifiedGaloisGroup O) :
    letI := unramifiedCohenResidueAlgebra p E O D
    k p O →ₐ[IsLocalRing.ResidueField O] k p O := by
  letI := unramifiedCohenResidueAlgebra p E O D
  let f := unramifiedGaloisResidueMap p O σ
  refine { f with commutes' := ?_ }
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (I p O)
      (unramifiedGaloisMap O σ (algebraMap O (R O) a)) =
    Ideal.Quotient.mk (I p O) (algebraMap O (R O) a)
  rw [(unramifiedGaloisMap O σ).commutes]

omit [Fact p.Prime] in
theorem unramifiedGaloisResidueMap_mul
    (σ τ : UnramifiedGaloisGroup O) :
    unramifiedGaloisResidueMap p O (σ * τ) =
      (unramifiedGaloisResidueMap p O σ).comp
        (unramifiedGaloisResidueMap p O τ) := by
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [unramifiedGaloisResidueMap_mk, RingHom.comp_apply]
  rw [unramifiedGaloisMap_mul]
  rfl

omit [Fact p.Prime] in
theorem unramifiedGaloisResidueMap_one :
    unramifiedGaloisResidueMap p O 1 = RingHom.id (k p O) := by
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [unramifiedGaloisResidueMap_mk, RingHom.id_apply]
  rw [unramifiedGaloisMap_one]
  rfl

/-- Reduction is an actual automorphism of the union residue field. -/
def unramifiedGaloisResidueAlgEquiv (σ : UnramifiedGaloisGroup O) :
    letI := unramifiedCohenResidueAlgebra p E O D
    k p O ≃ₐ[IsLocalRing.ResidueField O] k p O := by
  letI := unramifiedCohenResidueAlgebra p E O D
  let f := unramifiedGaloisResidueAlgHom p E O D σ
  let g := unramifiedGaloisResidueAlgHom p E O D σ⁻¹
  have hfg (a : k p O) : f (g a) = a := by
    have h := congrArg (fun z : k p O →+* k p O => z a)
      (unramifiedGaloisResidueMap_mul p O σ σ⁻¹)
    simpa only [mul_inv_cancel, unramifiedGaloisResidueMap_one,
      RingHom.comp_apply, RingHom.id_apply] using h.symm
  have hgf (a : k p O) : g (f a) = a := by
    have h := congrArg (fun z : k p O →+* k p O => z a)
      (unramifiedGaloisResidueMap_mul p O σ⁻¹ σ)
    simpa only [inv_mul_cancel, unramifiedGaloisResidueMap_one,
      RingHom.comp_apply, RingHom.id_apply] using h.symm
  exact AlgEquiv.ofBijective f
    ⟨fun a b hab => (hgf a).symm.trans ((congrArg g hab).trans (hgf b)),
      fun b => ⟨g b, hfg b⟩⟩

/-- The reduction respects multiplication in the actual infinite Galois
group. -/
def unramifiedGaloisResidueHom :
    UnramifiedGaloisGroup O →*
      (letI := unramifiedCohenResidueAlgebra p E O D
       k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) where
  toFun := unramifiedGaloisResidueAlgEquiv p E O D
  map_one' := by
    letI := unramifiedCohenResidueAlgebra p E O D
    apply AlgEquiv.ext
    intro a
    exact congrArg (fun f : k p O →+* k p O => f a)
      (unramifiedGaloisResidueMap_one p O)
  map_mul' σ τ := by
    letI := unramifiedCohenResidueAlgebra p E O D
    apply AlgEquiv.ext
    intro a
    exact congrArg (fun f : k p O →+* k p O => f a)
      (unramifiedGaloisResidueMap_mul p O σ τ)

/-- An automorphism acting trivially on the union residue acts trivially on
every finite unramified integer ring, hence on their union. -/
theorem unramifiedGaloisMap_eq_id_of_residue
    (D : CohenData p E O) (σ : UnramifiedGaloisGroup O)
    (h : unramifiedGaloisResidueMap p O σ = RingHom.id (k p O)) :
    unramifiedGaloisMap O σ = AlgHom.id O (R O) := by
  haveI : IsHausdorff (I p O) (R O) :=
    unramifiedCohen_isHausdorff p E O D
  apply AlgHom.ext
  intro a
  obtain ⟨L, b, rfl⟩ := exists_finiteToUnramifiedCohen O a
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  let j := finiteToUnramifiedCohen O L
  have hres : (Ideal.Quotient.mkₐ O (I p O)).comp
      ((unramifiedGaloisMap O σ).comp j) =
      (Ideal.Quotient.mkₐ O (I p O)).comp j := by
    apply AlgHom.ext
    intro b
    have hb := congrArg (fun f : k p O →+* k p O =>
      f (Ideal.Quotient.mk (I p O) (j b))) h
    simpa only [unramifiedGaloisResidueMap_mk, RingHom.id_apply]
      using hb
  have heq := etaleReduction_injective_of_hausdorff
    (I p O) ((unramifiedGaloisMap O σ).comp j) j hres
  exact AlgHom.congr_fun heq b

/-- The reduction map on the infinite Galois group is faithful. -/
theorem unramifiedGaloisResidueHom_injective :
    Function.Injective (unramifiedGaloisResidueHom p E O D) := by
  letI := unramifiedCohenResidueAlgebra p E O D
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro σ hσ
  have hmap : unramifiedGaloisResidueMap p O σ = RingHom.id (k p O) := by
    apply RingHom.ext
    intro a
    exact AlgEquiv.congr_fun hσ a
  have hring := unramifiedGaloisMap_eq_id_of_residue p E O D σ hmap
  haveI : IsFractionRing (R O) (maximalUnramifiedField O) :=
    unramifiedCohen_isFractionRing O
  apply AlgEquiv.ext
  intro a
  obtain ⟨b, c, hc, habc⟩ := IsFractionRing.div_surjective (R O) a
  have hb : σ (b : maximalUnramifiedField O) = b := by
    exact congrArg Subtype.val (AlgHom.congr_fun hring b)
  have hc' : σ (c : maximalUnramifiedField O) = c := by
    exact congrArg Subtype.val (AlgHom.congr_fun hring c)
  rw [← habc]
  change σ ((b : maximalUnramifiedField O) /
      (c : maximalUnramifiedField O)) =
    (b : maximalUnramifiedField O) / (c : maximalUnramifiedField O)
  simp only [map_div₀, hb, hc']

/-- The actual inclusion between finite unramified integer rings. -/
def finiteCohenIntegerInclusion
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val) :
    integralClosure O L.val →ₐ[O] integralClosure O M.val :=
  (cohenIntegerSubalgebraEquiv O M.val).symm.toAlgHom.comp
    ((Subalgebra.inclusion (cohenIntegerSubalgebra_mono O h)).comp
      (cohenIntegerSubalgebraEquiv O L.val).toAlgHom)

/-- The finite inclusion agrees with the canonical maps into the actual
maximal integer union. -/
theorem finiteToUnramifiedCohen_comp_inclusion
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val) :
    (finiteToUnramifiedCohen O M).comp
      (finiteCohenIntegerInclusion O h) =
      finiteToUnramifiedCohen O L := by
  apply AlgHom.ext
  intro a
  let e := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  apply e.injective
  apply Subtype.ext
  simp [finiteToUnramifiedCohen, finiteCohenIntegerInclusion, e]

/-- Reduction of the actual inclusion of finite unramified integer rings. -/
def finiteCohenResidueInclusion
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val) :
    finiteCohenResidueAlgebra O L.val →ₐ[IsLocalRing.ResidueField O]
      finiteCohenResidueAlgebra O M.val := by
  let f := finiteCohenIntegerInclusion O h
  let J : Ideal (integralClosure O M.val) :=
    (IsLocalRing.maximalIdeal O).map
      (algebraMap O (integralClosure O M.val))
  have hmap : ((IsLocalRing.maximalIdeal O).map
      (algebraMap O (integralClosure O L.val))).map f.toRingHom = J := by
    simp [J, D.maximalIdeal_eq, Ideal.map_span]
  let q := Ideal.quotientMap J f.toRingHom
    (Ideal.map_le_iff_le_comap.mp hmap.le)
  refine { q with commutes' := ?_ }
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk J (f (algebraMap O (integralClosure O L.val) a)) =
    Ideal.Quotient.mk J (algebraMap O (integralClosure O M.val) a)
  rw [f.commutes]

omit [Fact p.Prime] [CharP E p] in
/-- The finite residue inclusions agree with the maps into the actual union
residue field. -/
theorem finiteCohenResidueToUnion_comp_inclusion
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val) :
    letI := unramifiedCohenResidueAlgebra p E O D
    (finiteCohenResidueToUnionAlg p E O D M).comp
      (finiteCohenResidueInclusion p E O D h) =
      finiteCohenResidueToUnionAlg p E O D L := by
  letI := unramifiedCohenResidueAlgebra p E O D
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (I p O)
      (finiteToUnramifiedCohen O M
        (finiteCohenIntegerInclusion O h b)) =
    Ideal.Quotient.mk (I p O) (finiteToUnramifiedCohen O L b)
  rw [← finiteToUnramifiedCohen_comp_inclusion O h]
  rfl

/-- Any two actual residue classes occur together in one finite unramified
stage. -/
theorem exists_finiteCohenResidueToUnion_pair
    (a b : k p O) :
    ∃ (N : FiniteUnramifiedField O)
      (u v : finiteCohenResidueAlgebra O N.val),
      finiteCohenResidueToUnion p E O D N u = a ∧
        finiteCohenResidueToUnion p E O D N v = b := by
  letI := unramifiedCohenResidueAlgebra p E O D
  obtain ⟨L, u, hu⟩ := exists_finiteCohenResidueToUnion p E O D a
  obtain ⟨M, v, hv⟩ := exists_finiteCohenResidueToUnion p E O D b
  let N : FiniteUnramifiedField O :=
    ⟨L.val ⊔ M.val, isFiniteUnramified_sup O L.val M.val L.2 M.2⟩
  have hL : L.val ≤ N.val := le_sup_left
  have hM : M.val ≤ N.val := le_sup_right
  refine ⟨N, (finiteCohenResidueInclusion p E O D hL) u,
    (finiteCohenResidueInclusion p E O D hM) v, ?_, ?_⟩
  · rw [← hu]
    exact AlgHom.congr_fun
      (finiteCohenResidueToUnion_comp_inclusion p E O D hL) u
  · rw [← hv]
    exact AlgHom.congr_fun
      (finiteCohenResidueToUnion_comp_inclusion p E O D hM) v

/-- Finitely many residue classes can all be represented in one finite
unramified stage. -/
theorem exists_finiteCohenResidueToUnion_finset
    (S : Finset (k p O)) :
    ∃ N : FiniteUnramifiedField O,
      ∀ a ∈ S, ∃ b : finiteCohenResidueAlgebra O N.val,
        finiteCohenResidueToUnion p E O D N b = a := by
  classical
  letI := unramifiedCohenResidueAlgebra p E O D
  induction S using Finset.induction with
  | empty =>
      exact ⟨⟨⊥, isFiniteUnramified_bot O⟩, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨M, b, hb⟩ := exists_finiteCohenResidueToUnion p E O D a
      let N : FiniteUnramifiedField O :=
        ⟨L.val ⊔ M.val, isFiniteUnramified_sup O L.val M.val L.2 M.2⟩
      have hLN : L.val ≤ N.val := le_sup_left
      have hMN : M.val ≤ N.val := le_sup_right
      refine ⟨N, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine ⟨(finiteCohenResidueInclusion p E O D hMN) b, ?_⟩
        rw [← hb]
        exact AlgHom.congr_fun
          (finiteCohenResidueToUnion_comp_inclusion p E O D hMN) b
      · obtain ⟨c, hc⟩ := hL z hz
        refine ⟨(finiteCohenResidueInclusion p E O D hLN) c, ?_⟩
        rw [← hc]
        exact AlgHom.congr_fun
          (finiteCohenResidueToUnion_comp_inclusion p E O D hLN) c

/-- The image of a finite residue field under any automorphism of the union
residue field is contained in another actual finite unramified stage. -/
theorem finiteCohenResidue_aut_factors
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    ∃ (M : FiniteUnramifiedField O)
      (f : finiteCohenResidueAlgebra O L.val →ₐ[IsLocalRing.ResidueField O]
        finiteCohenResidueAlgebra O M.val),
      letI := unramifiedCohenResidueAlgebra p E O D
      (finiteCohenResidueToUnionAlg p E O D M).comp f =
        α.toAlgHom.comp (finiteCohenResidueToUnionAlg p E O D L) := by
  classical
  letI : Field (k p O) :=
    (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI : Field (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidueFieldStructure p E O L.val D L.2
  haveI : Module.Finite (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidue_finite O L.val L.2
  let B := Module.finBasis (IsLocalRing.ResidueField O)
    (finiteCohenResidueAlgebra O L.val)
  let jL := finiteCohenResidueToUnionAlg p E O D L
  let S : Finset (k p O) := Finset.univ.image (fun i => α (jL (B i)))
  obtain ⟨M, hM⟩ := exists_finiteCohenResidueToUnion_finset p E O D S
  letI : Field (finiteCohenResidueAlgebra O M.val) :=
    finiteCohenResidueFieldStructure p E O M.val D M.2
  let jM := finiteCohenResidueToUnionAlg p E O D M
  let f := α.toAlgHom.comp jL
  have hB (i : Fin (Module.finrank (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val))) : f (B i) ∈ jM.range := by
    obtain ⟨b, hb⟩ := hM _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩)
    exact ⟨b, hb⟩
  have hRange : ∀ a : finiteCohenResidueAlgebra O L.val,
      f a ∈ jM.range := by
    let T : Submodule (IsLocalRing.ResidueField O)
        (finiteCohenResidueAlgebra O L.val) :=
      jM.range.toSubmodule.comap f.toLinearMap
    have hspan : Submodule.span (IsLocalRing.ResidueField O)
        (Set.range B) ≤ T := by
      apply Submodule.span_le.mpr
      rintro a ⟨i, rfl⟩
      exact hB i
    intro a
    exact hspan (B.span_eq.symm ▸ Submodule.mem_top)
  let eM := AlgEquiv.ofInjectiveField jM
  let β : finiteCohenResidueAlgebra O L.val →ₐ[IsLocalRing.ResidueField O]
      finiteCohenResidueAlgebra O M.val :=
    eM.symm.toAlgHom.comp
      (f.codRestrict jM.range hRange)
  refine ⟨M, β, ?_⟩
  apply AlgHom.ext
  intro a
  change jM (eM.symm ⟨f a, hRange a⟩) = f a
  exact congrArg Subtype.val (eM.apply_symm_apply ⟨f a, hRange a⟩)

/-- A residue automorphism has an actual lift on each finite unramified
integer ring, with image in a possibly larger finite integer ring. -/
theorem finiteCohenResidue_aut_lift
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    ∃ (M : FiniteUnramifiedField O)
      (F : integralClosure O L.val →ₐ[O] integralClosure O M.val),
      ∀ a : integralClosure O L.val,
        finiteCohenResidueToUnion p E O D M
          (Ideal.Quotient.mk _ (F a)) =
        α (finiteCohenResidueToUnion p E O D L
          (Ideal.Quotient.mk _ a)) := by
  letI := unramifiedCohenResidueAlgebra p E O D
  obtain ⟨M, β, hβ⟩ := finiteCohenResidue_aut_factors p E O D L α
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  haveI : IsAdicComplete
      (Ideal.span {(p : integralClosure O M.val)})
      (integralClosure O M.val) :=
    finiteCohen_isAdicComplete p E O M.val D M.2
  let eL := finiteCohenResiduePrimeEquiv p E O L.val D
  let eM := finiteCohenResiduePrimeEquiv p E O M.val D
  letI : IsScalarTower O (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
    IsScalarTower.of_algebraMap_eq (by intro a; rfl)
  letI : IsScalarTower O (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O M.val) :=
    IsScalarTower.of_algebraMap_eq (by intro a; rfl)
  let βp : (integralClosure O L.val ⧸
      Ideal.span {(p : integralClosure O L.val)}) →ₐ[O]
      (integralClosure O M.val ⧸
        Ideal.span {(p : integralClosure O M.val)}) :=
    eM.toAlgHom.comp ((β.restrictScalars O).comp eL.symm.toAlgHom)
  let F : integralClosure O L.val →ₐ[O] integralClosure O M.val :=
    adicEtaleLift (Ideal.span {(p : integralClosure O M.val)})
      (βp.comp (Ideal.Quotient.mkₐ O _))
  refine ⟨M, F, ?_⟩
  intro a
  have hF := AlgHom.congr_fun
    (adicEtaleLift_residue (Ideal.span {(p : integralClosure O M.val)})
      (βp.comp (Ideal.Quotient.mkₐ O _))) a
  have hβa := AlgHom.congr_fun hβ (Ideal.Quotient.mk _ a)
  have hFm : (Ideal.Quotient.mk _ (F a) :
      finiteCohenResidueAlgebra O M.val) =
      β (Ideal.Quotient.mk _ a) := by
    apply eM.injective
    change Ideal.Quotient.mk (Ideal.span {(p : integralClosure O M.val)})
      (F a) = βp (Ideal.Quotient.mk
        (Ideal.span {(p : integralClosure O L.val)}) a)
    exact hF
  rw [hFm]
  simpa only [AlgHom.comp_apply] using hβa

/-- A finite-stage residue automorphism has an actual integer-ring map into
the maximal unramified integer union. -/
theorem exists_finiteResidueAutIntegerMap
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    ∃ g : integralClosure O L.val →ₐ[O] R O,
      ∀ a : integralClosure O L.val,
        Ideal.Quotient.mk (I p O) (g a) =
          α (Ideal.Quotient.mk (I p O)
            (finiteToUnramifiedCohen O L a)) := by
  obtain ⟨M, F, hF⟩ := finiteCohenResidue_aut_lift p E O D L α
  refine ⟨(finiteToUnramifiedCohen O M).comp F, ?_⟩
  intro a
  exact hF a

/-- The unique finite-stage lift into the union, selected from actual
finite étale lifts. -/
def finiteResidueAutIntegerMap
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    integralClosure O L.val →ₐ[O] R O :=
  Classical.choose (exists_finiteResidueAutIntegerMap p E O D L α)

theorem finiteResidueAutIntegerMap_spec
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (a : integralClosure O L.val) :
    Ideal.Quotient.mk (I p O) (finiteResidueAutIntegerMap p E O D L α a) =
      α (Ideal.Quotient.mk (I p O)
        (finiteToUnramifiedCohen O L a)) :=
  Classical.choose_spec (exists_finiteResidueAutIntegerMap p E O D L α) a

/-- The selected finite lifts are compatible along every inclusion of
finite unramified integer rings. -/
theorem finiteResidueAutIntegerMap_compatible
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    (finiteResidueAutIntegerMap p E O D M α).comp
      (finiteCohenIntegerInclusion O h) =
      finiteResidueAutIntegerMap p E O D L α := by
  haveI : IsHausdorff (I p O) (R O) :=
    unramifiedCohen_isHausdorff p E O D
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  apply etaleReduction_injective_of_hausdorff (I p O)
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk (I p O)
      (finiteResidueAutIntegerMap p E O D M α
        (finiteCohenIntegerInclusion O h a)) =
    Ideal.Quotient.mk (I p O)
      (finiteResidueAutIntegerMap p E O D L α a)
  rw [finiteResidueAutIntegerMap_spec,
    finiteResidueAutIntegerMap_spec]
  congr 1
  exact congrArg (Ideal.Quotient.mk (I p O))
    (AlgHom.congr_fun
      (finiteToUnramifiedCohen_comp_inclusion O h) a)

/-- The finite lift transported to the subalgebras of the fixed algebraic
closure. -/
def finiteResidueAutSubalgebraMap
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    cohenIntegerSubalgebra O L.val →ₐ[O]
      cohenIntegerSubalgebra O (maximalUnramifiedField O) :=
  (cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)).toAlgHom.comp
    ((finiteResidueAutIntegerMap p E O D L α).comp
      (cohenIntegerSubalgebraEquiv O L.val).symm.toAlgHom)

theorem finiteResidueAutSubalgebraMap_compatible
    {L M : FiniteUnramifiedField O} (h : L.val ≤ M.val)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    finiteResidueAutSubalgebraMap p E O D L α =
      (finiteResidueAutSubalgebraMap p E O D M α).comp
        (Subalgebra.inclusion (cohenIntegerSubalgebra_mono O h)) := by
  let eU := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  apply AlgHom.ext
  intro x
  apply eU.symm.injective
  simp only [finiteResidueAutSubalgebraMap, AlgHom.comp_apply]
  change eU.symm (eU (finiteResidueAutIntegerMap p E O D L α
      ((cohenIntegerSubalgebraEquiv O L.val).symm x))) =
    eU.symm (eU (finiteResidueAutIntegerMap p E O D M α
      ((cohenIntegerSubalgebraEquiv O M.val).symm
        (Subalgebra.inclusion (cohenIntegerSubalgebra_mono O h) x))))
  rw [eU.symm_apply_apply, eU.symm_apply_apply]
  change finiteResidueAutIntegerMap p E O D L α
      ((cohenIntegerSubalgebraEquiv O L.val).symm x) =
    finiteResidueAutIntegerMap p E O D M α
      ((cohenIntegerSubalgebraEquiv O M.val).symm
        (Subalgebra.inclusion (cohenIntegerSubalgebra_mono O h) x))
  have hinc : finiteCohenIntegerInclusion O h
      ((cohenIntegerSubalgebraEquiv O L.val).symm x) =
      (cohenIntegerSubalgebraEquiv O M.val).symm
        (Subalgebra.inclusion (cohenIntegerSubalgebra_mono O h) x) := by
    simp [finiteCohenIntegerInclusion]
  rw [← hinc]
  exact (AlgHom.congr_fun
    (finiteResidueAutIntegerMap_compatible p E O D h α)
      ((cohenIntegerSubalgebraEquiv O L.val).symm x)).symm

/-- The compatible finite lifts glue to an actual endomorphism of the
unramified integer union. -/
def unramifiedCohenResidueAutLift
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    R O →ₐ[O] R O := by
  let T := cohenIntegerSubalgebra O (maximalUnramifiedField O)
  let eU := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  let K : FiniteUnramifiedField O → Subalgebra O (CohenAlgebraicClosure O) :=
    fun L => cohenIntegerSubalgebra O L.val
  have hT : T ≤ ⨆ L : FiniteUnramifiedField O, K L := by
    change cohenIntegerSubalgebra O (maximalUnramifiedField O) ≤
      ⨆ L : FiniteUnramifiedField O, cohenIntegerSubalgebra O L.val
    rw [cohenIntegerSubalgebra_maximal_eq_iSup O]
  let f : ∀ L : FiniteUnramifiedField O, K L →ₐ[O] T :=
    fun L => finiteResidueAutSubalgebraMap p E O D L α
  have hf : ∀ (L M : FiniteUnramifiedField O) (h : K L ≤ K M),
      f L = (f M).comp (Subalgebra.inclusion h) := by
    intro L M h
    have hLM : L.val ≤ M.val := by
      rw [← cohenIntegerSubalgebra_adjoin O L.val L.2,
        ← cohenIntegerSubalgebra_adjoin O M.val M.2]
      exact IntermediateField.adjoin.mono (CohenFractionField O) _ _ h
    exact finiteResidueAutSubalgebraMap_compatible p E O D hLM α
  exact eU.symm.toAlgHom.comp
    ((Subalgebra.iSupLift K (cohenIntegerSubalgebra_directed O)
      f hf T hT).comp eU.toAlgHom)

theorem unramifiedCohenResidueAutLift_finite
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (L : FiniteUnramifiedField O) (a : integralClosure O L.val) :
    unramifiedCohenResidueAutLift p E O D α
      (finiteToUnramifiedCohen O L a) =
      finiteResidueAutIntegerMap p E O D L α a := by
  unfold unramifiedCohenResidueAutLift
  simp only [AlgHom.comp_apply]
  let eU := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  apply eU.injective
  change eU (eU.symm
      ((Subalgebra.iSupLift
        (fun L : FiniteUnramifiedField O => cohenIntegerSubalgebra O L.val)
        (cohenIntegerSubalgebra_directed O)
        (fun L => finiteResidueAutSubalgebraMap p E O D L α) _
        (cohenIntegerSubalgebra O (maximalUnramifiedField O)) _)
          (eU (finiteToUnramifiedCohen O L a)))) =
    eU (finiteResidueAutIntegerMap p E O D L α a)
  rw [eU.apply_symm_apply]
  have hL : cohenIntegerSubalgebra O L.val ≤
      cohenIntegerSubalgebra O (maximalUnramifiedField O) :=
    cohenIntegerSubalgebra_mono O (finiteUnramified_le_maximal O L)
  have harg : eU (finiteToUnramifiedCohen O L a) =
      Subalgebra.inclusion hL ((cohenIntegerSubalgebraEquiv O L.val) a) := by
    simp [finiteToUnramifiedCohen, eU]
  rw [harg]
  rw [Subalgebra.iSupLift_inclusion]
  simp [finiteResidueAutSubalgebraMap, eU]

theorem unramifiedCohenResidueAutLift_residue
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (a : R O) :
    Ideal.Quotient.mk (I p O)
      (unramifiedCohenResidueAutLift p E O D α a) =
      α (Ideal.Quotient.mk (I p O) a) := by
  obtain ⟨L, b, rfl⟩ := exists_finiteToUnramifiedCohen O a
  rw [unramifiedCohenResidueAutLift_finite,
    finiteResidueAutIntegerMap_spec]

/-- Algebra maps on the integer union are determined by their action on its
actual residue field. This uses formal étale uniqueness stage by stage. -/
theorem unramifiedCohenAlgHom_ext_of_residue
    (D : CohenData p E O) (f g : R O →ₐ[O] R O)
    (h : ∀ a : R O,
      Ideal.Quotient.mk (I p O) (f a) =
        Ideal.Quotient.mk (I p O) (g a)) : f = g := by
  haveI : IsHausdorff (I p O) (R O) :=
    unramifiedCohen_isHausdorff p E O D
  apply AlgHom.ext
  intro a
  obtain ⟨L, b, rfl⟩ := exists_finiteToUnramifiedCohen O a
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  have hfg : (Ideal.Quotient.mkₐ O (I p O)).comp
      (f.comp (finiteToUnramifiedCohen O L)) =
      (Ideal.Quotient.mkₐ O (I p O)).comp
        (g.comp (finiteToUnramifiedCohen O L)) := by
    apply AlgHom.ext
    intro b
    exact h (finiteToUnramifiedCohen O L b)
  exact AlgHom.congr_fun
    (etaleReduction_injective_of_hausdorff (I p O)
      (f.comp (finiteToUnramifiedCohen O L))
      (g.comp (finiteToUnramifiedCohen O L)) hfg) b

/-- Every automorphism of the actual union residue field has a unique
O-algebra automorphism lift on the unramified integer union. -/
def unramifiedCohenResidueAutAlgEquiv
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    R O ≃ₐ[O] R O := by
  letI := unramifiedCohenResidueAlgebra p E O D
  let f := unramifiedCohenResidueAutLift p E O D α
  let g := unramifiedCohenResidueAutLift p E O D α.symm
  have hfg : f.comp g = AlgHom.id O (R O) := by
    apply unramifiedCohenAlgHom_ext_of_residue p E O D
    intro a
    change Ideal.Quotient.mk (I p O) (f (g a)) =
      Ideal.Quotient.mk (I p O) a
    rw [unramifiedCohenResidueAutLift_residue,
      unramifiedCohenResidueAutLift_residue]
    exact α.apply_symm_apply _
  have hgf : g.comp f = AlgHom.id O (R O) := by
    apply unramifiedCohenAlgHom_ext_of_residue p E O D
    intro a
    change Ideal.Quotient.mk (I p O) (g (f a)) =
      Ideal.Quotient.mk (I p O) a
    rw [unramifiedCohenResidueAutLift_residue,
      unramifiedCohenResidueAutLift_residue]
    exact α.symm_apply_apply _
  exact AlgEquiv.ofBijective f
    ⟨fun a b hab => (AlgHom.congr_fun hgf a).symm.trans
      ((congrArg g hab).trans (AlgHom.congr_fun hgf b)),
      fun b => ⟨g b, AlgHom.congr_fun hfg b⟩⟩

theorem unramifiedCohenResidueAutAlgEquiv_residue
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (a : R O) :
    Ideal.Quotient.mk (I p O)
      (unramifiedCohenResidueAutAlgEquiv p E O D α a) =
      α (Ideal.Quotient.mk (I p O) a) :=
  unramifiedCohenResidueAutLift_residue p E O D α a

/-- The integer-ring lift extends uniquely to the actual maximal
unramified fraction field. -/
def unramifiedCohenResidueAutFieldEquiv
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    UnramifiedGaloisGroup O := by
  haveI : IsFractionRing (R O) (maximalUnramifiedField O) :=
    unramifiedCohen_isFractionRing O
  exact IsFractionRing.fieldEquivOfAlgEquiv
    (CohenFractionField O) (maximalUnramifiedField O)
      (maximalUnramifiedField O)
        (unramifiedCohenResidueAutAlgEquiv p E O D α)

theorem unramifiedCohenResidueAutFieldEquiv_integer
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (a : R O) :
    unramifiedGaloisMap O
      (unramifiedCohenResidueAutFieldEquiv p E O D α) a =
        unramifiedCohenResidueAutAlgEquiv p E O D α a := by
  haveI : IsFractionRing (R O) (maximalUnramifiedField O) :=
    unramifiedCohen_isFractionRing O
  apply Subtype.ext
  exact IsFractionRing.fieldEquivOfAlgEquiv_algebraMap
    (CohenFractionField O) (maximalUnramifiedField O)
      (maximalUnramifiedField O)
        (unramifiedCohenResidueAutAlgEquiv p E O D α) a

/-- Every residue automorphism is the reduction of its canonical lift to
the actual maximal unramified field. -/
theorem unramifiedGaloisResidueHom_lift
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    unramifiedGaloisResidueHom p E O D
      (unramifiedCohenResidueAutFieldEquiv p E O D α) = α := by
  letI := unramifiedCohenResidueAlgebra p E O D
  apply AlgEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change unramifiedGaloisResidueMap p O
      (unramifiedCohenResidueAutFieldEquiv p E O D α)
      (Ideal.Quotient.mk (I p O) a) =
    α (Ideal.Quotient.mk (I p O) a)
  rw [unramifiedGaloisResidueMap_mk]
  rw [unramifiedCohenResidueAutFieldEquiv_integer]
  exact unramifiedCohenResidueAutAlgEquiv_residue p E O D α a

/-- Reduction is an equivalence between the actual infinite unramified
Galois group and the automorphism group of its actual residue field. -/
def unramifiedGaloisResidueEquiv :
    UnramifiedGaloisGroup O ≃*
      (letI := unramifiedCohenResidueAlgebra p E O D
       k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
  MulEquiv.ofBijective (unramifiedGaloisResidueHom p E O D)
    ⟨unramifiedGaloisResidueHom_injective p E O D,
      fun α => ⟨unramifiedCohenResidueAutFieldEquiv p E O D α,
        unramifiedGaloisResidueHom_lift p E O D α⟩⟩

end

end LeanNTBench.PAdicHodge
