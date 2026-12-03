import Common.PAdicHodge.CohenFiniteResidueEmbedding
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Common.PAdicHodge.EtaleSubalgebraUnramified
import Mathlib.FieldTheory.Isaacs

/-! Polynomial lifts used to realize finite separable residue extensions. -/

namespace LeanNTBench.PAdicHodge

open Polynomial
open scoped nonZeroDivisors
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (O : Type*) [CommRing O] [IsLocalRing O]

/-- Every monic polynomial over the residue field has a monic lift of the
same degree to the local coefficient ring. -/
theorem exists_monic_residue_lift
    (q : (IsLocalRing.ResidueField O)[X]) (hq : q.Monic) :
    ∃ f : O[X], f.Monic ∧ f.map (IsLocalRing.residue O) = q ∧
      f.natDegree = q.natDegree := by
  obtain ⟨f, hf⟩ :=
    Polynomial.map_surjective (IsLocalRing.residue O)
      Ideal.Quotient.mk_surjective q
  obtain ⟨g, hg, hdegree, hmonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.mem_lifts q).2 ⟨f, hf⟩) hq
  exact ⟨g, hmonic, hg, hdegree⟩

/-- A monic lift of a separable residue polynomial has a unit resultant with
its derivative, hence is separable over the local coefficient ring. -/
theorem monic_residue_lift_separable (f : O[X]) (hf : f.Monic)
    (hsep : (f.map (IsLocalRing.residue O)).Separable) : f.Separable := by
  let q := f.map (IsLocalRing.residue O)
  have hq : q.Monic := hf.map (IsLocalRing.residue O)
  have hdeg : q.natDegree = f.natDegree := by simp [q, hf.natDegree_map]
  have hderiv : (f.derivative.map (IsLocalRing.residue O)) = q.derivative := by
    simp [q, derivative_map]
  have hderivdeg : q.derivative.natDegree ≤ f.derivative.natDegree := by
    rw [← hderiv]
    exact natDegree_map_le
  have hresultant :
      IsUnit (f.resultant f.derivative) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have hresultant_map :
        IsLocalRing.residue O (f.resultant f.derivative) =
          q.resultant q.derivative := by
      have h := Polynomial.resultant_map_map f f.derivative
        f.natDegree f.derivative.natDegree (IsLocalRing.residue O)
      change q.resultant (f.derivative.map (IsLocalRing.residue O))
        f.natDegree f.derivative.natDegree = _ at h
      rw [hderiv, ← hdeg] at h
      rw [← Nat.add_sub_of_le hderivdeg] at h
      rw [Polynomial.resultant_add_right_deg (f := q) (g := q.derivative)
        (m := q.natDegree) (n := q.derivative.natDegree)
        (k := f.derivative.natDegree - q.derivative.natDegree) le_rfl,
        hq.coeff_natDegree, one_pow, one_mul] at h
      simpa only [Nat.add_sub_of_le hderivdeg, hdeg] using h.symm
    rw [hresultant_map]
    exact ((Polynomial.isUnit_resultant_iff_isCoprime hq).2 hsep).ne_zero
  exact (Polynomial.isUnit_resultant_iff_isCoprime hf).1 hresultant

/-- The polynomial quotient of a separable monic lift is presented by a
standard étale pair with denominator one. -/
noncomputable def monicSeparableStandardEtalePair (f : O[X]) (hf : f.Monic)
    (hsep : f.Separable) : StandardEtalePair O where
  f := f
  monic_f := hf
  g := 1
  cond := by
    obtain ⟨a, b, hab⟩ := hsep
    refine ⟨b, a, 0, ?_⟩
    simpa [mul_comm, add_comm] using hab

noncomputable def monicSeparableAdjoinRootEquiv (f : O[X]) (hf : f.Monic)
    (hsep : f.Separable) :
    (monicSeparableStandardEtalePair O f hf hsep).Ring ≃ₐ[O] AdjoinRoot f := by
  let P := monicSeparableStandardEtalePair O f hf hsep
  let e : P.Ring ≃ₐ[O] Localization.Away (1 : AdjoinRoot f) := by
    simpa [P, monicSeparableStandardEtalePair] using P.equivAwayAdjoinRoot
  exact e.trans ((IsLocalization.atOne (R := AdjoinRoot f)
    (S := Localization.Away (1 : AdjoinRoot f))).restrictScalars O).symm

/-- A monic polynomial whose reduction is separable defines a finite étale
algebra over the Cohen coefficient ring. -/
theorem monic_residue_lift_adjoinRoot_etale (f : O[X]) (hf : f.Monic)
    (hsep : (f.map (IsLocalRing.residue O)).Separable) :
    Algebra.Etale O (AdjoinRoot f) := by
  let h := monic_residue_lift_separable O f hf hsep
  let P := monicSeparableStandardEtalePair O f hf h
  letI : Algebra.Etale O P.Ring := inferInstance
  exact Algebra.Etale.of_equiv (monicSeparableAdjoinRootEquiv O f hf h)

variable [IsDomain O] [IsIntegrallyClosed O]

/-- Irreducibility of the residue polynomial forces irreducibility over the
fraction field of the Cohen coefficient ring. -/
theorem monic_residue_irreducible_fraction (f : O[X]) (hf : f.Monic)
    (hirr : Irreducible (f.map (IsLocalRing.residue O))) :
    Irreducible (f.map (algebraMap O (FractionRing O))) := by
  have hO : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map (IsLocalRing.residue O) f hf hirr
  exact hf.irreducible_iff_irreducible_map_fraction_map.mp hO

variable [IsDiscreteValuationRing O]

omit [IsIntegrallyClosed O] in
theorem monic_residue_irreducible_adjoinRoot_isDomain (f : O[X]) (hf : f.Monic)
    (hirr : Irreducible (f.map (IsLocalRing.residue O))) :
    IsDomain (AdjoinRoot f) := by
  have hO : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map (IsLocalRing.residue O) f hf hirr
  exact AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hO)

omit [IsIntegrallyClosed O] in
/-- The finite étale domain defined by an irreducible residue polynomial is
Dedekind and hence integrally closed. -/
theorem monic_residue_irreducible_adjoinRoot_integrallyClosed
    (f : O[X]) (hf : f.Monic)
    (hsep : (f.map (IsLocalRing.residue O)).Separable)
    (hirr : Irreducible (f.map (IsLocalRing.residue O))) :
    IsIntegrallyClosed (AdjoinRoot f) := by
  letI : IsDomain (AdjoinRoot f) :=
    monic_residue_irreducible_adjoinRoot_isDomain O f hf hirr
  letI : Algebra.Etale O (AdjoinRoot f) :=
    monic_residue_lift_adjoinRoot_etale O f hf hsep
  letI : Module.Finite O (AdjoinRoot f) := hf.finite_adjoinRoot
  letI : IsDedekindDomain (AdjoinRoot f) :=
    isDedekindDomain.of_formallyUnramified O (AdjoinRoot f)
  infer_instance

omit [IsIntegrallyClosed O] in
/-- A finite separable residue polynomial gives an actual finite unramified
intermediate field in the fixed algebraic closure, together with an integral
root of the lifted polynomial. -/
theorem exists_unramifiedField_for_residuePolynomial
    (f : O[X]) (hf : f.Monic)
    (hsep : (f.map (IsLocalRing.residue O)).Separable)
    (hirr : Irreducible (f.map (IsLocalRing.residue O))) [CharZero O] :
    ∃ L : IntermediateField (FractionRing O) (CohenAlgebraicClosure O),
      IsFiniteUnramified O L ∧
        ∃ a : integralClosure O L, f.aeval a = 0 := by
  let A := AdjoinRoot f
  letI : IsDomain A := monic_residue_irreducible_adjoinRoot_isDomain O f hf hirr
  letI : Algebra.Etale O A := monic_residue_lift_adjoinRoot_etale O f hf hsep
  letI : Module.Finite O A := hf.finite_adjoinRoot
  letI : Module.Free O A := hf.free_adjoinRoot
  letI : Module.IsTorsionFree O A := inferInstance
  letI : IsIntegrallyClosed A :=
    monic_residue_irreducible_adjoinRoot_integrallyClosed O f hf hsep hirr
  let F := FractionRing A
  letI : FaithfulSMul O F :=
    (faithfulSMul_iff_algebraMap_injective O F).mpr
      ((IsFractionRing.injective A F).comp
        ((Module.isTorsionFree_iff_algebraMap_injective).mp
          (inferInstance : Module.IsTorsionFree O A)))
  letI : Algebra (FractionRing O) F := FractionRing.liftAlgebra O F
  letI : IsScalarTower O (FractionRing O) F :=
    FractionRing.isScalarTower_liftAlgebra O F
  letI : IsIntegralClosure A O F :=
    IsIntegralClosure.of_isIntegrallyClosed A O F
  letI : IsLocalization (Algebra.algebraMapSubmonoid A O⁰) F :=
    IsIntegralClosure.isLocalization O (FractionRing O) F A
  letI : Module.Finite (FractionRing O) F :=
    Module.Finite.of_isLocalization O A O⁰
  letI : Algebra.IsAlgebraic (FractionRing O) F := inferInstance
  let j : F →ₐ[FractionRing O] CohenAlgebraicClosure O := IsAlgClosed.lift
  let h : A →ₐ[O] CohenAlgebraicClosure O :=
    (j.restrictScalars O).comp (IsScalarTower.toAlgHom O A F)
  let S := h.range
  letI : Module.IsTorsionFree O (CohenAlgebraicClosure O) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr
      ((algebraMap (CohenFractionField O) (CohenAlgebraicClosure O)).injective.comp
        (IsFractionRing.injective O (CohenFractionField O)))
  haveI : Module.Finite O S := (finiteEtale_domainImage h).1
  haveI : Algebra.Etale O S := (finiteEtale_domainImage h).2
  haveI : IsIntegrallyClosed S := finiteEtale_domainImage_integrallyClosed h
  let L := subalgebraFractionField (F := FractionRing O) S
  let e := etaleSubalgebraIntegralClosureEquiv O S
  let x : S := ⟨h (AdjoinRoot.root f), ⟨AdjoinRoot.root f, rfl⟩⟩
  refine ⟨L, etaleSubalgebra_isFiniteUnramified O S, e x, ?_⟩
  have hx : f.aeval (AdjoinRoot.root f) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hxS : f.aeval x = 0 := by
    change f.aeval (h.rangeRestrict (AdjoinRoot.root f)) = 0
    rw [aeval_algHom_apply, hx, map_zero]
  rw [aeval_algHom_apply, hxS, map_zero]

omit [IsIntegrallyClosed O] in
/-- A monic irreducible separable polynomial over the base residue field
acquires a root in the residue field of an actual finite unramified stage. -/
theorem exists_finiteCohenResidue_root
    (q : (IsLocalRing.ResidueField O)[X]) (hq : q.Monic)
    (hsep : q.Separable) (hirr : Irreducible q) [CharZero O] :
    ∃ L : FiniteUnramifiedField O,
      ∃ b : finiteCohenResidueAlgebra O L.val, q.aeval b = 0 := by
  obtain ⟨f, hf, hmap, _⟩ := exists_monic_residue_lift O q hq
  obtain ⟨L, hL, a, ha⟩ :=
    exists_unramifiedField_for_residuePolynomial O f hf
      (by simpa [hmap] using hsep) (by simpa [hmap] using hirr)
  let b : finiteCohenResidueAlgebra O L := Ideal.Quotient.mk _ a
  refine ⟨⟨L, hL⟩, b, ?_⟩
  letI : IsScalarTower O (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← hmap]
  change (f.map (algebraMap O (IsLocalRing.ResidueField O))).aeval b = 0
  rw [aeval_map_algebraMap]
  change f.aeval ((Ideal.Quotient.mkₐ O _) a) = 0
  rw [aeval_algHom_apply, ha, map_zero]

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

omit [IsIntegrallyClosed O] [Fact (Nat.Prime p)] [CharP E p] in
/-- The actual union residue field contains a root of every monic separable
irreducible polynomial over its base residue field. -/
theorem exists_unramifiedCohenResidue_root
    [CharZero O] (D : CohenData p E O)
    (q : (IsLocalRing.ResidueField O)[X]) (hq : q.Monic)
    (hsep : q.Separable) (hirr : Irreducible q) :
    letI := unramifiedCohenResidueAlgebra p E O D
    ∃ b : unramifiedCohenRing O ⧸
        Ideal.span {(p : unramifiedCohenRing O)}, q.aeval b = 0 := by
  letI := unramifiedCohenResidueAlgebra p E O D
  obtain ⟨L, b, hb⟩ := exists_finiteCohenResidue_root O q hq hsep hirr
  refine ⟨finiteCohenResidueToUnionAlg p E O D L b, ?_⟩
  rw [aeval_algHom_apply, hb, map_zero]

omit [IsIntegrallyClosed O] [Fact (Nat.Prime p)] [CharP E p] in
/-- The residue of the actual maximal unramified Cohen ring is a separable
closure of the base residue field. The equivalence is noncanonical. -/
noncomputable def unramifiedCohenResidueSepEquiv [CharZero O]
    (D : CohenData p E O) :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    SeparableClosure (IsLocalRing.ResidueField O) ≃ₐ[IsLocalRing.ResidueField O]
      (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  let k := IsLocalRing.ResidueField O
  let U := unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}
  letI : Field U := (unramifiedCohenResidue_isField p E O D).toField
  letI : Algebra k U := unramifiedCohenResidueAlgebra p E O D
  letI : Algebra.IsSeparable k U := unramifiedCohenResidue_isSeparable p E O D
  let j : U →ₐ[k] SeparableClosure k := IsSepClosed.lift
  have hrange :
      Set.range (fun x : SeparableClosure k => minpoly k x) =
        Set.range (fun y : U => minpoly k y) := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      let q := minpoly k x
      have hint := Algebra.IsSeparable.isIntegral k x
      obtain ⟨b, hb⟩ := exists_unramifiedCohenResidue_root O p E D q
        (minpoly.monic hint) (Algebra.IsSeparable.isSeparable k x)
        (minpoly.irreducible hint)
      exact ⟨b, (minpoly.eq_of_irreducible_of_monic
        (minpoly.irreducible hint) hb (minpoly.monic hint)).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨j y, minpoly.algHom_eq j j.injective y⟩
  exact Classical.choice (Field.nonempty_algEquiv_of_range_minpoly_eq hrange)

omit [IsIntegrallyClosed O] in
/-- The actual maximal unramified residue field is separably closed. -/
theorem unramifiedCohenResidue_isSepClosed [CharZero O]
    (D : CohenData p E O) :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    IsSepClosed (unramifiedCohenRing O ⧸
      Ideal.span {(p : unramifiedCohenRing O)}) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  let e := unramifiedCohenResidueSepEquiv O p E D
  refine ⟨fun q hq => ?_⟩
  have hs : (q.map e.symm.toRingHom).Splits :=
    IsSepClosed.splits_of_separable _ hq.map
  have hs' := hs.map e.toRingHom
  have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by
    ext x
    exact e.apply_symm_apply x
  simpa only [Polynomial.map_map, he, Polynomial.map_id] using hs'

end LeanNTBench.PAdicHodge
