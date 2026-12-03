import Common.PAdicHodge.CohenInfiniteGalois
import Common.PAdicHodge.KrullAutContinuity

/-! Continuity of residue reduction on the actual infinite unramified
Galois group, with both groups carrying their Krull topologies. -/

namespace LeanNTBench.PAdicHodge

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

private abbrev R := unramifiedCohenRing O
private abbrev I := Ideal.span {(p : R O)}
private abbrev k := R O ⧸ I p O

/-- Reduction of an unramified Galois automorphism is continuous for the
Krull topologies: fixing an integer lift fixes its residue class. -/
theorem unramifiedGaloisResidueHom_continuous :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Continuous (unramifiedGaloisResidueHom p E O D) := by
  letI : Field (k p O) :=
    (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  haveI : Algebra.IsIntegral (CohenFractionField O)
      (maximalUnramifiedField O) := inferInstance
  apply continuous_galoisHom_of_open_fixed_sets
    (unramifiedGaloisResidueHom p E O D)
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let H : Subgroup (UnramifiedGaloisGroup O) :=
    MulAction.stabilizer (UnramifiedGaloisGroup O)
      (a : maximalUnramifiedField O)
  let J : Subgroup (UnramifiedGaloisGroup O) :=
    (MulAction.stabilizer
      (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
      (Ideal.Quotient.mk (I p O) a)).comap
        (unramifiedGaloisResidueHom p E O D)
  change IsOpen (J : Set (UnramifiedGaloisGroup O))
  apply Subgroup.isOpen_mono (H₁ := H) (H₂ := J) ?_ ?_
  · intro σ hσ
    change unramifiedGaloisResidueMap p O σ
        (Ideal.Quotient.mk (I p O) a) =
      Ideal.Quotient.mk (I p O) a
    rw [unramifiedGaloisResidueMap_mk]
    have ha : unramifiedGaloisMap O σ a = a := by
      apply Subtype.ext
      exact hσ
    exact congrArg (Ideal.Quotient.mk (I p O)) ha
  · exact stabilizer_isOpen_of_isIntegral
      (a : maximalUnramifiedField O)

/-- The unique lift fixes a finite integer stage whenever the residue
automorphism fixes that stage's actual residue field. -/
theorem unramifiedCohenResidueAutLift_finite_fixed
    (L : FiniteUnramifiedField O)
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (hfix : ∀ u : finiteCohenResidueAlgebra O L.val,
      α (finiteCohenResidueToUnion p E O D L u) =
        finiteCohenResidueToUnion p E O D L u)
    (a : integralClosure O L.val) :
    unramifiedCohenResidueAutLift p E O D α
      (finiteToUnramifiedCohen O L a) =
      finiteToUnramifiedCohen O L a := by
  letI := unramifiedCohenResidueAlgebra p E O D
  haveI : IsHausdorff (I p O) (R O) :=
    unramifiedCohen_isHausdorff p E O D
  haveI : Algebra.Etale O (integralClosure O L.val) := L.2.2.2
  let j := finiteToUnramifiedCohen O L
  have hres : (Ideal.Quotient.mkₐ O (I p O)).comp
      ((unramifiedCohenResidueAutLift p E O D α).comp j) =
      (Ideal.Quotient.mkₐ O (I p O)).comp j := by
    apply AlgHom.ext
    intro b
    change Ideal.Quotient.mk (I p O)
        (unramifiedCohenResidueAutLift p E O D α (j b)) =
      Ideal.Quotient.mk (I p O) (j b)
    rw [unramifiedCohenResidueAutLift_residue]
    exact hfix (Ideal.Quotient.mk _ b)
  exact AlgHom.congr_fun
    (etaleReduction_injective_of_hausdorff (I p O)
      ((unramifiedCohenResidueAutLift p E O D α).comp j) j hres) a

theorem unramifiedGaloisResidueEquiv_symm_apply
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :
    (unramifiedGaloisResidueEquiv p E O D).symm α =
      unramifiedCohenResidueAutFieldEquiv p E O D α := by
  apply (unramifiedGaloisResidueEquiv p E O D).injective
  rw [MulEquiv.apply_symm_apply]
  exact (unramifiedGaloisResidueHom_lift p E O D α).symm

/-- Fixing a basis of a finite residue stage forces its lifted automorphism
to fix every integer of the corresponding finite field stage. -/
theorem unramifiedCohenResidueAutFieldEquiv_fixed_of_basis
    (L : FiniteUnramifiedField O) :
    letI : Module.Finite (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
        finiteCohenResidue_finite O L.val L.2
    ∀
    (α : letI := unramifiedCohenResidueAlgebra p E O D
      k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
    (_h : ∀ i : Fin (Module.finrank (IsLocalRing.ResidueField O)
        (finiteCohenResidueAlgebra O L.val)),
      α (finiteCohenResidueToUnionAlg p E O D L
        ((Module.finBasis (IsLocalRing.ResidueField O)
          (finiteCohenResidueAlgebra O L.val)) i)) =
        finiteCohenResidueToUnionAlg p E O D L
          ((Module.finBasis (IsLocalRing.ResidueField O)
            (finiteCohenResidueAlgebra O L.val)) i))
    (a : integralClosure O L.val),
    unramifiedCohenResidueAutFieldEquiv p E O D α
      (finiteToUnramifiedCohen O L a : maximalUnramifiedField O) =
      (finiteToUnramifiedCohen O L a : maximalUnramifiedField O) := by
  letI : Module.Finite (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidue_finite O L.val L.2
  intro α h a
  letI : Field (k p O) :=
    (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI : Field (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidueFieldStructure p E O L.val D L.2
  let B := Module.finBasis (IsLocalRing.ResidueField O)
    (finiteCohenResidueAlgebra O L.val)
  let j := finiteCohenResidueToUnionAlg p E O D L
  have hlinear : (α.toAlgHom.comp j).toLinearMap = j.toLinearMap := by
    apply B.ext
    intro i
    exact h i
  have hfix (u : finiteCohenResidueAlgebra O L.val) :
      α (finiteCohenResidueToUnion p E O D L u) =
        finiteCohenResidueToUnion p E O D L u :=
    LinearMap.congr_fun hlinear u
  have ha := unramifiedCohenResidueAutLift_finite_fixed
    p E O D L α hfix a
  have hfield := unramifiedCohenResidueAutFieldEquiv_integer
    p E O D α (finiteToUnramifiedCohen O L a)
  exact congrArg Subtype.val (hfield.trans ha)

/-- Fixing an element of the maximal unramified field is an open condition
on automorphisms of its residue field. -/
theorem unramifiedGaloisResidueEquiv_symm_stabilizer_open_integer
    (a : R O) :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    IsOpen {α : k p O ≃ₐ[IsLocalRing.ResidueField O] k p O |
      (unramifiedGaloisResidueEquiv p E O D).symm α
        (a : maximalUnramifiedField O) = a} := by
  letI : Field (k p O) :=
    (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  letI : Algebra.IsSeparable (IsLocalRing.ResidueField O) (k p O) :=
    unramifiedCohenResidue_isSeparable p E O D
  haveI : Algebra.IsIntegral (IsLocalRing.ResidueField O) (k p O) :=
    inferInstance
  obtain ⟨L, b, rfl⟩ := exists_finiteToUnramifiedCohen O a
  letI : Field (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidueFieldStructure p E O L.val D L.2
  letI : Module.Finite (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidue_finite O L.val L.2
  let B := Module.finBasis (IsLocalRing.ResidueField O)
    (finiteCohenResidueAlgebra O L.val)
  let j := finiteCohenResidueToUnionAlg p E O D L
  let H : Subgroup (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
    ⨅ i, MulAction.stabilizer
      (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) (j (B i))
  let J : Subgroup (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
    (MulAction.stabilizer (UnramifiedGaloisGroup O)
      (finiteToUnramifiedCohen O L b : maximalUnramifiedField O)).comap
        (unramifiedGaloisResidueEquiv p E O D).symm.toMonoidHom
  change IsOpen J.carrier
  apply Subgroup.isOpen_mono (H₁ := H) (H₂ := J) ?_ ?_
  · intro α hα
    change (unramifiedGaloisResidueEquiv p E O D).symm α
      (finiteToUnramifiedCohen O L b : maximalUnramifiedField O) =
        (finiteToUnramifiedCohen O L b : maximalUnramifiedField O)
    rw [unramifiedGaloisResidueEquiv_symm_apply]
    apply unramifiedCohenResidueAutFieldEquiv_fixed_of_basis p E O D L α
    intro i
    exact (Subgroup.mem_iInf.mp hα i)
  · have hH : H.carrier = ⋂ i, (MulAction.stabilizer
        (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O)
          (j (B i))).carrier := by
      ext α
      simp [H, Subgroup.mem_iInf]
    change IsOpen H.carrier
    rw [hH]
    exact isOpen_iInter_of_finite
      (fun i => stabilizer_isOpen_of_isIntegral (j (B i)))

theorem unramifiedGaloisResidueEquiv_continuous :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Continuous (unramifiedGaloisResidueEquiv p E O D) := by
  exact unramifiedGaloisResidueHom_continuous p E O D

/-- The inverse residue lift is continuous: a field element is a fraction
of two integral elements, each controlled by a finite residue stage. -/
theorem unramifiedGaloisResidueEquiv_symm_continuous :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Continuous (unramifiedGaloisResidueEquiv p E O D).symm := by
  letI : Field (k p O) :=
    (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  haveI : IsFractionRing (R O) (maximalUnramifiedField O) :=
    unramifiedCohen_isFractionRing O
  apply continuous_galoisHom_of_open_fixed_sets
    (unramifiedGaloisResidueEquiv p E O D).symm.toMonoidHom
  intro x
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (R O) x
  let Hb : Subgroup (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
    (MulAction.stabilizer (UnramifiedGaloisGroup O)
      (b : maximalUnramifiedField O)).comap
        (unramifiedGaloisResidueEquiv p E O D).symm.toMonoidHom
  let Hc : Subgroup (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
    (MulAction.stabilizer (UnramifiedGaloisGroup O)
      (c : maximalUnramifiedField O)).comap
        (unramifiedGaloisResidueEquiv p E O D).symm.toMonoidHom
  let J : Subgroup (k p O ≃ₐ[IsLocalRing.ResidueField O] k p O) :=
    (MulAction.stabilizer (UnramifiedGaloisGroup O)
      ((b : maximalUnramifiedField O) / c)).comap
        (unramifiedGaloisResidueEquiv p E O D).symm.toMonoidHom
  change IsOpen J.carrier
  apply Subgroup.isOpen_mono (H₁ := Hb ⊓ Hc) (H₂ := J) ?_ ?_
  · intro α hα
    have hb : (unramifiedGaloisResidueEquiv p E O D).symm α
        (b : maximalUnramifiedField O) = b := hα.1
    have hc' : (unramifiedGaloisResidueEquiv p E O D).symm α
        (c : maximalUnramifiedField O) = c := hα.2
    change (unramifiedGaloisResidueEquiv p E O D).symm α
      ((b : maximalUnramifiedField O) / c) =
        (b : maximalUnramifiedField O) / c
    rw [map_div₀, hb, hc']
  · change IsOpen (Hb ⊓ Hc).carrier
    have hcarrier : (Hb ⊓ Hc).carrier = Hb.carrier ∩ Hc.carrier := by
      ext α
      simp
    rw [hcarrier]
    exact (unramifiedGaloisResidueEquiv_symm_stabilizer_open_integer
      p E O D b).inter
        (unramifiedGaloisResidueEquiv_symm_stabilizer_open_integer
          p E O D c)

end
end LeanNTBench.PAdicHodge
