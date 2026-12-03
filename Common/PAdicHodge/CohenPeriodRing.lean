import Mathlib
import Common.LocalField.PrimeAdicCompletion

/-! Concrete Cohen-ring and period-ring carriers for Brinon–Conrad §3.2.
The period ring is the p-adic completion of the integral closure in the
maximal unramified fraction-field extension. No descent or equivalence
conclusion is included here. -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

/-- The noncanonical Cohen ring and Frobenius lift allowed in the source.
Completeness and the residue field are pinned to the actual ring. -/
structure CohenData where
  residueEquiv : IsLocalRing.ResidueField O ≃+* E
  maximalIdeal_eq : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)}
  complete : IsAdicComplete (Ideal.span {(p : O)}) O
  frobeniusLift : O →+* O
  frobeniusLift_residue : ∀ a : O,
    residueEquiv (IsLocalRing.residue O (frobeniusLift a)) =
      residueEquiv (IsLocalRing.residue O a) ^ p

abbrev CohenFractionField := FractionRing O
abbrev CohenAlgebraicClosure := AlgebraicClosure (CohenFractionField O)

/-- The base-ring algebra on an actual intermediate fraction field. -/
noncomputable instance intermediateCohenAlgebra
    (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O)) :
    Algebra O L :=
  ((algebraMap (CohenFractionField O) L).comp
    (algebraMap O (CohenFractionField O))).toAlgebra

instance intermediateCohenTower
    (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O)) :
    IsScalarTower O (CohenFractionField O) L :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- A finite unramified fraction-field extension, defined by its actual
integral closure being finite étale over the Cohen ring. -/
def IsFiniteUnramified
    (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O)) : Prop :=
  FiniteDimensional (CohenFractionField O) L ∧
    Module.Finite O (integralClosure O L) ∧ Algebra.Etale O (integralClosure O L)

/-- The maximal unramified extension inside a fixed algebraic closure. -/
def maximalUnramifiedField :
    IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O) :=
  sSup {L | IsFiniteUnramified O L}

/-- The uncompleted maximal unramified Cohen ring, as an actual integral closure. -/
abbrev unramifiedCohenRing := integralClosure O (maximalUnramifiedField O)

/-- Actual automorphisms of the maximal unramified fraction field. -/
abbrev UnramifiedGaloisGroup :=
  (maximalUnramifiedField O) ≃ₐ[CohenFractionField O] (maximalUnramifiedField O)

/-- The Galois action on the integral closure is restriction of the actual
field automorphism, with integral elements preserved by the base-linear map. -/
def unramifiedGaloisMap (σ : UnramifiedGaloisGroup O) :
    unramifiedCohenRing O →ₐ[O] unramifiedCohenRing O :=
  ((σ.restrictScalars O).toAlgHom.comp
    (integralClosure O (maximalUnramifiedField O)).val).codRestrict
      (integralClosure O (maximalUnramifiedField O))
      (fun x => x.property.map (σ.restrictScalars O).toAlgHom)

/-- Fontaine's integral period ring in §3.2, with its actual p-adic completion
carrier. Actions and Frobenius must be constructed on this carrier, rather
than provided on an unrelated abstract ring. -/
abbrev cohenPeriodRing :=
  AdicCompletion (Ideal.span {(p : unramifiedCohenRing O)}) (unramifiedCohenRing O)

/-- Restriction respects composition, which is needed to define the action
on the completed ring. -/
theorem unramifiedGaloisMap_mul (σ τ : UnramifiedGaloisGroup O) :
    unramifiedGaloisMap O (σ * τ) =
      (unramifiedGaloisMap O σ).comp (unramifiedGaloisMap O τ) := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  rfl

theorem unramifiedGaloisMap_one :
    unramifiedGaloisMap O 1 = AlgHom.id O (unramifiedCohenRing O) := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  rfl

/-- The p-adic scalar structure comes from the compatible maps modulo p^n. -/
instance periodPadicAlgebra : Algebra ℤ_[p] (cohenPeriodRing p O) :=
  (LeanNTBench.LocalField.padicCompletionScalarMap
    (R := unramifiedCohenRing O) p).toAlgebra

/-- The completed Galois map is induced on every p-power quotient by the
actual field automorphism restricted to integral elements. -/
def periodGaloisMap (σ : UnramifiedGaloisGroup O) :
    cohenPeriodRing p O →+* cohenPeriodRing p O :=
  LeanNTBench.LocalField.primeAdicMap p (unramifiedGaloisMap O σ).toRingHom

theorem periodGaloisMap_one :
    periodGaloisMap p O 1 = RingHom.id (cohenPeriodRing p O) := by
  unfold periodGaloisMap
  rw [unramifiedGaloisMap_one]
  exact LeanNTBench.LocalField.primeAdicMap_id p

theorem periodGaloisMap_mul (σ τ : UnramifiedGaloisGroup O) :
    periodGaloisMap p O (σ * τ) =
      (periodGaloisMap p O σ).comp (periodGaloisMap p O τ) := by
  unfold periodGaloisMap
  rw [unramifiedGaloisMap_mul]
  exact LeanNTBench.LocalField.primeAdicMap_comp p _ _

instance periodGaloisAction :
    MulSemiringAction (UnramifiedGaloisGroup O) (cohenPeriodRing p O) where
  smul σ x := periodGaloisMap p O σ x
  one_smul x := by change periodGaloisMap p O 1 x = x; rw [periodGaloisMap_one]; rfl
  mul_smul σ τ x := by
    change periodGaloisMap p O (σ * τ) x = _
    rw [periodGaloisMap_mul]
    rfl
  smul_zero σ := (periodGaloisMap p O σ).map_zero
  smul_add σ x y := (periodGaloisMap p O σ).map_add x y
  smul_one σ := (periodGaloisMap p O σ).map_one
  smul_mul σ x y := (periodGaloisMap p O σ).map_mul x y

/-- Direct scalar-action instance avoids unfolding the large completion
carrier while looking for the already constructed Galois action. -/
instance (priority := 2000) periodGaloisSMul :
    SMul (UnramifiedGaloisGroup O) (cohenPeriodRing p O) :=
  ⟨fun σ x => periodGaloisMap p O σ x⟩

/-- Galois automorphisms fix the actual Cohen-ring coefficients. -/
theorem periodGaloisMap_cohenScalar (σ : UnramifiedGaloisGroup O) (a : O) :
    periodGaloisMap p O σ (algebraMap O (cohenPeriodRing p O) a) =
      algebraMap O (cohenPeriodRing p O) a := by
  unfold periodGaloisMap
  rw [AdicCompletion.algebraMap_apply, LeanNTBench.LocalField.primeAdicMap_of]
  congr 1
  exact (unramifiedGaloisMap O σ).commutes a

theorem periodGaloisMap_padicScalar (σ : UnramifiedGaloisGroup O) (a : ℤ_[p]) :
    periodGaloisMap p O σ (algebraMap ℤ_[p] (cohenPeriodRing p O) a) =
      algebraMap ℤ_[p] (cohenPeriodRing p O) a :=
  LeanNTBench.LocalField.primeAdicMap_padicScalar p _ a

instance periodGaloisCohenComm :
    SMulCommClass (UnramifiedGaloisGroup O) O (cohenPeriodRing p O) where
  smul_comm σ a x := by
    change periodGaloisMap p O σ (a • x) = a • periodGaloisMap p O σ x
    simp only [Algebra.smul_def, map_mul, periodGaloisMap_cohenScalar]

instance periodGaloisPadicComm :
    SMulCommClass (UnramifiedGaloisGroup O) ℤ_[p] (cohenPeriodRing p O) where
  smul_comm σ a x := by
    change periodGaloisMap p O σ (a • x) = a • periodGaloisMap p O σ x
    simp only [Algebra.smul_def, map_mul, periodGaloisMap_padicScalar]

end
end LeanNTBench.PAdicHodge
