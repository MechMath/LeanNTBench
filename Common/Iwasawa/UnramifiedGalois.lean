import Common.Iwasawa.ContinuousH1
import Common.EllipticCurve.PPowerTorsion
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.Valuation.RamificationGroup

set_option autoImplicit false

/-! The unramified Galois quotient attached to a valuation on an algebraic closure. -/

namespace LeanNTBench.Iwasawa

open LeanNTBench.EllipticCurve

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The decomposition group modulo the inertia kernel on the residue field. -/
abbrev UnramifiedGaloisGroup (𝒪 : ValuationSubring Ω) :=
  (𝒪.decompositionSubgroup K) ⧸ (𝒪.inertiaSubgroup K)

noncomputable instance (𝒪 : ValuationSubring Ω) :
    (𝒪.inertiaSubgroup K).Normal := by
  unfold ValuationSubring.inertiaSubgroup
  exact (MulSemiringAction.toRingAut (𝒪.decompositionSubgroup K)
    (IsLocalRing.ResidueField 𝒪)).normal_ker

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ)

/-- The representation of the valuation decomposition group on geometric p-power torsion. -/
noncomputable def decompositionTorsionRepresentation (𝒪 : ValuationSubring Ω) :
    (𝒪.decompositionSubgroup K) →* AddAut (pPowerTorsion (Kbar := Ω) E p) :=
  (galoisPPowerTorsionRepresentation (Kbar := Ω) E p).comp
    (𝒪.decompositionSubgroup K).subtype

/-- Inertia fixes every geometric p-power torsion point. This is the
unramified-action consequence of prime-to-residue-characteristic good reduction. -/
def IsUnramifiedTorsionAction (𝒪 : ValuationSubring Ω) : Prop :=
  𝒪.inertiaSubgroup K ≤ (decompositionTorsionRepresentation K Ω E p 𝒪).ker

/-- The descended action on p-power torsion over the maximal unramified extension. -/
noncomputable def unramifiedTorsionRepresentation (𝒪 : ValuationSubring Ω)
    (h : IsUnramifiedTorsionAction K Ω E p 𝒪) :
    UnramifiedGaloisGroup K Ω 𝒪 →* AddAut (pPowerTorsion (Kbar := Ω) E p) :=
  QuotientGroup.lift (𝒪.inertiaSubgroup K)
    (decompositionTorsionRepresentation K Ω E p 𝒪) h

/-- The actual continuous cohomology group in the first conclusion of
Greenberg's Exercise 2.5. -/
abbrev UnramifiedEllipticH1 (𝒪 : ValuationSubring Ω)
    (h : IsUnramifiedTorsionAction K Ω E p 𝒪) :=
  ContinuousH1 (fun g : UnramifiedGaloisGroup K Ω 𝒪 =>
    (unramifiedTorsionRepresentation K Ω E p 𝒪 h g).toAddMonoidHom)

/-- The p-primary subgroup of points rational over an intermediate field. -/
abbrev RationalPPowerTorsion (L : IntermediateField K Ω) :=
  pPowerTorsion (Kbar := L) E p

/-- The Galois action on the actual p-primary subgroup `E(L)[p^∞]`. -/
noncomputable def rationalTorsionRepresentation (L : IntermediateField K Ω) :
    (L ≃ₐ[K] L) →* AddAut (RationalPPowerTorsion K Ω E p L) :=
  galoisPPowerTorsionRepresentation (Kbar := L) E p

/-- The actual continuous cohomology group in the second conclusion. -/
abbrev RationalEllipticH1 (L : IntermediateField K Ω) :=
  ContinuousH1 (fun g : L ≃ₐ[K] L =>
    (rationalTorsionRepresentation K Ω E p L g).toAddMonoidHom)

end LeanNTBench.Iwasawa
