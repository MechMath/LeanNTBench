import Common.PAdicHodge.ValuedFontaineObjects
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual rational Fontaine map and its kernel-adic completion.
The discrete valuation ring structure, principal kernel and residue identification
are deliberately not part of these definitions. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
open scoped NNReal
noncomputable section
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- W(R)[1/p], with the actual Witt ring R attached to O_C. -/
abbrev AInfInvertP := Localization.Away (p : AInf C p)

/-- Fontaine theta after inverting p, landing in the actual field C. -/
def thetaQ : AInfInvertP C p →+* C :=
  Localization.awayLift
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype.comp (theta C p))
    (p : AInf C p) (by
      apply isUnit_iff_ne_zero.mpr
      simp only [map_natCast]
      intro hp
      have hv : Valued.v (p : C) ≠ 0 := Fact.out
      exact hv (hp ▸ map_zero _))

/-- The actual kernel-adic completion used to define B_dR^+. -/
abbrev deRhamPlus := AdicCompletion (RingHom.ker (thetaQ C p)) (AInfInvertP C p)

/-- The natural map from W(R)[1/p] into its kernel-adic completion. -/
def toDeRhamPlus : AInfInvertP C p →+* deRhamPlus C p :=
  algebraMap _ _

/-- The actual inverse-limit projection, not supplied as an arbitrary map. -/
def deRhamProjection (j : ℕ) :
    deRhamPlus C p →+* AInfInvertP C p ⧸ (RingHom.ker (thetaQ C p)) ^ j :=
  (AdicCompletion.evalₐ (RingHom.ker (thetaQ C p)) j).toRingHom
/-- The canonical map from the completed period ring to C, via its first
inverse-limit projection and the actual theta map on the kernel quotient. -/
def deRhamReduction : deRhamPlus C p →+* C :=
  (Ideal.Quotient.lift (RingHom.ker (thetaQ C p)) (thetaQ C p) (fun _ ha => ha)).comp
    (AdicCompletion.evalOneₐ (RingHom.ker (thetaQ C p))).toRingHom
end
end LeanNTBench.PAdicHodge.ValuedFontaine
