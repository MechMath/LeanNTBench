import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.IntermediateField

/-! Concrete maximal unramified subfield and its completion inside C_p.

For Brinon--Conrad Theorem 2.4.6 (NT-0118), printed p. 20. The inertia
subgroup is the actual kernel of the action on the residue field of the
valuation ring. Its fixed field in the algebraic closure is K^un; the
closure of that field inside C_p is its completion. No assertion about
Hodge--Tate representations, invariants in C_p, or Galois descent is assumed.
-/

namespace LeanNTBench.PAdicHodge

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The valuation integers in the actual algebraic closure of Q_p. -/
noncomputable abbrev padicClosureIntegers : ValuationSubring (PadicAlgCl p) :=
  (PadicAlgCl.valued p).v.valuationSubring

/-- Inertia as a subgroup of the absolute Galois group, using the actual
residue-field action of the decomposition group. -/
noncomputable def padicInertia : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
  ((padicClosureIntegers p).inertiaSubgroup K).map
    ((padicClosureIntegers p).decompositionSubgroup K).subtype

/-- The maximal unramified algebraic extension, as the inertia fixed field. -/
noncomputable def padicMaxUnramified : IntermediateField K (PadicAlgCl p) :=
  IntermediateField.fixedField (padicInertia p K)

/-- Its canonical image in C_p. -/
noncomputable def padicMaxUnramifiedImage : IntermediateField K ℂ_[p] :=
  (padicMaxUnramified p K).map (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])

/-- The completion of K^un, realized as its closure in C_p. -/
noncomputable def padicCompletedMaxUnramified : IntermediateField K ℂ_[p] where
  __ := (padicMaxUnramifiedImage p K).toSubfield.topologicalClosure
  algebraMap_mem' a :=
    (padicMaxUnramifiedImage p K).toSubfield.le_topologicalClosure
      ((padicMaxUnramifiedImage p K).algebraMap_mem a)

/-- The constructed field is complete for the topology induced from C_p. -/
instance : CompleteSpace (padicCompletedMaxUnramified p K) :=
  (padicMaxUnramifiedImage p K).toSubfield.isClosed_topologicalClosure.completeSpace_coe

/-- A supplied scalar field denotes the required completion precisely when
its canonical image is this concrete closed intermediate field. -/
def IsPadicCompletedMaxUnramified
    (F : Type*) [Field F] [Algebra K F] [Algebra F ℂ_[p]]
    [IsScalarTower K F ℂ_[p]] : Prop :=
  Set.range (algebraMap F ℂ_[p]) = (padicCompletedMaxUnramified p K : Set ℂ_[p])

end LeanNTBench.PAdicHodge
