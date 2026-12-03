import Mathlib

/-! Complete discretely valued fields without a finite-residue assumption. -/

namespace LeanNTBench.LocalField

open ValuativeRel

/-- A field complete for its discrete valuation topology. Unlike Mathlib's
`IsNonarchimedeanLocalField`, this permits infinite residue fields. -/
class CompleteDiscreteValuedField (K : Type*) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] : Prop extends
    IsValuativeTopology K, CompleteSpace K, IsDiscreteValuationRing 𝒪[K]

instance (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] :
    CompleteDiscreteValuedField K where
  toIsValuativeTopology := inferInstance
  toCompleteSpace := inferInstance
  toIsDiscreteValuationRing := inferInstance

end LeanNTBench.LocalField
