import Mathlib

set_option autoImplicit false

namespace LeanNTBench.LocalClassField

noncomputable section

/-- Additive notation commutes with quotienting a commutative group. -/
def additiveQuotientEquiv (G : Type*) [CommGroup G] (H : Subgroup G) :
    (Additive G ⧸ H.toAddSubgroup.toIntSubmodule) ≃+ Additive (G ⧸ H) := by
  let f : Additive G →+ Additive (G ⧸ H) :=
    MonoidHom.toAdditive (QuotientGroup.mk' H)
  have hker : H.toAddSubgroup = f.ker := by
    ext x
    change Additive.toMul x ∈ H ↔
      Additive.ofMul ((QuotientGroup.mk' H) (Additive.toMul x)) = 0
    constructor
    · intro hx
      exact congrArg Additive.ofMul
        ((QuotientGroup.eq_one_iff (Additive.toMul x)).2 hx)
    · intro hx
      exact (QuotientGroup.eq_one_iff (Additive.toMul x)).1
        (Additive.ofMul.injective hx)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective H
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

end
end LeanNTBench.LocalClassField
