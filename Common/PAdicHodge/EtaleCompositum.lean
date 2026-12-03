import Common.PAdicHodge.EtaleDomainImage
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite

/-! Finite étale subalgebras are closed under compositum inside a torsion-free
domain over a PID, as needed for the finite unramified Cohen system. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct

variable {R B : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [CommRing B] [IsDomain B] [Algebra R B] [Module.IsTorsionFree R B]

/-- The actual subalgebra supremum is finite étale. The multiplication map
from the tensor product has this supremum as its range. -/
theorem finiteEtale_sup (A C : Subalgebra R B)
    [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R C] [Algebra.Etale R C] :
    Module.Finite R ↥(A ⊔ C) ∧ Algebra.Etale R ↥(A ⊔ C) := by
  haveI : Algebra.Etale R (A ⊗[R] C) := Algebra.Etale.comp R A (A ⊗[R] C)
  let f : A ⊗[R] C →ₐ[R] B := Algebra.TensorProduct.productMap A.val C.val
  have h := finiteEtale_domainImage f
  have hrange : f.range = A ⊔ C := by
    simp only [f, Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
  rwa [hrange] at h

/-- The compositum is also integrally closed in its fraction field. -/
theorem finiteEtale_sup_integrallyClosed (A C : Subalgebra R B)
    [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R C] [Algebra.Etale R C] :
    IsIntegrallyClosed ↥(A ⊔ C) := by
  have h := finiteEtale_sup A C
  haveI := h.1
  haveI := h.2
  haveI : IsDedekindDomain ↥(A ⊔ C) := isDedekindDomain.of_formallyUnramified R ↥(A ⊔ C)
  infer_instance

end
end LeanNTBench.PAdicHodge
