import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Finite étale domain images over a Cohen DVR. This is the algebraic step
needed to form finite composita of actual unramified extensions. -/

namespace LeanNTBench.PAdicHodge

variable {R A B : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [CommRing A] [CommRing B] [IsDomain B] [Algebra R A] [Algebra R B]
  [Module.Finite R A] [Algebra.Etale R A] [Module.IsTorsionFree R B]

/-- A domain image of a finite étale algebra over a PID is again finite étale.
The image's torsion-freeness makes it flat; unramifiedness descends through
its actual surjective range map. -/
theorem finiteEtale_domainImage (f : A →ₐ[R] B) :
    Module.Finite R f.range ∧ Algebra.Etale R f.range := by
  haveI : Module.Finite R f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  haveI : Algebra.FormallyUnramified R f.range :=
    Algebra.FormallyUnramified.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  haveI : Module.IsTorsionFree R f.range := inferInstance
  haveI : Module.Free R f.range := inferInstance
  haveI : Algebra.FinitePresentation R f.range :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, Algebra.Etale.of_formallyUnramified_of_flat⟩

/-- These domain images are integrally closed, so they can be identified
with integral closures once their fraction field is the chosen compositum. -/
theorem finiteEtale_domainImage_integrallyClosed (f : A →ₐ[R] B) :
    IsIntegrallyClosed f.range := by
  have h := finiteEtale_domainImage f
  haveI := h.1
  haveI := h.2
  haveI : IsDedekindDomain f.range := isDedekindDomain.of_formallyUnramified R f.range
  infer_instance

end LeanNTBench.PAdicHodge
