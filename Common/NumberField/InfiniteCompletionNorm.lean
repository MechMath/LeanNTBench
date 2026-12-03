import Common.NumberField.InfiniteBaseChange
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.Finiteness.Basic

namespace LeanNTBench.NumberField

open _root_.NumberField

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
variable (v : InfinitePlace K) (w : InfinitePlace L)
  (hw : w.comap (algebraMap K L) = v)

private instance infiniteLocalAlgebra : Algebra v.Completion w.Completion :=
  (infiniteCompletionMap (algebraMap K L) v w (fun x => by
    simp [← hw])).toAlgebra

@[reducible] private def infiniteLocalContinuousSMul :
    letI : Algebra v.Completion w.Completion := infiniteLocalAlgebra K L v w hw
    ContinuousSMul v.Completion w.Completion := by
  letI : Algebra v.Completion w.Completion := infiniteLocalAlgebra K L v w hw
  apply continuousSMul_of_algebraMap
  change Continuous (infiniteCompletionMap (algebraMap K L) v w (fun x => by simp [← hw]))
  exact UniformSpace.Completion.continuous_map

@[reducible] private def infiniteLocalFinite :
    letI : Algebra v.Completion w.Completion := infiniteLocalAlgebra K L v w hw
    Module.Finite v.Completion w.Completion := by
  letI : Algebra v.Completion w.Completion := infiniteLocalAlgebra K L v w hw
  letI : ContinuousSMul v.Completion w.Completion :=
    infiniteLocalContinuousSMul K L v w hw
  have hnorm2 : ‖(2 : v.Completion)‖ = 2 := by
    have hnormK : ‖algebraMap K v.Completion (2 : K)‖ = 2 := by
      change ‖((WithAbs.equiv v.1).symm (2 : K) : v.Completion)‖ = 2
      rw [InfinitePlace.Completion.norm_coe]
      exact InfinitePlace.map_natCast v 2
    rw [map_ofNat] at hnormK
    exact hnormK
  letI : NontriviallyNormedField v.Completion :=
    NontriviallyNormedField.ofNormNeOne ⟨2, by intro h; have := congrArg (norm : v.Completion → ℝ) h; norm_num [hnorm2] at this, by rw [hnorm2]; norm_num⟩
  exact FiniteDimensional.of_locallyCompactSpace v.Completion

/-- The actual field norm at an infinite place above `v`. -/
def infiniteCompletionNorm : (w.Completion)ˣ →* (v.Completion)ˣ := by
  letI : Algebra v.Completion w.Completion := infiniteLocalAlgebra K L v w hw
  letI : Module.Finite v.Completion w.Completion := infiniteLocalFinite K L v w hw
  exact Units.map (Algebra.norm v.Completion)

/-- The infinite component of the idele norm at one base place. -/
def infiniteIdeleNormAt (v : InfinitePlace K) :
    (InfiniteAdeleRing L)ˣ →* (v.Completion)ˣ := by
  letI : Fintype {w : InfinitePlace L // w.comap (algebraMap K L) = v} :=
    Fintype.ofFinite _
  let F (w : {w : InfinitePlace L // w.comap (algebraMap K L) = v}) :
      (InfiniteAdeleRing L)ˣ →* (v.Completion)ˣ :=
    (infiniteCompletionNorm K L v w.1 w.2).comp
      (Units.map ((Pi.evalRingHom (fun w : InfinitePlace L => w.Completion) w.1).toMonoidHom))
  exact {
    toFun := fun u => ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v}, F w u
    map_one' := by simp
    map_mul' := by intro x y; simp [map_mul, Finset.prod_mul_distrib]
  }

/-- The norm on the infinite adelic units, built from the field norms at every archimedean
place. -/
def infiniteAdeleNorm : (InfiniteAdeleRing L)ˣ →* (InfiniteAdeleRing K)ˣ :=
  (MulEquiv.piUnits (M := fun v : InfinitePlace K => v.Completion)).symm.toMonoidHom.comp {
    toFun := fun u v => infiniteIdeleNormAt K L v u
    map_one' := by funext v; exact map_one (infiniteIdeleNormAt K L v)
    map_mul' := by intro x y; funext v; exact map_mul (infiniteIdeleNormAt K L v) x y
  }

end

end LeanNTBench.NumberField
