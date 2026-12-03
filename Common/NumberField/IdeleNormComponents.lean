import Common.NumberField.FiniteAdeleBaseChange
import Common.NumberField.Idele
import Common.NumberField.LocalCompletionNorm

namespace LeanNTBench.NumberField

open _root_.NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped RestrictedProduct

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The local unit at a finite place of an idele. -/
def finiteIdeleAt (w : HeightOneSpectrum (𝓞 L)) :
    IdeleGroup (𝓞 L) L →* (w.adicCompletion L)ˣ :=
  Units.map (((RestrictedProduct.evalRingHom
    (fun w : HeightOneSpectrum (𝓞 L) ↦ w.adicCompletion L) w).comp
      (RingHom.snd (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L))).toMonoidHom)

/-- The component at `v` of the idèle norm, as a product of genuine local field norms. -/
def finiteIdeleNormAt (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup (𝓞 L) L →* (v.adicCompletion K)ˣ := by
  letI : Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} :=
    (finite_under_fibre (A := 𝓞 K) (B := 𝓞 L) v).fintype
  let F (w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}) :
      IdeleGroup (𝓞 L) L →* (v.adicCompletion K)ˣ := by
    letI : w.1.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
    exact (localCompletionNorm K L v w.1).comp (finiteIdeleAt L w.1)
  exact {
    toFun := fun u ↦ ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}, F w u
    map_one' := by simp
    map_mul' := by
      intro x y
      simp [map_mul, Finset.prod_mul_distrib]
  }

/-- All finite components of the idèle norm, before the restricted-product
integrality condition is established. -/
def finiteIdeleNormComponents :
    IdeleGroup (𝓞 L) L →* (∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) where
  toFun u v := finiteIdeleNormAt K L v u
  map_one' := by
    funext v
    exact map_one (finiteIdeleNormAt K L v)
  map_mul' x y := by
    funext v
    exact map_mul (finiteIdeleNormAt K L v) x y

private theorem eventually_finiteIdeleAt_integer_units (a : IdeleGroup (𝓞 L) L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      finiteIdeleAt L w a ∈
        (Submonoid.ofClass (w.adicCompletionIntegers L)).units := by
  have h₁ := ((a.val : AdeleRing (𝓞 L) L).2).2
  have h₂ := ((a.inv : AdeleRing (𝓞 L) L).2).2
  filter_upwards [h₁, h₂] with w hw hw'
  exact ⟨hw, hw'⟩

private theorem eventually_finiteIdeleNormAt_integer_units (a : IdeleGroup (𝓞 L) L) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      finiteIdeleNormAt K L v a ∈
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  have h := eventually_finiteIdeleAt_integer_units L a
  have hbad : {w : HeightOneSpectrum (𝓞 L) |
      finiteIdeleAt L w a ∉
        (Submonoid.ofClass (w.adicCompletionIntegers L)).units}.Finite :=
    Filter.eventually_cofinite.mp h
  have himage : (fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K)) ''
      {w : HeightOneSpectrum (𝓞 L) |
        finiteIdeleAt L w a ∉
          (Submonoid.ofClass (w.adicCompletionIntegers L)).units} |>.Finite :=
    hbad.image _
  apply Filter.eventually_cofinite.mpr
  apply himage.subset
  intro v hv
  have hw : ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v ∧
      finiteIdeleAt L w a ∉
        (Submonoid.ofClass (w.adicCompletionIntegers L)).units := by
    classical
    by_contra hnone
    have hall (w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}) :
        finiteIdeleAt L w.1 a ∈
          (Submonoid.ofClass (w.1.adicCompletionIntegers L)).units := by
      by_contra hn
      exact hnone ⟨w.1, w.2, hn⟩
    letI : Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} :=
      (finite_under_fibre (A := 𝓞 K) (B := 𝓞 L) v).fintype
    letI (w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}) :
        w.1.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
    apply hv
    change (∏ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
      localCompletionNorm K L v w.1 (finiteIdeleAt L w.1 a)) ∈ _
    apply Submonoid.prod_mem
    intro w hw
    exact localCompletionNorm_mem_integer_units K L v w.1 _ (hall w)
  obtain ⟨w, hwv, hnot⟩ := hw
  exact ⟨w, hnot, hwv⟩

/-- The finite adelic factor of the idele norm. -/
def finiteIdeleNorm : IdeleGroup (𝓞 L) L →* (FiniteAdeleRing (𝓞 K) K)ˣ where
  toFun a := RestrictedProduct.mkUnit
    (finiteIdeleNormComponents K L a)
    (eventually_finiteIdeleNormAt_integer_units K L a)
  map_one' := by
    apply Units.ext
    apply RestrictedProduct.ext
    intro v
    change ((finiteIdeleNormComponents K L 1 v : (v.adicCompletion K)ˣ) :
      v.adicCompletion K) = 1
    simp
  map_mul' a b := by
    apply Units.ext
    apply RestrictedProduct.ext
    intro v
    change ((finiteIdeleNormComponents K L (a * b) v : (v.adicCompletion K)ˣ) :
      v.adicCompletion K) =
      ((finiteIdeleNormComponents K L a v : (v.adicCompletion K)ˣ) :
        v.adicCompletion K) *
      ((finiteIdeleNormComponents K L b v : (v.adicCompletion K)ˣ) :
        v.adicCompletion K)
    rw [map_mul]
    rfl

end

end LeanNTBench.NumberField
