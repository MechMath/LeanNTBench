import Common.NumberField.IdeleNormComponents
import Common.NumberField.InfiniteCompletionNorm

namespace LeanNTBench.NumberField

open _root_.NumberField IsDedekindDomain

noncomputable section

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The full idèle norm, with the actual local field norm at every infinite and finite place. -/
def ideleNorm : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K :=
  (MulEquiv.prodUnits.symm :
    (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ≃*
      IdeleGroup (𝓞 K) K).toMonoidHom.comp {
    toFun := fun a =>
      (infiniteAdeleNorm K L
        (Units.map (MonoidHom.fst (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)) a),
        finiteIdeleNorm K L a)
    map_one' := by
      apply Prod.ext
      · exact map_one ((infiniteAdeleNorm K L).comp
          (Units.map (MonoidHom.fst (InfiniteAdeleRing L)
            (FiniteAdeleRing (𝓞 L) L))))
      · exact map_one (finiteIdeleNorm K L)
    map_mul' := by
      intro x y
      apply Prod.ext
      · exact map_mul ((infiniteAdeleNorm K L).comp
          (Units.map (MonoidHom.fst (InfiniteAdeleRing L)
            (FiniteAdeleRing (𝓞 L) L)))) x y
      · exact map_mul (finiteIdeleNorm K L) x y
  }

end

end LeanNTBench.NumberField
