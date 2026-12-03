/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the Iwasawalib LICENSE file.
Adapted from Iwasawalib.NumberTheory.CFT.InfiniteAdeleBaseChange for Lean 4.29.1.
-/
import Mathlib
import Common.NumberField.Idele

/-!
Base change for the infinite factors of number-field adeles. A place of `L`
restricts to a place of `K`; its completion map is induced by `K → L` and
the equality of restricted absolute values.
-/

namespace LeanNTBench.NumberField

open _root_.NumberField

noncomputable section

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding between the underlying rings, with the source and
target equipped with the indicated infinite-place absolute values. -/
def withAbsMap (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L) :
    WithAbs v.1 →+* WithAbs w.1 :=
  (WithAbs.equiv w.1).symm.toRingHom.comp
    (f.comp (WithAbs.equiv v.1).toRingHom)

private theorem withAbsMap_norm (f : K →+* L)
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hf : ∀ x : K, w (f x) = v x) (x : WithAbs v.1) :
    ‖withAbsMap f v w x‖ = ‖x‖ := hf ((WithAbs.equiv v.1) x)

private theorem withAbsMap_isometry (f : K →+* L)
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hf : ∀ x : K, w (f x) = v x) :
    Isometry (withAbsMap f v w) :=
  AddMonoidHomClass.isometry_of_norm _ (withAbsMap_norm f v w hf)

/-- The induced ring homomorphism between completions at compatible infinite
places. -/
def infiniteCompletionMap (f : K →+* L)
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hf : ∀ x : K, w (f x) = v x) : v.Completion →+* w.Completion :=
  UniformSpace.Completion.mapRingHom (withAbsMap f v w)
    (withAbsMap_isometry f v w hf).continuous

@[simp] theorem infiniteCompletionMap_algebraMap (f : K →+* L)
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hf : ∀ x : K, w (f x) = v x) (x : K) :
    infiniteCompletionMap f v w hf (algebraMap K v.Completion x) =
      algebraMap L w.Completion (f x) := by
  change UniformSpace.Completion.map (withAbsMap f v w)
      ((WithAbs.equiv v.1).symm x : v.Completion) =
      ((WithAbs.equiv w.1).symm (f x) : w.Completion)
  simpa [withAbsMap] using
    (UniformSpace.Completion.map_coe (withAbsMap_isometry f v w hf).uniformContinuous
      ((WithAbs.equiv v.1).symm x))

variable [Algebra K L]

/-- The actual base-change map on the infinite adele rings. -/
def infiniteAdeleBaseChange :
    InfiniteAdeleRing K →+* InfiniteAdeleRing L where
  toFun x w := infiniteCompletionMap (algebraMap K L)
    (w.comap (algebraMap K L)) w (fun _ => rfl)
      (x (w.comap (algebraMap K L)))
  map_one' := by
    funext w
    exact map_one (infiniteCompletionMap (algebraMap K L)
      (w.comap (algebraMap K L)) w (fun _ => rfl))
  map_mul' x y := by
    funext w
    exact map_mul (infiniteCompletionMap (algebraMap K L)
      (w.comap (algebraMap K L)) w (fun _ => rfl)) _ _
  map_zero' := by
    funext w
    exact map_zero (infiniteCompletionMap (algebraMap K L)
      (w.comap (algebraMap K L)) w (fun _ => rfl))
  map_add' x y := by
    funext w
    exact (infiniteCompletionMap (algebraMap K L)
      (w.comap (algebraMap K L)) w (fun _ => rfl)).map_add _ _

@[simp] theorem infiniteAdeleBaseChange_algebraMap (x : K) :
    infiniteAdeleBaseChange (algebraMap K (InfiniteAdeleRing K) x) =
      algebraMap L (InfiniteAdeleRing L) (algebraMap K L x) := by
  funext w
  change infiniteCompletionMap (algebraMap K L)
    (w.comap (algebraMap K L)) w (fun _ => rfl)
      (algebraMap K (w.comap (algebraMap K L)).Completion x) =
    algebraMap L w.Completion (algebraMap K L x)
  exact infiniteCompletionMap_algebraMap (algebraMap K L)
    (w.comap (algebraMap K L)) w (fun _ => rfl) x

end

end LeanNTBench.NumberField
