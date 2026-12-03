/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from ValuedFieldTheory/LocalField/NonarchimedeanLocalField/NormQuotient.lean.
-/
import Common.LocalClassField.FieldNormQuotient

set_option autoImplicit false

noncomputable section

namespace ClassFieldTheory

universe u v w

/-- The canonical class of a unit in the quotient by field norms. -/
def fieldNormClass (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Kˣ →* FieldNormQuotient K L :=
  QuotientGroup.mk' (fieldNormSubgroup K L)

/-- A homomorphism killing every field norm descends to the genuine norm quotient. -/
def fieldNormQuotientLift {K : Type u} {L : Type v} {G : Type w}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Group G] (f : Kˣ →* G) (h : fieldNormSubgroup K L ≤ f.ker) :
    FieldNormQuotient K L →* G :=
  QuotientGroup.lift (fieldNormSubgroup K L) f h

@[simp] theorem fieldNormQuotientLift_class {K : Type u} {L : Type v} {G : Type w}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Group G] (f : Kˣ →* G) (h : fieldNormSubgroup K L ≤ f.ker) (a : Kˣ) :
    fieldNormQuotientLift f h (fieldNormClass K L a) = f a := rfl

end ClassFieldTheory
