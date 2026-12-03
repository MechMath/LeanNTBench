import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Completion by a family of quotient groups

Given a decreasing family of additive subgroups, the completion is the subgroup
of compatible families in the product of the corresponding quotient groups.
-/

namespace LeanNTBench.LocalField

variable {A I : Type*} [AddCommGroup A] [Preorder I]

/-- A decreasing family of additive subgroups, indexed by refinement. -/
structure QuotientSystem (A I : Type*) [AddCommGroup A] [Preorder I] where
  subgroup : I → AddSubgroup A
  antitone : ∀ {i j}, i ≤ j → subgroup j ≤ subgroup i

namespace QuotientSystem

variable (S : QuotientSystem A I)

/-- The quotient at level `i`. -/
abbrev Level (i : I) := A ⧸ S.subgroup i

/-- The map from a finer quotient to a coarser quotient. -/
def transition {i j : I} (h : i ≤ j) : S.Level j →+ S.Level i :=
  QuotientAddGroup.map (S.subgroup j) (S.subgroup i) (AddMonoidHom.id A)
    (by simpa using S.antitone h)

@[simp] theorem transition_mk {i j : I} (h : i ≤ j) (a : A) :
    S.transition h (QuotientAddGroup.mk a : S.Level j) =
      (QuotientAddGroup.mk a : S.Level i) := by
  rfl

/-- Families whose coordinates agree under every refinement map. -/
def compatible : AddSubgroup (∀ i : I, S.Level i) where
  carrier := {x | ∀ {i j}, ∀ h : i ≤ j, S.transition h (x j) = x i}
  zero_mem' := by
    intro i j h
    exact map_zero _
  add_mem' := by
    intro x y hx hy i j h
    simp [hx h, hy h]
  neg_mem' := by
    intro x hx i j h
    simp [hx h]

/-- The quotient-family completion. -/
abbrev Completion := S.compatible

/-- The canonical map sending an element to all its quotient classes. -/
def toCompletion : A →+ S.Completion where
  toFun a := ⟨fun i => QuotientAddGroup.mk a, by
    intro i j h
    exact S.transition_mk h a⟩
  map_zero' := by
    ext i
    exact map_zero (QuotientAddGroup.mk' (S.subgroup i))
  map_add' a b := by
    ext i
    exact map_add (QuotientAddGroup.mk' (S.subgroup i)) a b

/-- Evaluation of a compatible family at level `i`. -/
def projection (i : I) : S.Completion →+ S.Level i where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projection_toCompletion (i : I) (a : A) :
    S.projection i (S.toCompletion a) = QuotientAddGroup.mk a := rfl

theorem projection_compatible {i j : I} (h : i ≤ j) (x : S.Completion) :
    S.transition h (S.projection j x) = S.projection i x := x.2 h

end QuotientSystem

namespace QuotientSystem

variable {B J : Type*} [AddCommGroup B] [Preorder J]

/-- A map between quotient systems. A target level uses the indicated source
level, and the group map sends its defining subgroup into the target one. -/
structure Hom (S : QuotientSystem A I) (T : QuotientSystem B J) where
  index : J → I
  index_mono : Monotone index
  map : A →+ B
  respects : ∀ j, S.subgroup (index j) ≤ (T.subgroup j).comap map

variable {S : QuotientSystem A I} {T : QuotientSystem B J}

/-- The induced map at a quotient level. -/
def Hom.level (F : Hom S T) (j : J) : S.Level (F.index j) →+ T.Level j :=
  QuotientAddGroup.map (S.subgroup (F.index j)) (T.subgroup j) F.map (F.respects j)

@[simp] theorem Hom.level_mk (F : Hom S T) (j : J) (a : A) :
    F.level j (QuotientAddGroup.mk a : S.Level (F.index j)) =
      (QuotientAddGroup.mk (F.map a) : T.Level j) := rfl

theorem Hom.level_transition (F : Hom S T) {j k : J} (h : j ≤ k)
    (x : S.Level (F.index k)) :
    T.transition h (F.level k x) =
      F.level j (S.transition (F.index_mono h) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a => simp

/-- A quotient-system map sends compatible families to compatible families. -/
def Hom.completion (F : Hom S T) : S.Completion →+ T.Completion where
  toFun x := ⟨fun j => F.level j (x.1 (F.index j)), by
    intro j k h
    rw [F.level_transition h]
    exact congrArg (F.level j) (S.projection_compatible (F.index_mono h) x)⟩
  map_zero' := by
    ext j
    exact map_zero (F.level j)
  map_add' x y := by
    ext j
    exact map_add (F.level j) (x.1 (F.index j)) (y.1 (F.index j))

@[simp] theorem Hom.completion_toCompletion (F : Hom S T) (a : A) :
    F.completion (S.toCompletion a) = T.toCompletion (F.map a) := by
  ext j
  rfl

end QuotientSystem

end LeanNTBench.LocalField
