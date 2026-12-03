/- @problem
id:          NT-0312
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/322
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.RegularNormCompletion

namespace Neukirch_ANT_IV_6_Ex13.Sec6B.IV_6_ex13

open CategoryTheory LeanNTBench.ClassField.Sec6B.IV_6_common
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

open LeanNTBench.ClassField.Sec6B.IV_6_ex20

section Kernel
variable {G} {A B : GModulation G} (h : GModulationHom G A B)

private def kernelPull {X Y : BSet G} (f : X ⟶ Y) :
    (h.app Y).ker →+ (h.app X).ker where
  toFun a := ⟨A.pull f a, by
    change h.app X (A.pull f a) = 0
    have hh := congrArg (fun k => k a.1) (h.natural_pull f)
    exact hh.trans ((congrArg (B.pull f) a.2).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def kernelPush {X Y : BSet G} (f : X ⟶ Y) :
    (h.app X).ker →+ (h.app Y).ker where
  toFun a := ⟨A.push f a, by
    change h.app Y (A.push f a) = 0
    have hh := congrArg (fun k => k a.1) (h.natural_push f)
    exact hh.trans ((congrArg (B.push f) a.2).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def kernelModulation : GModulation G where
  obj X := AddCommGrpCat.of (h.app X).ker
  pull := kernelPull h
  push := kernelPush h
  pull_id X := by
    ext a
    exact congrArg (fun k => k a.1) (A.pull_id X)
  push_id X := by
    ext a
    exact congrArg (fun k => k a.1) (A.push_id X)
  pull_comp f g := by
    ext a
    exact congrArg (fun k => k a.1) (A.pull_comp f g)
  push_comp f g := by
    ext a
    exact congrArg (fun k => k a.1) (A.push_comp f g)
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab
      apply Subtype.ext
      apply (A.additive i j hij).1
      exact Prod.ext
        (congrArg Subtype.val (congrArg Prod.fst hab))
        (congrArg Subtype.val (congrArg Prod.snd hab))
    · rintro ⟨a, b⟩
      obtain ⟨c, hc⟩ := (A.additive i j hij).2 (a.1, b.1)
      have hi : A.pull i c = a.1 := congrArg Prod.fst hc
      have hj : A.pull j c = b.1 := congrArg Prod.snd hc
      have hz : h.app Z c = 0 := by
        apply (B.additive i j hij).1
        apply Prod.ext
        · change B.pull i (h.app Z c) = B.pull i 0
          rw [map_zero]
          have hn := congrArg (fun k => k c) (h.natural_pull i)
          exact hn.symm.trans (by simpa only [AddMonoidHom.comp_apply, hi] using a.2)
        · change B.pull j (h.app Z c) = B.pull j 0
          rw [map_zero]
          have hn := congrArg (fun k => k c) (h.natural_pull j)
          exact hn.symm.trans (by simpa only [AddMonoidHom.comp_apply, hj] using b.2)
      exact ⟨⟨c, hz⟩, Prod.ext (Subtype.ext hi) (Subtype.ext hj)⟩
  mackey g' f' f g hc := by
    ext a
    exact congrArg (fun k => k a.1) (A.mackey g' f' f g hc)

private def kernelInclusion : GModulationHom G (kernelModulation h) A where
  app X := (h.app X).ker.subtype
  natural_pull _ := rfl
  natural_push _ := rfl

end Kernel

private theorem normCompletion_ker (A : GModulation G) (X : BSet G)
    (hX : IsConn G X) :
    (regularNormCompletionMap G A X).ker =
      ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range := by
  ext a
  have heq : regularNormCompletionMap G A X a = 0 ↔ normCompletionMap G A X a = 0 := by
    rw [← (regularConnectedEquiv G A X hX).map_eq_zero_iff]
    change regularToConnected G A X hX (regularNormCompletionMap G A X a) = 0 ↔ _
    rw [regularToConnected_map]
  change regularNormCompletionMap G A X a = 0 ↔ _
  rw [heq]
  simp only [AddSubgroup.mem_iInf]
  constructor
  · intro ha Y f hf
    have hv := congrArg (fun z : normCompletion G A X => z.1 ⟨Y, f, hf⟩) ha
    exact (QuotientAddGroup.eq_zero_iff a).mp hv
  · intro ha
    apply Subtype.ext
    funext c
    exact (QuotientAddGroup.eq_zero_iff a).mpr (ha c.source c.map c.galois)

/-- **Neukirch IV.§6, Exercise 13** (book p. 308).

"Let `A` be a `G`-modulation. For every connected finite `G`-set `X`, let
`NA(X) = ⋂ f_* A(Y)`, where the intersection is over all Galois maps
`f : Y → X`. Show that `NA(X)` defines a `G`-submodulation `NA` of `A`, the
**modulation of universal norms**."

Encoding.  "`NA` is a `G`-submodulation of `A`" is: there is a `G`-modulation
`NA` and a homomorphism of modulations `ι : NA → A` whose components are all
injective (a subobject), such that for every connected `X` the image of the
component `ι(X)` is exactly the intersection
`⋂_{Y} ⋂_{f : Y → X} ⋂_{f Galois} (A.push f).range` of the images of the norm
maps `f_* = A.push f` over all Galois covers `f : Y → X`. -/
theorem statement (A : GModulation G) :
    ∃ (NA : GModulation G) (ι : GModulationHom G NA A),
      (∀ X : BSet G, Function.Injective (ι.app X)) ∧
      (∀ X : BSet G, IsConn G X →
        (ι.app X).range =
          ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range) := by
  let c := regularNormCompletionHom G A
  refine ⟨kernelModulation c, kernelInclusion c, ?_, ?_⟩
  · intro X
    exact Subtype.val_injective
  · intro X hX
    change (c.app X).ker.subtype.range = _
    rw [AddSubgroup.range_subtype]
    exact normCompletion_ker G A X hX


end Neukirch_ANT_IV_6_Ex13.Sec6B.IV_6_ex13
