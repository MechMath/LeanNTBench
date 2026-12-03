/- @problem
id:          NT-0313
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex14
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/323
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.RegularNormCompletion

namespace Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14

open CategoryTheory LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

open LeanNTBench.LocalField

section Systems
variable {D E F : Type*} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
variable {S : QuotientSystem D I} {T : QuotientSystem E J} {U : QuotientSystem F K}

private def systemComp (H : QuotientSystem.Hom T U) (F : QuotientSystem.Hom S T) :
    QuotientSystem.Hom S U where
  index k := F.index (H.index k)
  index_mono := F.index_mono.comp H.index_mono
  map := H.map.comp F.map
  respects k := fun _ ha => H.respects k (F.respects (H.index k) ha)

private theorem systemComp_apply (H : QuotientSystem.Hom T U)
    (F : QuotientSystem.Hom S T) (a : S.Completion) :
    (systemComp H F).completion a = H.completion (F.completion a) := by
  apply Subtype.ext
  funext k
  change (systemComp H F).level k (a.1 (F.index (H.index k))) =
    H.level k (F.level (H.index k) (a.1 (F.index (H.index k))))
  induction a.1 (F.index (H.index k)) using QuotientAddGroup.induction_on with
  | _ x => rfl

private theorem system_map_ext
    (F H : QuotientSystem.Hom S T) (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (hmap : F.map = H.map) (a : S.Completion) :
    F.completion a = H.completion a := by
  apply Subtype.ext
  funext j
  obtain ⟨k, hF, hH⟩ := hdir (F.index j) (H.index j)
  change F.level j (a.1 (F.index j)) = H.level j (a.1 (H.index j))
  rw [← a.2 hF, ← a.2 hH]
  induction a.1 k using QuotientAddGroup.induction_on with
  | _ x =>
    simp only [QuotientSystem.transition_mk, QuotientSystem.Hom.level_mk, hmap]

end Systems

/-- Neukirch IV.6 Exercise 14 (p. 308). The norm completion of a modulation
is again a modulation. On connected objects it is the actual inverse limit
of quotients by Galois norm images. The canonical map, pull and push must
agree with the actual maps of compatible quotient families, so arbitrary
unrelated modulation operations do not satisfy the statement.
The ambient profinite group is the one fixed in Chapter IV. -/
theorem statement (A : GModulation G) :
    ∃ (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat),
      IsUniversalNormCompletion G A Ahat cmpl := by
  refine ⟨regularNormCompletionModulation G A, regularNormCompletionHom G A, ?_⟩
  refine ⟨regularConnectedEquiv G A, ?_, ?_, ?_⟩
  · intro X hX a
    exact regularToConnected_map G A X hX a
  · intro X Y hX hY f a
    change (regularToConnectedSystem G A X hX).completion
      ((regularNormPullSystem G A f).completion a) =
        (normPullSystemHom G A f hX hY).completion
          ((regularToConnectedSystem G A Y hY).completion a)
    rw [← systemComp_apply, ← systemComp_apply]
    apply system_map_ext
    · intro i j
      exact ⟨i ⊔ j, le_sup_left, le_sup_right⟩
    · rfl
  · intro X Y hX hY f a
    change (regularToConnectedSystem G A Y hY).completion
      ((regularNormPushSystem G A f).completion a) =
        (normPushSystemHom G A f (canonicalPushRefinement G f hX)).completion
          ((regularToConnectedSystem G A X hX).completion a)
    rw [← systemComp_apply, ← systemComp_apply]
    apply system_map_ext
    · intro i j
      exact ⟨i ⊔ j, le_sup_left, le_sup_right⟩
    · rfl

end Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14
