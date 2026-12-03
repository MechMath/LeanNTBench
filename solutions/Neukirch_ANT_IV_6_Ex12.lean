import Common.ClassField.PiAbModulation
import Common.ClassField.ProfiniteModulation
import Mathlib

namespace NT0311Proof
open CategoryTheory LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (X : BSet G) (x : X.carrier)

private instance stabCompact : CompactSpace ↥(MulAction.stabilizer G x) :=
  isCompact_iff_compactSpace.mp
    ((MulAction.stabilizer G x).isClosed_of_isOpen (X.cont x)).isCompact

private instance stabAbT2 : T2Space
    (TopologicalAbelianization ↥(MulAction.stabilizer G x)) := by
  letI : T1Space (TopologicalAbelianization ↥(MulAction.stabilizer G x)) :=
    QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
  infer_instance

private theorem quotient_td {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H]
    (N : Subgroup H) [N.Normal] (hN : IsClosed (N : Set H)) :
    TotallyDisconnectedSpace (H ⧸ N) := by
  letI : T1Space (H ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  letI : T2Space (H ⧸ N) := inferInstance
  haveI : TotallySeparatedSpace (H ⧸ N) :=
    totallySeparatedSpace_iff_exists_isClopen.mpr (by
      intro q₁ q₂ hne
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      let U : Set H := (QuotientGroup.mk : H → H ⧸ N) ⁻¹' ({q₂}ᶜ)
      have hUopen : IsOpen U := isOpen_compl_singleton.preimage QuotientGroup.continuous_mk
      have haU : a ∈ U := by simp [U, hne]
      obtain ⟨V, hV, haV, hVU⟩ := compact_exists_isClopen_in_isOpen hUopen haU
      refine ⟨(QuotientGroup.mk : H → H ⧸ N) '' V, ?_, ⟨a, haV, rfl⟩, ?_⟩
      · constructor
        · exact (hV.1.isCompact.image QuotientGroup.continuous_mk).isClosed
        · exact QuotientGroup.isOpenMap_coe V hV.2
      · intro hq
        obtain ⟨b, hbV, hbq⟩ := hq
        exact (hVU hbV) hbq)
  infer_instance

private instance stabAbTD : TotallyDisconnectedSpace
    (TopologicalAbelianization ↥(MulAction.stabilizer G x)) := by
  letI : CompactSpace ↥(MulAction.stabilizer G x) := stabCompact G X x
  exact quotient_td (commutator ↥(MulAction.stabilizer G x)).topologicalClosure
    (Subgroup.isClosed_topologicalClosure _)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem push_cont (U V : Subgroup G) (h : V ≤ U) :
    Continuous (orbitTopAbelianizationPush G U V h) := by
  unfold orbitTopAbelianizationPush
  exact topAbelianizationMap_continuous _ _

private theorem pull_cont (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    Continuous (orbitTopAbelianizationPull G U V h hU hV) := by
  letI : T1Space (TopologicalAbelianization ↥V) :=
    QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
  unfold orbitTopAbelianizationPull
  exact topAbelianizationLift_continuous _ _

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem conj_cont {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) :
    Continuous (pointConjEquiv G x y hxy) := by
  let σ : G := Classical.choose hxy
  have hσ : σ • y = x := Classical.choose_spec hxy
  let e := (MulAction.stabilizerEquivStabilizer hσ.symm).symm
  have he : Continuous e := by
    change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
      (⟨σ⁻¹ * a.1 * σ, _⟩ : ↥(MulAction.stabilizer G y)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  change Continuous (topAbelianizationMap e.toMonoidHom he)
  exact topAbelianizationMap_continuous _ _

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem conj_symm_cont {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) :
    Continuous (pointConjEquiv G x y hxy).symm := by
  let σ : G := Classical.choose hxy
  have hσ : σ • y = x := Classical.choose_spec hxy
  let e := (MulAction.stabilizerEquivStabilizer hσ.symm).symm
  have hes : Continuous e.symm := by
    change Continuous (fun a : ↥(MulAction.stabilizer G y) =>
      (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G x)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  change Continuous (topAbelianizationMap e.symm.toMonoidHom hes)
  exact topAbelianizationMap_continuous _ _

private theorem component_push_cont {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) : Continuous (orbitComponentPush G f o) := by
  let x := orbitRepresentative G X o
  let y := orbitRepresentative G Y (orbitIndexMap G f o)
  have hxy := orbitRepresentative_map_related G f o
  have h := stabilizer_le_map G f x
  change Continuous ((pointConjEquiv G (f.1 x) y hxy).toAddMonoidHom.comp
    (pointAbelianizationPush G f x))
  exact (conj_cont G (f.1 x) y hxy).comp (push_cont G _ _ h)

private theorem component_pull_cont {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) : Continuous (orbitComponentPull G f o) := by
  let x := orbitRepresentative G X o
  let y := orbitRepresentative G Y (orbitIndexMap G f o)
  have hxy := orbitRepresentative_map_related G f o
  have h := stabilizer_le_map G f x
  change Continuous ((pointAbelianizationPull G f x).comp
    (pointConjEquiv G (f.1 x) y hxy).symm.toAddMonoidHom)
  exact (pull_cont G _ _ h (Y.cont (f.1 x)) (X.cont x)).comp
    (conj_symm_cont G (f.1 x) y hxy)

private theorem orbit_pull_cont {X Y : BSet G} (f : X ⟶ Y) :
    Continuous (orbitAbelianizationPull G f) := by
  apply continuous_pi
  intro o
  change Continuous (fun a : orbitAbelianization G Y =>
    orbitComponentPull G f o (a (orbitIndexMap G f o)))
  exact (component_pull_cont G f o).comp (continuous_apply _)

private theorem orbit_push_cont {X Y : BSet G} (f : X ⟶ Y) :
    Continuous (orbitAbelianizationPush G f) := by
  classical
  unfold orbitAbelianizationPush finiteDependentPush
  apply continuous_pi
  intro j
  dsimp only
  apply continuous_finset_sum
  intro i hi
  split_ifs with h
  · subst j
    simpa using (component_push_cont G f i).comp (continuous_apply i)
  · fun_prop

private noncomputable def orbitTopology :
    ProfiniteModulationTopology (piAbModulation G) where
  topology := fun X => inferInstanceAs (TopologicalSpace (orbitAbelianization G X))
  topologicalAddGroup := fun X => inferInstanceAs
    (IsTopologicalAddGroup (orbitAbelianization G X))
  compact := fun X => inferInstanceAs (CompactSpace (orbitAbelianization G X))
  hausdorff := fun X => inferInstanceAs (T2Space (orbitAbelianization G X))
  totallyDisconnected := fun X => inferInstanceAs
    (TotallyDisconnectedSpace (orbitAbelianization G X))
  continuous_pull := by
    intro X Y f
    exact orbit_pull_cont G f
  continuous_push := by
    intro X Y f
    exact orbit_push_cont G f

private noncomputable def evalHomeo (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) :
    letI := (orbitTopology G).topology
    (piAbModulation G).obj X ≃ₜ+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) := by
  letI := (orbitTopology G).topology
  let e := connectedPointEvaluation G X hX x
  have hc : Continuous e := by
    let o : orbitIndex G X := Quotient.mk _ x
    let r := orbitRepresentative G X o
    have hr : MulAction.orbitRel G X.carrier r x := by
      apply Quotient.exact
      exact Quotient.out_eq o
    change Continuous ((connectedOrbitEvaluation G X hX o).trans
      (pointConjEquiv G r x hr))
    exact (conj_cont G r x hr).comp (continuous_apply o)
  exact { e with
    continuous_toFun := hc
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousClosed hc
      hc.isClosedMap).continuous_invFun }

private theorem target :
    ∃ (B : GModulation G) (T : ProfiniteModulationTopology B),
      letI := T.topology
      ∃ (ι : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
          B.obj X ≃ₜ+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))),
        IsPiAbModulation G B (fun X hX x => (ι X hX x).toAddEquiv) := by
  refine ⟨piAbModulation G, orbitTopology G, ?_⟩
  letI := (orbitTopology G).topology
  refine ⟨fun X hX x => evalHomeo G X hX x, ?_⟩
  exact piAbModulation_isPiAb G

end NT0311Proof

/- @problem
id:          NT-0311
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/321
upstream:
reviewed_by:
defects:
-/
namespace Neukirch_ANT_IV_6_Ex12.Sec6B.IV_6_ex12

open CategoryTheory LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u

/-- Neukirch IV.6 Exercise 12 (p. 308). The stabilizer abelianizations extend
to a modulation valued in profinite abelian groups. On connected objects,
pull is actual transfer, push is induced by inclusion, and changing the
base point acts by actual conjugation. All identifications preserve topology.

Existence of the modulation, its profinite topologies, and these compatible
identifications is the conclusion; no modulation laws are hypotheses. -/
theorem statement
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] :
    ∃ (B : GModulation G) (T : ProfiniteModulationTopology B),
      letI := T.topology
      ∃ (ι : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
          B.obj X ≃ₜ+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))),
        IsPiAbModulation G B (fun X hX x => (ι X hX x).toAddEquiv) := by
  exact NT0311Proof.target G

end Neukirch_ANT_IV_6_Ex12.Sec6B.IV_6_ex12
