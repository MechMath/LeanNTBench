/- @problem
id:          NT-0317
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex18
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex18.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/327
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.ClassField.ModulationReciprocity

/-! Standalone NT0317 proof. Reuses the NT0317 scratch development,
NT0315 ZHat classification, and the ClassFormation degree-field library.
Original source attribution is retained with every inlined module.
The finite orbit decomposition was adapted from NT0310/NT0314. -/

/- Inlined from .workspace/tmp/NT0317Prereqs.lean (NT0317Prereqs). -/
section NT0317Module0
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317Prereqs

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory

universe NT0317univ0_u
variable (G : Type NT0317univ0_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem prime_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (S : OpenSubgroup G) :
    ∃ π : A.obj (quotObj G S S.isOpen),
      ιZ (quotObj G S S.isOpen) (quotient_connected G S)
        (v.app (quotObj G S S.isOpen) π) = 1 := by
  obtain ⟨Z, hZint, _, _, hZimage⟩ := hv
  have hone : (1 : ZHatModel) ∈ Z := by
    simpa using hZint 1
  rw [← hZimage (quotObj G S S.isOpen) (quotient_connected G S)] at hone
  obtain ⟨z, hz, hzval⟩ := hone
  obtain ⟨π, hπ⟩ := hz
  exact ⟨π, by simpa only [← hπ] using hzval⟩

private theorem reciprocity_unique_of_witness
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y)
    (hwitness : ∀ ε : ↥(deck G f), ∃ (x : X.carrier) (σ : G),
      σ ∈ MulAction.stabilizer G (f.1 x) ∧ ε.val x = σ • x ∧
      (∃ n : ℕ, 0 < n ∧ d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) ∧
      ∃ (S : OpenSubgroup G) (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)),
        S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ∧
        ∃ π : A.obj (quotObj G S S.isOpen),
          ιZ (quotObj G S S.isOpen) (quotient_connected G S)
            (v.app (quotObj G S S.isOpen) π) = 1)
    (r s : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : IsReciprocity G d hd Zmod ιZ A v f r)
    (hs : IsReciprocity G d hd Zmod ιZ A v f s) : r = s := by
  ext ε
  obtain ⟨x, σ, hσ, hε, hdσ, S, hS, hS_eq, π, hπ⟩ := hwitness ε
  rw [hr x ε σ hσ hε hdσ S hS hS_eq π hπ,
    hs x ε σ hσ hε hdσ S hS hS_eq π hπ]

private theorem equal_valuation_mod_unramified_norm
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hunram : Unramified G d hd f x)
    (φ : ↥(deck G f)) (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k)
    (a b : A.obj Y) (hab : v.app Y a = v.app Y b) :
    (QuotientAddGroup.mk a : A.obj Y ⧸ (A.push f).range) =
      QuotientAddGroup.mk b := by
  have hunit : v.app Y (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨c, hcunit, hcnorm⟩ :=
    (hyp.1 X Y hX hY f x hunram φ hφ).2.2.2 (a - b) hunit
  apply QuotientAddGroup.eq.mpr
  refine ⟨-c, ?_⟩
  rw [map_neg, hcnorm]
  abel

private theorem deck_lift
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    ∃ σ : G, σ ∈ MulAction.stabilizer G (f.1 x) ∧ ε.val x = σ • x := by
  obtain ⟨σ, hσ⟩ := hf.1.2 x (ε.val x)
  refine ⟨σ, ?_, hσ.symm⟩
  apply MulAction.mem_stabilizer_iff.mpr
  rw [← f.2 σ x, hσ, ε.property.2]

private theorem auxiliary_subgroup_le_base
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x)) :
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ≤
      MulAction.stabilizer G (f.1 x) := by
  let K := MulAction.stabilizer G (f.1 x)
  have hKopen : IsOpen (K : Set G) := Y.cont (f.1 x)
  have hKclosed : IsClosed (K : Set G) := Subgroup.isClosed_of_isOpen K hKopen
  apply Subgroup.topologicalClosure_minimal
  · apply sup_le
    · exact Subgroup.zpowers_le.mpr hσ
    · intro g hg
      have hgX : g ∈ MulAction.stabilizer G x := hg.2
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hgX)]
  · exact hKclosed

theorem stabilizer_normal_of_galois
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := by
    intro σ hσ
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 σ x, (MulAction.mem_stabilizer_iff.mp hσ)]
  rw [Subgroup.normal_subgroupOf_iff hHK]
  intro a b ha hb
  have hbx : f.1 (b • x) = f.1 x := by
    rw [f.2, (MulAction.mem_stabilizer_iff.mp hb)]
  obtain ⟨e, he, hex⟩ := hf.2.2 x (b • x) hbx.symm
  have hfix : a • (b • x) = b • x := by
    calc
      a • (b • x) = a • e x := congrArg (a • ·) hex.symm
      _ = e (a • x) := (he.1 a x).symm
      _ = e x := congrArg e (MulAction.mem_stabilizer_iff.mp ha)
      _ = b • x := hex
  have hcomm : b⁻¹ * a * b ∈ H := by
    apply MulAction.mem_stabilizer_iff.mpr
    simpa only [mul_smul, inv_smul_smul] using congrArg (b⁻¹ • ·) hfix
  have hconj : b * a * b⁻¹ ∈ H := by
    have hbfix : b⁻¹ ∈ K := K.inv_mem hb
    have hbx' : f.1 (b⁻¹ • x) = f.1 x := by
      rw [f.2, (MulAction.mem_stabilizer_iff.mp hbfix)]
    obtain ⟨e', he', he'x⟩ := hf.2.2 x (b⁻¹ • x) hbx'.symm
    have hfix' : a • (b⁻¹ • x) = b⁻¹ • x := by
      calc
        a • (b⁻¹ • x) = a • e' x := congrArg (a • ·) he'x.symm
        _ = e' (a • x) := (he'.1 a x).symm
        _ = e' x := congrArg e' (MulAction.mem_stabilizer_iff.mp ha)
        _ = b⁻¹ • x := he'x
    apply MulAction.mem_stabilizer_iff.mpr
    simpa [mul_smul] using congrArg (b • ·) hfix'
  exact hconj

private theorem inertia_normal_in_base
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    ((inertiaSub G d hd x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHnormal : (H.subgroupOf K).Normal :=
    stabilizer_normal_of_galois G f hf x
  have hI_le_K : inertiaSub G d hd x ≤ K := by
    intro g hg
    have hHK : H ≤ K := by
      intro a ha
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2 a x, (MulAction.mem_stabilizer_iff.mp ha)]
    exact hHK hg.2
  rw [Subgroup.normal_subgroupOf_iff hI_le_K]
  intro a b ha hb
  have hH : b * a * b⁻¹ ∈ H := by
    have hconj := hHnormal.conj_mem
      (⟨a, hI_le_K ha⟩ : K) ha.2 (⟨b, hb⟩ : K)
    simpa [Subgroup.mem_subgroupOf] using hconj
  have hker : b * a * b⁻¹ ∈ dKernel G d hd := by
    change d (b * a * b⁻¹) = 0
    have h1 : d 1 = 0 := by
      have hh := hd 1 1
      rw [one_mul] at hh
      exact add_left_cancel (a := d 1) (by simpa using hh.symm)
    have hinv : d b⁻¹ = -d b := by
      have hh := hd b b⁻¹
      rw [mul_inv_cancel, h1] at hh
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh.symm)
    have ha0 : d a = 0 := ha.1
    simp [hd, hinv, ha0]
  exact ⟨hker, hH⟩

private def auxiliaryOpenSubgroup
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (σ : G)
    (hopen : IsOpen (((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure :
      Subgroup G) : Set G)) : OpenSubgroup G :=
  ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩

private theorem auxiliaryOpenSubgroup_le_base
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (hopen : IsOpen (((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure :
      Subgroup G) : Set G)) :
    (auxiliaryOpenSubgroup G d hd x σ hopen).toSubgroup ≤
      MulAction.stabilizer G (f.1 x) :=
  auxiliary_subgroup_le_base G d hd f x σ hσ

end NT0317Prereqs


end NT0317Module0

/- Inlined from .workspace/tmp/NT0317UnramifiedColimit.lean (NT0317UnramifiedColimit). -/
section NT0317Module1
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-!
Proof-local construction of the additive group at the maximal unramified
cover used in Neukirch IV.5.5 / IV.6 Exercise 18.

The stages are open subgroups containing the inertia subgroup.  They are
ordered by reverse inclusion, so intersection is an upper bound and pullback
along `G/V ⟶ G/U` is the transition map from the `U` stage to the `V` stage.
-/
namespace NT0317UnramifiedColimit

noncomputable section

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory

universe NT0317univ1_u

variable (G : Type NT0317univ1_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Finite unramified stages above a fixed (usually inertia) subgroup. -/
structure Stage (I : Subgroup G) where
  subgroup : OpenSubgroup G
  inertia_le : I ≤ subgroup.toSubgroup

namespace Stage

variable {G} {I : Subgroup G}

instance : SetLike (Stage G I) G where
  coe U := U.subgroup
  coe_injective' U V h := by
    cases U
    cases V
    congr
    exact SetLike.coe_injective h

/-- Reverse inclusion is the refinement order. -/
instance : PartialOrder (Stage G I) where
  le U V := V.subgroup.toSubgroup ≤ U.subgroup.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ hUV hVW := hVW.trans hUV
  le_antisymm U V hUV hVU := by
    cases U with
    | mk U hIU =>
      cases V with
      | mk V hIV =>
        congr
        exact OpenSubgroup.toSubgroup_injective (le_antisymm hVU hUV)

/-- Intersection is a common finite refinement. -/
def sup (U V : Stage G I) : Stage G I where
  subgroup :=
    { toSubgroup := U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup
      isOpen' := U.subgroup.isOpen.inter V.subgroup.isOpen }
  inertia_le g hg := ⟨U.inertia_le hg, V.inertia_le hg⟩

theorem le_sup_left (U V : Stage G I) : U ≤ sup U V := by
  change (U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup) ≤ U.subgroup.toSubgroup
  exact inf_le_left

theorem le_sup_right (U V : Stage G I) : V ≤ sup U V := by
  change (U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup) ≤ V.subgroup.toSubgroup
  exact inf_le_right

instance : Nonempty (Stage G I) :=
  ⟨⟨⊤, fun _ _ => trivial⟩⟩

instance : IsDirected (Stage G I) (· ≤ ·) :=
  ⟨fun U V => ⟨sup U V, le_sup_left U V, le_sup_right U V⟩⟩

end Stage

variable {G} (A : GModulation G) (I : Subgroup G)

/-- The connected quotient attached to a finite unramified stage. -/
abbrev stageObj (U : Stage G I) : BSet G :=
  quotObj G U.subgroup.toSubgroup U.subgroup.isOpen

/-- The quotient map associated to a refinement. -/
def stageMor {U V : Stage G I} (h : U ≤ V) :
    stageObj (G := G) (I := I) V ⟶ stageObj (G := G) (I := I) U :=
  quotientPointMor G V.subgroup.toSubgroup V.subgroup.isOpen
    (QuotientGroup.mk 1 : (stageObj (G := G) (I := I) U).carrier) (by
      intro g hg
      apply MulAction.mem_stabilizer_iff.mpr
      apply QuotientGroup.eq.mpr
      simpa using h hg)

@[simp]
theorem stageMor_mk {U V : Stage G I} (h : U ≤ V) (g : G) :
    (stageMor (G := G) (I := I) h).1 (QuotientGroup.mk g) =
      (QuotientGroup.mk g : (stageObj (G := G) (I := I) U).carrier) := by
  change g • (QuotientGroup.mk 1 : G ⧸ U.subgroup.toSubgroup) = _
  simp

theorem stageMor_refl (U : Stage G I) :
    stageMor (G := G) (I := I) (le_refl U) = 𝟙 (stageObj (G := G) (I := I) U) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      rw [stageMor_mk]
      rfl

theorem stageMor_trans {U V W : Stage G I} (hUV : U ≤ V) (hVW : V ≤ W) :
    stageMor (G := G) (I := I) (hUV.trans hVW) =
      stageMor (G := G) (I := I) hVW ≫ stageMor (G := G) (I := I) hUV := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      rw [stageMor_mk]
      change (QuotientGroup.mk g : G ⧸ U.subgroup.toSubgroup) =
        (stageMor (G := G) (I := I) hUV).1
          ((stageMor (G := G) (I := I) hVW).1 (QuotientGroup.mk g))
      rw [stageMor_mk, stageMor_mk]

/-- Values of the modulation at finite unramified stages. -/
abbrev stageGroup (U : Stage G I) := A.obj (stageObj (G := G) (I := I) U)

/-- Pullback is the transition map toward a finer unramified stage. -/
def transition {U V : Stage G I} (h : U ≤ V) :
    stageGroup (G := G) A I U →+ stageGroup (G := G) A I V :=
  A.pull (stageMor (G := G) (I := I) h)

instance transitionSystem : DirectedSystem
    (fun U => (stageGroup (G := G) A I U : Type NT0317univ1_u))
    (fun ⦃_ _⦄ h => ⇑(transition (G := G) A I h)) := by
  constructor
  · intro U x
    change A.pull (stageMor (G := G) (I := I) le_rfl) x = x
    rw [stageMor_refl, A.pull_id]
    rfl
  · intro W V U hUV hVW x
    change A.pull (stageMor (G := G) (I := I) hVW)
        (A.pull (stageMor (G := G) (I := I) hUV) x) =
      A.pull (stageMor (G := G) (I := I) (hUV.trans hVW)) x
    have hm := stageMor_trans (G := G) (I := I) hUV hVW
    rw [hm, A.pull_comp]
    rfl

instance transitionLinearSystem : DirectedSystem
    (fun U => (stageGroup (G := G) A I U : Type NT0317univ1_u))
    (fun ⦃_ _⦄ h => ⇑(transition (G := G) A I h).toNatLinearMap) :=
  transitionSystem A I

/-- The additive group on the maximal unramified cover, constructed as a
filtered colimit of the modulation on finite unramified covers. -/
local instance : DecidableEq (Stage G I) := Classical.decEq _

noncomputable abbrev UnramifiedColimit :=
  AddCommGroup.DirectLimit (fun U => (stageGroup (G := G) A I U : Type NT0317univ1_u))
    (fun _ _ h => (transition (G := G) A I h : _ →+ _))

/-- Embed a finite stage into the unramified colimit. -/
noncomputable def incl (U : Stage G I) :
    stageGroup (G := G) A I U →+ UnramifiedColimit A I :=
  AddCommGroup.DirectLimit.of (fun U => (stageGroup (G := G) A I U : Type NT0317univ1_u))
    (fun _ _ h => (transition (G := G) A I h : _ →+ _)) U

@[simp]
theorem incl_transition {U V : Stage G I} (h : U ≤ V)
    (a : stageGroup (G := G) A I U) :
    incl A I V (transition (G := G) A I h a) = incl A I U a :=
  AddCommGroup.DirectLimit.of_f
    (G := fun U => (stageGroup (G := G) A I U : Type NT0317univ1_u))
    (f := fun _ _ h => (transition (G := G) A I h : _ →+ _)) h a

/-- Every colimit element is represented on one finite unramified cover. -/
theorem exists_stage (a : UnramifiedColimit A I) :
    ∃ (U : Stage G I) (b : stageGroup (G := G) A I U), incl A I U b = a :=
  Module.DirectLimit.exists_of a

/-- An equality in the colimit already holds after one finite refinement. -/
theorem incl_eq_refines (U : Stage G I) (a b : stageGroup (G := G) A I U)
    (h : incl A I U a = incl A I U b) :
    ∃ (V : Stage G I) (hUV : U ≤ V),
      transition (G := G) A I hUV a = transition (G := G) A I hUV b :=
  Module.DirectLimit.exists_eq_of_of_eq h


end

end NT0317UnramifiedColimit


end NT0317Module1

/- Inlined from .workspace/tmp/NT0317RelativeUnramifiedColimit.lean (NT0317RelativeUnramifiedColimit). -/
section NT0317Module2
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-!
# NT-0317: the unramified tower inside a decomposition subgroup

The inertia subgroup need not be normal in the ambient profinite group.  The
finite stages used for the Frobenius argument therefore only have to be
normal inside the relevant decomposition subgroup `H`.  This file constructs
that directed system and its Frobenius endomorphism.
-/

namespace NT0317RelativeUnramifiedColimit

noncomputable section

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory

universe NT0317univ2_u

variable (G : Type NT0317univ2_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- An open unramified stage inside `H`, normal under conjugation by `H`.
The proof `hIH` is made an index parameter so that `H` itself is the initial
finite stage. -/
structure Stage (I : Subgroup G) (H : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) where
  subgroup : OpenSubgroup G
  inertia_le : I ≤ subgroup.toSubgroup
  subgroup_le : subgroup.toSubgroup ≤ H.toSubgroup
  normalized : ∀ g ∈ H.toSubgroup, ∀ s : G,
    s ∈ subgroup.toSubgroup ↔ g * s * g⁻¹ ∈ subgroup.toSubgroup

namespace Stage

variable {G} {I : Subgroup G} {H : OpenSubgroup G} {hIH : I ≤ H.toSubgroup}

/-- Reverse inclusion is the refinement order. -/
instance : PartialOrder (Stage G I H hIH) where
  le U V := V.subgroup.toSubgroup ≤ U.subgroup.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ hUV hVW := hVW.trans hUV
  le_antisymm U V hUV hVU := by
    cases U
    cases V
    congr
    exact OpenSubgroup.toSubgroup_injective (le_antisymm hVU hUV)

/-- Intersection is a common refinement and remains normal under `H`. -/
def sup (U V : Stage G I H hIH) : Stage G I H hIH where
  subgroup :=
    { toSubgroup := U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup
      isOpen' := U.subgroup.isOpen.inter V.subgroup.isOpen }
  inertia_le g hg := ⟨U.inertia_le hg, V.inertia_le hg⟩
  subgroup_le g hg := U.subgroup_le hg.1
  normalized g hg s := by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, U.normalized g hg s,
      V.normalized g hg s]

theorem le_sup_left (U V : Stage G I H hIH) : U ≤ sup U V := by
  change (U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup) ≤ U.subgroup.toSubgroup
  exact inf_le_left

theorem le_sup_right (U V : Stage G I H hIH) : V ≤ sup U V := by
  change (U.subgroup.toSubgroup ⊓ V.subgroup.toSubgroup) ≤ V.subgroup.toSubgroup
  exact inf_le_right

instance : Nonempty (Stage G I H hIH) :=
  ⟨⟨H, hIH, le_rfl, by
    intro g hg s
    constructor
    · intro hs
      exact H.toSubgroup.mul_mem (H.toSubgroup.mul_mem hg hs)
        (H.toSubgroup.inv_mem hg)
    · intro hs
      have := H.toSubgroup.mul_mem
        (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem hg) hs) hg
      convert this using 1 <;> group⟩⟩

instance : IsDirected (Stage G I H hIH) (· ≤ ·) :=
  ⟨fun U V => ⟨sup U V, le_sup_left U V, le_sup_right U V⟩⟩

end Stage

variable {G} (A : GModulation G) (I : Subgroup G) (H : OpenSubgroup G)
  (hIH : I ≤ H.toSubgroup)

abbrev stageObj (U : Stage G I H hIH) : BSet G :=
  quotObj G U.subgroup.toSubgroup U.subgroup.isOpen

/-- Projection from a finer relative unramified stage. -/
def stageMor {U V : Stage G I H hIH} (h : U ≤ V) :
    stageObj (G := G) I H hIH V ⟶ stageObj (G := G) I H hIH U :=
  quotientPointMor G V.subgroup.toSubgroup V.subgroup.isOpen
    (QuotientGroup.mk 1) (by
      intro g hg
      apply MulAction.mem_stabilizer_iff.mpr
      apply QuotientGroup.eq.mpr
      simpa using h hg)

@[simp] theorem stageMor_mk {U V : Stage G I H hIH} (h : U ≤ V) (g : G) :
    (stageMor (G := G) I H hIH h).1 (QuotientGroup.mk g) =
      (QuotientGroup.mk g : G ⧸ U.subgroup.toSubgroup) := by
  change g • (QuotientGroup.mk 1 : G ⧸ U.subgroup.toSubgroup) = _
  simp

theorem stageMor_refl (U : Stage G I H hIH) :
    stageMor (G := G) I H hIH (le_refl U) = 𝟙 _ := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g => rw [stageMor_mk]; rfl

theorem stageMor_trans {U V W : Stage G I H hIH} (hUV : U ≤ V) (hVW : V ≤ W) :
    stageMor (G := G) I H hIH (hUV.trans hVW) =
      stageMor (G := G) I H hIH hVW ≫ stageMor (G := G) I H hIH hUV := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      rw [stageMor_mk]
      change (QuotientGroup.mk g : G ⧸ U.subgroup.toSubgroup) =
        (stageMor (G := G) I H hIH hUV).1
          ((stageMor (G := G) I H hIH hVW).1 (QuotientGroup.mk g))
      rw [stageMor_mk, stageMor_mk]

abbrev stageGroup (U : Stage G I H hIH) := A.obj (stageObj (G := G) I H hIH U)

def transition {U V : Stage G I H hIH} (h : U ≤ V) :
    stageGroup (G := G) A I H hIH U →+ stageGroup (G := G) A I H hIH V :=
  A.pull (stageMor (G := G) I H hIH h)

instance transitionSystem : DirectedSystem
    (fun U => (stageGroup (G := G) A I H hIH U : Type NT0317univ2_u))
    (fun ⦃_ _⦄ h => ⇑(transition (G := G) A I H hIH h)) := by
  constructor
  · intro U x
    change A.pull (stageMor (G := G) I H hIH le_rfl) x = x
    rw [stageMor_refl, A.pull_id]
    rfl
  · intro W V U hUV hVW x
    change A.pull (stageMor (G := G) I H hIH hVW)
        (A.pull (stageMor (G := G) I H hIH hUV) x) =
      A.pull (stageMor (G := G) I H hIH (hUV.trans hVW)) x
    have hm := stageMor_trans (G := G) I H hIH hUV hVW
    rw [hm, A.pull_comp]
    rfl

local instance : DecidableEq (Stage G I H hIH) := Classical.decEq _

noncomputable abbrev Colimit :=
  AddCommGroup.DirectLimit
    (fun U => (stageGroup (G := G) A I H hIH U : Type NT0317univ2_u))
    (fun _ _ h => transition (G := G) A I H hIH h)

noncomputable def incl (U : Stage G I H hIH) :
    stageGroup (G := G) A I H hIH U →+ Colimit A I H hIH :=
  AddCommGroup.DirectLimit.of _ (fun _ _ h => transition (G := G) A I H hIH h) U

@[simp] theorem incl_transition {U V : Stage G I H hIH} (h : U ≤ V)
    (a : stageGroup (G := G) A I H hIH U) :
    incl A I H hIH V (transition (G := G) A I H hIH h a) = incl A I H hIH U a :=
  AddCommGroup.DirectLimit.of_f
    (G := fun U => (stageGroup (G := G) A I H hIH U : Type NT0317univ2_u))
    (f := fun _ _ h => transition (G := G) A I H hIH h) h a

/-- Right multiplication by `σ⁻¹`; relative normality is exactly what
makes this well-defined for `σ ∈ H`. -/
def frobeniusMor (σ : G) (hσ : σ ∈ H.toSubgroup) (U : Stage G I H hIH) :
    stageObj (G := G) I H hIH U ⟶ stageObj (G := G) I H hIH U :=
  ⟨fun q => Quotient.liftOn' q
      (fun g : G => (QuotientGroup.mk (g * σ⁻¹) : G ⧸ U.subgroup.toSubgroup))
      (by
        intro a b hab
        apply QuotientGroup.eq.mpr
        have habU : a⁻¹ * b ∈ U.subgroup.toSubgroup := QuotientGroup.leftRel_apply.mp hab
        have hc := (U.normalized σ hσ (a⁻¹ * b)).mp habU
        convert hc using 1 <;> group),
    by
      intro g q
      induction q using QuotientGroup.induction_on with
      | _ a =>
        change QuotientGroup.mk (g * a * σ⁻¹) = QuotientGroup.mk (g * (a * σ⁻¹))
        rw [mul_assoc]⟩

@[simp] theorem frobeniusMor_mk (σ : G) (hσ : σ ∈ H.toSubgroup) (g : G)
    (U : Stage G I H hIH) :
    (frobeniusMor (G := G) I H hIH σ hσ U).1 (QuotientGroup.mk g) =
      QuotientGroup.mk (g * σ⁻¹) := by rfl

def stageFrobenius (σ : G) (hσ : σ ∈ H.toSubgroup) (U : Stage G I H hIH) :
    stageGroup (G := G) A I H hIH U →+ stageGroup (G := G) A I H hIH U :=
  A.pull (frobeniusMor (G := G) I H hIH σ hσ U)

theorem frobeniusMor_natural (σ : G) (hσ : σ ∈ H.toSubgroup)
    {U V : Stage G I H hIH} (h : U ≤ V) :
    frobeniusMor (G := G) I H hIH σ hσ V ≫ stageMor (G := G) I H hIH h =
      stageMor (G := G) I H hIH h ≫ frobeniusMor (G := G) I H hIH σ hσ U := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      change (stageMor (G := G) I H hIH h).1
          ((frobeniusMor (G := G) I H hIH σ hσ V).1 (QuotientGroup.mk g)) =
        (frobeniusMor (G := G) I H hIH σ hσ U).1
          ((stageMor (G := G) I H hIH h).1 (QuotientGroup.mk g))
      rw [frobeniusMor_mk, stageMor_mk, stageMor_mk, frobeniusMor_mk]

theorem stageFrobenius_natural (σ : G) (hσ : σ ∈ H.toSubgroup)
    {U V : Stage G I H hIH} (h : U ≤ V) :
    (stageFrobenius (G := G) A I H hIH σ hσ V).comp
        (transition (G := G) A I H hIH h) =
      (transition (G := G) A I H hIH h).comp
        (stageFrobenius (G := G) A I H hIH σ hσ U) := by
  unfold stageFrobenius transition
  rw [← A.pull_comp, ← A.pull_comp, frobeniusMor_natural]

/-- Frobenius on the relative maximal-unramified colimit. -/
noncomputable def colimitFrobenius (σ : G) (hσ : σ ∈ H.toSubgroup) :
    Colimit A I H hIH →+ Colimit A I H hIH :=
  AddCommGroup.DirectLimit.map
    (f := fun _ _ h => transition (G := G) A I H hIH h)
    (f' := fun _ _ h => transition (G := G) A I H hIH h)
    (fun U => stageFrobenius (G := G) A I H hIH σ hσ U)
    (fun _ _ h => stageFrobenius_natural (G := G) A I H hIH σ hσ h)

@[simp] theorem colimitFrobenius_incl (σ : G) (hσ : σ ∈ H.toSubgroup)
    (U : Stage G I H hIH) (a : stageGroup (G := G) A I H hIH U) :
    colimitFrobenius (G := G) A I H hIH σ hσ (incl A I H hIH U a) =
      incl A I H hIH U (stageFrobenius (G := G) A I H hIH σ hσ U a) := by
  exact AddCommGroup.DirectLimit.map_apply_of _ _ _

variable (Zmod : GModulation G) (v : GModulationHom G A Zmod)

/-- Units at a finite relative unramified stage. -/
abbrev stageUnits (U : Stage G I H hIH) :=
  (v.app (stageObj (G := G) I H hIH U)).ker

/-- Pullback to a relative refinement preserves the unit subgroup. -/
def unitTransition {U V : Stage G I H hIH} (h : U ≤ V) :
    stageUnits A I H hIH Zmod v U →+
      stageUnits A I H hIH Zmod v V where
  toFun a := ⟨transition (G := G) A I H hIH h a.1, by
    change v.app _ (A.pull (stageMor (G := G) I H hIH h) a.1) = 0
    have hn := DFunLike.congr_fun (v.natural_pull
      (stageMor (G := G) I H hIH h)) a.1
    change v.app _ (A.pull _ a.1) = Zmod.pull _ (v.app _ a.1) at hn
    rw [hn, a.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

@[simp] theorem unitTransition_coe {U V : Stage G I H hIH} (h : U ≤ V)
    (a : stageUnits A I H hIH Zmod v U) :
    (unitTransition A I H hIH Zmod v h a :
      stageGroup (G := G) A I H hIH V) =
        transition (G := G) A I H hIH h a.1 := rfl

instance unitTransitionSystem : DirectedSystem
    (fun U => (stageUnits A I H hIH Zmod v U : Type NT0317univ2_u))
    (fun ⦃_ _⦄ h => ⇑(unitTransition A I H hIH Zmod v h)) := by
  constructor
  · intro U a
    apply Subtype.ext
    change transition (G := G) A I H hIH le_rfl a.1 = a.1
    change A.pull (stageMor (G := G) I H hIH le_rfl) a.1 = a.1
    rw [stageMor_refl, A.pull_id]
    rfl
  · intro W V U hUV hVW a
    apply Subtype.ext
    change transition (G := G) A I H hIH hVW
        (transition (G := G) A I H hIH hUV a.1) =
      transition (G := G) A I H hIH (hUV.trans hVW) a.1
    change A.pull _ (A.pull _ a.1) = A.pull _ a.1
    have hm := stageMor_trans (G := G) I H hIH hUV hVW
    rw [hm, A.pull_comp]
    rfl

local instance : DecidableEq (Stage G I H hIH) := Classical.decEq _

/-- The unit group on the relative maximal unramified cover. -/
noncomputable abbrev UnitColimit :=
  AddCommGroup.DirectLimit
    (fun U => (stageUnits A I H hIH Zmod v U : Type NT0317univ2_u))
    (fun _ _ h => unitTransition A I H hIH Zmod v h)

noncomputable def unitIncl (U : Stage G I H hIH) :
    stageUnits A I H hIH Zmod v U →+
      UnitColimit A I H hIH Zmod v :=
  AddCommGroup.DirectLimit.of
    (fun U => (stageUnits A I H hIH Zmod v U : Type NT0317univ2_u))
    (fun _ _ h => unitTransition A I H hIH Zmod v h) U

@[simp] theorem unitIncl_transition {U V : Stage G I H hIH} (h : U ≤ V)
    (a : stageUnits A I H hIH Zmod v U) :
    unitIncl A I H hIH Zmod v V
        (unitTransition A I H hIH Zmod v h a) =
      unitIncl A I H hIH Zmod v U a := by
  exact AddCommGroup.DirectLimit.of_f
    (G := fun U => (stageUnits A I H hIH Zmod v U : Type NT0317univ2_u))
    (f := fun _ _ h => unitTransition A I H hIH Zmod v h) h a

/-- Frobenius pullback preserves units at every relative stage. -/
def stageUnitFrobenius (σ : G) (hσ : σ ∈ H.toSubgroup)
    (U : Stage G I H hIH) :
    stageUnits A I H hIH Zmod v U →+
      stageUnits A I H hIH Zmod v U where
  toFun a := ⟨stageFrobenius (G := G) A I H hIH σ hσ U a.1, by
    change v.app _ (A.pull (frobeniusMor (G := G) I H hIH σ hσ U) a.1) = 0
    have hn := DFunLike.congr_fun (v.natural_pull
      (frobeniusMor (G := G) I H hIH σ hσ U)) a.1
    change v.app _ (A.pull _ a.1) = Zmod.pull _ (v.app _ a.1) at hn
    rw [hn, a.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

theorem stageUnitFrobenius_natural (σ : G) (hσ : σ ∈ H.toSubgroup)
    {U V : Stage G I H hIH} (h : U ≤ V) :
    (stageUnitFrobenius A I H hIH Zmod v σ hσ V).comp
        (unitTransition A I H hIH Zmod v h) =
      (unitTransition A I H hIH Zmod v h).comp
        (stageUnitFrobenius A I H hIH Zmod v σ hσ U) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  exact DFunLike.congr_fun
    (stageFrobenius_natural (G := G) A I H hIH σ hσ h) a.1

/-- Frobenius on the relative maximal unramified unit group. -/
noncomputable def unitColimitFrobenius (σ : G) (hσ : σ ∈ H.toSubgroup) :
    UnitColimit A I H hIH Zmod v →+ UnitColimit A I H hIH Zmod v :=
  AddCommGroup.DirectLimit.map
    (f := fun _ _ h => unitTransition A I H hIH Zmod v h)
    (f' := fun _ _ h => unitTransition A I H hIH Zmod v h)
    (fun U => stageUnitFrobenius A I H hIH Zmod v σ hσ U)
    (fun _ _ h => stageUnitFrobenius_natural A I H hIH Zmod v σ hσ h)

@[simp] theorem unitColimitFrobenius_unitIncl (σ : G)
    (hσ : σ ∈ H.toSubgroup) (U : Stage G I H hIH)
    (a : stageUnits A I H hIH Zmod v U) :
    unitColimitFrobenius A I H hIH Zmod v σ hσ
        (unitIncl A I H hIH Zmod v U a) =
      unitIncl A I H hIH Zmod v U
        (stageUnitFrobenius A I H hIH Zmod v σ hσ U a) := by
  exact AddCommGroup.DirectLimit.map_apply_of _ _ _

end

end NT0317RelativeUnramifiedColimit


end NT0317Module2

/- Inlined from .workspace/tmp/NT0317RelativeStagesOverSourceInertiaConstruct.lean (NT0317RelativeStagesOverSourceInertiaConstruct). -/
section NT0317Module3
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Relative stages based at source inertia for the pinned prime in IV.6 Ex.18. -/

namespace NT0317RelativeStagesOverSourceInertiaConstruct

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ3_u
variable {G : Type NT0317univ3_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The pinned subgroup itself is the initial stage of the tower over source inertia. -/
def pinnedStage (I : Subgroup G) (S : OpenSubgroup G)
    (hIS : I ≤ S.toSubgroup) : Stage G I S hIS where
  subgroup := S
  inertia_le := hIS
  subgroup_le := le_rfl
  normalized g hg s := by
    constructor
    · intro hs
      exact S.toSubgroup.mul_mem
        (S.toSubgroup.mul_mem hg hs) (S.toSubgroup.inv_mem hg)
    · intro hs
      have h := S.toSubgroup.mul_mem
        (S.toSubgroup.mul_mem (S.toSubgroup.inv_mem hg) hs) hg
      convert h using 1 <;> group

/-- The source stabilizer intersects the pinned subgroup in a normal relative
stage. This is the stage through which its norm to the base factors via `X`. -/
def sourceStage (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup) :
    Stage G (inertiaSub G d hd x) S hIS where
  subgroup :=
    { toSubgroup := S.toSubgroup ⊓ MulAction.stabilizer G x
      isOpen' := S.isOpen.inter (X.cont x) }
  inertia_le a ha := ⟨hIS ha, ha.2⟩
  subgroup_le := inf_le_left
  normalized g hg s := by
    have hnormal := NT0317Prereqs.stabilizer_normal_of_galois (G := G) f hf x
    have hconjS : s ∈ S.toSubgroup ↔
        g * s * g⁻¹ ∈ S.toSubgroup := by
      constructor
      · intro hs
        exact S.toSubgroup.mul_mem
          (S.toSubgroup.mul_mem hg hs) (S.toSubgroup.inv_mem hg)
      · intro hs
        have h := S.toSubgroup.mul_mem
          (S.toSubgroup.mul_mem (S.toSubgroup.inv_mem hg) hs) hg
        convert h using 1 <;> group
    have hconj : s ∈ MulAction.stabilizer G x ↔
        g * s * g⁻¹ ∈ MulAction.stabilizer G x := by
      constructor
      · intro hs
        have hc := hnormal.conj_mem
          (⟨s, stabilizer_le_map (G := G) f x hs⟩ :
            MulAction.stabilizer G (f.1 x))
          hs (⟨g, hS hg⟩ : MulAction.stabilizer G (f.1 x))
        simpa [Subgroup.mem_subgroupOf] using hc
      · intro hs
        have hc := hnormal.conj_mem
          (⟨g * s * g⁻¹, stabilizer_le_map (G := G) f x hs⟩ :
            MulAction.stabilizer G (f.1 x)) hs
          (⟨g⁻¹, hS (S.toSubgroup.inv_mem hg)⟩ :
            MulAction.stabilizer G (f.1 x))
        have hc' : g⁻¹ * (g * s * g⁻¹) * (g⁻¹)⁻¹ ∈
            MulAction.stabilizer G x := hc
        convert hc' using 1 <;> group
    rw [Subgroup.mem_inf, Subgroup.mem_inf, hconjS, hconj]

/-- At the source stage, the two pointed routes to `Y` agree. -/
theorem sourceStage_pointed_triangle
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup) :
    let U := sourceStage d hd f hf x S hS hIS
    stageMor (G := G) (inertiaSub G d hd x) S hIS
        (show pinnedStage (inertiaSub G d hd x) S hIS ≤ U from U.subgroup_le) ≫
        quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS =
      quotientPointMor G U.subgroup.toSubgroup U.subgroup.isOpen x
        (show U.subgroup.toSubgroup ≤ MulAction.stabilizer G x from inf_le_right) ≫ f := by
  dsimp only
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    simp only [CategoryStruct.comp]
    change (quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS).1
      ((stageMor (G := G) (inertiaSub G d hd x) S hIS
        (show pinnedStage (inertiaSub G d hd x) S hIS ≤
          sourceStage d hd f hf x S hS hIS from
            (sourceStage d hd f hf x S hS hIS).subgroup_le)).1
          (QuotientGroup.mk g)) =
        f.1 ((quotientPointMor G
          (sourceStage d hd f hf x S hS hIS).subgroup.toSubgroup
          (sourceStage d hd f hf x S hS hIS).subgroup.isOpen x
          inf_le_right).1 (QuotientGroup.mk g))
    rw [stageMor_mk]
    change g • f.1 x = f.1 (g • x)
    exact (f.2 g x).symm

/-- Pushing the source stage to `Y` gives an actual norm from `X`. -/
theorem sourceStage_push_mem_normRange
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (a : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS
      (sourceStage d hd f hf x S hS hIS))) :
    A.push (stageMor (G := G) (inertiaSub G d hd x) S hIS
      (show pinnedStage (inertiaSub G d hd x) S hIS ≤
        sourceStage d hd f hf x S hS hIS from
          (sourceStage d hd f hf x S hS hIS).subgroup_le) ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS) a ∈
      (A.push f).range := by
  let U := sourceStage d hd f hf x S hS hIS
  let hUX : U.subgroup.toSubgroup ≤ MulAction.stabilizer G x := inf_le_right
  let p := quotientPointMor G U.subgroup.toSubgroup U.subgroup.isOpen x hUX
  refine ⟨A.push p a, ?_⟩
  rw [sourceStage_pointed_triangle (G := G) d hd f hf x S hS hIS]
  exact (DFunLike.congr_fun (A.push_comp p f) a).symm

/-- Every refinement of the source stage still maps through the original
source cover. -/
theorem refinedSourceStage_push_mem_normRange
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (W : Stage G (inertiaSub G d hd x) S hIS)
    (hUW : sourceStage d hd f hf x S hS hIS ≤ W)
    (a : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS W)) :
    A.push (stageMor (G := G) (inertiaSub G d hd x) S hIS
      ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
        sourceStage d hd f hf x S hS hIS from
          (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW) ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS) a ∈
      (A.push f).range := by
  have hWX : W.subgroup.toSubgroup ≤ MulAction.stabilizer G x := by
    intro g hg
    exact (hUW hg).2
  let p := quotientPointMor G W.subgroup.toSubgroup W.subgroup.isOpen x hWX
  refine ⟨A.push p a, ?_⟩
  have htriangle :
      stageMor (G := G) (inertiaSub G d hd x) S hIS
        ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
          sourceStage d hd f hf x S hS hIS from
            (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW) ≫
        quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS = p ≫ f := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change (quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS).1
        ((stageMor (G := G) (inertiaSub G d hd x) S hIS
          ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
            sourceStage d hd f hf x S hS hIS from
              (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW)).1
            (QuotientGroup.mk g)) =
          f.1 (p.1 (QuotientGroup.mk g))
      rw [stageMor_mk]
      change g • f.1 x = f.1 (g • x)
      exact (f.2 g x).symm
  rw [htriangle]
  exact (DFunLike.congr_fun (A.push_comp p f) a).symm

end NT0317RelativeStagesOverSourceInertiaConstruct


end NT0317Module3

/- Inlined from .workspace/tmp/NT0317RelativeColimitUnitExactness.lean (NT0317RelativeColimitUnitExactness). -/
section NT0317Module4
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-!
# NT-0317: exactness on the relative unramified unit colimit

This is the actual modulation counterpart of the finite-stage coboundary step
used in power-fixed universal norm descent.  Stages are normal only inside the
chosen decomposition subgroup, which is the geometry required by the
reciprocity construction.
-/

namespace NT0317RelativeUnramifiedColimit

noncomputable section

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe NT0317univ4_u

variable {G : Type NT0317univ4_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
  (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)

/-- A finite-stage unit is a Frobenius difference in the relative colimit
once its push vanishes after a cyclic unramified refinement. -/
theorem exists_unit_frobenius_sub_eq_of_eventual_push_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (σ : G) (hσ : σ ∈ H.toSubgroup)
    (U V : Stage G I H hIH) (hUV : U ≤ V)
    (a : stageUnits A I H hIH Zmod v U)
    (φ : ↥(deck G (stageMor (G := G) I H hIH hUV)))
    (hunramified : Unramified G d hd
      (stageMor (G := G) I H hIH hUV) (QuotientGroup.mk 1))
    (hφ_generates : ∀ ε : ↥(deck G
      (stageMor (G := G) I H hIH hUV)), ∃ k : ℕ, ε = φ ^ k)
    (hφ : deckMor G (stageMor (G := G) I H hIH hUV) φ =
      frobeniusMor (G := G) I H hIH σ hσ V)
    (hpush : A.push (stageMor (G := G) I H hIH hUV)
      (unitTransition A I H hIH Zmod v hUV a).1 = 0) :
    ∃ b : UnitColimit A I H hIH Zmod v,
      unitColimitFrobenius A I H hIH Zmod v σ hσ b - b =
        unitIncl A I H hIH Zmod v U a := by
  let f := stageMor (G := G) I H hIH hUV
  let aV := unitTransition A I H hIH Zmod v hUV a
  have hexact0 := (hyp.1
    (stageObj (G := G) I H hIH V)
    (stageObj (G := G) I H hIH U)
    (LeanNTBench.ClassField.ModulationReciprocity.quotient_connected G V.subgroup)
    (LeanNTBench.ClassField.ModulationReciprocity.quotient_connected G U.subgroup)
    f (QuotientGroup.mk 1) hunramified φ hφ_generates).2.2.1
      aV.1 aV.2
  obtain ⟨b, hbunit, hb⟩ := hexact0.mp hpush
  let bV : stageUnits A I H hIH Zmod v V := ⟨b, hbunit⟩
  refine ⟨unitIncl A I H hIH Zmod v V bV, ?_⟩
  have hb' :
      stageUnitFrobenius A I H hIH Zmod v σ hσ V bV - bV = aV := by
    apply Subtype.ext
    change A.pull (frobeniusMor (G := G) I H hIH σ hσ V) b - b = aV.1
    rw [← hφ]
    exact hb
  rw [unitColimitFrobenius_unitIncl]
  rw [← map_sub, hb', unitIncl_transition]

end

end NT0317RelativeUnramifiedColimit


end NT0317Module4

/- Inlined from Common/ClassField/Norm.lean (Common.ClassField.Norm). -/
section NT0317Module5
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi. All rights reserved.
Released under Apache 2.0 license.
Adapted from ClassFieldTheory.AbstractClassFieldTheory.Degree.Norm,
https://github.com/n-yamaguchi-0729/ClassFieldTheory
commit 7713795234690681b4406ae198b07aa95e82716a.
The adaptation uses multiplicative modules and plain subgroups, and is
independently checked against this repository's Lean 4.29.1 toolchain.
-/

/-! Actual coset-product norms between fixed subgroups, including non-Galois
extensions. Only well-definedness of the maps is proved here. -/

namespace LeanNTBench.ClassField

noncomputable section

variable (G A : Type*) [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- Fixed elements under a subgroup of the acting group. -/
def fixedSubgroup (H : Subgroup G) : Subgroup A where
  carrier := {a | ∀ h : H, (h : G) • a = a}
  one_mem' := by simp
  mul_mem' ha hb := by intro h; simp [smul_mul', ha h, hb h]
  inv_mem' ha := by intro h; simp [smul_inv', ha h]

/-- The action of a coset on an element fixed by the smaller subgroup. -/
def cosetAction (H L : Subgroup G) (hLH : L ≤ H) (a : fixedSubgroup G A L)
    (q : H ⧸ L.subgroupOf H) : A :=
  Quotient.liftOn' q (fun h : H => (h : G) • a.val) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ L.subgroupOf H := QuotientGroup.leftRel_apply.mp hxy
    let l : L := ⟨((x⁻¹ * y : H) : G), hmem⟩
    have hy : y = x * ⟨l.val, hLH l.property⟩ := by
      apply Subtype.ext
      simp [l]
    rw [hy]
    change (x : G) • a.val = ((x : G) * l.val) • a.val
    rw [mul_smul, a.property l])

@[simp] theorem cosetAction_mk (H L : Subgroup G) (hLH : L ≤ H)
    (a : fixedSubgroup G A L) (h : H) :
    cosetAction G A H L hLH a (QuotientGroup.mk h) = (h : G) • a.val := rfl

/-- Coset-product norm, before restricting its target to fixed elements. -/
def normValue (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) : A := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  exact ∏ q, cosetAction G A H L hLH a q

private def cosetLeftEquiv (H L : Subgroup G) (h : H) :
    (H ⧸ L.subgroupOf H) ≃ (H ⧸ L.subgroupOf H) where
  toFun q := h • q
  invFun q := h⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp

/-- The product lies in the fixed subgroup of the base. -/
theorem normValue_fixed (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) (h : H) :
    (h : G) • normValue G A H L hLH a = normValue G A H L hLH a := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  have ht (q : H ⧸ L.subgroupOf H) :
      (h : G) • cosetAction G A H L hLH a q =
        cosetAction G A H L hLH a (cosetLeftEquiv G H L h q) := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (h : G) • ((x : G) • a.val) = ((h : G) * (x : G)) • a.val
      exact (mul_smul _ _ _).symm
  unfold normValue
  simp_rw [Finset.smul_prod', ht]
  exact (cosetLeftEquiv G H L h).prod_comp (cosetAction G A H L hLH a)

/-- The genuine finite relative norm on fixed subgroups. -/
def relativeNorm (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] : fixedSubgroup G A L →* fixedSubgroup G A H where
  toFun a := ⟨normValue G A H L hLH a, normValue_fixed G A H L hLH a⟩
  map_one' := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    unfold normValue
    change (∏ q, cosetAction G A H L hLH 1 q) = 1
    apply Finset.prod_eq_one
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp
  map_mul' a b := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    change (∏ q, cosetAction G A H L hLH (a * b) q) =
      (∏ q, cosetAction G A H L hLH a q) * (∏ q, cosetAction G A H L hLH b q)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp [smul_mul']

end
end LeanNTBench.ClassField


end NT0317Module5

/- Inlined from Common/ClassField/PValuation.lean (Common.ClassField.PValuation). -/
section NT0317Module6
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! The pro-P valuation data in Neukirch IV.5 Exercise 2. Norms are actual
coset products. Relative valuations are normalized by the base valuation;
reciprocity is not part of these definitions. -/

namespace LeanNTBench.ClassField

noncomputable section

instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev ZP (P : Set Nat.Primes) := ∀ p : P, ℤ_[(p : Nat.Primes).1]

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

abbrev Fixed (H : OpenSubgroup G) := fixedSubgroup G A H.toSubgroup

/-- Norm for an inclusion of open subgroups, hence a finite abstract extension. -/
def openNorm (L H : OpenSubgroup G) (h : L ≤ H) : Fixed (A := A) L →* Fixed (A := A) H :=
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  relativeNorm G A H.toSubgroup L.toSubgroup h

/-- The residue degree determined by the actual degree homomorphism. -/
def residueDegree {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (H : OpenSubgroup G) : ℕ := (H.toSubgroup.map d).index

/-- Discrete continuity of the coefficient action is the convention in the
book's term `G-module`. -/
def IsDiscreteModule : Prop := ∀ a : A, IsOpen {g : G | g • a = a}

/-- A Henselian P-valuation, with the indexed valuations fixed by their
normalization against the base valuation. The norm map is not a data field. -/
structure PValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : ∀ H : OpenSubgroup G, Fixed (A := A) H →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation ⊤ a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation ⊤ a = Multiplicative.ofAdd (m : ZP P) * (valuation ⊤ b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation ⊤ b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation ⊤).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation ⊤ b) ^ residueDegree d H)
  normalized : ∀ (H : OpenSubgroup G) (a : Fixed (A := A) H),
    (valuation H a) ^ residueDegree d H = valuation ⊤ (openNorm H ⊤ le_top a)

/-- The cyclic unit-cohomology condition for unramified extensions, written
as norm surjectivity and the norm-one/coboundary condition. -/
def UnitCohomologyVanishes {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (v : PValuation (A := A) P d) : Prop :=
  ∀ (H L : OpenSubgroup G) (h : L ≤ H),
    (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
    H.toSubgroup ⊓ d.ker ≤ L.toSubgroup →
    ∀ st : H, d st = Multiplicative.ofAdd (residueDegree d H : ZP P) →
      (∀ u : Fixed (A := A) H, v.valuation H u = 1 →
        ∃ w : Fixed (A := A) L, v.valuation L w = 1 ∧ openNorm L H h w = u) ∧
      (∀ w : Fixed (A := A) L, v.valuation L w = 1 → openNorm L H h w = 1 →
        ∃ a : Fixed (A := A) L, v.valuation L a = 1 ∧
          (w : A) = (st : G) • (a : A) * (a : A)⁻¹)

end
end LeanNTBench.ClassField


end NT0317Module6

/- Inlined from Common/ClassField/BasePValuation.lean (Common.ClassField.BasePValuation). -/
section NT0317Module7
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Construct the indexed valuations from the single base valuation in the source. -/
namespace LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The single Henselian valuation specified in Neukirch IV.5 Exercise 2.
Relative valuations are derived below, not additional input. -/
structure BasePValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : Fixed (A := A) (⊤ : OpenSubgroup G) →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation a = Multiplicative.ofAdd (m : ZP P) * (valuation b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation b) ^ residueDegree d H)

variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem residueDegree_ne_zero (hd : Function.Surjective d) (H : OpenSubgroup G) :
    residueDegree d H ≠ 0 := by
  exact ne_zero_of_dvd_ne_zero H.toSubgroup.index_ne_zero_of_finite
    (H.toSubgroup.index_map_dvd hd)

theorem zp_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : Multiplicative (ZP P) => x ^ n) := by
  exact pow_left_injective hn

@[simp] theorem openNorm_self (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    openNorm H H le_rfl a = a := by
  have hs : H.toSubgroup.subgroupOf H.toSubgroup = ⊤ := by ext x; simp
  letI : Finite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; infer_instance
  letI := Fintype.ofFinite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup H.toSubgroup le_rfl a = a.val
  unfold normValue
  haveI : Subsingleton (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; exact QuotientGroup.subsingleton_quotient_top
  trans cosetAction G A H.toSubgroup H.toSubgroup le_rfl a (QuotientGroup.mk (1 : H))
  · exact Fintype.prod_subsingleton _ _
  · change (1 : G) • (a : A) = a
    exact one_smul G _

namespace BasePValuation
variable (v : BasePValuation (A := A) P d)

theorem exists_normalized (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    ∃ x : Multiplicative (ZP P), x ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) := by
  have h : v.valuation (openNorm H ⊤ le_top a) ∈
      Set.range ((v.valuation).comp (openNorm H ⊤ le_top)) := ⟨a, rfl⟩
  rw [v.norm_image] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨v.valuation b, hb⟩

/-- Division of the base valuation of the norm by the actual residue degree. -/
def normalizedValue (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    Multiplicative (ZP P) := (v.exists_normalized H a).choose

theorem normalizedValue_spec (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    v.normalizedValue H a ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) :=
  (v.exists_normalized H a).choose_spec

/-- The relative valuation is a homomorphism by uniqueness of division. -/
def normalizedHom (hd : Function.Surjective d) (H : OpenSubgroup G) :
    Fixed (A := A) H →* Multiplicative (ZP P) where
  toFun := v.normalizedValue H
  map_one' := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    simp [v.normalizedValue_spec]
  map_mul' a b := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    dsimp only
    rw [mul_pow, v.normalizedValue_spec, v.normalizedValue_spec,
      v.normalizedValue_spec, map_mul, map_mul]

@[simp] theorem normalizedHom_top (hd : Function.Surjective d)
    (a : Fixed (A := A) (⊤ : OpenSubgroup G)) :
    v.normalizedHom hd ⊤ a = v.valuation a := by
  have hf : residueDegree d (⊤ : OpenSubgroup G) = 1 := by
    unfold residueDegree
    have hmap : (⊤ : Subgroup G).map d = ⊤ := Subgroup.map_top_of_surjective d hd
    rw [show (⊤ : OpenSubgroup G).toSubgroup = ⊤ from rfl, hmap]
    exact Subgroup.index_top
  have h := v.normalizedValue_spec ⊤ a
  simpa [hf, normalizedHom] using h

/-- Construct every indexed valuation from the single valuation in the book. -/
def toPValuation (hd : Function.Surjective d) : PValuation (A := A) P d where
  valuation := v.normalizedHom hd
  integers := by simpa using v.integers
  mod_integers := by simpa using v.mod_integers
  norm_image H := by
    simpa only [MonoidHom.coe_comp, Function.comp_def, normalizedHom_top] using v.norm_image H
  normalized H a := by
    simpa only [normalizedHom_top] using v.normalizedValue_spec H a

end BasePValuation
end
end LeanNTBench.ClassField


end NT0317Module7

/- Inlined from Common/ClassField/UnramifiedExtension.lean (Common.ClassField.UnramifiedExtension). -/
section NT0317Module8
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Statement objects for Neukirch IV.5 Exercise 1 (Dwork's theorem).
The units in the maximal unramified extension are the union of the units
in its finite subextensions (IV.4, p. 289). The norm between two maximal
unramified extensions is the actual finite coset product, even though their
absolute subgroups need not be open. No reciprocity identity is assumed.
-/

namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))

/-- The subgroup fixing the maximal unramified extension of the field H. -/
def unramifiedSubgroup (H : OpenSubgroup G) : Subgroup G :=
  H.toSubgroup ⊓ d.ker

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem unramifiedSubgroup_mono {L H : OpenSubgroup G} (h : L ≤ H) :
    unramifiedSubgroup d L ≤ unramifiedSubgroup d H :=
  inf_le_inf_right _ h

/-- Finiteness needed to define the relative norm; the two subgroups
themselves are usually not open. -/
theorem unramified_quotient_finite (L H : OpenSubgroup G) :
    Finite (unramifiedSubgroup d H ⧸
      (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H)) := by
  have heq : (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H) =
      L.toSubgroup.subgroupOf (unramifiedSubgroup d H) := by
    ext x
    change ((x : G) ∈ L ∧ d (x : G) = 1) ↔ (x : G) ∈ L
    exact and_iff_left x.property.2
  rw [heq]
  letI : L.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

/-- The actual norm from the maximal unramified extension of L to that of H. -/
def unramifiedNorm (L H : OpenSubgroup G) (h : L ≤ H) :
    fixedSubgroup G A (unramifiedSubgroup d L) →*
      fixedSubgroup G A (unramifiedSubgroup d H) :=
  letI := unramified_quotient_finite d L H
  relativeNorm G A (unramifiedSubgroup d H) (unramifiedSubgroup d L)
    (unramifiedSubgroup_mono d h)

/-- Membership in the union of finite unramified unit groups. Relative
valuations are constructed from the single Henselian base valuation.
This is the source's direct-limit definition, not a freely chosen valuation
on an infinite extension. -/
def IsUnramifiedUnit (v : BasePValuation (A := A) P d)
    (hd : Function.Surjective d) (H : OpenSubgroup G)
    (y : fixedSubgroup G A (unramifiedSubgroup d H)) : Prop :=
  ∃ (S : OpenSubgroup G), S ≤ H ∧ unramifiedSubgroup d H ≤ S.toSubgroup ∧
    ∃ u : Fixed (A := A) S,
      (u : A) = (y : A) ∧ v.normalizedHom hd S u = 1

end
end LeanNTBench.ClassField


end NT0317Module8

/- Inlined from Common/ClassField/Microprime.lean (Common.ClassField.Microprime). -/
section NT0317Module9
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Microprimes and norm quotients in Neukirch IV.4 Exercise 1 and IV.5
Exercise 3 (pp. 290, 299). Only objects, maps and defining predicates are
introduced here; existence of the reciprocity mapping is an exercise target. -/
namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Positive integral degree relative to K. -/
def IsPositiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  s ∈ H ∧ residueDegree d H ≠ 0 ∧
    ∃ n : ℕ, 0 < n ∧ d s = Multiplicative.ofAdd
      ((n * residueDegree d H : ℕ) : ZP Set.univ)

/-- A Frobenius that is not a proper positive power of another Frobenius. -/
def IsPrimitiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  IsPositiveFrobenius d H s ∧
    ¬ ∃ t : G, IsPositiveFrobenius d H t ∧ ∃ n : ℕ, 1 < n ∧ s = t ^ n

def conjugacyClassIn (H : OpenSubgroup G) (s : G) : Set G :=
  (fun t => t * s * t⁻¹) '' (H : Set G)

/-- The spectrum consists of actual conjugacy classes of primitive Frobenii. -/
def Microprime (d : G →* Multiplicative (ZP Set.univ)) (H : OpenSubgroup G) :=
  {P : Set G // ∃ s, IsPrimitiveFrobenius d H s ∧ P = conjugacyClassIn H s}

def MicroprimeLiesOver {d : G →* Multiplicative (ZP Set.univ)}
    {L H : OpenSubgroup G} (P : Microprime d L) (Q : Microprime d H) : Prop :=
  ∃ s ∈ P.val, ∃ t ∈ Q.val, ∃ n : ℕ, 0 < n ∧ s = t ^ n

/-- The assumption on closed abelian subgroups in IV.4 Exercise 1,
where the spectrum and its restriction mapping are introduced. -/
def ClosedAbelianSubgroupsProcyclic (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) →
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
    ∃ s ∈ H, closure ((Subgroup.zpowers s : Subgroup G) : Set G) = (H : Set G)

/-- N_{kbar/K} A_{kbar}: the intersection of actual finite-extension norm images. -/
def absoluteNormSubgroup (H : OpenSubgroup G) : Subgroup (Fixed (A := A) H) :=
  ⨅ L : {L : OpenSubgroup G // L ≤ H}, (openNorm L.val H L.property).range

/-- The raw quotient. Its canonical map to the completion below need not be
surjective without an additional completeness theorem. -/
abbrev RawAbsoluteNormQuotient (H : OpenSubgroup G) :=
  Fixed (A := A) H ⧸ absoluteNormSubgroup (A := A) H

/-- A finite collection of extensions of `H`. -/
abbrev NormLevels (H : OpenSubgroup G) := {L : OpenSubgroup G // L ≤ H}

/-- Intersect the genuine norm images at a finite collection of levels. -/
def finiteNormSubgroup (H : OpenSubgroup G) (S : Finset (NormLevels H)) :
    Subgroup (Fixed (A := A) H) where
  carrier := {a | ∀ L ∈ S, a ∈ (openNorm L.val H L.property).range}
  one_mem' := by intro L _; exact Subgroup.one_mem _
  mul_mem' := by
    intro a b ha hb L hL
    exact Subgroup.mul_mem _ (ha L hL) (hb L hL)
  inv_mem' := by
    intro a ha L hL
    exact Subgroup.inv_mem _ (ha L hL)

abbrev FiniteNormQuotient (H : OpenSubgroup G) (S : Finset (NormLevels H)) :=
  Fixed (A := A) H ⧸ finiteNormSubgroup (A := A) H S

/-- Forget some finite norm congruences. -/
def finiteNormTransition (H : OpenSubgroup G)
    (T S : Finset (NormLevels H)) (hTS : T ⊆ S) :
    FiniteNormQuotient (A := A) H S →* FiniteNormQuotient (A := A) H T :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro a ha L hL
    exact ha L (hTS hL))

/-- The canonical inverse limit over finite collections of actual norm
images. Compatibility is data about coordinates, not an assumed theorem
identifying the limit with the raw quotient. -/
structure CompletedNormQuotient (H : OpenSubgroup G) where
  coord : ∀ S : Finset (NormLevels H), FiniteNormQuotient (A := A) H S
  compatible : ∀ (T S : Finset (NormLevels H)) (hTS : T ⊆ S),
    finiteNormTransition (A := A) H T S hTS (coord S) = coord T

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Compatible families are equal when every coordinate is equal. -/
theorem CompletedNormQuotient.ext {H : OpenSubgroup G}
    {x y : CompletedNormQuotient (A := A) H}
    (h : ∀ S, x.coord S = y.coord S) : x = y := by
  cases x with
  | mk cx hx =>
    cases y with
    | mk cy hy =>
      have hc : cx = cy := funext h
      subst cy
      rfl

/-- The inverse limit carries its pointwise commutative group law. -/
instance (H : OpenSubgroup G) : CommGroup (CompletedNormQuotient (A := A) H) where
  one := ⟨fun _ => 1, by intros; simp⟩
  mul x y := ⟨fun S => x.coord S * y.coord S, by
    intro T S hTS
    simp [map_mul, x.compatible T S hTS, y.compatible T S hTS]⟩
  inv x := ⟨fun S => (x.coord S)⁻¹, by
    intro T S hTS
    simp [map_inv, x.compatible T S hTS]⟩
  mul_assoc x y z := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_assoc _ _ _
  one_mul x := by
    apply CompletedNormQuotient.ext
    intro S
    exact one_mul _
  mul_one x := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_one _
  inv_mul_cancel x := by
    apply CompletedNormQuotient.ext
    intro S
    exact inv_mul_cancel _
  mul_comm x y := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_comm _ _

/-- An actual fixed element defines compatible finite norm classes. -/
def absoluteNormCompletionOfFixed (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    CompletedNormQuotient (A := A) H where
  coord _ := QuotientGroup.mk a
  compatible T S hTS := by
    simp [finiteNormTransition]

/-- The canonical comparison from the raw quotient to its finite-norm
completion. No surjectivity claim is built into this map. -/
def rawToNormCompletion (H : OpenSubgroup G) :
    RawAbsoluteNormQuotient (A := A) H → CompletedNormQuotient (A := A) H :=
  fun x => Quotient.liftOn' x (fun a => absoluteNormCompletionOfFixed H a) (by
      intro a b hab
      have hcoord : ∀ S : Finset (NormLevels H),
          (absoluteNormCompletionOfFixed H a).coord S =
            (absoluteNormCompletionOfFixed H b).coord S := by
        intro S
        change (QuotientGroup.mk a : FiniteNormQuotient (A := A) H S) =
          QuotientGroup.mk b
        exact QuotientGroup.eq.mpr (by
        change a⁻¹ * b ∈ finiteNormSubgroup H S
        intro L hL
        have hmem : a⁻¹ * b ∈ absoluteNormSubgroup (A := A) H :=
          QuotientGroup.leftRel_apply.mp hab
        exact (show absoluteNormSubgroup (A := A) H ≤
          (openNorm L.val H L.property).range from
            iInf_le (fun L : NormLevels H => (openNorm L.val H L.property).range) L) hmem)
      exact CompletedNormQuotient.ext hcoord
    )

/-- Formula (5.2) at every finite Galois level. The fixed field Σ is taken
inside L-tilde, hence its subgroup contains L ∩ ker d. This is a predicate
on a proposed map, not an assumption that a reciprocity map exists. -/
def IsMicroprimeReciprocity (d : G →* Multiplicative (ZP Set.univ))
    (v : BasePValuation (A := A) Set.univ d) (hd : Function.Surjective d)
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H : OpenSubgroup G) (P : Microprime d H) (s : G),
    IsPrimitiveFrobenius d H s → P.val = conjugacyClassIn H s →
    ∀ (L : OpenSubgroup G) (hLH : L ≤ H),
      (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
      ∀ (S : OpenSubgroup G) (hSH : S ≤ H),
        closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d L : Subgroup G) : Set G) =
          (S : Set G) →
        ∀ π : Fixed (A := A) S,
          v.normalizedHom hd S π = Multiplicative.ofAdd (1 : ZP Set.univ) →
          (r H P).coord {⟨L, hLH⟩} = QuotientGroup.mk (openNorm S H hSH π)

/-- Norm compatibility with the residue-degree weight witnessed by
`s = t ^ n`. At each finite collection of base levels, a sufficiently
precise upstairs coordinate controls the norm of every representative. -/
def MicroprimeNormCompatible (d : G →* Multiplicative (ZP Set.univ))
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (P : Microprime d L) (Q : Microprime d H)
    (s : G), s ∈ P.val →
    ∀ (t : G), t ∈ Q.val →
    ∀ (n : ℕ), 0 < n → s = t ^ n →
    ∀ S : Finset (NormLevels H), ∃ T : Finset (NormLevels L),
      ∀ a : Fixed (A := A) L,
        (QuotientGroup.mk a : FiniteNormQuotient (A := A) L T) = (r L P).coord T →
        (QuotientGroup.mk (openNorm L H hLH a) : FiniteNormQuotient (A := A) H S) =
          ((r H Q).coord S) ^ n

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- At each finite cyclic open level, the norm quotient has the degree of the
extension, and every element of norm one is a cyclic coboundary. -/
def RawCyclicClassFieldAxiom : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (_hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal) (s : H),
    (∀ q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup,
      q ∈ Subgroup.zpowers (QuotientGroup.mk s)) →
    let N := (openNorm (A := A) L H hLH).range
    Finite (Fixed (A := A) H ⧸ N) ∧
      Nat.card (Fixed (A := A) H ⧸ N) =
        Nat.card (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ∧
      ∀ a : Fixed (A := A) L,
        openNorm (A := A) L H hLH a = 1 ↔
          ∃ b : Fixed (A := A) L, (a : A) = (s : G) • (b : A) * (b : A)⁻¹


end LeanNTBench.ClassField


end NT0317Module9

/- Inlined from Common/LocalClassField/TopologicalGeneration.lean (Common.LocalClassField.TopologicalGeneration). -/
section NT0317Module10
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# normalized degree and Frobenius theory: topological generation

This file contains the small amount of topological-generation theory used in
the construction of Frobenius fixed fields, next to its sole application.
-/

open Set
open scoped Topology Pointwise

universe NT0317univ10_u NT0317univ10_v

section

variable {G : Type NT0317univ10_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A set topologically generates a group when the closure of the abstract
subgroup it generates is the whole group. -/
def TopologicallyGenerates (X : Set G) : Prop :=
  (Subgroup.closure X).topologicalClosure = ⊤

/-- Topological generation is equivalently density of the generated abstract
subgroup. -/
theorem topologicallyGenerates_iff_dense {X : Set G} :
    TopologicallyGenerates (G := G) X ↔
      Dense ((Subgroup.closure X : Subgroup G) : Set G) := by
  rw [TopologicallyGenerates, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]

/-- The closed subgroup topologically generated by a set. -/
def closedSubgroupGenerated (X : Set G) : ClosedSubgroup G where
  toSubgroup := (Subgroup.closure X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

/-- The canonical family in the closed subgroup that it generates. -/
def closedSubgroupGeneratedMap {A : Type NT0317univ10_v} (φ : A → G) :
    A → (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G) :=
  fun a =>
    ⟨φ a, Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨a, rfl⟩)⟩

/-- The canonical family topologically generates its closed generated
subgroup. -/
theorem closedSubgroupGeneratedMap_topologicallyGenerates {A : Type NT0317univ10_v}
    (φ : A → G) :
    TopologicallyGenerates
      (G := (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G))
      (Set.range (closedSubgroupGeneratedMap (G := G) φ)) := by
  let K : ClosedSubgroup G := closedSubgroupGenerated (G := G) (Set.range φ)
  let φK : A → (K : Subgroup G) := closedSubgroupGeneratedMap (G := G) φ
  let L : Subgroup (K : Subgroup G) := Subgroup.closure (Set.range φK)
  have hmap :
      Subgroup.map (K : Subgroup G).subtype L =
        Subgroup.closure (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · rw [Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      change φ a ∈ Subgroup.map (K : Subgroup G).subtype L
      exact ⟨φK a, Subgroup.subset_closure ⟨a, rfl⟩, rfl⟩
  have himage :
      ((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))) =
        ((Subgroup.map (K : Subgroup G).subtype L : Subgroup G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
  rw [topologicallyGenerates_iff_dense, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp only [mem_univ]
  · intro _
    change y ∈ closure ((L : Subgroup K) : Set K)
    rw [closure_subtype]
    change (y : G) ∈
      closure
        (((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))))
    rw [himage, hmap]
    change (y : G) ∈
      ((Subgroup.closure (Set.range φ)).topologicalClosure : Set G)
    exact y.2

/-- Membership in a closed generated subgroup is preserved by a continuous
homomorphism after mapping the generating set. -/
theorem map_mem_closedSubgroupGenerated_image
    {H : Type NT0317univ10_v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (hy : y ∈ (closedSubgroupGenerated (G := G) X : Subgroup G)) :
    φ y ∈ (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H) := by
  let K : Subgroup G :=
    (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H).comap
      (φ : G →* H)
  have hX : X ⊆ K := by
    intro x hx
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨x, hx, rfl⟩)
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {x : G | φ x ∈
      (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H)}
    exact (closedSubgroupGenerated (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le (K := K)).2 hX) hKclosed) hy

/-- The singleton form of functoriality of closed topological generation. -/
theorem map_mem_closedSubgroupGenerated_singleton
    {H : Type NT0317univ10_v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (hy : y ∈
      (closedSubgroupGenerated (G := G) ({x} : Set G) : Subgroup G)) :
    φ y ∈
      (closedSubgroupGenerated (G := H) ({φ x} : Set H) : Subgroup H) := by
  simpa using
    (map_mem_closedSubgroupGenerated_image (G := G) (H := H) φ
      (X := ({x} : Set G)) hy)

/-- A dense image of the infinite cyclic group is topologically generated by
the image of `1`. -/
theorem topologicallyGenerates_singleton_of_denseRange_mint
    {H : Type NT0317univ10_v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : Multiplicative ℤ →* H) (hf : DenseRange f) :
    TopologicallyGenerates
      (G := H) ({f (Multiplicative.ofAdd 1)} : Set H) := by
  let g : H := f (Multiplicative.ofAdd 1)
  have hsubset :
      Set.range f ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hz : f n ∈ Subgroup.zpowers g := by
      have hEq : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [hEq]
      exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact Subgroup.le_topologicalClosure _
      (by simpa [g, Subgroup.zpowers_eq_closure] using hz)
  have hclosure :
      closure (Set.range f) ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) :=
    closure_minimal hsubset (Subgroup.isClosed_topologicalClosure _)
  rw [TopologicallyGenerates]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Set.range f) := by
    rw [hf.closure_range]
    simp only [mem_univ]
  exact hclosure hx'

/-- Topological generation pushes forward along a continuous surjective
homomorphism. -/
theorem topologicallyGenerates_image_of_continuousSurjective
    {H : Type NT0317univ10_v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (hfsurj : Function.Surjective f)
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates (G := H) (f '' X) := by
  have hmap :
      (Subgroup.closure X).map f = Subgroup.closure (f '' X) := by
    simpa using MonoidHom.map_closure f X
  have htop :
      ((Subgroup.closure X).map f).topologicalClosure = ⊤ := by
    exact DenseRange.topologicalClosure_map_subgroup
      (f := f) (hf := hf) (hf' := hfsurj.denseRange)
      (by simpa [TopologicallyGenerates] using hX)
  rw [TopologicallyGenerates, ← hmap]
  exact htop

/-- Topological generation descends to a quotient by a normal subgroup. -/
theorem topologicallyGenerates_quotient_image
    (N : Subgroup G) [N.Normal]
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates
      (G := G ⧸ N) ((QuotientGroup.mk' N) '' X) :=
  topologicallyGenerates_image_of_continuousSurjective
    (G := G) (H := G ⧸ N) (QuotientGroup.mk' N)
    continuous_quotient_mk' (QuotientGroup.mk'_surjective N) hX

end

end ClassFormation


end NT0317Module10

/- Inlined from Common/LocalClassField/ProfiniteIntegerCore.lean (Common.LocalClassField.ProfiniteIntegerCore). -/
section NT0317Module11
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# Profinite completion of the integers

We construct `ℤ̂` as the topological closure of the diagonal image of `ℤ`
inside the product of all positive cyclic quotients `ZMod n`.  This realizes
the canonical reduction maps and the dense integer embedding directly in
Mathlib.
-/

open scoped Topology

private structure ZHatIndex where
  modulus : ℕ
  positive : 0 < modulus

private instance (i : ZHatIndex) : NeZero i.modulus :=
  ⟨Nat.ne_of_gt i.positive⟩

private def zHatIndex (n : ℕ) (hn : 0 < n) : ZHatIndex :=
  ⟨n, hn⟩

private abbrev ZHatAmbient : Type 0 :=
  ∀ i : ZHatIndex, ZMod i.modulus

private def zHatDiagonal : ℤ →+* ZHatAmbient where
  toFun a i := (a : ZMod i.modulus)
  map_zero' := by
    funext i
    exact Int.cast_zero
  map_one' := by
    funext i
    exact Int.cast_one
  map_add' a b := by
    funext i
    exact Int.cast_add a b
  map_mul' a b := by
    funext i
    exact Int.cast_mul a b

private def zHatIntegerSubring : Subring ZHatAmbient :=
  zHatDiagonal.range

private abbrev ZHatClosureModel : Type 0 :=
  zHatIntegerSubring.topologicalClosure

/-- The profinite completion `ℤ̂ = lim ℤ/nℤ` over all positive moduli.

This is deliberately a `def`, rather than an `abbrev`: clients use the
reduction maps and the representation equivalence below instead of depending
on the closure subtype. -/
def ZHat : Type 0 :=
  ZHatClosureModel

/-- The closure model equips `ZHat` with its canonical commutative ring structure. -/
instance : CommRing ZHat := by
  change CommRing ZHatClosureModel
  infer_instance

/-- The closure model equips `ZHat` with its subspace topology. -/
instance : TopologicalSpace ZHat := by
  change TopologicalSpace ZHatClosureModel
  infer_instance

/-- Ring operations on `ZHat` are continuous for the closure-model topology. -/
instance : IsTopologicalRing ZHat := by
  change IsTopologicalRing ZHatClosureModel
  infer_instance

/-- The closure-model topology on `ZHat` is Hausdorff. -/
instance : T2Space ZHat := by
  change T2Space ZHatClosureModel
  infer_instance

/-- The profinite integer model is totally disconnected. -/
instance : TotallyDisconnectedSpace ZHat := by
  change TotallyDisconnectedSpace ZHatClosureModel
  infer_instance

/-- The profinite integer closure model is compact. -/
instance : CompactSpace ZHat :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure zHatIntegerSubring).isClosedEmbedding_subtypeVal

/-- `ZHat` as Mathlib's bundled profinite additive group. -/
def zHatProfiniteAddGrp : ProfiniteAddGrp :=
  ProfiniteAddGrp.of ZHat

/-- The multiplicative presentation of `ZHat` remains totally disconnected. -/
instance : TotallyDisconnectedSpace (Multiplicative ZHat) := by
  change TotallyDisconnectedSpace ZHat
  infer_instance

/-- The multiplicative presentation of `ZHat` as Mathlib's bundled profinite
group.  Its multiplication is addition in `ZHat`. -/
def zHatMulProfiniteGrp : ProfiniteGrp :=
  ProfiniteGrp.of (Multiplicative ZHat)

/-- The canonical continuous reduction `ℤ̂ → ℤ/nℤ`. -/
def zHatReduction (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ZHat (ZMod n) where
  toFun x := (show ZHatClosureModel from x).1 (zHatIndex n hn)
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous
      (fun x : ZHatClosureModel => x.1 (zHatIndex n hn))
    exact (continuous_apply (zHatIndex n hn)).comp continuous_subtype_val

/-- Reduction agrees with the ordinary integer cast.  This is the public
computation rule; it does not expose the closure model used to construct
`ZHat`. -/
@[simp] theorem zHatReduction_intCast (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn (a : ZHat) = (a : ZMod n) :=
  rfl

/-- Reduction modulo one sends every profinite integer to the unique residue class. -/
@[simp] theorem zHatReduction_one (n : ℕ) (hn : 0 < n) :
    zHatReduction n hn (1 : ZHat) = 1 := by
  simpa only [Int.cast_one] using zHatReduction_intCast n hn 1

namespace ZHat

/-- Profinite integers are determined by all positive-modulus reductions. -/
@[ext]
theorem ext {x y : ZHat}
    (h : ∀ n (hn : 0 < n), zHatReduction n hn x = zHatReduction n hn y) :
    x = y := by
  apply Subtype.ext
  funext i
  rcases i with ⟨n, hn⟩
  exact h n hn

end ZHat

/-- Reduction maps commute with reduction along a divisibility relation. -/
theorem zHatReduction_transition {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) (x : ZHat) :
    ZMod.castHom hmn (ZMod m) (zHatReduction n hn x) =
      zHatReduction m hm x := by
  let f : ZHatAmbient → ZMod m :=
    fun z => ZMod.castHom hmn (ZMod m) (z (zHatIndex n hn))
  let g : ZHatAmbient → ZMod m :=
    fun z => z (zHatIndex m hm)
  have hfg : Set.EqOn f g (zHatIntegerSubring : Set ZHatAmbient) := by
    rintro _ ⟨a, rfl⟩
    exact map_intCast (ZMod.castHom hmn (ZMod m)) a
  have hf : Continuous f :=
    continuous_of_discreteTopology.comp (continuous_apply (zHatIndex n hn))
  have hg : Continuous g :=
    continuous_apply (zHatIndex m hm)
  exact hfg.closure hf hg x.property

/-- The ordinary integers have dense image in their profinite completion. -/
theorem denseRange_intCast_zHat :
    DenseRange (Int.castRingHom ZHat) := by
  have hinclusion : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring)) := by
    apply (denseRange_inclusion_iff
      (Subring.le_topologicalClosure zHatIntegerSubring)).2
    change closure (zHatIntegerSubring : Set ZHatAmbient) ⊆
      closure (zHatIntegerSubring : Set ZHatAmbient)
    exact Set.Subset.rfl
  have hdiagonal : DenseRange zHatDiagonal.rangeRestrict :=
    zHatDiagonal.rangeRestrict_surjective.denseRange
  have hcomp : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
        zHatDiagonal.rangeRestrict) :=
    hinclusion.comp hdiagonal
      (continuous_inclusion
        (Subring.le_topologicalClosure zHatIntegerSubring))
  have heq :
      Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
          zHatDiagonal.rangeRestrict =
        (fun a : ℤ => Int.castRingHom ZHat a) := by
    funext a
    apply Subtype.ext
    funext i
    rfl
  rw [heq] at hcomp
  exact hcomp

/-- The element `1` topologically generates the additive profinite integers,
written multiplicatively. -/
theorem zHatOne_topologicallyGenerates :
    TopologicallyGenerates
      (G := Multiplicative ZHat)
      ({Multiplicative.ofAdd (1 : ZHat)} : Set (Multiplicative ZHat)) := by
  let f : Multiplicative ℤ →* Multiplicative ZHat :=
    AddMonoidHom.toMultiplicative (Int.castRingHom ZHat).toAddMonoidHom
  have hf : DenseRange f := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) from
        fun x => ⟨Multiplicative.toAdd x, rfl⟩).denseRange
    have hCast :
        DenseRange
          (Multiplicative.ofAdd ∘ fun a : ℤ => (a : ZHat)) :=
      hOfAdd.comp denseRange_intCast_zHat continuous_id
    have hToAdd :
        DenseRange (Multiplicative.toAdd : Multiplicative ℤ → ℤ) :=
      (show Function.Surjective
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) from
        fun a => ⟨Multiplicative.ofAdd a, rfl⟩).denseRange
    simpa [f, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  simpa [f] using
    (topologicallyGenerates_singleton_of_denseRange_mint f hf)

end ClassFormation


end NT0317Module11

/- Inlined from Common/ClassField/FrobeniusCharacter.lean (Common.ClassField.FrobeniusCharacter). -/
section NT0317Module12
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! The character of an unramified finite G-set cover induced by d.
This specifies the actual character; existence and bijectivity remain targets. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B.IV_6_common CategoryTheory
universe NT0317univ12_u
variable (G : Type NT0317univ12_u) [Group G] [TopologicalSpace G]

/-- A character on the deck group is induced by the normalized degree.
For σ in the base-point stabilizer, its degree modulo d(G_x) is the
base absolute residue degree times the character's residue class.
The natural representative of a ZMod class merely makes this formula
explicit; changing it by a multiple of f gives the same quotient class. -/
def IsInducedDegreeCharacter (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (χ : ↥(deck G f) →* Multiplicative (ZMod (inertiaDeg G d f x))) : Prop :=
  ∀ (ε : ↥(deck G f)) (σ : G), σ ∈ MulAction.stabilizer G (f.1 x) →
    ε.val x = σ • x →
    (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ dImg G d x) =
      QuotientAddGroup.mk (absoluteDegree G d (f.1 x) •
        ((Multiplicative.toAdd (χ ε)).val : ZHatModel))

end DegreeModulation
end LeanNTBench.ClassField


end NT0317Module12

/- Inlined from solutions/Neukirch_ANT_IV_6_Ex16.lean (solutions.Neukirch_ANT_IV_6_Ex16). -/
section NT0317Module13
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000



/- Proof-only profinite subgroup classification adapted from Naganori Yamaguchi,
Common/LocalClassField/ProfiniteInteger.lean, Apache-2.0. Inlined here. -/
set_option autoImplicit false

namespace NT0315Profinite
open ClassFormation

/-!
# normalized degree and Frobenius theory: the profinite integers

This file supplies the source-producing facts about `ℤ̂` used to normalize the
surjection in the opening datum of abstract valuation theory.  In particular,
multiplication by a positive integer identifies `ℤ̂` with the closed subgroup
`n ℤ̂`, which is the kernel of reduction modulo `n`.
-/

noncomputable section

/-- Distinct natural powers of the canonical positive generator of `ℤ̂` are
distinct.  This common exponent-uniqueness fact is independent of the later
reciprocity constructions that use it. -/
theorem proCIntegerOne_pow_nat_injective :
    Function.Injective (fun n : ℕ =>
      (Multiplicative.ofAdd (1 : ZHat)) ^ n) := by
  intro a b hab
  let m := a + b + 1
  have hm : 0 < m := by simp [m]
  have ha : a < m := by omega
  have hb : b < m := by omega
  have habAdd := congrArg Multiplicative.toAdd hab
  have habAdd' : a • (1 : ZHat) = b • (1 : ZHat) := by
    simpa using habAdd
  have habRed := congrArg (fun z : ZHat => zHatReduction m hm z) habAdd'
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  change zHatReduction m hm (a • (1 : ZHat)) =
      zHatReduction m hm (b • (1 : ZHat)) at habRed
  rw [map_nsmul, map_nsmul, hredOne] at habRed
  have hval := congrArg ZMod.val habRed
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

/-- Multiplication by `n` on the additive group of the profinite integers. -/
def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

/-- The defining evaluation formula for `zHatMulNat` is `zHatMulNat n x = n • x`. -/
@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl

private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv

/-- Multiplication by a positive integer is injective on `ℤ̂`. -/
theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj

/-- The image `n ℤ̂` is closed. -/
theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed

/-- Establishes the identity `zHatReduction n hn ((Int.castRingHom ZHat) a) = (a : ZMod n)`. -/
@[simp]
theorem zHatReduction_int (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn
        ((Int.castRingHom ZHat) a) =
      (a : ZMod n) :=
  rfl

/-- Reduction modulo a positive integer is onto. -/
theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

/--
Establishes the identity `zHatMulNat n ((Int.castRingHom ZHat) a) = (Int.castRingHom ZHat) ((n :
ℤ) * a)`.
-/
@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]

/-- The subgroup `n ℤ̂` is exactly the kernel of reduction modulo `n`. -/
theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure

/-- The additive index of `n ℤ̂` in `ℤ̂` is `n`. -/
theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

/-- Every additive subgroup of finite nonzero index in `ℤ̂` is the expected
principal subgroup.  Closedness is not needed: the quotient is abelian, so its
cardinality annihilates every quotient class, and comparison of indices forces
equality. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

/-- Index-explicit form of the classification of finite-index additive
subgroups of `ℤ̂`. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)

/-- A subgroup with finite quotient is the subgroup obtained by multiplying by
its index. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_finite_quotient
    (H : AddSubgroup ZHat) [Finite (ZHat ⧸ H)] :
    H = (zHatMulNat H.index).toAddMonoidHom.range :=
  zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    H.index_ne_zero_of_finite

/-- Multiplication by `n > 0` identifies `ℤ̂` continuously with its image. -/
noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- Division by `n` on the subgroup `n ℤ̂`. -/
noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm

/-- Establishes the identity `zHatMulNat n (zHatDivide n hn y) = y.1`. -/
@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)

/-- Establishes the identity `zHatDivide n hn ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x`. -/
@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x

end
end NT0315Profinite


namespace LeanNTBench.ClassField
noncomputable section

/-- Multiplication by a nonzero natural number has open range in the product
of all p-adic integer rings. -/
theorem zp_nsmul_range_isOpen (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP Set.univ => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP Set.univ => n • z) := by
    intro x hx
    let z : ZP Set.univ := fun p =>
      if hp : (p.1 : ℕ) ∣ n then
        Classical.choose (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      else
        Classical.choose (isUnit_iff_exists_inv.mp (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp)))) * x p
    refine ⟨z, funext fun p => ?_⟩
    by_cases hp : (p.1 : ℕ) ∣ n
    · have hz := Classical.choose_spec
        (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      simpa [z, hp, nsmul_eq_mul, mul_comm] using hz.symm
    · have hu : IsUnit (n : ℤ_[p.1.1]) := by
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp))
      change (n : ℤ_[p.1.1]) * z p = x p
      rw [show z p = Classical.choose (isUnit_iff_exists_inv.mp hu) * x p by simp [z, hp]]
      rw [← mul_assoc, (Classical.choose_spec (isUnit_iff_exists_inv.mp hu)), one_mul]
  have hzero : (0 : ZP Set.univ) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP Set.univ) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

end
end LeanNTBench.ClassField



namespace LeanNTBench.ClassField
noncomputable section

theorem zp_finite_approximation (s : Finset {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (k : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, ℕ)
    (x : ZP Set.univ) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ p.1.2.ne_zero
  have hcop : (s : Set _).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes p.1.2 q.1.2).mpr (fun heq =>
      hpq (Subtype.ext (Subtype.ext heq)))
  let a := Nat.chineseRemainderOfFinset b m s hm hcop
  refine ⟨a.1, ?_⟩
  intro p hp
  have hmod := a.2 p hp
  simp only [m, b] at hmod
  have hcast : (a.1 : ZMod (p.1.1 ^ k p)) = ((x p).appr (k p) : ZMod (p.1.1 ^ k p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [PadicInt.toZModPow, PadicInt.toZModHom] using hcast

private theorem padic_congruence_mem_open
    (p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (x : ℤ_[p.1.1]) (U : Set ℤ_[p.1.1])
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k x → y ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
  refine ⟨k, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]


/-- The ordinary nonnegative integers are dense in the product of all p-adic
integer rings. The simultaneous approximation is the finite Chinese remainder
theorem, with no imposed compatibility between different primes. -/
theorem zp_nat_diagonal_dense :
    DenseRange (fun n : ℕ => (n : ZP Set.univ)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation s k x
  refine ⟨(a : ZP Set.univ), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

theorem zp_diagonal_multiples_closure (n : ℕ) :
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
      Set.range (fun z : ZP Set.univ => n • z) := by
  let f : ZP Set.univ → ZP Set.univ := fun z => n • z
  have hf : Continuous f := continuous_nsmul n
  have hclosed : IsClosedMap f := hf.isClosedMap
  calc
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
        closure (f '' Set.range (fun k : ℕ => (k : ZP Set.univ))) := by
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨(k : ZP Set.univ), ⟨k, rfl⟩, by simp [f, nsmul_eq_mul]⟩
          · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, by simp [f, nsmul_eq_mul]⟩
    _ = f '' closure (Set.range (fun k : ℕ => (k : ZP Set.univ))) :=
      hclosed.closure_image_eq_of_continuous hf _
    _ = Set.range f := by rw [zp_nat_diagonal_dense.closure_range]; simp

theorem zp_degree_isOpenMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IsOpenMap d :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (IsQuotientMap.of_surjective_continuous hd_surj hd_cont)).isOpenMap

private theorem zpowers_kernel_closure_contains_degree_preimage
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (hs : s ∈ M) :
    (M : Set G) ∩ d ⁻¹' closure (Set.range (fun k : ℤ => d (s ^ k))) ⊆
      closure ((Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
  intro g hg
  have hgc : g ∈ closure (d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    (zp_degree_isOpenMap d hd_cont hd_surj).preimage_closure_subset_closure_preimage hg.2
  have hgi : g ∈ closure ((M : Set G) ∩ d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    by simpa only [Set.inter_comm] using M.isOpen.closure_inter ⟨hgc, hg.1⟩
  apply (closure_mono ?_) hgi
  rintro x ⟨hxM, k, hk⟩
  have hspow : s ^ k ∈ M.toSubgroup := M.toSubgroup.zpow_mem hs k
  have hker : x * (s ^ k)⁻¹ ∈ d.ker := by
    change d (x * (s ^ k)⁻¹) = 1
    rw [map_mul, map_inv, ← hk, mul_inv_cancel]
  have hMker : x * (s ^ k)⁻¹ ∈ M.toSubgroup ⊓ d.ker :=
    ⟨M.toSubgroup.mul_mem hxM (M.toSubgroup.inv_mem hspow), hker⟩
  have hsup : (x * (s ^ k)⁻¹) * s ^ k ∈
      Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) :=
    (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).mul_mem
      ((le_sup_right : M.toSubgroup ⊓ d.ker ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)) hMker)
      ((le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker))
        (Subgroup.zpow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) k))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hsup

theorem zpowers_unramified_closure_isOpen
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ M)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP Set.univ)) :
    IsOpen (closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d M : Subgroup G) : Set G)) := by
  let K : Subgroup G :=
    (Subgroup.zpowers s ⊔ unramifiedSubgroup d M).topologicalClosure
  let t : G := s ^ q
  have hdt : d t = Multiplicative.ofAdd (q * n : ZP Set.univ) := by
    dsimp [t]
    rw [map_pow, hds]
    change Multiplicative.ofAdd (q • (n : ZP Set.univ)) =
      Multiplicative.ofAdd (q * n : ZP Set.univ)
    simp [nsmul_eq_mul]
  have hqn : q * n ≠ 0 := mul_ne_zero hq hn
  have hrange : Set.range
      (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z)) ⊆
      closure (Set.range (fun k : ℤ => d (t ^ k))) := by
    have hsmall : Set.range
        (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)) ⊆
        Set.range (fun k : ℤ => d (t ^ k)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      change d (t ^ (k : ℤ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      rw [zpow_natCast, map_pow, hdt]
      change Multiplicative.ofAdd (k • (q * n : ZP Set.univ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      simp [nsmul_eq_mul, mul_comm]
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : Multiplicative.ofAdd ((q * n) • z) ∈
        closure (Set.range
          (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ))) := by
      change (q * n) • z ∈ closure
        (Set.range (fun k : ℕ => ((q * n) * k : ZP Set.univ)))
      convert (show (q * n) • z ∈
        Set.range (fun w : ZP Set.univ => (q * n) • w) from ⟨z, rfl⟩) using 1
      simpa only [Nat.cast_mul, mul_assoc] using
        zp_diagonal_multiples_closure (q * n)
    exact closure_mono hsmall hz
  have hpre0 : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆
      closure ((Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
    intro g hg
    exact zpowers_kernel_closure_contains_degree_preimage d hd_cont hd_surj M t
      (by simpa [t] using hsq) ⟨hg.1, hrange hg.2⟩
  have hauxle : Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) ≤
      Subgroup.zpowers s ⊔ unramifiedSubgroup d M := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      exact (le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ unramifiedSubgroup d M)
        (Subgroup.pow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) q)
    · exact le_sup_right
  have hpre : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆ (K : Set G) := by
    exact hpre0.trans (closure_mono hauxle)
  have hopenpre : IsOpen ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    have hopen : IsOpen (Set.range
        (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) :=
      zp_nsmul_range_isOpen (q * n) hqn
    exact M.isOpen.inter (hopen.preimage hd_cont)
  have hone : (1 : G) ∈ ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    refine ⟨M.one_mem, ⟨0, ?_⟩⟩
    simp
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_of_mem_nhds K
      (Filter.mem_of_superset (hopenpre.mem_nhds hone) hpre)
  simpa [K, Subgroup.topologicalClosure_coe] using hKopen

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField
noncomputable section

open scoped Topology

private def zHatReductionRing (n : ℕ) (hn : 0 < n) :
    ClassFormation.ZHat →+* ZMod n where
  toFun := ClassFormation.zHatReduction n hn
  map_zero' := by rfl
  map_one' := ClassFormation.zHatReduction_one n hn
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

private def zHatToPadic (p : Nat.Primes) :
    ClassFormation.ZHat →+* ℤ_[p.1] := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  let f : (k : ℕ) → ClassFormation.ZHat →+* ZMod (p.1 ^ k) :=
    fun k => zHatReductionRing (p.1 ^ k) (pow_pos p.2.pos k)
  have hcompat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow p.1 hk) (ZMod (p.1 ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    ext x
    exact ClassFormation.zHatReduction_transition
      (pow_pos p.2.pos k1) (pow_pos p.2.pos k2) (pow_dvd_pow p.1 hk) x
  exact PadicInt.lift hcompat

private theorem zHatToPadic_spec (p : Nat.Primes) (k : ℕ) (x : ClassFormation.ZHat) :
    PadicInt.toZModPow k (zHatToPadic p x) =
      ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  unfold zHatToPadic
  simp only
  rw [← RingHom.comp_apply, PadicInt.lift_spec]
  rfl

private theorem zHatToPadic_intCast (p : Nat.Primes) (a : ℤ) :
    zHatToPadic p (a : ClassFormation.ZHat) = (a : ℤ_[p.1]) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [zHatToPadic_spec, ClassFormation.zHatReduction_intCast]
  exact (map_intCast (PadicInt.toZModPow (p := p.1) k) a).symm

private def zHatToZP : ClassFormation.ZHat →+* ZP Set.univ :=
  Pi.ringHom (fun p => zHatToPadic p.1)

@[simp] private theorem zHatToZP_intCast (a : ℤ) :
    zHatToZP (a : ClassFormation.ZHat) = (a : ZP Set.univ) := by
  funext p
  exact zHatToPadic_intCast p.1 a

private theorem zHatToPadic_continuous (p : Nat.Primes) :
    Continuous (zHatToPadic p) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply continuous_of_continuousAt_zero (zHatToPadic p).toAddMonoidHom
  rw [ContinuousAt]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1 hε
  let U : Set ClassFormation.ZHat :=
    {x | ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x = 0}
  have hU : U ∈ 𝓝 (0 : ClassFormation.ZHat) := by
    exact ((isOpen_discrete ({0} : Set (ZMod (p.1 ^ k)))).preimage
      (ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k)).continuous).mem_nhds
      (by simp)
  filter_upwards [hU] with x hx
  have hz : PadicInt.toZModPow k (zHatToPadic p x) = 0 := by
    rw [zHatToPadic_spec]
    exact hx
  have hn : ‖zHatToPadic p x‖ ≤ (p.1 : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker]
    exact hz
  simpa [dist_eq_norm] using lt_of_le_of_lt hn hk

private theorem zHatToZP_continuous : Continuous zHatToZP := by
  apply continuous_pi
  intro p
  exact zHatToPadic_continuous p.1

private theorem zHatToZP_surjective : Function.Surjective zHatToZP := by
  have hclosed : IsClosed (Set.range zHatToZP) :=
    by simpa only [Set.image_univ] using
      zHatToZP_continuous.isClosedMap _ isClosed_univ
  have hincl : Set.range (fun n : ℕ => (n : ZP Set.univ)) ⊆
      Set.range zHatToZP := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ClassFormation.ZHat), by simp⟩
  have hall : Set.range zHatToZP = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    calc
      Set.univ = closure (Set.range (fun n : ℕ => (n : ZP Set.univ))) :=
        zp_nat_diagonal_dense.closure_range.symm
      _ ⊆ closure (Set.range zHatToZP) := closure_mono hincl
      _ = Set.range zHatToZP := hclosed.closure_eq
  exact Set.range_eq_univ.mp hall

private theorem zHatReduction_crt (n : ℕ) (hn : 0 < n)
    (p : n.primeFactors) (x : ClassFormation.ZHat) :
    ZMod.equivPi n (Nat.ne_of_gt hn) (ClassFormation.zHatReduction n hn x) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x := by
  let f : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn x) p
  let g : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x
  have hf : Continuous f := by
    have h : Continuous (fun z : ZMod n => ZMod.equivPi n (Nat.ne_of_gt hn) z p) :=
      continuous_of_discreteTopology
    exact h.comp (ClassFormation.zHatReduction n hn).continuous
  have hg : Continuous g :=
    (ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)).continuous
  have hcast : Set.EqOn f g (Set.range (Int.castRingHom ClassFormation.ZHat)) := by
    rintro _ ⟨a, rfl⟩
    change ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn (a : ClassFormation.ZHat)) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) (a : ClassFormation.ZHat)
    rw [ClassFormation.zHatReduction_intCast,
      ClassFormation.zHatReduction_intCast]
    exact congrFun (map_intCast (ZMod.equivPi n (Nat.ne_of_gt hn)).toRingHom a) p
  have h := hcast.closure hf hg
    (show x ∈ closure (Set.range (Int.castRingHom ClassFormation.ZHat)) by
      rw [ClassFormation.denseRange_intCast_zHat.closure_range]
      trivial)
  exact h

private theorem zHatToZP_injective : Function.Injective zHatToZP := by
  intro x y hxy
  apply ClassFormation.ZHat.ext
  intro n hn
  apply (ZMod.equivPi n (Nat.ne_of_gt hn)).injective
  funext p
  let pp : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
  have hcoord : zHatToPadic pp x = zHatToPadic pp y :=
    congrFun hxy ⟨pp, Set.mem_univ pp⟩
  have hmod := congrArg (PadicInt.toZModPow (n.factorization p.1)) hcoord
  rw [zHatToPadic_spec, zHatToPadic_spec] at hmod
  rw [zHatReduction_crt n hn p x, zHatReduction_crt n hn p y]
  exact hmod

/-- The actual equivalence between the all-moduli closure and the product of
p-adic integer rings. -/
def zpZHatEquiv : ZP Set.univ ≃ₜ+ ClassFormation.ZHat := by
  let e : ClassFormation.ZHat ≃ ZP Set.univ :=
    Equiv.ofBijective zHatToZP ⟨zHatToZP_injective, zHatToZP_surjective⟩
  let eadd : ClassFormation.ZHat ≃+ ZP Set.univ :=
    { e with map_add' := fun x y => map_add zHatToZP x y }
  have hecont : Continuous (e : ClassFormation.ZHat → ZP Set.univ) :=
    zHatToZP_continuous
  have heinv : Continuous eadd.symm := by
    change Continuous e.symm
    exact hecont.continuous_symm_of_equiv_compact_to_t2
  let econt : ClassFormation.ZHat ≃ₜ+ ZP Set.univ :=
    { eadd with
      continuous_toFun := zHatToZP_continuous
      continuous_invFun := heinv }
  exact econt.symm

@[simp] theorem zpZHatEquiv_intCast (a : ℤ) :
    zpZHatEquiv (a : ZP Set.univ) = (a : ClassFormation.ZHat) := by
  apply zpZHatEquiv.symm.injective
  simp only [ContinuousAddEquiv.symm_apply_apply]
  change (a : ZP Set.univ) = zHatToZP (a : ClassFormation.ZHat)
  simp

/-- Multiplicative presentation used by the degree datum. -/
def zpZHatMulEquiv : Multiplicative (ZP Set.univ) ≃ₜ*
    Multiplicative ClassFormation.ZHat := by
  let e := zpZHatEquiv.toAddEquiv.toMultiplicative
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact continuous_ofAdd.comp (zpZHatEquiv.continuous.comp continuous_toAdd)
  · exact continuous_ofAdd.comp (zpZHatEquiv.symm.continuous.comp continuous_toAdd)

@[simp] theorem zpZHatMulEquiv_intCast (a : ℤ) :
    zpZHatMulEquiv (Multiplicative.ofAdd (a : ZP Set.univ)) =
      Multiplicative.ofAdd (a : ClassFormation.ZHat) := by
  exact congrArg Multiplicative.ofAdd (zpZHatEquiv_intCast a)

end
end LeanNTBench.ClassField


namespace NT0315ZHatClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open ClassFormation
noncomputable section

def modelZPEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

def modelZHatEquiv : ZHatModel ≃+ ZHat :=
  modelZPEquiv.trans zpZHatEquiv.toAddEquiv

theorem modelZHatEquiv_intCast (a : ℤ) :
    modelZHatEquiv (a : ZHatModel) = (a : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (a : ZHatModel)) = (a : ZHat)
  have h : modelZPEquiv (a : ZHatModel) = (a : ZP Set.univ) := by
    funext p
    rfl
  rw [h, zpZHatEquiv_intCast]

theorem modelZHatEquiv_nsmul (n : ℕ) (z : ZHatModel) :
    modelZHatEquiv (n • z) = n • modelZHatEquiv z :=
  map_nsmul modelZHatEquiv n z

def modelMul (n : ℕ) : ZHatModel →+ ZHatModel :=
  n • AddMonoidHom.id ZHatModel

theorem modelMul_apply (n : ℕ) (z : ZHatModel) : modelMul n z = n • z :=
  rfl

theorem subgroup_eq_mul_range (H : AddSubgroup ZHatModel)
    (hH : H.index ≠ 0) : H = (modelMul H.index).range := by
  let E := modelZHatEquiv
  have hidx : (H.map E.toAddMonoidHom).index = H.index :=
    H.index_map_equiv E
  have hclass := NT0315Profinite.zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H.map E.toAddMonoidHom) (by rw [hidx]; exact hH)
  rw [hidx] at hclass
  ext z
  constructor
  · intro hz
    have hzE : E z ∈ H.map E.toAddMonoidHom := ⟨z, hz, rfl⟩
    rw [hclass] at hzE
    obtain ⟨w, hw⟩ := hzE
    refine ⟨E.symm w, ?_⟩
    change NT0315Profinite.zHatMulNat H.index w = E z at hw
    change H.index • E.symm w = z
    apply E.injective
    rw [map_nsmul, E.apply_symm_apply]
    exact hw
  · rintro ⟨w, hw⟩
    have hwE : E z ∈ H.map E.toAddMonoidHom := by
      rw [hclass]
      refine ⟨E w, ?_⟩
      change H.index • w = z at hw
      change NT0315Profinite.zHatMulNat H.index (E w) = E z
      rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
      exact congrArg E hw
    obtain ⟨NT0317univ13_v, hv, hEq⟩ := hwE
    exact E.injective hEq ▸ hv

def divideB (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    B →+ ZHat := by
  let E := modelZHatEquiv
  let n := B.index
  let f : B →+ ZHat := E.toAddMonoidHom.comp B.subtype
  have hf (b : B) : f b ∈ (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range := by
    have hmem : b.1 ∈ (modelMul B.index).range :=
      (subgroup_eq_mul_range B hB).le b.2
    obtain ⟨w, hw⟩ := hmem
    refine ⟨E w, ?_⟩
    change n • w = b.1 at hw
    change NT0315Profinite.zHatMulNat n (E w) = E b.1
    rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
    exact congrArg E hw
  exact (NT0315Profinite.zHatDivide n (Nat.pos_of_ne_zero hB)).toAddMonoidHom.comp
    (f.codRestrict (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range hf)

theorem divideB_spec (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (b : B) : NT0315Profinite.zHatMulNat B.index (divideB B hB b) = modelZHatEquiv b.1 := by
  unfold divideB
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply,
    AddSubgroup.subtype_apply]
  exact NT0315Profinite.zHatMulNat_zHatDivide _ _ _

theorem divideB_surjective (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    Function.Surjective (divideB B hB) := by
  intro z
  let w : ZHatModel := modelZHatEquiv.symm z
  have hw : B.index • w ∈ B := by
    exact (subgroup_eq_mul_range B hB).symm.le ⟨w, rfl⟩
  let b : B := ⟨B.index • w, hw⟩
  refine ⟨b, ?_⟩
  apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
  rw [divideB_spec]
  change modelZHatEquiv (B.index • w) = NT0315Profinite.zHatMulNat B.index z
  rw [map_nsmul, NT0315Profinite.zHatMulNat_apply]
  simp [w]

def reduceB (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : B →+ ZMod (A.relIndex B) :=
  (zHatReduction (A.relIndex B) (Nat.pos_of_ne_zero hf)).toAddMonoidHom.comp
    (divideB B hB)

theorem reduceB_surjective (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : Function.Surjective (reduceB A B hB hf) := by
  exact (NT0315Profinite.zHatReduction_surjective _ (Nat.pos_of_ne_zero hf)).comp
    (divideB_surjective B hB)

theorem reduceB_ker (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (reduceB A B hB hf).ker = A.comap B.subtype := by
  let n := B.index
  let f := A.relIndex B
  have hAindex : A.index = f * n := (AddSubgroup.relIndex_mul_index hAB).symm
  have hA : A.index ≠ 0 := by rw [hAindex]; exact mul_ne_zero hf hB
  have hclassA := subgroup_eq_mul_range A hA
  ext b
  constructor
  · intro hb
    have hred : zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0 := hb
    have hmem : divideB B hB b ∈ (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
      rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
      exact hred
    obtain ⟨w, hw⟩ := hmem
    have hEb : modelZHatEquiv b.1 = (f * n) • w := by
      rw [← divideB_spec B hB b, ← hw]
      change n • (f • w) = (f * n) • w
      rw [smul_smul, mul_comm]
    have hbVal : b.1 = A.index • modelZHatEquiv.symm w := by
      apply modelZHatEquiv.injective
      rw [hAindex, map_nsmul, modelZHatEquiv.apply_symm_apply]
      exact hEb
    have hmemA : b.1 ∈ A := by
      apply hclassA.symm.le
      exact ⟨modelZHatEquiv.symm w, hbVal.symm⟩
    exact hmemA
  · intro hb
    have hbA : b.1 ∈ (modelMul A.index).range := hclassA.le hb
    obtain ⟨w, hw⟩ := hbA
    have hdiv : divideB B hB b = f • modelZHatEquiv w := by
      apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
      rw [divideB_spec B hB b, NT0315Profinite.zHatMulNat_apply]
      change A.index • w = b.1 at hw
      rw [← hw, hAindex, map_nsmul, mul_comm f n, mul_smul]
    change zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0
    rw [hdiv, map_nsmul]
    simp

def quotientClass (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (B ⧸ A.comap B.subtype) ≃+ ZMod (A.relIndex B) := by
  let r := reduceB A B hB hf
  have hker : r.ker = A.comap B.subtype := reduceB_ker A B hAB hB hf
  let e : (B ⧸ A.comap B.subtype) →+ ZMod (A.relIndex B) :=
    QuotientAddGroup.lift (A.comap B.subtype) r (by rw [← hker])
  apply AddEquiv.ofBijective e
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn' with | _ x =>
      induction y using Quotient.inductionOn' with | _ y =>
        apply QuotientAddGroup.eq.mpr
        change -x + y ∈ A.comap B.subtype
        rw [← hker]
        change r (-x + y) = 0
        simpa only [map_add, map_neg, neg_add_eq_zero] using hxy
  · intro z
    obtain ⟨b, hb⟩ := reduceB_surjective A B hB hf z
    exact ⟨QuotientAddGroup.mk b, hb⟩

theorem quotientClass_apply (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    quotientClass A B hAB hB hf (QuotientAddGroup.mk b) =
      reduceB A B hB hf b := by
  unfold quotientClass
  rfl

theorem modelZHatEquiv_natCast (n : ℕ) :
    modelZHatEquiv (n : ZHatModel) = (n : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (n : ZHatModel)) = (n : ZHat)
  have h : modelZPEquiv (n : ZHatModel) = (n : ZP Set.univ) := by
    funext p
    rfl
  rw [h]
  simpa using zpZHatEquiv_intCast (n : ℤ)

theorem quotientClass_spec (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    (QuotientAddGroup.mk b.1 : ZHatModel ⧸ A) =
      QuotientAddGroup.mk
        (B.index • ((quotientClass A B hAB hB hf
          (QuotientAddGroup.mk b)).val : ZHatModel)) := by
  let f := A.relIndex B
  rw [quotientClass_apply]
  letI : NeZero f := ⟨hf⟩
  have hdiff : divideB B hB b -
      ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat) ∈
      (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
    rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
    change zHatReduction f (Nat.pos_of_ne_zero hf)
      (divideB B hB b -
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat)) = 0
    rw [map_sub]
    have hcast : zHatReduction f (Nat.pos_of_ne_zero hf)
        (((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℕ) : ZHat) =
        zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) := by
      have := NT0315Profinite.zHatReduction_int f (Nat.pos_of_ne_zero hf)
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℤ)
      simpa using this.trans (by
        simpa only [Int.cast_natCast] using
          ZMod.natCast_zmod_val
            (zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)))
    rw [hcast]
    simp
  obtain ⟨w, hw⟩ := hdiff
  apply QuotientAddGroup.eq.mpr
  have hval : b.1 = B.index • modelZHatEquiv.symm (divideB B hB b) := by
    apply modelZHatEquiv.injective
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
    exact (divideB_spec B hB b).symm
  have hdiffModel : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) =
      A.index • modelZHatEquiv.symm w := by
    rw [hval]
    have heq : divideB B hB b -
        ((reduceB A B hB hf b).val : ZHat) =
        f • w := by simpa [NT0315Profinite.zHatMulNat_apply] using hw.symm
    apply modelZHatEquiv.injective
    rw [map_sub, map_nsmul, map_nsmul, modelZHatEquiv_natCast,
      modelZHatEquiv.apply_symm_apply]
    rw [← smul_sub, heq, smul_smul, mul_comm]
    rw [← AddSubgroup.relIndex_mul_index hAB]
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
  change -(b.1) + B.index • _ ∈ A
  have hmem : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) ∈ A := by
    have hclass := subgroup_eq_mul_range A (by
      rw [← AddSubgroup.relIndex_mul_index hAB]
      exact mul_ne_zero hf hB)
    apply hclass.symm.le
    exact ⟨modelZHatEquiv.symm w, hdiffModel.symm⟩
  convert A.neg_mem hmem using 1
  abel


end
end NT0315ZHatClassification


/- The coset and deck-quotient construction below is adapted from the
standalone reference proof `solutions/Neukirch_ANT_IV_6_Ex8.lean` (NT-0321),
specialized here to the shared `BSet` interface. -/

namespace Neukirch_ANT_IV_6_Ex16
namespace Sec6B.IV_6_ex16

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open DegreeModulation CategoryTheory

universe NT0317univ13_u NT0317univ13_v

variable (G : Type NT0317univ13_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def cosetRight (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) : G ⧸ H → G ⧸ H :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ H))
    (by
    intro a b hab
    have habH : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have habK : a⁻¹ * b ∈ K := hHK habH
    have hq : (⟨a⁻¹ * b, habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem (⟨a⁻¹ * b, habK⟩ : K) hq (⟨t, ht⟩ : K)
    have hcH : t * (a⁻¹ * b) * t⁻¹ ∈ H := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    apply QuotientGroup.eq.mpr
    convert hcH using 1 <;> group)

private theorem cosetRight_mk (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) :
    cosetRight G H K hHK t ht (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) := rfl

private theorem cosetRight_smul (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) (q : G ⧸ H) :
    cosetRight G H K hHK t ht (g • q) = g • cosetRight G H K hHK t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_bijective (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) :
    Function.Bijective (cosetRight G H K hHK t ht) := by
  let s := cosetRight G H K hHK t⁻¹ (K.inv_mem ht)
  have hs (q : G ⧸ H) : s (cosetRight G H K hHK t ht q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * t⁻¹) * (t⁻¹)⁻¹) = QuotientGroup.mk a
    congr 1
    group
  have ht' (q : G ⧸ H) : cosetRight G H K hHK t ht (s q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * (t⁻¹)⁻¹) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group
  exact ⟨Function.LeftInverse.injective hs, Function.RightInverse.surjective ht'⟩

private noncomputable def quotientOrbitEquiv (α : Type NT0317univ13_v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) : G ⧸ MulAction.stabilizer G x ≃ α :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x) ⟨
    MulAction.injective_ofQuotientStabilizer G x,
    fun y => let ⟨g, hg⟩ := htrans x y; ⟨QuotientGroup.mk g, by simpa using hg⟩⟩

private theorem quotientOrbitEquiv_smul (α : Type NT0317univ13_v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) (g : G)
    (q : G ⧸ MulAction.stabilizer G x) :
    quotientOrbitEquiv G α x htrans (g • q) = g • quotientOrbitEquiv G α x htrans q :=
  MulAction.ofQuotientStabilizer_smul G x g q

private noncomputable def deckOfStabilizer {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) : ↥(deck G f) := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  let e : Equiv.Perm X.carrier := E.symm.trans (R.trans E)
  refine ⟨e, ?_⟩
  constructor
  · intro g a
    change E (R (E.symm (g • a))) = g • E (R (E.symm a))
    have hE (q : G ⧸ H) : E (g • q) = g • E q := by
      simpa [E] using quotientOrbitEquiv_smul G X.carrier x htransX g q
    rw [← hE]
    apply congrArg E
    have hsymm : E.symm (g • a) = g • E.symm a := by
      apply E.injective
      simp only [Equiv.apply_symm_apply]
      rw [hE, Equiv.apply_symm_apply]
    rw [hsymm]
    exact cosetRight_smul G H K hHK t ht g (E.symm a)
  · intro a
    obtain ⟨g, rfl⟩ := htransX x a
    have hs : E.symm (g • x) = QuotientGroup.mk g := by
      apply E.injective
      simp [E, quotientOrbitEquiv]
    change f.1 (E (R (E.symm (g • x)))) = f.1 (g • x)
    rw [hs]
    change f.1 (E (R (QuotientGroup.mk g))) = f.1 (g • x)
    rw [show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
      simp [R, cosetRight_mk]]
    change f.1 ((g * t⁻¹) • x) = f.1 (g • x)
    rw [f.2, f.2, mul_smul]
    have htfix : t • f.1 x = f.1 x := MulAction.mem_stabilizer_iff.mp ht
    have htinverse : t⁻¹ • f.1 x = f.1 x := by
      calc
        t⁻¹ • f.1 x = t⁻¹ • (t • f.1 x) := congrArg (t⁻¹ • ·) htfix.symm
        _ = f.1 x := inv_smul_smul t _
    rw [htinverse]

@[simp] private theorem deckOfStabilizer_apply_base {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) :
    (deckOfStabilizer G htransX f x hHK t ht).1 x = t⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  change E (R (E.symm x)) = t⁻¹ • x
  have hs : E.symm x = QuotientGroup.mk (1 : G) := by
    apply E.injective
    simp [E, quotientOrbitEquiv]
  rw [hs]
  change E (R (QuotientGroup.mk (1 : G))) = t⁻¹ • x
  rw [show R (QuotientGroup.mk (1 : G)) = QuotientGroup.mk ((1 : G) * t⁻¹) by
    simp [R, cosetRight_mk]]
  simp only [one_mul]
  change MulAction.ofQuotientStabilizer G x
    (QuotientGroup.mk t⁻¹) = t⁻¹ • x
  exact MulAction.ofQuotientStabilizer_mk G x t⁻¹

private theorem stabilizer_le {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) := by
  intro σ hσ
  change σ • f.1 x = f.1 x
  rw [← f.2 σ x, hσ]

private theorem degree_one (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul] at h
  exact (add_left_cancel (a := d 1) (by simpa using h.symm))

private theorem degree_inv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (g : G) :
    d g⁻¹ = -d g := by
  have h := hd g g⁻¹
  rw [mul_inv_cancel, degree_one G d hd] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The stabilizer quotient is abelian once unramifiedness has identified the
two inertia subgroups. This is the algebraic step that lets the canonical deck
quotient be used without retaining an opposite group. -/
private theorem stabilizerQuotient_commutative
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hI : dKernel G d hd ⊓ MulAction.stabilizer G x =
      dKernel G d hd ⊓ MulAction.stabilizer G (f.1 x))
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∀ a b : ↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)),
      a * b = b * a := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  intro a b
  refine Quotient.inductionOn₂' a b ?_
  intro s t
  apply QuotientGroup.eq.mpr
  change ((s : K) * (t : K))⁻¹ * ((t : K) * (s : K)) ∈ N
  have hk : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ dKernel G d hd := by
    change d (((s : G) * (t : G))⁻¹ * ((t : G) * (s : G))) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hK : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ K := by
    exact K.mul_mem (K.inv_mem (K.mul_mem s.2 t.2)) (K.mul_mem t.2 s.2)
  have hi : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈
      dKernel G d hd ⊓ H := by
    rw [hI]
    exact ⟨hk, hK⟩
  exact hi.2

private theorem galois_of_normal {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) : IsGaloisMap G f := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  letI : (H.subgroupOf K).Normal := hnormal
  refine ⟨hX, hY, ?_⟩
  intro a b hab
  obtain ⟨g, hg⟩ := hX.2 x a
  obtain ⟨h, hh⟩ := hX.2 x b
  have hpoints : g • f.1 x = h • f.1 x := by
    rw [← f.2, ← f.2, hg, hh, hab]
  let t := h⁻¹ * g
  have ht : t ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    dsimp [t]
    rw [mul_smul, hpoints, inv_smul_smul]
  let e := deckOfStabilizer G hX.2 f x hHK t ht
  refine ⟨e.1, e.2, ?_⟩
  rw [← hg, ← hh]
  change e.1 (g • x) = h • x
  rw [e.2.1, deckOfStabilizer_apply_base]
  dsimp [t]
  simp [mul_smul]

private theorem deckQuotientEquiv {X Y : BSet G} (hX : IsConn G X)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∃ φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
        ↥(deck G f),
      ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
        (φ (QuotientGroup.mk σ)).1 x = (σ : G)⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  have dext (d₁ d₂ : ↥(deck G f)) (hx : d₁.1 x = d₂.1 x) : d₁ = d₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨g, rfl⟩ := hX.2 x a
    rw [d₁.2.1, d₂.2.1, hx]
  let ψ : K →* ↥(deck G f) := {
    toFun := fun t => deckOfStabilizer G hX.2 f x hHK t.1 t.2
    map_one' := by
      apply dext
      simp
    map_mul' := by
      intro a b
      apply dext
      change (deckOfStabilizer G hX.2 f x hHK (a * b).1 (mul_mem a.2 b.2)).1 x =
        ((deckOfStabilizer G hX.2 f x hHK a.1 a.2) *
          (deckOfStabilizer G hX.2 f x hHK b.1 b.2)).1 x
      rw [deckOfStabilizer_apply_base]
      change (a.1 * b.1)⁻¹ • x =
        (deckOfStabilizer G hX.2 f x hHK a.1 a.2).1
          ((deckOfStabilizer G hX.2 f x hHK b.1 b.2).1 x)
      rw [deckOfStabilizer_apply_base, (deckOfStabilizer G hX.2 f x hHK a.1 a.2).2.1,
        deckOfStabilizer_apply_base]
      simp [mul_smul]
  }
  have hNker : N ≤ ψ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK n.1 n.2).1 x = x
    rw [deckOfStabilizer_apply_base]
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hn
    calc
      (n : G)⁻¹ • x = (n : G)⁻¹ • ((n : G) • x) :=
        congrArg ((n : G)⁻¹ • ·) hnfix.symm
      _ = x := inv_smul_smul (n : G) x
  let φ0 : (K ⧸ N) →* ↥(deck G f) := QuotientGroup.lift N ψ hNker
  have hsurj : Function.Surjective φ0 := by
    intro e
    obtain ⟨g, hg⟩ := hX.2 x (e.1 x)
    have hgK : g ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2, hg, e.2.2]
    refine ⟨QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩, ?_⟩
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK g⁻¹ (K.inv_mem hgK)).1 x = e.1 x
    rw [deckOfStabilizer_apply_base]
    simpa using hg
  have hinj : Function.Injective φ0 := by
    intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂' q₁ q₂ ?_
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hbase := congrArg (fun e : ↥(deck G f) => e.1 x) hab
    have hbase' : (a : G)⁻¹ • x = (b : G)⁻¹ • x := by
      simpa [φ0, QuotientGroup.lift_mk, ψ] using hbase
    have hba : (b : G) * (a : G)⁻¹ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, hbase', smul_inv_smul]
    have hqN : (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) ∈ N := hba
    have hc := (show N.Normal from inferInstance).conj_mem
      (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) hqN
      (⟨(a : G)⁻¹, K.inv_mem a.2⟩ : K)
    change ((a : K)⁻¹ * b) ∈ N
    have hc' := Subgroup.mem_subgroupOf.mp hc
    change (a : G)⁻¹ * ((b : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ ∈ H at hc'
    simpa [mul_assoc] using hc'
  let φ : (K ⧸ N) ≃* ↥(deck G f) := MulEquiv.ofBijective φ0 ⟨hinj, hsurj⟩
  refine ⟨φ, ?_⟩
  intro σ
  change (deckOfStabilizer G hX.2 f x hHK σ.1 σ.2).1 x = (σ : G)⁻¹ • x
  exact deckOfStabilizer_apply_base G hX.2 f x hHK σ.1 σ.2

private def degreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := congrArg Multiplicative.ofAdd (degree_one G d hd)
  map_mul' σ τ := congrArg Multiplicative.ofAdd (hd σ τ)

private theorem dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

private theorem dImg_mono (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  exact Set.image_mono (stabilizer_le G f x)

private noncomputable def stabilizerDegreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    ↥(MulAction.stabilizer G (f.1 x)) →*
      Multiplicative (↥(dImg G d (f.1 x)) ⧸
        (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  have hxy : Dx ≤ Dy := dImg_mono G d f x
  let h : Additive ↥(MulAction.stabilizer G (f.1 x)) →+ Dy := {
    toFun := fun σ => ⟨d σ.toMul.1, by
      apply AddSubgroup.subset_closure
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩⟩
    map_zero' := Subtype.ext (degree_one G d hd)
    map_add' := fun σ τ => Subtype.ext (hd σ.toMul.1 τ.toMul.1) }
  refine {
    toFun := fun σ => Multiplicative.ofAdd
      (QuotientAddGroup.mk (h (Additive.ofMul σ)))
    map_one' := by
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_zero)
    map_mul' := by
      intro σ τ
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_add (Additive.ofMul σ) (Additive.ofMul τ)) }

private theorem stabilizerDegreeHom_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    Function.Surjective (stabilizerDegreeHom G d hd f x) := by
  intro z
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  letI : (Dx.addSubgroupOf Dy).Normal := inferInstance
  change ∃ σ, stabilizerDegreeHom G d hd f x σ = z
  let q : Dy ⧸ Dx.addSubgroupOf Dy := Multiplicative.toAdd z
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q
  have hz : z = Multiplicative.ofAdd (QuotientAddGroup.mk a) := by
    change q = QuotientAddGroup.mk a
    exact ha.symm
  subst z
  obtain ⟨σ, hσ, hdσ⟩ : ∃ σ : G,
      σ ∈ MulAction.stabilizer G (f.1 x) ∧ d σ = a.1 := by
    have ha : (a : ZHatModel) ∈ dImg G d (f.1 x) := a.2
    change (a : ZHatModel) ∈ (dImg G d (f.1 x) : Set ZHatModel) at ha
    rw [dImg_eq_image G d hd] at ha
    rcases ha with ⟨σ, hσ, hdσ⟩
    exact ⟨σ, hσ, hdσ⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  change QuotientAddGroup.mk (⟨d σ, _⟩ : Dy) = QuotientAddGroup.mk a
  exact congrArg QuotientAddGroup.mk (Subtype.ext hdσ)

private theorem stabilizerDegreeHom_ker (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    (stabilizerDegreeHom G d hd f x).ker =
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x)) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let Dx := dImg G d x
  let Dy := dImg G d (f.1 x)
  have hI : dKernel G d hd ⊓ H = dKernel G d hd ⊓ K := by
    apply le_antisymm
    · exact inf_le_inf_left _ (stabilizer_le G f x)
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  ext σ
  constructor
  · intro hσ
    have hdσ : d σ.1 ∈ Dx := by
      have hq :
          QuotientAddGroup.mk (s := Dx.addSubgroupOf Dy) (⟨d σ.1, by
            apply AddSubgroup.subset_closure
            exact ⟨σ.1, σ.2, rfl⟩⟩ : Dy) = 0 := by
        simpa [stabilizerDegreeHom] using hσ
      exact (AddSubgroup.mem_addSubgroupOf).mp
        ((QuotientAddGroup.eq_zero_iff _).mp hq)
    change d σ.1 ∈ (dImg G d x : Set ZHatModel) at hdσ
    rw [dImg_eq_image G d hd] at hdσ
    obtain ⟨τ, hτ, hdeg⟩ := hdσ
    have hker : σ.1 * τ⁻¹ ∈ dKernel G d hd := by
      change d (σ.1 * τ⁻¹) = 0
      rw [hd, degree_inv G d hd, hdeg, add_neg_cancel]
    have hK : σ.1 * τ⁻¹ ∈ K := K.mul_mem σ.2 (K.inv_mem ((stabilizer_le G f x) hτ))
    have hH : σ.1 * τ⁻¹ ∈ H := by
      have hi : σ.1 * τ⁻¹ ∈ dKernel G d hd ⊓ H := by
        rw [hI]
        exact ⟨hker, hK⟩
      exact hi.2
    have hh := H.mul_mem hH hτ
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  · intro hσ
    apply MonoidHom.mem_ker.mpr
    have hdσ : d σ.1 ∈ Dx := by
      apply AddSubgroup.subset_closure
      exact ⟨σ.1, hσ, rfl⟩
    change Multiplicative.ofAdd
      (QuotientAddGroup.mk (⟨d σ.1, _⟩ : Dy)) = 1
    exact congrArg Multiplicative.ofAdd
      ((QuotientAddGroup.eq_zero_iff _).mpr hdσ)

private noncomputable def stabilizerDegreeEquiv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
    Multiplicative (↥(dImg G d (f.1 x)) ⧸
      (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let N := (MulAction.stabilizer G x).subgroupOf
    (MulAction.stabilizer G (f.1 x))
  letI : N.Normal := hnormal
  exact QuotientGroup.liftEquiv N (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm

@[simp] private theorem stabilizerDegreeEquiv_mk (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    stabilizerDegreeEquiv G d hd f x hunram hnormal (QuotientGroup.mk σ) =
      stabilizerDegreeHom G d hd f x σ := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  exact QuotientGroup.liftEquiv_mk
    ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)))
    (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm σ

private theorem stabilizer_index_ne_zero {X : BSet G} (x : X.carrier) :
    (MulAction.stabilizer G x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  exact H.index_ne_zero_of_finite

private theorem dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero (stabilizer_index_ne_zero G x) hdvd

private theorem deckDegree_relation (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x))) ≃* ↥(deck G f))
    (hφ : ∀ t : ↥(MulAction.stabilizer G (f.1 x)),
      (φ (QuotientGroup.mk t)).1 x = (t : G)⁻¹ • x)
    (ε : ↥(deck G f)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (he : ε.1 x = σ • x) :
    ∃ t : ↥(MulAction.stabilizer G (f.1 x)),
      φ (QuotientGroup.mk t) = ε ∧ d ((t : G) * σ) ∈ dImg G d x := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (φ.symm ε)
  have hte : φ (QuotientGroup.mk t) = ε := by
    rw [ht]
    simp
  refine ⟨t, hte, ?_⟩
  have htx : (t : G) * σ ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, ← he, ← hte, hφ]
    exact smul_inv_smul (t : G) x
  apply AddSubgroup.subset_closure
  exact ⟨(t : G) * σ, htx, rfl⟩

private theorem stabilizer_normal_of_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := by
  let U := MulAction.stabilizer G x
  let V := MulAction.stabilizer G (f.1 x)
  have hUV : U ≤ V := stabilizer_le G f x
  have hI : dKernel G d hd ⊓ U = dKernel G d hd ⊓ V := by
    apply le_antisymm
    · exact inf_le_inf_left _ hUV
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  rw [Subgroup.normal_subgroupOf_iff hUV]
  intro a b ha hb
  have hk : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd := by
    change d (b * a * b⁻¹ * a⁻¹) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hv : b * a * b⁻¹ * a⁻¹ ∈ V :=
    V.mul_mem (V.mul_mem (V.mul_mem hb (hUV ha)) (V.inv_mem hb))
      (V.inv_mem (hUV ha))
  have hu : b * a * b⁻¹ * a⁻¹ ∈ U := by
    have hi : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd ⊓ U := by
      rw [hI]
      exact ⟨hk, hv⟩
    exact hi.2
  have hm := U.mul_mem hu ha
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

private def negAddEquiv (A : Type*) [AddCommGroup A] : A ≃+ A where
  toFun a := -a
  invFun a := -a
  left_inv a := neg_neg a
  right_inv a := neg_neg a
  map_add' a b := neg_add a b

theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hunram : Unramified G d hd f x) :
    IsGaloisMap G f ∧
    ∃ (e : ↥(deck G f) ≃* Multiplicative (ZMod (inertiaDeg G d f x)))
      (φ : ↥(deck G f)),
      IsInducedDegreeCharacter G d f x e.toMonoidHom ∧
      e φ = Multiplicative.ofAdd (1 : ZMod (inertiaDeg G d f x)) := by
  classical
  let A := dImg G d x
  let B := dImg G d (f.1 x)
  have hAB : A ≤ B := dImg_mono G d f x
  have hB : B.index ≠ 0 := dImg_index_ne_zero G d hd hd_surj (f.1 x)
  have hf : A.relIndex B ≠ 0 := by
    intro hz
    have := AddSubgroup.relIndex_mul_index hAB
    rw [hz, zero_mul] at this
    exact (dImg_index_ne_zero G d hd hd_surj x) this.symm
  have hn := stabilizer_normal_of_unramified G d hd f x hunram
  obtain ⟨φ, hφ⟩ := deckQuotientEquiv G hX f x hn
  let qdeg := stabilizerDegreeEquiv G d hd f x hunram hn
  let qclass := NT0315ZHatClassification.quotientClass A B hAB hB hf
  let qclassMul := qclass.toMultiplicative
  let qneg := (negAddEquiv (ZMod (A.relIndex B))).toMultiplicative
  let e : ↥(deck G f) ≃* Multiplicative (ZMod (A.relIndex B)) :=
    φ.symm.trans (qdeg.trans (qclassMul.trans qneg))
  have hechar : IsInducedDegreeCharacter G d f x e.toMonoidHom := by
    intro ε σ hσ he
    obtain ⟨t, hte, hdeg⟩ := deckDegree_relation G d hd f x hn φ hφ ε σ hσ he
    have hsum : (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ A) =
        QuotientAddGroup.mk (-(d (t : G))) := by
      apply QuotientAddGroup.eq.mpr
      change -d σ + -d (t : G) ∈ A
      have hneg : -(d ((t : G) * σ)) ∈ A := A.neg_mem hdeg
      simpa only [hd, neg_add_rev, add_comm] using hneg
    rw [hsum]
    have hspec := NT0315ZHatClassification.quotientClass_spec A B hAB hB hf
      (⟨-d (t : G), B.neg_mem (by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩)⟩ : B)
    rw [hspec]
    have hcoord : qclass (QuotientAddGroup.mk
        (⟨-d (t : G), B.neg_mem (by
          apply AddSubgroup.subset_closure
          exact ⟨(t : G), t.2, rfl⟩)⟩ : B)) =
        Multiplicative.toAdd (e ε) := by
      subst ε
      let bt : B := ⟨d (t : G), by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩⟩
      have hnegmk : (QuotientAddGroup.mk (⟨-d (t : G), B.neg_mem bt.2⟩ : B) :
          B ⧸ A.comap B.subtype) = -(QuotientAddGroup.mk bt) := rfl
      rw [hnegmk, map_neg]
      have heval : Multiplicative.toAdd (e (φ (QuotientGroup.mk t))) =
          -(qclass (QuotientAddGroup.mk bt)) := by
        change Multiplicative.toAdd
          (qneg (qclassMul (qdeg (φ.symm (φ (QuotientGroup.mk t)))))) = _
        rw [φ.symm_apply_apply, stabilizerDegreeEquiv_mk]
        change -(qclass (QuotientAddGroup.mk
          (⟨d (t : G), by
            apply AddSubgroup.subset_closure
            exact ⟨(t : G), t.2, rfl⟩⟩ : B))) = _
        rfl
      rw [heval]
    simpa [absoluteDegree, A, B] using
      congrArg (fun z : ZMod (A.relIndex B) =>
        (QuotientAddGroup.mk (B.index • (z.val : ZHatModel)) : ZHatModel ⧸ A)) hcoord
  refine ⟨galois_of_normal G hX hY f x hn, ?_⟩
  have hone : Function.Surjective e := e.surjective
  obtain ⟨frobenius, hfrob⟩ := hone
    (Multiplicative.ofAdd (1 : ZMod (A.relIndex B)))
  exact ⟨e, frobenius, hechar, hfrob⟩

end Sec6B.IV_6_ex16
end Neukirch_ANT_IV_6_Ex16



end NT0317Module13

/- Inlined from .workspace/tmp/NT0317Open.lean (NT0317Open). -/
section NT0317Module14
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory


namespace NT0317Open
universe NT0317univ14_u
variable (G : Type NT0317univ14_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

private noncomputable def degreeMul (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative (ZP Set.univ) where
  toFun σ := Multiplicative.ofAdd (NT0315ZHatClassification.modelZPEquiv (d σ))
  map_one' := by
    have h := hd 1 1
    rw [one_mul] at h
    have hd1 : d 1 = 0 := (add_left_cancel (a := d 1) (by simpa using h.symm))
    simp [hd1]
  map_mul' σ τ := by simp [hd, map_add]

private theorem degreeMul_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hs : Function.Surjective d) : Function.Surjective (degreeMul G d hd) := by
  intro z
  obtain ⟨g, hg⟩ := hs (NT0315ZHatClassification.modelZPEquiv.symm z.toAdd)
  refine ⟨g, ?_⟩
  apply Multiplicative.ext
  simpa [degreeMul, hg]

private theorem degreeMul_continuous (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) : Continuous (degreeMul G d hd) := by
  change Continuous (fun σ : G => NT0315ZHatClassification.modelZPEquiv (d σ))
  exact continuous_pi (fun p => (continuous_apply p.1).comp hc)

private theorem inertia_eq_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    inertiaSub G d hd x =
      unramifiedSubgroup (degreeMul G d hd)
        ⟨MulAction.stabilizer G x, X.cont x⟩ := by
  ext g
  simp [inertiaSub, dKernel, unramifiedSubgroup, degreeMul, and_comm]

private theorem dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
    Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

private theorem dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero H.index_ne_zero_of_finite hdvd

private theorem positive_representative
    (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (z : B) :
    ∃ n : ℕ, 0 < n ∧ z.1 - ((n * B.index : ℕ) : ZHatModel) ∈ A := by
  have hf : A.relIndex B ≠ 0 := by
    intro hz
    have hindex := AddSubgroup.relIndex_mul_index hAB
    rw [hz, zero_mul] at hindex
    exact hA hindex.symm
  let q := NT0315ZHatClassification.quotientClass A B hAB hB hf
    (QuotientAddGroup.mk z)
  let n := q.val + A.relIndex B
  refine ⟨n, Nat.add_pos_right _ (Nat.pos_of_ne_zero hf), ?_⟩
  have hspec := NT0315ZHatClassification.quotientClass_spec A B hAB hB hf z
  have hdiff : z.1 - B.index • (q.val : ZHatModel) ∈ A := by
    simpa only [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hspec.symm
  have hperiod : (A.relIndex B * B.index : ℕ) • (1 : ZHatModel) ∈ A := by
    rw [AddSubgroup.relIndex_mul_index hAB]
    exact A.nsmul_index_mem 1
  have hdiff' : z.1 - B.index • (q.val : ZHatModel) -
      ((A.relIndex B * B.index : ℕ) : ZHatModel) ∈ A := by
    simpa [nsmul_eq_mul] using A.sub_mem hdiff hperiod
  convert hdiff' using 1
  push_cast
  dsimp [n]
  rw [Nat.cast_add]
  simp only [nsmul_eq_mul]
  ring

theorem positive_deck_lift
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    ∃ σ : G, σ ∈ MulAction.stabilizer G (f.1 x) ∧ ε.val x = σ • x ∧
      ∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let A := dImg G d x
  let B := dImg G d (f.1 x)
  have hHK : H ≤ K := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg)]
  have hAB : A ≤ B := by
    apply AddSubgroup.closure_mono
    exact Set.image_mono hHK
  obtain ⟨σ₀, hσ₀x⟩ := hf.1.2 x (ε.val x)
  have hσ₀K : σ₀ ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 σ₀ x, hσ₀x, ε.property.2]
  have hzB : d σ₀ ∈ B := by
    change d σ₀ ∈ dImg G d (f.1 x)
    exact AddSubgroup.subset_closure ⟨σ₀, hσ₀K, rfl⟩
  obtain ⟨n, hn, hnA⟩ := positive_representative A B hAB
    (dImg_index_ne_zero G d hd hd_surj x)
    (dImg_index_ne_zero G d hd hd_surj (f.1 x)) ⟨d σ₀, hzB⟩
  have hnH : d σ₀ - ((n * B.index : ℕ) : ZHatModel) ∈
      d '' (H : Set G) := by
    rw [← dImg_eq_image G d hd]
    exact hnA
  obtain ⟨η, hηH, hηd⟩ := hnH
  let σ := σ₀ * η⁻¹
  refine ⟨σ, K.mul_mem hσ₀K (K.inv_mem (hHK hηH)), ?_, n, hn, ?_⟩
  · change ε.val x = (σ₀ * η⁻¹) • x
    rw [mul_smul]
    have hηfix : η⁻¹ • x = x := MulAction.mem_stabilizer_iff.mp (H.inv_mem hηH)
    rw [hηfix]
    exact hσ₀x.symm
  · change d (σ₀ * η⁻¹) = _
    have hηinv : d η⁻¹ = -d η := by
      have h1 : d 1 = 0 := by
        have h11 := hd 1 1
        rw [one_mul] at h11
        exact add_left_cancel (a := d 1) (by simpa using h11.symm)
      have hh := hd η η⁻¹
      rw [mul_inv_cancel, h1] at hh
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh.symm)
    rw [hd, hηinv, hηd]
    change d σ₀ + -(d σ₀ - ((n * B.index : ℕ) : ZHatModel)) = _
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    simp [B, DegreeModulation.absoluteDegree]

theorem auxiliary_isOpen
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hds : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    IsOpen (((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure :
      Subgroup G) : Set G) := by
  let dx := degreeMul G d hd
  let M : OpenSubgroup G := ⟨MulAction.stabilizer G x, X.cont x⟩
  letI : Fintype X.carrier := Fintype.ofFinite _
  let q := Nat.card (Equiv.Perm X.carrier)
  have hq : q ≠ 0 := Nat.card_pos.ne'
  have hsq : σ ^ q ∈ M := by
    apply MulAction.mem_stabilizer_iff.mpr
    have hp : (MulAction.toPerm σ : Equiv.Perm X.carrier) ^ q = 1 := pow_card_eq_one'
    have hp' := Equiv.congr_fun hp x
    change ((MulAction.toPermHom G X.carrier σ) ^ q) x = x at hp'
    rw [← map_pow (MulAction.toPermHom G X.carrier) σ q] at hp'
    exact hp'
  have hn' : n * DegreeModulation.absoluteDegree G d (f.1 x) ≠ 0 := by
    apply mul_ne_zero hn.ne'
    exact dImg_index_ne_zero G d hd hd_surj (f.1 x)
  have hds' : dx σ = Multiplicative.ofAdd
      ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZP Set.univ) := by
    apply Multiplicative.ext
    change NT0315ZHatClassification.modelZPEquiv (d σ) = _
    rw [hds]
    rfl
  have hopen := zpowers_unramified_closure_isOpen dx
    (degreeMul_continuous G d hd hd_cont)
    (degreeMul_surjective G d hd hd_surj) M σ q hq hsq
    (n * DegreeModulation.absoluteDegree G d (f.1 x)) hn' hds'
  have heq : inertiaSub G d hd x = unramifiedSubgroup dx M := by
    exact inertia_eq_unramified G d hd x
  rw [heq]
  simpa [Subgroup.topologicalClosure_coe, dx, M] using hopen

end NT0317Open



end NT0317Module14

/- Inlined from Common/LocalClassField/IntegralRepUniverse.lean (Common.LocalClassField.IntegralRepUniverse). -/
section NT0317Module15
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-!
# Universe boundary for integral representations

Mathlib's `Rep ℤ G` currently requires the coefficient ring and acting group
to inhabit the same universe.  Since `ℤ : Type 0`, every representation-bearing
part of local class field theory uses this single named boundary.  Keeping the
restriction here makes a future universe-polymorphic migration searchable and
prevents individual subtrees from inventing private aliases.
-/

set_option autoImplicit false

/-- The universe-zero group boundary imposed by integral representations. -/
abbrev IntegralRepGroupType := Type 0


end NT0317Module15

/- Inlined from Common/LocalClassField/TateBoundary.lean (Common.LocalClassField.TateBoundary). -/
section NT0317Module16
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/TateComparison.lean for Mathlib v4.29.1.
-/

/-! Boundary-degree Tate groups of finite cyclic representations. -/

noncomputable section

namespace LeanNTBench.LocalClassField

universe NT0317univ16_u

/-- `Ĥ⁰(G,A)` as `Aᴳ/N(A)` for a chosen cyclic generator. -/
abbrev tateHZero {R G : Type NT0317univ16_u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) :=
  (Rep.FiniteCyclicGroup.normHomCompSub A g).homology

/-- `Ĥ⁻¹(G,A)` as `ker(N)/(g-1)A` for a chosen cyclic generator. -/
abbrev tateHMinusOne {R G : Type NT0317univ16_u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) :=
  (Rep.FiniteCyclicGroup.subCompNormHom A g).homology

end LeanNTBench.LocalClassField

end

end NT0317Module16

/- Inlined from Common/LocalClassField/NormKernelVanishing.lean (Common.LocalClassField.NormKernelVanishing). -/
section NT0317Module17
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/NormKernelVanishing.lean for Mathlib v4.29.1.
-/

/-! The finite-cyclic calculation converts vanishing of Tate degree -1 into
an explicit equation in the coefficient representation. -/

set_option autoImplicit false

namespace LeanNTBench.LocalClassField

noncomputable section

open CategoryTheory

/-- A specified generator supplies the cyclic group instance. -/
private theorem isCyclic_of_generator {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact hg x

/-- Vanishing of the actual degree -1 Tate homology says that every norm-zero
element is a difference by the chosen cyclic generator. -/
theorem normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
    {G : Type} [CommGroup G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateHMinusOne A g)) :
    ∀ x : A.V, A.norm.hom x = 0 →
      ∃ y : A.V, A.ρ g y - y = x := by
  let : IsCyclic G := isCyclic_of_generator g hg
  have hH1 : Limits.IsZero (groupCohomology.H1 A) :=
    Limits.IsZero.of_iso hzero
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by simp))
  let : Subsingleton (groupCohomology.H1 A) :=
    ModuleCat.subsingleton_of_isZero hH1
  intro x hx
  let : Module ℤ A.V := A.hV2
  let x' : LinearMap.ker A.norm.hom.toLinearMap := ⟨x, hx⟩
  have hclass :
      Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg 1 (by simp) x' = 0 :=
    Subsingleton.elim _ _
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g hg 1 (by simp) x').1 hclass with ⟨y, hy⟩
  exact ⟨y, by simpa [Rep.sub_hom] using hy⟩

attribute [local instance] IsCyclic.commGroup in
/-- Hilbert 90 gives vanishing of the actual degree -1 Tate object for
the units of a finite cyclic field extension. -/
theorem fieldUnitsTateHMinusOne_isZero
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    (g : L ≃ₐ[K] L) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Limits.IsZero (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) := by
  let e := Rep.FiniteCyclicGroup.groupCohomologyIsoOdd
    (Rep.ofAlgebraAutOnUnits K L) g
    hg 1 (by simp)
  have hzero : Limits.IsZero (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
    ModuleCat.isZero_of_subsingleton _
  exact Limits.IsZero.of_iso hzero e.symm

attribute [local instance] IsCyclic.commGroup in
theorem fieldUnitsTateHMinusOne_card_eq_one
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    (g : L ≃ₐ[K] L) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Nat.card (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) = 1 := by
  letI : Subsingleton (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) :=
    ModuleCat.subsingleton_of_isZero
      (fieldUnitsTateHMinusOne_isZero K L g hg)
  exact Nat.card_unique

end
end LeanNTBench.LocalClassField


end NT0317Module17

/- Inlined from Common/LocalClassField/QuotientTower.lean (Common.LocalClassField.QuotientTower). -/
section NT0317Module18
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

/-!
# Quotients in subgroup towers

This file supplies the type-level equivalences between the quotient of a
subgroup and the corresponding quotient after viewing that subgroup inside a
larger group. They complement Mathlib's natural-number relative-index laws
when cardinal-valued indices must also cover infinite towers.
-/

noncomputable section

universe NT0317univ18_u

namespace Subgroup

variable {G : Type NT0317univ18_u} [Group G]

/-- Viewing `H` inside `K` does not change the quotient of `H` by the
subgroup induced by `M`. -/
def quotientSubgroupOfEquiv {H K M : Subgroup G} (hHK : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := Quotient.map' (subgroupOfEquivOfLe hHK) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  invFun := Quotient.map' (subgroupOfEquivOfLe hHK).symm (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).apply_symm_apply x)

/-- A quotient by the bottom of a subgroup tower is equivalent to the product
of the two successive quotient types. -/
def quotientTowerEquiv {M L K : Subgroup G} (hML : M ≤ L) (hLK : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K hML)).trans
    (Equiv.prodCongr (Equiv.refl _) (quotientSubgroupOfEquiv hLK))

end Subgroup

end

end NT0317Module18

/- Inlined from Common/LocalClassField/Indices.lean (Common.LocalClassField.Indices). -/
section NT0317Module19
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# Relative indices

This file isolates the group-theoretic index calculation used in abstract valuation theory.
For a homomorphism `d`, an inclusion `L ≤ K` splits its relative index into the index of
the images under `d` and the relative index inside `ker d`.
-/

open scoped Pointwise

universe NT0317univ19_u NT0317univ19_v

variable {G : Type NT0317univ19_u} {D : Type NT0317univ19_v} [Group G] [Group D]

private def kernelToSaturation (d : G →* D) (L K : Subgroup G) :
    ↑(K ⊓ d.ker) →* ↑(K ⊓ (L ⊔ d.ker)) :=
  Subgroup.inclusion (inf_le_inf le_rfl le_sup_right)

private theorem kernelToSaturation_rel_iff (d : G →* D) (L K : Subgroup G)
    (x y : ↑(K ⊓ d.ker)) :
    QuotientGroup.leftRel ((L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) x y ↔
      QuotientGroup.leftRel (L.subgroupOf (K ⊓ (L ⊔ d.ker)))
        (kernelToSaturation d L K x) (kernelToSaturation d L K y) := by
  simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, d.ker.mul_mem (d.ker.inv_mem x.property.2) y.property.2⟩

private noncomputable def kernelCosetToSaturationCoset (d : G →* D) (L K : Subgroup G) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) →
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  Quotient.map' (kernelToSaturation d L K) fun x y h ↦
    (kernelToSaturation_rel_iff d L K x y).mp h

private theorem kernelCosetToSaturationCoset_injective (d : G →* D) (L K : Subgroup G) :
    Function.Injective (kernelCosetToSaturationCoset d L K) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (kernelToSaturation_rel_iff d L K x y).mpr
  apply Quotient.eq''.mp
  simpa only [kernelCosetToSaturationCoset, Quotient.map'_mk''] using h

private theorem kernelCosetToSaturationCoset_surjective (d : G →* D) {L K : Subgroup G}
    (hLK : L ≤ K) : Function.Surjective (kernelCosetToSaturationCoset d L K) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  have hzSup : (z : G) ∈ d.ker ⊔ L := by
    rw [sup_comm]
    exact z.property.2
  obtain ⟨n, hnKer, l, hlL, hnl⟩ :=
    (Subgroup.mem_sup_of_normal_left (s := d.ker) (t := L)).mp hzSup
  have hnK : n ∈ K := by
    rw [show n = (z : G) * l⁻¹ by rw [← hnl]; simp]
    exact K.mul_mem z.property.1 (K.inv_mem (hLK hlL))
  let n' : ↑(K ⊓ d.ker) := ⟨n, hnK, hnKer⟩
  refine ⟨Quotient.mk'' n', ?_⟩
  simp only [kernelCosetToSaturationCoset, Quotient.map'_mk'']
  apply Quotient.eq''.mpr
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
  change n⁻¹ * (z : G) ∈ L
  rw [← hnl]
  simpa using hlL

/-- The kernel cosets for `L ≤ K` are the cosets in the part of `K` saturated by `ker d`.

This is the set-level second-isomorphism argument needed for relative indices; no normality
assumption on `L` is required. -/
noncomputable def kernelCosetEquivSaturation (d : G →* D) {L K : Subgroup G} (hLK : L ≤ K) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) ≃
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  Equiv.ofBijective (kernelCosetToSaturationCoset d L K)
    ⟨kernelCosetToSaturationCoset_injective d L K,
      kernelCosetToSaturationCoset_surjective d hLK⟩

/-- The index of `L` in the `ker d`-saturated part of `K` is the relative
index of the corresponding kernel intersections. -/
theorem relIndex_saturation_eq_inf_ker_relIndex (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    L.relIndex (K ⊓ (L ⊔ d.ker)) =
      (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  unfold Subgroup.relIndex
  exact Nat.card_congr (kernelCosetEquivSaturation d hLK).symm

/-- The mapped relative index is the index of the `ker d`-saturated part of
`K`. -/
theorem map_relIndex_eq_saturation_relIndex (d : G →* D)
    (L K : Subgroup G) :
    (L.map d).relIndex (K.map d) =
      (K ⊓ (L ⊔ d.ker)).relIndex K := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, ← Subgroup.inf_relIndex_right,
    inf_comm]

/-- The exact relative-index identity associated to a group homomorphism.

No finite-index assumption is needed: the proof is induced by equivalences
of coset types, so the equality remains valid with Mathlib's convention that
an infinite relative index is `0`. -/
theorem relIndex_eq_map_relIndex_mul_inf_ker_relIndex (d : G →* D) {L K : Subgroup G}
    (hLK : L ≤ K) :
    L.relIndex K =
      (L.map d).relIndex (K.map d) * (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  rw [map_relIndex_eq_saturation_relIndex,
    ← relIndex_saturation_eq_inf_ker_relIndex d hLK, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex L (K ⊓ (L ⊔ d.ker)) K
    (fun x hx ↦ ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) inf_le_left).symm

/-! ## Cardinal-valued relative indices

The natural-valued `Subgroup.relIndex` is useful only after finiteness is
known: it represents every infinite index by zero.  The following API keeps
the actual coset cardinality and is therefore the source for general tower
and image--kernel laws.  Chosen representatives occur only in private
equivalences used to prove these canonical equalities. -/

/-- The cardinality of the coset type of the intersection of two subgroups.

This is defined for arbitrary subgroups.  For the cardinal relative index of
an inclusion, use `relativeIndexCardinal`, which records the inclusion in its
domain. -/
noncomputable def intersectionIndexCardinal (L K : Subgroup G) : Cardinal :=
  Cardinal.mk (K ⧸ L.subgroupOf K)

/-- The cardinality of the actual relative coset type of a subgroup inclusion. -/
noncomputable def relativeIndexCardinal {L K : Subgroup G} (_ : L ≤ K) : Cardinal :=
  intersectionIndexCardinal L K

/-- At an explicitly finite boundary, the cardinal relative index specializes
to Mathlib's natural-valued relative index. -/
theorem relativeIndexCardinal_eq_index_of_finite {L K : Subgroup G} (hLK : L ≤ K)
    [Finite (K ⧸ L.subgroupOf K)] :
    relativeIndexCardinal hLK = (L.relIndex K : Cardinal) := by
  rw [relativeIndexCardinal, intersectionIndexCardinal, Subgroup.relIndex, Subgroup.index]
  exact Nat.cast_card.symm

/-- Establishes the identity `relativeIndexCardinal (le_refl K) = 1`. -/
@[simp] theorem relativeIndexCardinal_self (K : Subgroup G) :
    relativeIndexCardinal (le_refl K) = 1 := by
  let α := K ⧸ K.subgroupOf K
  let : Subsingleton α := by
    constructor
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y
    apply Quotient.eq''.mpr
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    exact (x⁻¹ * y).2
  change Cardinal.mk α = 1
  exact Cardinal.mk_eq_one α

/-- Relative cardinal indices multiply in every subgroup tower. -/
theorem relativeIndexCardinal_mul {M L K : Subgroup G}
    (hML : M ≤ L) (hLK : L ≤ K) :
    relativeIndexCardinal hML * relativeIndexCardinal hLK =
      relativeIndexCardinal (hML.trans hLK) := by
  rw [mul_comm, relativeIndexCardinal, relativeIndexCardinal,
    relativeIndexCardinal, intersectionIndexCardinal, intersectionIndexCardinal,
    intersectionIndexCardinal, Cardinal.mul_def]
  exact Cardinal.mk_congr (Subgroup.quotientTowerEquiv hML hLK).symm

private def subgroupMapRestriction (d : G →* D) (K : Subgroup G) :
    K →* K.map d where
  toFun x := ⟨d x.1, ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one d)
  map_mul' x y := Subtype.ext (map_mul d x.1 y.1)

private theorem subgroupMapRestriction_surjective (d : G →* D) (K : Subgroup G) :
    Function.Surjective (subgroupMapRestriction d K) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem subgroupMapRestriction_rel_iff (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) (x y : K) :
    QuotientGroup.leftRel ((H.comap d).subgroupOf K) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (K.map d))
        (subgroupMapRestriction d K x) (subgroupMapRestriction d K y) := by
  simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
    Subgroup.mem_comap]
  change d (x.1⁻¹ * y.1) ∈ H ↔ (d x.1)⁻¹ * d y.1 ∈ H
  rw [map_mul, map_inv]

private noncomputable def relativeCosetComapMap (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    (K ⧸ (H.comap d).subgroupOf K) →
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  Quotient.map' (subgroupMapRestriction d K) fun x y h ↦
    (subgroupMapRestriction_rel_iff d H K x y).mp h

private theorem relativeCosetComapMap_injective (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    Function.Injective (relativeCosetComapMap d H K) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (subgroupMapRestriction_rel_iff d H K x y).mpr
  apply Quotient.eq''.mp
  simpa only [relativeCosetComapMap, Quotient.map'_mk''] using h

private theorem relativeCosetComapMap_surjective (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    Function.Surjective (relativeCosetComapMap d H K) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro z
  obtain ⟨x, rfl⟩ := subgroupMapRestriction_surjective d K z
  exact ⟨Quotient.mk'' x, by
    simp only [relativeCosetComapMap, Quotient.map'_mk'']⟩

private noncomputable def relativeCosetComapEquiv (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    (K ⧸ (H.comap d).subgroupOf K) ≃
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  Equiv.ofBijective (relativeCosetComapMap d H K)
    ⟨relativeCosetComapMap_injective d H K,
      relativeCosetComapMap_surjective d H K⟩

private noncomputable def imageCosetEquivSaturation (d : G →* D)
    (L K : Subgroup G) :
    (K ⧸ (K ⊓ (L ⊔ d.ker)).subgroupOf K) ≃
      (K.map d ⧸ (L.map d).subgroupOf (K.map d)) := by
  have hsub :
      ((L.map d).comap d).subgroupOf K =
        (K ⊓ (L ⊔ d.ker)).subgroupOf K := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    rw [Subgroup.comap_map_eq]
    exact (and_iff_right x.2).symm
  exact (Subgroup.quotientEquivOfEq hsub.symm).trans
    (relativeCosetComapEquiv d (L.map d) K)

/-- Cardinal form of the image contribution: it is the intersection index of
the kernel-saturated part of the upper subgroup. -/
theorem intersectionIndexCardinal_image_eq_saturation (d : G →* D)
    (L K : Subgroup G) :
    Cardinal.lift.{NT0317univ19_u} (intersectionIndexCardinal (L.map d) (K.map d)) =
      Cardinal.lift.{NT0317univ19_v}
        (intersectionIndexCardinal (K ⊓ (L ⊔ d.ker)) K) := by
  exact (imageCosetEquivSaturation d L K).lift_cardinal_eq.symm

/-- Cardinal form of the kernel contribution: intersecting both subgroups
with the kernel gives the saturated inner index. -/
theorem relativeIndexCardinal_kernel_eq_saturation (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    relativeIndexCardinal
      (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl) =
      relativeIndexCardinal
        (show L ≤ K ⊓ (L ⊔ d.ker) from fun _ hx ↦
          ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) := by
  exact Cardinal.mk_congr (kernelCosetEquivSaturation d hLK)

/-- The cardinal image--kernel identity for a subgroup inclusion.  It remains
valid for infinite indices because it is induced by equivalences of the
actual coset types. -/
theorem relativeIndexCardinal_eq_map_mul_inf_ker (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    Cardinal.lift.{NT0317univ19_v} (relativeIndexCardinal hLK) =
      Cardinal.lift.{NT0317univ19_u}
          (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) *
        Cardinal.lift.{NT0317univ19_v}
          (relativeIndexCardinal
            (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) := by
  have hLS : L ≤ K ⊓ (L ⊔ d.ker) := fun _ hx ↦
    ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩
  have hSK : K ⊓ (L ⊔ d.ker) ≤ K := inf_le_left
  calc
    Cardinal.lift.{NT0317univ19_v} (relativeIndexCardinal hLK) =
        Cardinal.lift.{NT0317univ19_v}
            (relativeIndexCardinal hLS) *
          Cardinal.lift.{NT0317univ19_v}
            (relativeIndexCardinal hSK) := by
      rw [← Cardinal.lift_mul, relativeIndexCardinal_mul hLS hSK]
    _ = Cardinal.lift.{NT0317univ19_v}
            (relativeIndexCardinal
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) *
          Cardinal.lift.{NT0317univ19_u}
            (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) := by
      have hkernel :
          intersectionIndexCardinal (L ⊓ d.ker) (K ⊓ d.ker) =
            intersectionIndexCardinal L (K ⊓ (L ⊔ d.ker)) := by
        simpa only [relativeIndexCardinal] using
          relativeIndexCardinal_kernel_eq_saturation d hLK
      change
        Cardinal.lift.{NT0317univ19_v}
            (intersectionIndexCardinal L (K ⊓ (L ⊔ d.ker))) *
          Cardinal.lift.{NT0317univ19_v}
            (intersectionIndexCardinal (K ⊓ (L ⊔ d.ker)) K) =
          Cardinal.lift.{NT0317univ19_v}
            (intersectionIndexCardinal (L ⊓ d.ker) (K ⊓ d.ker)) *
          Cardinal.lift.{NT0317univ19_u}
            (intersectionIndexCardinal (L.map d) (K.map d))
      rw [hkernel, intersectionIndexCardinal_image_eq_saturation d L K]
    _ = Cardinal.lift.{NT0317univ19_u}
            (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) *
          Cardinal.lift.{NT0317univ19_v}
            (relativeIndexCardinal
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) := mul_comm _ _

end ClassFormation


end NT0317Module19

/- Inlined from Common/LocalClassField/ProfiniteInteger.lean (Common.LocalClassField.ProfiniteInteger). -/
section NT0317Module20
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# normalized degree and Frobenius theory: the profinite integers

This file supplies the source-producing facts about `ℤ̂` used to normalize the
surjection in the opening datum of abstract valuation theory.  In particular,
multiplication by a positive integer identifies `ℤ̂` with the closed subgroup
`n ℤ̂`, which is the kernel of reduction modulo `n`.
-/

noncomputable section

/-- Distinct natural powers of the canonical positive generator of `ℤ̂` are
distinct.  This common exponent-uniqueness fact is independent of the later
reciprocity constructions that use it. -/
theorem proCIntegerOne_pow_nat_injective :
    Function.Injective (fun n : ℕ =>
      (Multiplicative.ofAdd (1 : ZHat)) ^ n) := by
  intro a b hab
  let m := a + b + 1
  have hm : 0 < m := by simp [m]
  have ha : a < m := by omega
  have hb : b < m := by omega
  have habAdd := congrArg Multiplicative.toAdd hab
  have habAdd' : a • (1 : ZHat) = b • (1 : ZHat) := by
    simpa using habAdd
  have habRed := congrArg (fun z : ZHat => zHatReduction m hm z) habAdd'
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  change zHatReduction m hm (a • (1 : ZHat)) =
      zHatReduction m hm (b • (1 : ZHat)) at habRed
  rw [map_nsmul, map_nsmul, hredOne] at habRed
  have hval := congrArg ZMod.val habRed
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

/-- Multiplication by `n` on the additive group of the profinite integers. -/
def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

/-- The defining evaluation formula for `zHatMulNat` is `zHatMulNat n x = n • x`. -/
@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl

private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv

/-- Multiplication by a positive integer is injective on `ℤ̂`. -/
theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj

/-- The image `n ℤ̂` is closed. -/
theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed

/-- Establishes the identity `zHatReduction n hn ((Int.castRingHom ZHat) a) = (a : ZMod n)`. -/
@[simp]
theorem zHatReduction_int (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn
        ((Int.castRingHom ZHat) a) =
      (a : ZMod n) :=
  rfl

/-- Reduction modulo a positive integer is onto. -/
theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

/--
Establishes the identity `zHatMulNat n ((Int.castRingHom ZHat) a) = (Int.castRingHom ZHat) ((n :
ℤ) * a)`.
-/
@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]

/-- The subgroup `n ℤ̂` is exactly the kernel of reduction modulo `n`. -/
theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure

/-- The additive index of `n ℤ̂` in `ℤ̂` is `n`. -/
theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

/-- Every additive subgroup of finite nonzero index in `ℤ̂` is the expected
principal subgroup.  Closedness is not needed: the quotient is abelian, so its
cardinality annihilates every quotient class, and comparison of indices forces
equality. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

/-- Index-explicit form of the classification of finite-index additive
subgroups of `ℤ̂`. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)

/-- A subgroup with finite quotient is the subgroup obtained by multiplying by
its index. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_finite_quotient
    (H : AddSubgroup ZHat) [Finite (ZHat ⧸ H)] :
    H = (zHatMulNat H.index).toAddMonoidHom.range :=
  zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    H.index_ne_zero_of_finite

/-- Multiplication by `n > 0` identifies `ℤ̂` continuously with its image. -/
noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- Division by `n` on the subgroup `n ℤ̂`. -/
noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm

/-- Establishes the identity `zHatMulNat n (zHatDivide n hn y) = y.1`. -/
@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)

/-- Establishes the identity `zHatDivide n hn ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x`. -/
@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x

end
end ClassFormation


end NT0317Module20

/- Inlined from Common/LocalClassField/AbstractExtensionSubgroup.lean (Common.LocalClassField.AbstractExtensionSubgroup). -/
section NT0317Module21
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/NormKernelVanishing.lean.
-/

namespace CyclicCohomology

universe NT0317univ21_u

/-- The closed subgroup of an upper field, viewed inside the subgroup
representing its base field. -/
abbrev extensionSubgroup {G : Type NT0317univ21_u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (_hLK : L.toSubgroup ≤ K.toSubgroup) :
    Subgroup K.toSubgroup :=
  L.toSubgroup.subgroupOf K.toSubgroup

@[simp]
theorem mem_extensionSubgroup_iff {G : Type NT0317univ21_u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (g : K.toSubgroup) :
    g ∈ extensionSubgroup K L hLK ↔ (g : G) ∈ L := Iff.rfl

theorem extensionSubgroup_isClosed {G : Type NT0317univ21_u} [Group G]
    [TopologicalSpace G] (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IsClosed (extensionSubgroup K L hLK : Set K.toSubgroup) := by
  change IsClosed ((fun x : K.toSubgroup => (x : G)) ⁻¹' (L : Set G))
  exact L.isClosed'.preimage continuous_subtype_val

end CyclicCohomology


end NT0317Module21

/- Inlined from Common/LocalClassField/HerbrandLowDegreeBasic.lean (Common.LocalClassField.HerbrandLowDegreeBasic). -/
section NT0317Module22
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace CyclicCohomology

/-!
# Low-degree Herbrand quotients

This reusable implementation supplies the low-degree cyclic cohomology used
by the class-formation and local class field theory layers.
-/

noncomputable section

open scoped BigOperators

namespace ProfiniteCohomology
namespace Herbrand

universe NT0317univ22_uG NT0317univ22_uA NT0317univ22_uB NT0317univ22_uC

/-- Herbrand-quotient theory: the finite-group norm `N_G a = ∏ g, g • a`
for a multiplicative `G`-module. -/
def tateNorm (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] (a : A) : A :=
  ∏ g : G, g • a

/-- Herbrand-quotient theory: the multiplicative coboundary `a^(σ-1)`. -/
def sigmaMinusOne (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] (σ : G) (a : A) : A :=
  σ • a * a⁻¹

/-- Herbrand-quotient theory: the fixed subgroup `A^G`. -/
def fixedSubgroup (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] : Subgroup A where
  carrier := {a | ∀ g : G, g • a = a}
  one_mem' := by
    intro g
    exact MulDistribMulAction.smul_one g
  mul_mem' := by
    intro a b ha hb g
    rw [MulDistribMulAction.smul_mul, ha g, hb g]
  inv_mem' := by
    intro a ha g
    calc
      g • a⁻¹ = (g • a)⁻¹ := smul_inv' g a
      _ = a⁻¹ := by rw [ha g]

variable {G : Type NT0317univ22_uG} {A : Type NT0317univ22_uA} {B : Type NT0317univ22_uB} {C : Type NT0317univ22_uC}
variable [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
variable [MulDistribMulAction G A] [MulDistribMulAction G B] [MulDistribMulAction G C]

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A `σ`-coboundary equal to `1` makes every element of the cyclic subgroup
generated by `σ` fix the point. -/
theorem smul_eq_of_mem_zpowers_of_sigmaMinusOne_eq_one
    {σ g : G} {a : A} (hg : g ∈ Subgroup.zpowers σ)
    (hσ : sigmaMinusOne G A σ a = 1) :
    g • a = a := by
  have hσa : σ • a = a := by
    exact mul_inv_eq_one.mp (by simpa [sigmaMinusOne] using hσ)
  exact smul_eq_self_of_mem_zpowers hg hσa

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- If `σ` generates `G`, then a trivial `σ`-coboundary is genuinely fixed by
all of `G`. -/
theorem fixed_of_forall_mem_zpowers_of_sigmaMinusOne_eq_one
    {σ : G} {a : A} (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hσ : sigmaMinusOne G A σ a = 1) :
    ∀ g : G, g • a = a := by
  intro g
  exact smul_eq_of_mem_zpowers_of_sigmaMinusOne_eq_one
    (G := G) (A := A) (g := g) (hg := hgen g) hσ

omit [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- First-isomorphism cardinality source for finite exactness calculations:
the cardinality of the source of a group homomorphism is the product of the
cardinalities of its kernel and range. -/
theorem monoidHom_card_eq_card_ker_mul_card_range
    {X : Type NT0317univ22_uA} {Y : Type NT0317univ22_uB} [Group X] [Group Y] [Finite X] (f : X →* Y) :
    Nat.card X = Nat.card (MonoidHom.ker f) * Nat.card (MonoidHom.range f) := by
  rw [← (MonoidHom.ker f).card_mul_index,
    Subgroup.index_ker]

omit [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Cardinality source for one exact spot of a group-hom sequence.  If
`range f = ker g`, then the middle group has cardinality
`#range(f) * #range(g)`. -/
theorem monoidHom_card_eq_card_range_mul_card_range_of_exact
    {X : Type NT0317univ22_uA} {Y : Type NT0317univ22_uB} {Z : Type NT0317univ22_uC} [Group X] [Group Y] [Group Z]
    [Finite Y]
    (f : X →* Y) (g : Y →* Z)
    (hexact : MonoidHom.range f = MonoidHom.ker g) :
    Nat.card Y = Nat.card (MonoidHom.range f) * Nat.card (MonoidHom.range g) := by
  rw [monoidHom_card_eq_card_ker_mul_card_range g, ← hexact]

omit [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- If `H ≤ K`, viewing `H` as a subgroup of `K` does not change its
cardinality. -/
theorem card_subgroupOf_eq_card
    {X : Type NT0317univ22_uA} [Group X] [Finite X] {H K : Subgroup X} (hHK : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The multiplicative induced module from the trivial subgroup, represented
as functions on `G` with the right-regular action. This is the concrete model
used in the low-degree Herbrand comparison. -/
@[reducible] def rightRegularFunctionMulDistribMulAction :
    MulDistribMulAction G (G → B) where
  smul g f := fun x => f (x * g)
  one_smul := by
    intro f
    change (fun x => f (x * 1)) = f
    funext x
    rw [mul_one]
  mul_smul := by
    intro g h f
    change (fun x => f (x * (g * h))) = fun x => f ((x * g) * h)
    funext x
    rw [mul_assoc]
  smul_mul := by
    intro g f h
    funext x
    rfl
  smul_one := by
    intro g
    funext x
    rfl

/-- An equivariant homomorphism commutes with the Tate norm. -/
theorem map_tateNorm (f : A →* B)
    (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (a : A) :
    f (tateNorm G A a) = tateNorm G B (f a) := by
  simp only [tateNorm, map_prod]
  exact Finset.prod_congr rfl (fun g _hg => hf g a)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The finite-group norm is multiplicative. -/
theorem tateNorm_mul (a b : A) :
    tateNorm G A (a * b) = tateNorm G A a * tateNorm G A b := by
  calc
    tateNorm G A (a * b) = ∏ g : G, (g • a) * (g • b) := by
      unfold tateNorm
      apply Finset.prod_congr rfl
      intro g _hg
      exact MulDistribMulAction.smul_mul g a b
    _ = tateNorm G A a * tateNorm G A b := by
      simp only [tateNorm, Finset.prod_mul_distrib]

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The Tate norm of the identity is the identity. -/
@[simp]
theorem tateNorm_one : tateNorm G A 1 = 1 := by
  unfold tateNorm
  exact Finset.prod_eq_one (fun g _hg => MulDistribMulAction.smul_one g)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The finite-group norm as a multiplicative homomorphism. -/
def tateNormHom : A →* A where
  toFun := tateNorm G A
  map_one' := tateNorm_one (G := G) (A := A)
  map_mul' := tateNorm_mul (G := G) (A := A)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The Tate norm homomorphism evaluates to the Tate norm. -/
@[simp]
theorem tateNormHom_apply (a : A) :
    tateNormHom (G := G) (A := A) a = tateNorm G A a :=
  rfl

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The Tate norm of an inverse is the inverse Tate norm. -/
theorem tateNorm_inv (a : A) : tateNorm G A a⁻¹ = (tateNorm G A a)⁻¹ :=
  map_inv (tateNormHom (G := G) (A := A)) a

omit [Fintype G] [CommGroup C] [MulDistribMulAction G C] in
/-- An equivariant homomorphism commutes with the sigma-minus-one operator. -/
theorem map_sigmaMinusOne (f : A →* B)
    (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (σ : G) (a : A) :
    f (sigmaMinusOne G A σ a) = sigmaMinusOne G B σ (f a) := by
  simp [sigmaMinusOne, hf σ a]

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The multiplicative coboundary `a ↦ a^(σ-1)` is multiplicative. -/
theorem sigmaMinusOne_mul (σ : G) (a b : A) :
    sigmaMinusOne G A σ (a * b) = sigmaMinusOne G A σ a * sigmaMinusOne G A σ b := by
  simp [sigmaMinusOne, mul_comm, mul_left_comm, mul_assoc]

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The multiplicative coboundary `a ↦ a^(σ-1)` as a homomorphism. -/
def sigmaMinusOneHom (σ : G) : A →* A where
  toFun := sigmaMinusOne G A σ
  map_one' := by simp [sigmaMinusOne, MulDistribMulAction.smul_one]
  map_mul' := sigmaMinusOne_mul (G := G) (A := A) σ

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The sigma-minus-one homomorphism evaluates to the sigma-minus-one operator. -/
@[simp]
theorem sigmaMinusOneHom_apply (σ : G) (a : A) :
    sigmaMinusOneHom (G := G) (A := A) σ a = sigmaMinusOne G A σ a :=
  rfl

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Rewriting used in the cyclic-cohomology exact sequence: changing a lift
by `a' * a⁻¹` changes `a^(σ-1)` by an element of `I_G A`. -/
theorem sigmaMinusOne_mul_inv_mul (σ : G) (a a' : A) :
    sigmaMinusOne G A σ a' =
      sigmaMinusOne G A σ (a' * a⁻¹) * sigmaMinusOne G A σ a := by
  simp only [sigmaMinusOne, MulDistribMulAction.smul_mul, smul_inv', mul_inv_rev]
  simp only [inv_inv]
  symm
  calc
    σ • a' * (σ • a)⁻¹ * (a * a'⁻¹) * (σ • a * a⁻¹)
        = σ • a' * (((σ • a)⁻¹ * σ • a) * ((a * a⁻¹) * a'⁻¹)) := by
          ac_rfl
    _ = σ • a' * a'⁻¹ := by simp

/-- Herbrand-quotient theory: the norm image `N_G A`. -/
def tateNormSubgroup (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] : Subgroup A :=
  MonoidHom.range (tateNormHom (G := G) (A := A))

/-- Herbrand-quotient theory: the norm kernel `{a | N_G a = 1}`. -/
def normKernelSubgroup (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] : Subgroup A :=
  MonoidHom.ker (tateNormHom (G := G) (A := A))

/-- Herbrand-quotient theory: the augmentation image `I_G A` for a chosen `σ`. -/
def augmentationSubgroup (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] (σ : G) : Subgroup A :=
  MonoidHom.range (sigmaMinusOneHom (G := G) (A := A) σ)

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- If `σ` generates `G`, the kernel of `a ↦ a^(σ-1)` is the fixed subgroup. -/
theorem sigmaMinusOneHom_ker_eq_fixedSubgroup
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    MonoidHom.ker (sigmaMinusOneHom (G := G) (A := A) σ) = fixedSubgroup G A := by
  ext a
  constructor
  · intro ha
    exact fixed_of_forall_mem_zpowers_of_sigmaMinusOne_eq_one
      (G := G) (A := A) (σ := σ) hgen (by simpa using ha)
  · intro ha
    change sigmaMinusOne G A σ a = 1
    simp [sigmaMinusOne, ha σ]

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Finite-module source: the norm homomorphism factors the cardinality of
`A` into norm-kernel and norm-image cardinalities. -/
theorem card_eq_card_normKernelSubgroup_mul_card_tateNormSubgroup [Finite A] :
    Nat.card A = Nat.card (normKernelSubgroup G A) * Nat.card (tateNormSubgroup G A) := by
  simpa [normKernelSubgroup, tateNormSubgroup] using
    monoidHom_card_eq_card_ker_mul_card_range (tateNormHom (G := G) (A := A))

omit [Fintype G] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Finite-module source: for a cyclic generator `σ`, the coboundary
homomorphism factors the cardinality of `A` into fixed and augmentation
cardinalities. -/
theorem card_eq_card_fixedSubgroup_mul_card_augmentationSubgroup
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) [Finite A] :
    Nat.card A = Nat.card (fixedSubgroup G A) * Nat.card (augmentationSubgroup G A σ) := by
  simpa [sigmaMinusOneHom_ker_eq_fixedSubgroup (G := G) (A := A) σ hgen,
    augmentationSubgroup] using
    monoidHom_card_eq_card_ker_mul_card_range
      (sigmaMinusOneHom (G := G) (A := A) σ)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Finite-module cardinality balance behind `h(G,A)=1`: for a finite cyclic
group action, the product `#A^G · #I_G A` equals `#ker N_G · #N_G A`. -/
theorem herbrand_finite_module_cardinality_balance
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) [Finite A] :
    Nat.card (fixedSubgroup G A) * Nat.card (augmentationSubgroup G A σ) =
      Nat.card (normKernelSubgroup G A) * Nat.card (tateNormSubgroup G A) := by
  rw [← card_eq_card_fixedSubgroup_mul_card_augmentationSubgroup
      (G := G) (A := A) σ hgen,
    ← card_eq_card_normKernelSubgroup_mul_card_tateNormSubgroup (G := G) (A := A)]

/-- Herbrand-quotient theory: multiplicative model of `H⁰(G,A)=A^G/N_G A`. -/
def HerbrandH0 (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] : Type NT0317univ22_uA :=
  fixedSubgroup G A ⧸ (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)

/-- Herbrand-quotient theory: multiplicative model of
`H^{-1}(G,A) = ker(N_G)/I_G A` for a chosen generator `σ`. -/
def HerbrandHMinusOne (G : Type NT0317univ22_uG) (A : Type NT0317univ22_uA) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] (σ : G) : Type NT0317univ22_uA :=
  normKernelSubgroup G A ⧸ (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Degree-zero Herbrand cohomology is a commutative group. -/
instance herbrandH0CommGroup : CommGroup (HerbrandH0 G A) := by
  unfold HerbrandH0
  infer_instance

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Degree-minus-one Herbrand cohomology is a commutative group. -/
instance herbrandHMinusOneCommGroup (σ : G) :
    CommGroup (HerbrandHMinusOne G A σ) := by
  unfold HerbrandHMinusOne
  infer_instance

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The sole public equivalence to the concrete quotient implementing
`H⁰(G,A)`. -/
def HerbrandH0.equiv :
    HerbrandH0 G A ≃*
      fixedSubgroup G A ⧸
        (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A) := by
  change
    (fixedSubgroup G A ⧸
        (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)) ≃*
      fixedSubgroup G A ⧸
        (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)
  exact MulEquiv.refl _

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The sole public equivalence to the concrete quotient implementing
`H⁻¹(G,A)`. -/
def HerbrandHMinusOne.equiv (σ : G) :
    HerbrandHMinusOne G A σ ≃*
      normKernelSubgroup G A ⧸
        (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A) := by
  change
    (normKernelSubgroup G A ⧸
        (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)) ≃*
      normKernelSubgroup G A ⧸
        (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)
  exact MulEquiv.refl _

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Canonical projection from fixed points to `H⁰(G,A)`. -/
def HerbrandH0.mk : fixedSubgroup G A →* HerbrandH0 G A := by
  unfold HerbrandH0
  exact QuotientGroup.mk'
    ((tateNormSubgroup G A).subgroupOf (fixedSubgroup G A))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Canonical projection from the norm kernel to `H⁻¹(G,A)`. -/
def HerbrandHMinusOne.mk (σ : G) :
    normKernelSubgroup G A →* HerbrandHMinusOne G A σ := by
  unfold HerbrandHMinusOne
  exact QuotientGroup.mk'
    ((augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The degree-zero quotient equivalence sends the canonical class to the raw quotient class. -/
@[simp]
theorem HerbrandH0.equiv_mk (a : fixedSubgroup G A) :
    HerbrandH0.equiv (G := G) (A := A) (HerbrandH0.mk a) =
      QuotientGroup.mk a := by
  rfl

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The degree-minus-one quotient equivalence sends the canonical class to the
raw quotient class. -/
@[simp]
theorem HerbrandHMinusOne.equiv_mk (σ : G) (a : normKernelSubgroup G A) :
    HerbrandHMinusOne.equiv (G := G) (A := A) σ
        (HerbrandHMinusOne.mk σ a) =
      QuotientGroup.mk a := by
  rfl

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Every degree-zero Herbrand class has a fixed-point representative. -/
theorem HerbrandH0.mk_surjective :
    Function.Surjective (HerbrandH0.mk (G := G) (A := A)) := by
  intro q
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective
    ((tateNormSubgroup G A).subgroupOf (fixedSubgroup G A))
    (HerbrandH0.equiv (G := G) (A := A) q)
  refine ⟨a, (HerbrandH0.equiv (G := G) (A := A)).injective ?_⟩
  rw [HerbrandH0.equiv_mk]
  exact ha

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Every degree-minus-one Herbrand class has a norm-kernel representative. -/
theorem HerbrandHMinusOne.mk_surjective (σ : G) :
    Function.Surjective (HerbrandHMinusOne.mk (G := G) (A := A) σ) := by
  intro q
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective
    ((augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A))
    (HerbrandHMinusOne.equiv (G := G) (A := A) σ q)
  refine ⟨a, (HerbrandHMinusOne.equiv (G := G) (A := A) σ).injective ?_⟩
  rw [HerbrandHMinusOne.equiv_mk]
  exact ha

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A fixed-point representative gives the trivial degree-zero class exactly
when it is a Tate norm. -/
@[simp]
theorem HerbrandH0.mk_eq_one_iff (a : fixedSubgroup G A) :
    HerbrandH0.mk a = 1 ↔ (a : A) ∈ tateNormSubgroup G A := by
  constructor
  · intro h
    have hraw :
        (QuotientGroup.mk a :
          fixedSubgroup G A ⧸
            (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)) = 1 := by
      simpa only [HerbrandH0.equiv_mk, map_one] using
        congrArg (HerbrandH0.equiv (G := G) (A := A)) h
    simpa only [Subgroup.mem_subgroupOf] using
      (QuotientGroup.eq_one_iff a).1 hraw
  · intro h
    apply (HerbrandH0.equiv (G := G) (A := A)).injective
    rw [HerbrandH0.equiv_mk, map_one]
    apply (QuotientGroup.eq_one_iff a).2
    simpa only [Subgroup.mem_subgroupOf] using h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A norm-kernel representative gives the trivial degree-minus-one class
exactly when it is an augmentation. -/
@[simp]
theorem HerbrandHMinusOne.mk_eq_one_iff (σ : G)
    (a : normKernelSubgroup G A) :
    HerbrandHMinusOne.mk σ a = 1 ↔
      (a : A) ∈ augmentationSubgroup G A σ := by
  constructor
  · intro h
    have hraw :
        (QuotientGroup.mk a :
          normKernelSubgroup G A ⧸
            (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)) = 1 := by
      simpa only [HerbrandHMinusOne.equiv_mk, map_one] using
        congrArg (HerbrandHMinusOne.equiv (G := G) (A := A) σ) h
    simpa only [Subgroup.mem_subgroupOf] using
      (QuotientGroup.eq_one_iff a).1 hraw
  · intro h
    apply (HerbrandHMinusOne.equiv (G := G) (A := A) σ).injective
    rw [HerbrandHMinusOne.equiv_mk, map_one]
    apply (QuotientGroup.eq_one_iff a).2
    simpa only [Subgroup.mem_subgroupOf] using h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Two degree-zero representatives agree exactly when their quotient is a Tate norm. -/
theorem HerbrandH0.mk_eq_mk_iff_div_mem (a b : fixedSubgroup G A) :
    HerbrandH0.mk a = HerbrandH0.mk b ↔
      (a : A) / b ∈ tateNormSubgroup G A := by
  constructor
  · intro h
    have hraw :
        (QuotientGroup.mk a :
          fixedSubgroup G A ⧸
            (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)) =
          QuotientGroup.mk b := by
      simpa only [HerbrandH0.equiv_mk] using
        congrArg (HerbrandH0.equiv (G := G) (A := A)) h
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_div] using
      (QuotientGroup.eq_iff_div_mem).1 hraw
  · intro h
    apply (HerbrandH0.equiv (G := G) (A := A)).injective
    rw [HerbrandH0.equiv_mk, HerbrandH0.equiv_mk]
    apply (QuotientGroup.eq_iff_div_mem).2
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_div] using h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Two degree-minus-one representatives agree exactly when their quotient is an augmentation. -/
theorem HerbrandHMinusOne.mk_eq_mk_iff_div_mem (σ : G)
    (a b : normKernelSubgroup G A) :
    HerbrandHMinusOne.mk σ a = HerbrandHMinusOne.mk σ b ↔
      (a : A) / b ∈ augmentationSubgroup G A σ := by
  constructor
  · intro h
    have hraw :
        (QuotientGroup.mk a :
          normKernelSubgroup G A ⧸
            (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)) =
          QuotientGroup.mk b := by
      simpa only [HerbrandHMinusOne.equiv_mk] using
        congrArg (HerbrandHMinusOne.equiv (G := G) (A := A) σ) h
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_div] using
      (QuotientGroup.eq_iff_div_mem).1 hraw
  · intro h
    apply (HerbrandHMinusOne.equiv (G := G) (A := A) σ).injective
    rw [HerbrandHMinusOne.equiv_mk, HerbrandHMinusOne.equiv_mk]
    apply (QuotientGroup.eq_iff_div_mem).2
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_div] using h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Two degree-zero representatives agree exactly when the inverse-times-second
ratio is a Tate norm. -/
theorem HerbrandH0.mk_eq_mk_iff_inv_mul_mem (a b : fixedSubgroup G A) :
    HerbrandH0.mk a = HerbrandH0.mk b ↔
      (a : A)⁻¹ * b ∈ tateNormSubgroup G A := by
  rw [HerbrandH0.mk_eq_mk_iff_div_mem]
  constructor
  · intro h
    have hinv := (tateNormSubgroup G A).inv_mem h
    simpa [div_eq_mul_inv, mul_comm] using hinv
  · intro h
    have hinv := (tateNormSubgroup G A).inv_mem h
    simpa [div_eq_mul_inv, mul_comm] using hinv

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Two degree-minus-one representatives agree exactly when the
inverse-times-second ratio is an augmentation. -/
theorem HerbrandHMinusOne.mk_eq_mk_iff_inv_mul_mem (σ : G)
    (a b : normKernelSubgroup G A) :
    HerbrandHMinusOne.mk σ a = HerbrandHMinusOne.mk σ b ↔
      (a : A)⁻¹ * b ∈ augmentationSubgroup G A σ := by
  rw [HerbrandHMinusOne.mk_eq_mk_iff_div_mem]
  constructor
  · intro h
    have hinv := (augmentationSubgroup G A σ).inv_mem h
    simpa [div_eq_mul_inv, mul_comm] using hinv
  · intro h
    have hinv := (augmentationSubgroup G A σ).inv_mem h
    simpa [div_eq_mul_inv, mul_comm] using hinv

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Eliminate a degree-zero Herbrand class through an arbitrary fixed-point
representative and the canonical class map. -/
protected theorem HerbrandH0.inductionOn
    {motive : HerbrandH0 G A → Prop} (q : HerbrandH0 G A)
    (h : ∀ a : fixedSubgroup G A, motive (HerbrandH0.mk a)) : motive q := by
  obtain ⟨a, rfl⟩ := HerbrandH0.mk_surjective (G := G) (A := A) q
  exact h a

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Eliminate a degree-minus-one Herbrand class through an arbitrary
norm-kernel representative and the canonical class map. -/
protected theorem HerbrandHMinusOne.inductionOn (σ : G)
    {motive : HerbrandHMinusOne G A σ → Prop}
    (q : HerbrandHMinusOne G A σ)
    (h : ∀ a : normKernelSubgroup G A,
      motive (HerbrandHMinusOne.mk σ a)) : motive q := by
  obtain ⟨a, rfl⟩ :=
    HerbrandHMinusOne.mk_surjective (G := G) (A := A) σ q
  exact h a

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Evaluate a function on `H⁰(G,A)` from a representative-level function
which is invariant under equality of canonical quotient classes.  This is the
non-homomorphic elimination API; clients never need the underlying quotient
relation. -/
noncomputable def HerbrandH0.liftOn {M : Sort*}
    (q : HerbrandH0 G A) (f : fixedSubgroup G A → M)
    (_h : ∀ a b, HerbrandH0.mk a = HerbrandH0.mk b → f a = f b) : M :=
  f (Classical.choose (HerbrandH0.mk_surjective (G := G) (A := A) q))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Eliminating a canonical degree-zero class evaluates the representative-level function. -/
@[simp]
theorem HerbrandH0.liftOn_mk {M : Sort*}
    (f : fixedSubgroup G A → M)
    (h : ∀ a b, HerbrandH0.mk a = HerbrandH0.mk b → f a = f b)
    (a : fixedSubgroup G A) :
    HerbrandH0.liftOn (HerbrandH0.mk a) f h = f a := by
  unfold HerbrandH0.liftOn
  apply h
  exact Classical.choose_spec
    (HerbrandH0.mk_surjective (G := G) (A := A) (HerbrandH0.mk a))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Evaluate a function on `H⁻¹(G,A)` from a representative-level
function which is invariant under equality of canonical quotient classes. -/
noncomputable def HerbrandHMinusOne.liftOn {M : Sort*} (σ : G)
    (q : HerbrandHMinusOne G A σ) (f : normKernelSubgroup G A → M)
    (_h : ∀ a b,
      HerbrandHMinusOne.mk σ a = HerbrandHMinusOne.mk σ b → f a = f b) : M :=
  f (Classical.choose
    (HerbrandHMinusOne.mk_surjective (G := G) (A := A) σ q))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Eliminating a canonical degree-minus-one class evaluates the representative-level function. -/
@[simp]
theorem HerbrandHMinusOne.liftOn_mk {M : Sort*} (σ : G)
    (f : normKernelSubgroup G A → M)
    (h : ∀ a b,
      HerbrandHMinusOne.mk σ a = HerbrandHMinusOne.mk σ b → f a = f b)
    (a : normKernelSubgroup G A) :
    HerbrandHMinusOne.liftOn σ (HerbrandHMinusOne.mk σ a) f h = f a := by
  unfold HerbrandHMinusOne.liftOn
  apply h
  exact Classical.choose_spec
    (HerbrandHMinusOne.mk_surjective (G := G) (A := A) σ
      (HerbrandHMinusOne.mk σ a))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Descend a homomorphism on fixed points through `H⁰(G,A)`. -/
def HerbrandH0.lift {M : Type*} [Group M]
    (f : fixedSubgroup G A →* M)
    (h : (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A) ≤ f.ker) :
    HerbrandH0 G A →* M := by
  unfold HerbrandH0
  exact QuotientGroup.lift
    ((tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)) f h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Descend a homomorphism on the norm kernel through `H⁻¹(G,A)`. -/
def HerbrandHMinusOne.lift {M : Type*} [Group M] (σ : G)
    (f : normKernelSubgroup G A →* M)
    (h : (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A) ≤
      f.ker) : HerbrandHMinusOne G A σ →* M := by
  unfold HerbrandHMinusOne
  exact QuotientGroup.lift
    ((augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)) f h

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A homomorphism descended through degree-zero Herbrand cohomology agrees on representatives. -/
@[simp]
theorem HerbrandH0.lift_mk {M : Type*} [Group M]
    (f : fixedSubgroup G A →* M)
    (h : (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A) ≤ f.ker)
    (a : fixedSubgroup G A) : HerbrandH0.lift f h (HerbrandH0.mk a) = f a := by
  rfl

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A homomorphism descended through degree-minus-one Herbrand cohomology agrees
on representatives. -/
@[simp]
theorem HerbrandHMinusOne.lift_mk {M : Type*} [Group M] (σ : G)
    (f : normKernelSubgroup G A →* M)
    (h : (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A) ≤
      f.ker) (a : normKernelSubgroup G A) :
    HerbrandHMinusOne.lift σ f h (HerbrandHMinusOne.mk σ a) = f a := by
  rfl

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Degree-zero Herbrand cohomology is finite when the coefficient group is finite. -/
noncomputable instance herbrandH0FiniteOfFinite [Finite A] :
    Finite (HerbrandH0 G A) := by
  exact Finite.of_equiv
    (fixedSubgroup G A ⧸
      (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A))
    (HerbrandH0.equiv (G := G) (A := A)).symm.toEquiv

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Degree-minus-one Herbrand cohomology is finite when the coefficient group is finite. -/
noncomputable instance herbrandHMinusOneFiniteOfFinite (σ : G) [Finite A] :
    Finite (HerbrandHMinusOne G A σ) := by
  exact Finite.of_equiv
    (normKernelSubgroup G A ⧸
      (augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A))
    (HerbrandHMinusOne.equiv (G := G) (A := A) σ).symm.toEquiv

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Fixed subgroup of the right-regular multiplicative induced module. -/
abbrev rightRegularFunctionFixedSubgroup : Subgroup (G → B) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact fixedSubgroup G (G → B)

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Norm image subgroup of the right-regular multiplicative induced module. -/
abbrev rightRegularFunctionTateNormSubgroup : Subgroup (G → B) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact tateNormSubgroup G (G → B)

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- `H⁰` of the right-regular multiplicative induced module. -/
def rightRegularFunctionHerbrandH0 := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact HerbrandH0 G (G → B)

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Degree-zero Herbrand cohomology of right-regular functions is a commutative group. -/
noncomputable instance rightRegularFunctionHerbrandH0CommGroup :
    CommGroup (rightRegularFunctionHerbrandH0 (G := G) (B := B)) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  change CommGroup (HerbrandH0 G (G → B))
  infer_instance

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Norm-kernel subgroup of the right-regular multiplicative induced module. -/
abbrev rightRegularFunctionNormKernelSubgroup : Subgroup (G → B) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact normKernelSubgroup G (G → B)

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Augmentation subgroup of the right-regular multiplicative induced module. -/
abbrev rightRegularFunctionAugmentationSubgroup (σ : G) : Subgroup (G → B) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact augmentationSubgroup G (G → B) σ

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- `H^{-1}` of the right-regular multiplicative induced module. -/
def rightRegularFunctionHerbrandHMinusOne (σ : G) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact HerbrandHMinusOne G (G → B) σ

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Degree-minus-one Herbrand cohomology of right-regular functions is a commutative group. -/
noncomputable instance rightRegularFunctionHerbrandHMinusOneCommGroup (σ : G) :
    CommGroup
      (rightRegularFunctionHerbrandHMinusOne (G := G) (B := B) σ) := by
  letI := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  change CommGroup (HerbrandHMinusOne G (G → B) σ)
  infer_instance

/-- The norm of a multiplicative coboundary is trivial. This is the calculation
`N_G(b^(σ-1)) = 1` used in the low-degree cyclic-cohomology exact sequence. -/
theorem tateNorm_sigmaMinusOne_eq_one (σ : G) (a : A) :
    tateNorm G A (sigmaMinusOne G A σ a) = 1 := by
  have hshift : (∏ g : G, (g * σ) • a) = ∏ g : G, g • a := by
    exact Fintype.prod_equiv (Equiv.mulRight σ)
      (fun g : G => (g * σ) • a) (fun g : G => g • a) (by intro g; rfl)
  calc
    tateNorm G A (sigmaMinusOne G A σ a) = ∏ g : G, ((g * σ) • a) * (g • a)⁻¹ := by
      unfold tateNorm sigmaMinusOne
      apply Finset.prod_congr rfl
      intro g _hg
      calc
        g • (σ • a * a⁻¹) = g • (σ • a) * g • a⁻¹ :=
          MulDistribMulAction.smul_mul g (σ • a) a⁻¹
        _ = (g * σ) • a * (g • a)⁻¹ := by
          rw [← SemigroupAction.mul_smul, smul_inv']
    _ = (∏ g : G, (g * σ) • a) * ∏ g : G, (g • a)⁻¹ := by
      exact Finset.prod_mul_distrib
    _ = 1 := by
      rw [hshift, Finset.prod_inv_distrib, mul_inv_cancel]

/-- The augmentation image lies in the norm kernel. -/
theorem augmentationSubgroup_le_normKernelSubgroup (σ : G) :
    augmentationSubgroup G A σ ≤ normKernelSubgroup G A := by
  intro a ha
  rcases ha with ⟨b, rfl⟩
  exact tateNorm_sigmaMinusOne_eq_one (G := G) (A := A) σ b

/-- The norm is fixed by every group element, placing `N_G b` in `A^G` in the
low-degree cyclic-cohomology exact sequence. -/
theorem smul_tateNorm_eq (h : G) (a : A) :
    h • tateNorm G A a = tateNorm G A a := by
  have hmap : h • (∏ g : G, g • a) = ∏ g : G, h • (g • a) := by
    exact map_prod (MulDistribMulAction.toMonoidHom A h) (fun g : G => g • a) Finset.univ
  have hshift : (∏ g : G, (h * g) • a) = ∏ g : G, g • a := by
    exact Fintype.prod_equiv (Equiv.mulLeft h)
      (fun g : G => (h * g) • a) (fun g : G => g • a) (by intro g; rfl)
  calc
    h • tateNorm G A a = ∏ g : G, h • (g • a) := by
      simpa [tateNorm] using hmap
    _ = ∏ g : G, (h * g) • a := by
      apply Finset.prod_congr rfl
      intro g _hg
      exact (SemigroupAction.mul_smul h g a).symm
    _ = tateNorm G A a := by
      simpa [tateNorm] using hshift

/-- The norm image lies in the fixed subgroup, as in Herbrand-quotient theory. -/
theorem tateNormSubgroup_le_fixedSubgroup :
    tateNormSubgroup G A ≤ fixedSubgroup G A := by
  intro a ha g
  rcases ha with ⟨b, rfl⟩
  exact smul_tateNorm_eq (G := G) (A := A) g b

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A quotient-level criterion for vanishing of `H⁰`: if every fixed point is
a norm, then the low-degree Herbrand `H⁰` quotient is a subsingleton. -/
theorem herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
    (h : fixedSubgroup G A ≤ tateNormSubgroup G A) :
    Subsingleton (HerbrandH0 G A) := by
  refine ⟨fun q r => ?_⟩
  have hq : q = 1 := by
    refine HerbrandH0.inductionOn (motive := fun z => z = 1) q ?_
    intro a
    apply (HerbrandH0.mk_eq_one_iff (G := G) (A := A) a).2
    exact h a.2
  have hr : r = 1 := by
    refine HerbrandH0.inductionOn (motive := fun z => z = 1) r ?_
    intro a
    apply (HerbrandH0.mk_eq_one_iff (G := G) (A := A) a).2
    exact h a.2
  rw [hq, hr]

/-- Degree-zero Herbrand cohomology is trivial exactly when every fixed
element is a Tate norm. -/
theorem herbrandH0_subsingleton_iff_fixed_le_tateNormSubgroup :
    Subsingleton (HerbrandH0 G A) ↔
      fixedSubgroup G A ≤ tateNormSubgroup G A := by
  constructor
  · intro h a ha
    apply (HerbrandH0.mk_eq_one_iff (G := G) (A := A) ⟨a, ha⟩).1
    exact h.elim _ _
  · exact herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
      (G := G) (A := A)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- A quotient-level criterion for vanishing of `H^{-1}`: if every norm-kernel
element is an augmentation element, then the low-degree Herbrand `H^{-1}`
quotient is a subsingleton. -/
theorem herbrandHMinusOne_subsingleton_of_normKernel_le_augmentationSubgroup
    (σ : G) (h : normKernelSubgroup G A ≤ augmentationSubgroup G A σ) :
    Subsingleton (HerbrandHMinusOne G A σ) := by
  refine ⟨fun q r => ?_⟩
  have hq : q = 1 := by
    refine HerbrandHMinusOne.inductionOn σ
      (motive := fun z => z = 1) q ?_
    intro a
    apply (HerbrandHMinusOne.mk_eq_one_iff (G := G) (A := A) σ a).2
    exact h a.2
  have hr : r = 1 := by
    refine HerbrandHMinusOne.inductionOn σ
      (motive := fun z => z = 1) r ?_
    intro a
    apply (HerbrandHMinusOne.mk_eq_one_iff (G := G) (A := A) σ a).2
    exact h a.2
  rw [hq, hr]

/-- Degree-minus-one Herbrand cohomology is trivial exactly when every
norm-kernel element is an augmentation element. -/
theorem herbrandHMinusOne_subsingleton_iff_normKernel_le_augmentationSubgroup
    (σ : G) :
    Subsingleton (HerbrandHMinusOne G A σ) ↔
      normKernelSubgroup G A ≤ augmentationSubgroup G A σ := by
  constructor
  · intro h a ha
    apply (HerbrandHMinusOne.mk_eq_one_iff (G := G) (A := A) σ ⟨a, ha⟩).1
    exact h.elim _ _
  · exact herbrandHMinusOne_subsingleton_of_normKernel_le_augmentationSubgroup
      (G := G) (A := A) σ

omit [Fintype G] [CommGroup C] [MulDistribMulAction G C] in
/-- The inverse of an equivariant multiplicative equivalence is equivariant. -/
theorem mulEquiv_symm_commutes_smul
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    ∀ (g : G) (b : B), e.symm (g • b) = g • e.symm b := by
  intro g b
  apply e.injective
  calc
    e (e.symm (g • b)) = g • b := e.apply_symm_apply (g • b)
    _ = g • e (e.symm b) := by rw [e.apply_symm_apply]
    _ = e (g • e.symm b) := (he g (e.symm b)).symm

omit [CommGroup C] [MulDistribMulAction G C] in
/-- Transport the `H⁰` vanishing source `A^G ≤ N_G A` across an equivariant
multiplicative equivalence. -/
theorem fixed_le_tateNormSubgroup_of_mulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a)
    (hB : fixedSubgroup G B ≤ tateNormSubgroup G B) :
    fixedSubgroup G A ≤ tateNormSubgroup G A := by
  intro a ha
  have hea : e a ∈ fixedSubgroup G B := by
    intro g
    rw [← he g a, ha g]
  rcases hB hea with ⟨b, hb⟩
  refine ⟨e.symm b, ?_⟩
  apply e.injective
  calc
    e (tateNorm G A (e.symm b)) =
        tateNorm G B (e (e.symm b)) :=
      map_tateNorm (G := G) (A := A) (B := B) e.toMonoidHom
        (fun g a => by simpa using he g a) (e.symm b)
    _ = tateNorm G B b := by rw [e.apply_symm_apply]
    _ = e a := hb

omit [CommGroup C] [MulDistribMulAction G C] in
/-- Transport the `H^{-1}` vanishing source `ker N_G ≤ I_G A` across an
equivariant multiplicative equivalence. -/
theorem normKernel_le_augmentationSubgroup_of_mulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a)
    (σ : G) (hB : normKernelSubgroup G B ≤ augmentationSubgroup G B σ) :
    normKernelSubgroup G A ≤ augmentationSubgroup G A σ := by
  intro a ha
  have haNorm : tateNorm G A a = 1 := by
    simpa [normKernelSubgroup] using ha
  have hea : e a ∈ normKernelSubgroup G B := by
    change tateNorm G B (e a) = 1
    calc
      tateNorm G B (e a) = e (tateNorm G A a) :=
        (map_tateNorm (G := G) (A := A) (B := B) e.toMonoidHom
          (fun g a => by simpa using he g a) a).symm
      _ = e 1 := by rw [haNorm]
      _ = 1 := by simp
  rcases hB hea with ⟨b, hb⟩
  refine ⟨e.symm b, ?_⟩
  apply e.injective
  calc
    e (sigmaMinusOne G A σ (e.symm b)) =
        sigmaMinusOne G B σ (e (e.symm b)) :=
      map_sigmaMinusOne (G := G) (A := A) (B := B) e.toMonoidHom
        (fun g a => by simpa using he g a) σ (e.symm b)
    _ = sigmaMinusOne G B σ b := by rw [e.apply_symm_apply]
    _ = e a := hb

omit [CommGroup C] [MulDistribMulAction G C] in
/-- Transport low-degree `H⁰` triviality across an equivariant multiplicative
equivalence. -/
theorem herbrandH0_subsingleton_of_mulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a)
    (hB : fixedSubgroup G B ≤ tateNormSubgroup G B) :
    Subsingleton (HerbrandH0 G A) :=
  herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
    (G := G) (A := A)
    (fixed_le_tateNormSubgroup_of_mulEquiv (G := G) (A := A) (B := B) e he hB)

omit [CommGroup C] [MulDistribMulAction G C] in
/-- Transport low-degree `H^{-1}` triviality across an equivariant
multiplicative equivalence. -/
theorem herbrandHMinusOne_subsingleton_of_mulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a)
    (σ : G) (hB : normKernelSubgroup G B ≤ augmentationSubgroup G B σ) :
    Subsingleton (HerbrandHMinusOne G A σ) :=
  herbrandHMinusOne_subsingleton_of_normKernel_le_augmentationSubgroup
    (G := G) (A := A) σ
    (normKernel_le_augmentationSubgroup_of_mulEquiv
      (G := G) (A := A) (B := B) e he σ hB)

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Membership in the right-regular norm kernel is the single product
condition `∏ g, f g = 1`. -/
theorem rightRegularFunction_mem_normKernelSubgroup_iff (f : G → B) :
    f ∈ rightRegularFunctionNormKernelSubgroup (G := G) (B := B) ↔
      (∏ g : G, f g) = 1 := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  have hnorm (x : G) : tateNorm G (G → B) f x = ∏ g : G, f g := by
    calc
      tateNorm G (G → B) f x = ∏ g : G, f (x * g) := by
        unfold tateNorm
        let ev : (G → B) →* B := {
          toFun q := q x
          map_one' := rfl
          map_mul' := by
            intro q r
            rfl
        }
        calc
          ((∏ c : G, c • f) : G → B) x = ev (∏ c : G, c • f) := rfl
          _ = ∏ c : G, ev (c • f) := by rw [map_prod]
          _ = ∏ c : G, f (x * c) := by
            refine Finset.prod_congr rfl ?_
            intro c _hc
            change (c • f) x = f (x * c)
            rfl
      _ = ∏ g : G, f g := by
        exact Fintype.prod_equiv (Equiv.mulLeft x)
          (fun g : G => f (x * g)) (fun g : G => f g) (by intro g; rfl)
  constructor
  · intro hf
    change tateNorm G (G → B) f = 1 at hf
    have hx := congrArg (fun q : G → B => q 1) hf
    calc
      (∏ g : G, f g) = tateNorm G (G → B) f 1 := (hnorm 1).symm
      _ = 1 := by simpa using hx
  · intro hf
    change tateNorm G (G → B) f = 1
    funext x
    calc
      tateNorm G (G → B) f x = ∏ g : G, f g := hnorm x
      _ = 1 := hf

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The partial primitive along the cyclic powers of `σ`.  This is the
candidate used to solve `b (x * σ) * (b x)⁻¹ = f x` on the right-regular
induced module. -/
def rightRegularCyclicPartialProduct (σ : G) (f : G → B) (i : ℕ) : B :=
  (Finset.range i).prod (fun k => f (σ ^ k))

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The partial primitive starts at `1`. -/
theorem rightRegularCyclicPartialProduct_zero (σ : G) (f : G → B) :
    rightRegularCyclicPartialProduct (G := G) (B := B) σ f 0 = 1 := by
  simp [rightRegularCyclicPartialProduct]

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Successor step for the cyclic partial primitive. -/
theorem rightRegularCyclicPartialProduct_succ (σ : G) (f : G → B) (i : ℕ) :
    rightRegularCyclicPartialProduct (G := G) (B := B) σ f (i + 1) =
      rightRegularCyclicPartialProduct (G := G) (B := B) σ f i * f (σ ^ i) := by
  simp [rightRegularCyclicPartialProduct, Finset.prod_range_succ]

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The successor step is the desired coboundary equation away from the
wrap-around point. -/
theorem rightRegularCyclicPartialProduct_succ_mul_inv
    (σ : G) (f : G → B) (i : ℕ) :
    rightRegularCyclicPartialProduct (G := G) (B := B) σ f (i + 1) *
        (rightRegularCyclicPartialProduct (G := G) (B := B) σ f i)⁻¹ =
      f (σ ^ i) := by
  rw [rightRegularCyclicPartialProduct_succ]
  simp [mul_comm, mul_assoc]

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The product-one condition gives the wrap-around coboundary equation for
the cyclic partial primitive. -/
theorem rightRegularCyclicPartialProduct_wrap_mul_inv_of_eq_one
    (σ : G) (f : G → B) {n : ℕ} (hn : 0 < n)
    (hprod : rightRegularCyclicPartialProduct (G := G) (B := B) σ f n = 1) :
    rightRegularCyclicPartialProduct (G := G) (B := B) σ f 0 *
        (rightRegularCyclicPartialProduct (G := G) (B := B) σ f (n - 1))⁻¹ =
      f (σ ^ (n - 1)) := by
  cases n with
  | zero => cases hn
  | succ n =>
      have hlast :
          rightRegularCyclicPartialProduct (G := G) (B := B) σ f n * f (σ ^ n) = 1 := by
        simpa [rightRegularCyclicPartialProduct_succ] using hprod
      have hinv :
          (rightRegularCyclicPartialProduct (G := G) (B := B) σ f n)⁻¹ = f (σ ^ n) :=
        (mul_eq_one_iff_inv_eq).1 hlast
      simpa [rightRegularCyclicPartialProduct, hinv]

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The canonical `ZMod |G|` index of a group element with respect to a chosen
cyclic generator. -/
noncomputable def rightRegularCyclicIndex
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : G) :
    ZMod (Fintype.card G) :=
  Classical.choose (IsCyclic.unique_zpow_zmod (a := σ) hgen x)

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The cyclic index represents the original group element. -/
theorem rightRegularCyclicIndex_spec
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : G) :
    x = σ ^ (rightRegularCyclicIndex (G := G) σ hgen x).val := by
  simpa [rightRegularCyclicIndex] using
    (Classical.choose_spec (IsCyclic.unique_zpow_zmod (a := σ) hgen x)).1

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- If a concrete `ZMod |G|` representative is known, the cyclic index chooser
returns it. -/
theorem rightRegularCyclicIndex_eq_of_repr
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {x : G} {m : ZMod (Fintype.card G)} (hm : x = σ ^ m.val) :
    rightRegularCyclicIndex (G := G) σ hgen x = m := by
  exact ((Classical.choose_spec (IsCyclic.unique_zpow_zmod (a := σ) hgen x)).2 m hm).symm

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- On natural powers in the standard range, the cyclic index has the expected
value. -/
theorem rightRegularCyclicIndex_val_pow_of_lt
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {i : ℕ} (hi : i < Fintype.card G) :
    (rightRegularCyclicIndex (G := G) σ hgen (σ ^ i)).val = i := by
  have hidx :
      rightRegularCyclicIndex (G := G) σ hgen (σ ^ i) =
        (i : ZMod (Fintype.card G)) := by
    apply rightRegularCyclicIndex_eq_of_repr (G := G) σ hgen
    simp [ZMod.val_natCast_of_lt hi]
  rw [hidx, ZMod.val_natCast_of_lt hi]

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The group-element-indexed primitive candidate obtained from the cyclic
partial products. -/
noncomputable def rightRegularCyclicPrimitive
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (f : G → B) : G → B :=
  fun x =>
    rightRegularCyclicPartialProduct (G := G) (B := B) σ f
      (rightRegularCyclicIndex (G := G) σ hgen x).val

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Away from the wrap-around index, the cyclic primitive solves the
right-regular coboundary equation. -/
theorem rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_index_succ_lt
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (f : G → B) (x : G)
    (hix : (rightRegularCyclicIndex (G := G) σ hgen x).val + 1 < Fintype.card G) :
    rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f (x * σ) *
        (rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f x)⁻¹ =
      f x := by
  let i := (rightRegularCyclicIndex (G := G) σ hgen x).val
  have hi : i + 1 < Fintype.card G := by
    simpa [i] using hix
  have hx : x = σ ^ i := by
    simpa [i] using rightRegularCyclicIndex_spec (G := G) σ hgen x
  have hxσ : x * σ = σ ^ (i + 1) := by
    calc
      x * σ = σ ^ i * σ := by rw [hx]
      _ = σ ^ (i + 1) := (pow_succ σ i).symm
  have hidx_xσ :
      (rightRegularCyclicIndex (G := G) σ hgen (x * σ)).val = i + 1 := by
    rw [hxσ]
    exact rightRegularCyclicIndex_val_pow_of_lt (G := G) σ hgen hi
  change rightRegularCyclicPartialProduct (G := G) (B := B) σ f
        (rightRegularCyclicIndex (G := G) σ hgen (x * σ)).val *
      (rightRegularCyclicPartialProduct (G := G) (B := B) σ f
        (rightRegularCyclicIndex (G := G) σ hgen x).val)⁻¹ = f x
  rw [hidx_xσ, show (rightRegularCyclicIndex (G := G) σ hgen x).val = i by rfl, hx]
  exact rightRegularCyclicPartialProduct_succ_mul_inv (G := G) (B := B) σ f i

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- At the wrap-around index, the product-one condition makes the cyclic
primitive solve the right-regular coboundary equation. -/
theorem rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_index_eq_card_sub_one
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (f : G → B) (x : G)
    (hix : (rightRegularCyclicIndex (G := G) σ hgen x).val = Fintype.card G - 1)
    (hprod :
      rightRegularCyclicPartialProduct (G := G) (B := B) σ f (Fintype.card G) = 1) :
    rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f (x * σ) *
        (rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f x)⁻¹ =
      f x := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  let i := (rightRegularCyclicIndex (G := G) σ hgen x).val
  have hi : i = Fintype.card G - 1 := by
    simpa [i] using hix
  have hx : x = σ ^ i := by
    simpa [i] using rightRegularCyclicIndex_spec (G := G) σ hgen x
  have horder : orderOf σ = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using
      orderOf_eq_card_of_forall_mem_zpowers (g := σ) hgen
  have hpow_card : σ ^ Fintype.card G = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one σ
  have hxσ : x * σ = 1 := by
    calc
      x * σ = σ ^ i * σ := by rw [hx]
      _ = σ ^ (i + 1) := (pow_succ σ i).symm
      _ = σ ^ Fintype.card G := by
        rw [hi, Nat.sub_add_cancel (Nat.succ_le_of_lt hcard_pos)]
      _ = 1 := hpow_card
  have hidx_xσ :
      (rightRegularCyclicIndex (G := G) σ hgen (x * σ)).val = 0 := by
    have hidx :
        rightRegularCyclicIndex (G := G) σ hgen (x * σ) =
          (0 : ZMod (Fintype.card G)) := by
      apply rightRegularCyclicIndex_eq_of_repr (G := G) σ hgen
      simp [hxσ]
    rw [hidx]
    simp
  have hwrap :
      rightRegularCyclicPartialProduct (G := G) (B := B) σ f 0 *
          (rightRegularCyclicPartialProduct (G := G) (B := B) σ f
            (Fintype.card G - 1))⁻¹ =
        f (σ ^ (Fintype.card G - 1)) :=
    rightRegularCyclicPartialProduct_wrap_mul_inv_of_eq_one
      (G := G) (B := B) σ f hcard_pos hprod
  change rightRegularCyclicPartialProduct (G := G) (B := B) σ f
        (rightRegularCyclicIndex (G := G) σ hgen (x * σ)).val *
      (rightRegularCyclicPartialProduct (G := G) (B := B) σ f
        (rightRegularCyclicIndex (G := G) σ hgen x).val)⁻¹ = f x
  rw [hidx_xσ, hix, hx, hi]
  exact hwrap

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- If the cyclic partial product over a full period is `1`, the group-indexed
cyclic primitive solves the right-regular coboundary equation at every point. -/
theorem rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_partialProduct_eq_one
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (f : G → B)
    (hprod :
      rightRegularCyclicPartialProduct (G := G) (B := B) σ f (Fintype.card G) = 1)
    (x : G) :
    rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f (x * σ) *
        (rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f x)⁻¹ =
      f x := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have : NeZero (Fintype.card G) := ⟨hcard_pos.ne'⟩
  let i := (rightRegularCyclicIndex (G := G) σ hgen x).val
  have hi_lt : i < Fintype.card G := by
    simpa [i] using ZMod.val_lt (rightRegularCyclicIndex (G := G) σ hgen x)
  by_cases hsucc : i + 1 < Fintype.card G
  · exact rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_index_succ_lt
      (G := G) (B := B) σ hgen f x (by simpa [i] using hsucc)
  · have hsucc_le : i + 1 ≤ Fintype.card G := Nat.succ_le_of_lt hi_lt
    have hcard_le : Fintype.card G ≤ i + 1 := le_of_not_gt hsucc
    have hsucc_eq : i + 1 = Fintype.card G := le_antisymm hsucc_le hcard_le
    have hlast : i = Fintype.card G - 1 := by
      rw [← hsucc_eq]
      simp
    exact rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_index_eq_card_sub_one
      (G := G) (B := B) σ hgen f x (by simpa [i] using hlast) hprod

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- A right-regular norm-kernel element has product `1` along one full cyclic
enumeration by a generator. -/
theorem rightRegularFunction_prod_powers_eq_one_of_mem_normKernel
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {f : G → B}
    (hf : f ∈ rightRegularFunctionNormKernelSubgroup (G := G) (B := B)) :
    (Finset.range (Nat.card G)).prod (fun i => f (σ ^ i)) = 1 := by
  classical
  have hprod : (∏ g : G, f g) = 1 :=
    (rightRegularFunction_mem_normKernelSubgroup_iff (G := G) (B := B) f).1 hf
  have hcard : orderOf σ = Nat.card G :=
    orderOf_eq_card_of_forall_mem_zpowers (g := σ) hgen
  have hinj : Set.InjOn (fun i : ℕ => σ ^ i) (Finset.range (Nat.card G) : Set ℕ) := by
    intro i hi j hj hij
    have hmod : i ≡ j [MOD orderOf σ] := (pow_eq_pow_iff_modEq (x := σ)).1 hij
    rw [hcard] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod (by simpa using hi) (by simpa using hj)
  have himage :
      Finset.image (fun i : ℕ => σ ^ i) (Finset.range (Nat.card G)) = Finset.univ :=
    IsCyclic.image_range_card (a := σ) hgen
  calc
    (Finset.range (Nat.card G)).prod (fun i => f (σ ^ i)) =
        (Finset.image (fun i : ℕ => σ ^ i) (Finset.range (Nat.card G))).prod
          (fun x => f x) := by
      exact (Finset.prod_image (s := Finset.range (Nat.card G))
        (g := fun i : ℕ => σ ^ i) (f := f) hinj).symm
    _ = ∏ x : G, f x := by
      rw [himage]
    _ = 1 := hprod

omit [Fintype G] [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Membership in the right-regular augmentation subgroup is the pointwise
difference equation `b (x * σ) * (b x)⁻¹ = f x`. -/
theorem rightRegularFunction_mem_augmentationSubgroup_iff
    (σ : G) (f : G → B) :
    f ∈ rightRegularFunctionAugmentationSubgroup (G := G) (B := B) σ ↔
      ∃ b : G → B, ∀ x : G, b (x * σ) * (b x)⁻¹ = f x := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  constructor
  · intro hf
    change f ∈ augmentationSubgroup G (G → B) σ at hf
    rcases hf with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x
    have hx := congrArg (fun q : G → B => q x) hb
    change b (x * σ) * (b x)⁻¹ = f x at hx
    exact hx
  · rintro ⟨b, hb⟩
    change f ∈ augmentationSubgroup G (G → B) σ
    refine ⟨b, ?_⟩
    funext x
    change b (x * σ) * (b x)⁻¹ = f x
    exact hb x

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Concrete `H^{-1}` source for the right-regular multiplicative induced
module: every norm-kernel element is an augmentation element. -/
theorem rightRegularFunction_normKernel_le_augmentationSubgroup
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    rightRegularFunctionNormKernelSubgroup (G := G) (B := B) ≤
      rightRegularFunctionAugmentationSubgroup (G := G) (B := B) σ := by
  intro f hf
  have hprod_nat :
      (Finset.range (Nat.card G)).prod (fun i => f (σ ^ i)) = 1 :=
    rightRegularFunction_prod_powers_eq_one_of_mem_normKernel
      (G := G) (B := B) σ hgen hf
  have hprod :
      rightRegularCyclicPartialProduct (G := G) (B := B) σ f (Fintype.card G) = 1 := by
    simpa [rightRegularCyclicPartialProduct, Nat.card_eq_fintype_card] using hprod_nat
  rw [rightRegularFunction_mem_augmentationSubgroup_iff (G := G) (B := B) σ f]
  refine ⟨rightRegularCyclicPrimitive (G := G) (B := B) σ hgen f, ?_⟩
  intro x
  exact rightRegularCyclicPrimitive_mul_sigma_mul_inv_of_partialProduct_eq_one
    (G := G) (B := B) σ hgen f hprod x

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The `H^{-1}` quotient of the right-regular multiplicative induced module
is trivial for a cyclic group generated by `σ`. -/
theorem rightRegularFunction_herbrandHMinusOne_subsingleton
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Subsingleton (rightRegularFunctionHerbrandHMinusOne (G := G) (B := B) σ) := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact herbrandHMinusOne_subsingleton_of_normKernel_le_augmentationSubgroup
    (G := G) (A := G → B) σ
    (rightRegularFunction_normKernel_le_augmentationSubgroup
      (G := G) (B := B) σ hgen)

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Concrete `H⁰` source for induced modules: for the right-regular
multiplicative induced module `G → B`, every fixed point is a norm. -/
theorem rightRegularFunction_fixed_le_tateNormSubgroup :
    rightRegularFunctionFixedSubgroup (G := G) (B := B) ≤
      rightRegularFunctionTateNormSubgroup (G := G) (B := B) := by
  classical
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  intro f hf
  change f ∈ fixedSubgroup G (G → B) at hf
  change f ∈ tateNormSubgroup G (G → B)
  let d : G → B := fun y => if y = 1 then f 1 else 1
  refine ⟨d, ?_⟩
  funext x
  have hfixed_x : f x = f 1 := by
    have hx := congrArg (fun q : G → B => q 1) (hf x)
    change f (1 * x) = f 1 at hx
    simpa using hx
  calc
    tateNorm G (G → B) d x = ∏ g : G, d (x * g) := by
      unfold tateNorm
      let ev : (G → B) →* B := {
        toFun q := q x
        map_one' := rfl
        map_mul' := by
          intro q r
          rfl
      }
      calc
        ((∏ c : G, c • d) : G → B) x = ev (∏ c : G, c • d) := rfl
        _ = ∏ c : G, ev (c • d) := by rw [map_prod]
        _ = ∏ c : G, d (x * c) := by
          refine Finset.prod_congr rfl ?_
          intro c _hc
          change (c • d) x = d (x * c)
          rfl
    _ = f 1 := by
      calc
        (∏ g : G, d (x * g)) = d (x * x⁻¹) := by
          refine Finset.prod_eq_single (s := Finset.univ) x⁻¹ ?_ ?_
          · intro g _hg hg
            have hxg : x * g ≠ 1 := by
              intro hxg_one
              apply hg
              calc
                g = 1 * g := by simp
                _ = (x⁻¹ * x) * g := by simp
                _ = x⁻¹ * (x * g) := by rw [mul_assoc]
                _ = x⁻¹ * 1 := by rw [hxg_one]
                _ = x⁻¹ := by simp
            simp [d, hxg]
          · intro hxinv
            simp at hxinv
        _ = f 1 := by simp [d]
    _ = f x := hfixed_x.symm

omit [CommGroup A] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- The `H⁰` quotient of the right-regular multiplicative induced module is
trivial. This is the degree-zero half of the low-degree Herbrand comparison. -/
theorem rightRegularFunction_herbrandH0_subsingleton :
    Subsingleton (rightRegularFunctionHerbrandH0 (G := G) (B := B)) := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
    (G := G) (A := G → B) (rightRegularFunction_fixed_le_tateNormSubgroup
      (G := G) (B := B))

omit [CommGroup C] [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Transport `H⁰` vanishing from the right-regular trivial-subgroup model
along an explicit multiplicative equivalence. -/
theorem herbrandH0_subsingleton_of_equiv_rightRegularFunction
    (e : A ≃* (G → B))
    (he : ∀ (g : G) (a : A) (x : G), e (g • a) x = e a (x * g)) :
    Subsingleton (HerbrandH0 G A) := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact herbrandH0_subsingleton_of_mulEquiv
    (G := G) (A := A) (B := G → B) e
    (by
      intro g a
      funext x
      change e (g • a) x = e a (x * g)
      exact he g a x)
    (rightRegularFunction_fixed_le_tateNormSubgroup (G := G) (B := B))

omit [CommGroup C] [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Transport `H^{-1}` vanishing from the right-regular trivial-subgroup model
along an explicit multiplicative equivalence. -/
theorem herbrandHMinusOne_subsingleton_of_equiv_rightRegularFunction
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (e : A ≃* (G → B))
    (he : ∀ (g : G) (a : A) (x : G), e (g • a) x = e a (x * g)) :
    Subsingleton (HerbrandHMinusOne G A σ) := by
  let := rightRegularFunctionMulDistribMulAction (G := G) (B := B)
  exact herbrandHMinusOne_subsingleton_of_mulEquiv
    (G := G) (A := A) (B := G → B) e
    (by
      intro g a
      funext x
      change e (g • a) x = e a (x * g)
      exact he g a x)
    σ
    (rightRegularFunction_normKernel_le_augmentationSubgroup
      (G := G) (B := B) σ hgen)

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- A distributive action on an additive group induces a multiplicative action
on its `Multiplicative` wrapper. -/
@[reducible] def multiplicativeMulDistribMulActionOfDistribMulAction
    (G : Type NT0317univ22_uG) (M : Type NT0317univ22_uA) [Group G] [AddCommGroup M]
    [DistribMulAction G M] :
    MulDistribMulAction G (Multiplicative M) where
  smul g m := Multiplicative.ofAdd (g • Multiplicative.toAdd m)
  one_smul := by
    intro m
    change Multiplicative.ofAdd (1 • Multiplicative.toAdd m) =
      Multiplicative.ofAdd (Multiplicative.toAdd m)
    rw [one_smul]
  mul_smul := by
    intro g h m
    change Multiplicative.ofAdd ((g * h) • Multiplicative.toAdd m) =
      Multiplicative.ofAdd (g • h • Multiplicative.toAdd m)
    rw [mul_smul]
  smul_mul := by
    intro g m n
    change Multiplicative.ofAdd (g • Multiplicative.toAdd (m * n)) =
      Multiplicative.ofAdd
        (g • Multiplicative.toAdd m + g • Multiplicative.toAdd n)
    rw [show Multiplicative.toAdd (m * n) =
        Multiplicative.toAdd m + Multiplicative.toAdd n from rfl]
    rw [smul_add]
  smul_one := by
    intro g
    change Multiplicative.ofAdd (g • (0 : M)) = Multiplicative.ofAdd (0 : M)
    rw [smul_zero]

omit [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Pointwise conversion between a multiplicative wrapper on additive
functions and functions into the multiplicative wrapper. -/
def multiplicativeFunctionMulEquiv
    (G : Type NT0317univ22_uG) (D : Type NT0317univ22_uB) [AddCommGroup D] :
    Multiplicative (G → D) ≃* (G → Multiplicative D) where
  toFun f := fun x => Multiplicative.ofAdd (Multiplicative.toAdd f x)
  invFun f := Multiplicative.ofAdd (fun x => Multiplicative.toAdd (f x))
  left_inv := by
    intro f
    rfl
  right_inv := by
    intro f
    funext x
    rfl
  map_mul' := by
    intro f h
    funext x
    rfl

omit [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Convert an additive equivalence with a function space into the
multiplicative right-regular function model used by the Herbrand quotient API. -/
def mulEquivRightRegularFunctionOfAddEquiv
    (G : Type NT0317univ22_uG) {M : Type NT0317univ22_uA} {D : Type NT0317univ22_uB}
    [AddCommGroup M] [AddCommGroup D] (e : M ≃+ (G → D)) :
    Multiplicative M ≃* (G → Multiplicative D) where
  toFun m := fun x => Multiplicative.ofAdd (e (Multiplicative.toAdd m) x)
  invFun f := Multiplicative.ofAdd (e.symm (fun x => Multiplicative.toAdd (f x)))
  left_inv := by
    intro m
    change Multiplicative.ofAdd
        (e.symm (e (Multiplicative.toAdd m))) =
      Multiplicative.ofAdd (Multiplicative.toAdd m)
    exact congrArg Multiplicative.ofAdd (e.left_inv (Multiplicative.toAdd m))
  right_inv := by
    intro f
    funext x
    change Multiplicative.ofAdd
        (e (e.symm (fun y : G => Multiplicative.toAdd (f y))) x) =
      Multiplicative.ofAdd (Multiplicative.toAdd (f x))
    exact congrArg Multiplicative.ofAdd
      (congrArg (fun q : G → D => q x)
        (e.right_inv (fun y : G => Multiplicative.toAdd (f y))))
  map_mul' := by
    intro m n
    funext x
    change Multiplicative.ofAdd (e (Multiplicative.toAdd (m * n)) x) =
      Multiplicative.ofAdd
        (e (Multiplicative.toAdd m) x + e (Multiplicative.toAdd n) x)
    rw [show Multiplicative.toAdd (m * n) =
        Multiplicative.toAdd m + Multiplicative.toAdd n from rfl]
    exact congrArg Multiplicative.ofAdd
      (congrArg (fun q : G → D => q x)
        (e.map_add (Multiplicative.toAdd m) (Multiplicative.toAdd n)))

omit [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- Equivariance of `mulEquivRightRegularFunctionOfAddEquiv`, assuming the
input additive equivalence is right-regular equivariant pointwise. -/
theorem mulEquivRightRegularFunctionOfAddEquiv_commutes
    {M : Type NT0317univ22_uA} {D : Type NT0317univ22_uB}
    [AddCommGroup M] [DistribMulAction G M] [AddCommGroup D]
    (e : M ≃+ (G → D))
    (he : ∀ (g : G) (m : M) (x : G), e (g • m) x = e m (x * g))
    (g : G) (m : Multiplicative M) (x : G) :
    letI := multiplicativeMulDistribMulActionOfDistribMulAction G M
    mulEquivRightRegularFunctionOfAddEquiv G e (g • m) x =
      mulEquivRightRegularFunctionOfAddEquiv G e m (x * g) := by
  change Multiplicative.ofAdd (e (g • Multiplicative.toAdd m) x) =
    Multiplicative.ofAdd (e (Multiplicative.toAdd m) (x * g))
  exact congrArg Multiplicative.ofAdd (he g (Multiplicative.toAdd m) x)

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- `H⁰` vanishing for a multiplicative wrapper transported from an additive
right-regular equivalence. -/
theorem herbrandH0_subsingleton_of_addEquiv_rightRegularFunction
    {M : Type NT0317univ22_uA} {D : Type NT0317univ22_uB}
    [AddCommGroup M] [DistribMulAction G M] [AddCommGroup D]
    (e : M ≃+ (G → D))
    (he : ∀ (g : G) (m : M) (x : G), e (g • m) x = e m (x * g)) :
    letI := multiplicativeMulDistribMulActionOfDistribMulAction G M
    Subsingleton (HerbrandH0 G (Multiplicative M)) := by
  let := multiplicativeMulDistribMulActionOfDistribMulAction G M
  let : MulDistribMulAction G (Multiplicative D) := {
    smul _ d := d
    one_smul := by
      intro d
      rfl
    mul_smul := by
      intro _ _ d
      rfl
    smul_mul := by
      intro _ d e
      rfl
    smul_one := by
      intro _
      rfl
  }
  exact herbrandH0_subsingleton_of_equiv_rightRegularFunction
    (G := G) (A := Multiplicative M) (B := Multiplicative D)
    (mulEquivRightRegularFunctionOfAddEquiv G e)
    (by
      intro g m x
      exact mulEquivRightRegularFunctionOfAddEquiv_commutes
        (G := G) e he g m x)

omit [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C] in
/-- `H^{-1}` vanishing for a multiplicative wrapper transported from an
additive right-regular equivalence. -/
theorem herbrandHMinusOne_subsingleton_of_addEquiv_rightRegularFunction
    {M : Type NT0317univ22_uA} {D : Type NT0317univ22_uB}
    [AddCommGroup M] [DistribMulAction G M] [AddCommGroup D]
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (e : M ≃+ (G → D))
    (he : ∀ (g : G) (m : M) (x : G), e (g • m) x = e m (x * g)) :
    letI := multiplicativeMulDistribMulActionOfDistribMulAction G M
    Subsingleton (HerbrandHMinusOne G (Multiplicative M) σ) := by
  let := multiplicativeMulDistribMulActionOfDistribMulAction G M
  let : MulDistribMulAction G (Multiplicative D) := {
    smul _ d := d
    one_smul := by
      intro d
      rfl
    mul_smul := by
      intro _ _ d
      rfl
    smul_mul := by
      intro _ d e
      rfl
    smul_one := by
      intro _
      rfl
  }
  exact herbrandHMinusOne_subsingleton_of_equiv_rightRegularFunction
    (G := G) (A := Multiplicative M) (B := Multiplicative D)
    σ hgen (mulEquivRightRegularFunctionOfAddEquiv G e)
    (by
      intro g m x
      exact mulEquivRightRegularFunctionOfAddEquiv_commutes
        (G := G) e he g m x)

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Quotient-cardinality source for `H⁰(G,A)=A^G/N_G A`. -/
theorem card_fixedSubgroup_eq_card_herbrandH0_mul_card_tateNormSubgroup [Finite A] :
    Nat.card (fixedSubgroup G A) =
      Nat.card (HerbrandH0 G A) * Nat.card (tateNormSubgroup G A) := by
  simpa [HerbrandH0,
    card_subgroupOf_eq_card (tateNormSubgroup_le_fixedSubgroup (G := G) (A := A))] using
    (Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- Quotient-cardinality source for
`H^{-1}(G,A)=ker(N_G)/I_G A`. -/
theorem card_normKernelSubgroup_eq_card_herbrandHMinusOne_mul_card_augmentationSubgroup
    (σ : G) [Finite A] :
    Nat.card (normKernelSubgroup G A) =
      Nat.card (HerbrandHMinusOne G A σ) *
        Nat.card (augmentationSubgroup G A σ) := by
  simpa [HerbrandHMinusOne,
    card_subgroupOf_eq_card (augmentationSubgroup_le_normKernelSubgroup (G := G) (A := A) σ)] using
    (Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((augmentationSubgroup G A σ).subgroupOf (normKernelSubgroup G A)))

omit [CommGroup B] [CommGroup C]
    [MulDistribMulAction G B] [MulDistribMulAction G C] in
/-- The two low-degree Herbrand quotients of a finite cyclic module have equal
cardinality, the finite-module source for Herbrand-quotient multiplicativity. -/
theorem herbrand_finite_module_card_eq
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) [Finite A] :
    Nat.card (HerbrandH0 G A) = Nat.card (HerbrandHMinusOne G A σ) := by
  have h0 := card_fixedSubgroup_eq_card_herbrandH0_mul_card_tateNormSubgroup
    (G := G) (A := A)
  have hm := card_normKernelSubgroup_eq_card_herbrandHMinusOne_mul_card_augmentationSubgroup
    (G := G) (A := A) σ
  have hbal := herbrand_finite_module_cardinality_balance
    (G := G) (A := A) σ hgen
  rw [h0, hm] at hbal
  have hfactor :
      Nat.card (HerbrandH0 G A) *
          (Nat.card (tateNormSubgroup G A) * Nat.card (augmentationSubgroup G A σ)) =
        Nat.card (HerbrandHMinusOne G A σ) *
          (Nat.card (tateNormSubgroup G A) * Nat.card (augmentationSubgroup G A σ)) := by
    calc
      Nat.card (HerbrandH0 G A) *
          (Nat.card (tateNormSubgroup G A) * Nat.card (augmentationSubgroup G A σ))
          =
          (Nat.card (HerbrandH0 G A) * Nat.card (tateNormSubgroup G A)) *
            Nat.card (augmentationSubgroup G A σ) := by
            ac_rfl
      _ = (Nat.card (HerbrandHMinusOne G A σ) *
            Nat.card (augmentationSubgroup G A σ)) *
            Nat.card (tateNormSubgroup G A) := hbal
      _ = Nat.card (HerbrandHMinusOne G A σ) *
          (Nat.card (tateNormSubgroup G A) * Nat.card (augmentationSubgroup G A σ)) := by
            ac_rfl
  have hNpos : 0 < Nat.card (tateNormSubgroup G A) :=
    Finite.card_pos (α := tateNormSubgroup G A)
  have hIpos : 0 < Nat.card (augmentationSubgroup G A σ) :=
    Finite.card_pos (α := augmentationSubgroup G A σ)
  exact Nat.mul_right_cancel (Nat.mul_pos hNpos hIpos) hfactor

end Herbrand
end ProfiniteCohomology

end
end CyclicCohomology


end NT0317Module22

/- Inlined from Common/LocalClassField/AbstractDegreeFields.lean (Common.LocalClassField.AbstractDegreeFields). -/
section NT0317Module23
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

open CyclicCohomology

/-!
# normalized degree and Frobenius theory: the initial datum and abstract fields

This file records the opening datum of abstract valuation theory and the
residue and ramification indices attached to inclusions of abstract fields.
As in, a field is represented contravariantly by a closed subgroup of the
ambient profinite group.
-/

noncomputable section

universe NT0317univ23_u

/-- The multiplicative presentation of `ℤ̂`; multiplication here is addition
in the profinite integers. -/
abbrev ZHatMul : Type 0 := Multiplicative ZHat

/-- The degree datum on a topological group: a continuous surjection
`d : G → ℤ̂`.  Profinite hypotheses belong to the ambient group and are
requested only by results that use them; they are not duplicated as proof
fields inside this datum. -/
structure DegreeData (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The continuous degree homomorphism to the profinite integers. -/
  degree : G →ₜ* ZHatMul
  /-- The degree homomorphism is surjective. -/
  degree_surjective : Function.Surjective degree

variable {G : Type NT0317univ23_u} [Group G] [TopologicalSpace G]

/-- The distinguished base field, represented contravariantly by the full
ambient group. -/
def baseField (G : Type NT0317univ23_u) [Group G] [TopologicalSpace G] : ClosedSubgroup G where
  toSubgroup := ⊤
  isClosed' := isClosed_univ

/-- The distinguished base field is represented by the full ambient subgroup. -/
@[simp]
theorem baseField_toSubgroup (G : Type NT0317univ23_u) [Group G] [TopologicalSpace G] :
    (baseField G).toSubgroup = ⊤ :=
  rfl

/-- Every abstract field lies over the distinguished base field. -/
theorem le_baseField (K : ClosedSubgroup G) :
    K.toSubgroup ≤ (baseField G).toSubgroup :=
  le_top

namespace DegreeData

/-- The inertia group `I = ker d`, including its closedness. -/
def inertia (D : DegreeData G) : ClosedSubgroup G where
  toSubgroup := D.degree.toMonoidHom.ker
  isClosed' := by
    change IsClosed {g : G | (D.degree g).toAdd = 0}
    exact isClosed_eq D.degree.continuous_toFun continuous_const

/-- An element is inertial exactly when its degree is the multiplicative identity. -/
@[simp]
theorem mem_inertia_iff (D : DegreeData G) (g : G) :
    g ∈ D.inertia ↔ D.degree g = 1 :=
  Iff.rfl

/-- The restriction of `d` to the subgroup representing an abstract field. -/
def restrictedDegree (D : DegreeData G) (K : ClosedSubgroup G) :
    K.toSubgroup →ₜ* ZHatMul where
  toMonoidHom := D.degree.toMonoidHom.comp K.toSubgroup.subtype
  continuous_toFun := D.degree.continuous_toFun.comp continuous_subtype_val

/-- The restricted degree map evaluates through the underlying ambient element. -/
@[simp]
theorem restrictedDegree_apply (D : DegreeData G) (K : ClosedSubgroup G)
    (k : K.toSubgroup) : D.restrictedDegree K k = D.degree k.1 :=
  rfl

/-- The image `d(G_K)` in `ℤ̂`. -/
def fieldImage (D : DegreeData G) (K : ClosedSubgroup G) : Subgroup ZHatMul :=
  (D.restrictedDegree K).toMonoidHom.range

/-- The field's degree image is the image of its subgroup under the ambient degree map. -/
theorem fieldImage_eq_map (D : DegreeData G) (K : ClosedSubgroup G) :
    D.fieldImage K = K.toSubgroup.map D.degree.toMonoidHom := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- The inertia group `I_K = G_K ∩ I` over `K`. -/
def fieldInertia (D : DegreeData G) (K : ClosedSubgroup G) : ClosedSubgroup G :=
  K ⊓ D.inertia

/-- Field inertia consists of field elements whose ambient degree is one. -/
@[simp]
theorem mem_fieldInertia_iff (D : DegreeData G) (K : ClosedSubgroup G) (g : G) :
    g ∈ D.fieldInertia K ↔ g ∈ K ∧ D.degree g = 1 :=
  Iff.rfl

/-- `I_K` viewed inside `G_K`; equivalently, the kernel of `d|G_K`. -/
def fieldInertiaWithin (D : DegreeData G) (K : ClosedSubgroup G) :
    Subgroup K.toSubgroup :=
  (D.restrictedDegree K).toMonoidHom.ker

/-- The degree kernel defining inertia inside a field subgroup is normal. -/
instance fieldInertiaWithin_normal (D : DegreeData G) (K : ClosedSubgroup G) :
    (D.fieldInertiaWithin K).Normal := by
  rw [fieldInertiaWithin]
  infer_instance

/-- Membership in internal field inertia is equivalent to having ambient degree one. -/
@[simp]
theorem mem_fieldInertiaWithin_iff (D : DegreeData G) (K : ClosedSubgroup G)
    (k : K.toSubgroup) : k ∈ D.fieldInertiaWithin K ↔ D.degree k.1 = 1 :=
  Iff.rfl

/-- The absolute residue degree as the cardinality of the actual quotient of
`ZHat` by the degree image. -/
noncomputable def residueDegreeCardinal (D : DegreeData G)
    (K : ClosedSubgroup G) : Cardinal :=
  relativeIndexCardinal
    (show D.fieldImage K ≤ (⊤ : Subgroup ZHatMul) from le_top)

/-- The actual quotient whose cardinality is the absolute residue degree. -/
def residueQuotient (D : DegreeData G) (K : ClosedSubgroup G) : Type :=
  (⊤ : Subgroup ZHatMul) ⧸ (D.fieldImage K).subgroupOf ⊤

/-- The cardinal residue degree is the cardinality of the concrete residue quotient. -/
@[simp] theorem residueDegreeCardinal_eq_mk_residueQuotient
    (D : DegreeData G) (K : ClosedSubgroup G) :
    D.residueDegreeCardinal K = Cardinal.mk (D.residueQuotient K) :=
  rfl

/-- The distinguished base field has absolute residue degree one, without
passing through a natural-valued subgroup index. -/
@[simp] theorem residueDegreeCardinal_baseField (D : DegreeData G) :
    D.residueDegreeCardinal (baseField G) = 1 := by
  change
    intersectionIndexCardinal (D.fieldImage (baseField G))
      (⊤ : Subgroup ZHatMul) = 1
  rw [D.fieldImage_eq_map, baseField_toSubgroup,
    Subgroup.map_top_of_surjective _ D.degree_surjective]
  change Cardinal.mk (↥(⊤ : Subgroup ZHatMul) ⧸ ⊤) = 1
  let : Subsingleton (↥(⊤ : Subgroup ZHatMul) ⧸
      (⊤ : Subgroup ↥(⊤ : Subgroup ZHatMul))) :=
    QuotientGroup.subsingleton_quotient_top
  exact Cardinal.mk_eq_one _

/-- An abstract field together with finiteness of its actual degree-image
quotient.  Its numerical residue degree is therefore genuinely positive. -/
structure FiniteResidueAbstractField (D : DegreeData G) where
  /-- The closed subgroup representing the abstract field. -/
  field : ClosedSubgroup G
  /-- The field's residue quotient is finite. -/
  finiteResidueQuotient : Finite (D.residueQuotient field)

namespace FiniteResidueAbstractField

variable {D : DegreeData G}

/-- Bundle a field at the boundary where its actual residue quotient is known
to be finite. -/
def ofField (D : DegreeData G) (K : ClosedSubgroup G)
    [hfinite : Finite (D.residueQuotient K)] :
    FiniteResidueAbstractField D where
  field := K
  finiteResidueQuotient := hfinite

/-- The underlying subgroup. -/
@[implicit_reducible]
def toSubgroup (K : FiniteResidueAbstractField D) : Subgroup G :=
  K.field.toSubgroup

/-- A finite-residue abstract field supplies finiteness of its residue quotient. -/
instance (K : FiniteResidueAbstractField D) :
    Finite (D.residueQuotient K.field) :=
  K.finiteResidueQuotient

/-- The positive absolute residue degree. -/
noncomputable def residueDegree (K : FiniteResidueAbstractField D) : ℕ+ := by
  letI : Nonempty (D.residueQuotient K.field) := ⟨QuotientGroup.mk 1⟩
  exact ⟨Nat.card (D.residueQuotient K.field), Nat.card_pos⟩

/-- The natural value of the positive residue degree is the quotient's `Nat.card`. -/
@[simp] theorem residueDegree_coe (K : FiniteResidueAbstractField D) :
    (K.residueDegree : ℕ) = Nat.card (D.residueQuotient K.field) :=
  rfl

/-- Cardinal-to-positive-natural specialization at the finite boundary. -/
@[simp] theorem residueDegreeCardinal_eq_coe
    (K : FiniteResidueAbstractField D) :
    D.residueDegreeCardinal K.field = ((K.residueDegree : ℕ) : Cardinal) := by
  change Cardinal.mk (D.residueQuotient K.field) =
    (Nat.card (D.residueQuotient K.field) : Cardinal)
  exact Nat.cast_card.symm

end FiniteResidueAbstractField

end DegreeData

namespace DegreeData

/-- An abstract field extension, including the containment which makes the
notation `L / K` meaningful in the closed-subgroup model.  Keeping this proof
in the object prevents predicates for extensions from being formed for
unrelated closed subgroups. -/
structure AbstractExtension (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The closed subgroup contravariantly representing the extension field. -/
  field : ClosedSubgroup G
  /-- The closed subgroup contravariantly representing the base field. -/
  base : ClosedSubgroup G
  /-- Contravariance turns the field inclusion into this subgroup inclusion. -/
  below : field.toSubgroup ≤ base.toSubgroup

namespace AbstractExtension

/-- The subgroup of the base group represented by the extension field.  This
projection packages the proof-dependent `subgroupOf` construction behind the
extension object. -/
def subgroup (E : AbstractExtension G) : Subgroup E.base.toSubgroup :=
  extensionSubgroup E.base E.field E.below

/-- The actual relative coset space of an abstract extension. -/
def quotient (E : AbstractExtension G) : Type NT0317univ23_u :=
  E.base.toSubgroup ⧸ E.subgroup

/-- The honest cardinal degree of an arbitrary abstract extension.  Unlike
the raw natural-valued subgroup index, this does not encode infinity as zero. -/
noncomputable def degreeCardinal (E : AbstractExtension G) : Cardinal :=
  relativeIndexCardinal E.below

/-- The cardinal degree of an abstract extension is the cardinality of its coset space. -/
@[simp] theorem degreeCardinal_eq_mk_quotient (E : AbstractExtension G) :
    E.degreeCardinal = Cardinal.mk E.quotient :=
  rfl

/-- The relative residue degree of an arbitrary abstract extension, as the
cardinality of the actual coset type of degree images.  This is the canonical
general API: an infinite residue degree remains an infinite cardinal. -/
noncomputable def relativeResidueDegreeCardinal
    (E : AbstractExtension G) (D : DegreeData G) : Cardinal :=
  relativeIndexCardinal (Subgroup.map_mono (f := D.degree.toMonoidHom) E.below)

/-- The relative ramification index of an arbitrary abstract extension, as
the cardinality of the actual coset type inside the degree kernel.  In
particular, infinity is not encoded as zero. -/
noncomputable def relativeRamificationIndexCardinal
    (E : AbstractExtension G) (D : DegreeData G) : Cardinal :=
  relativeIndexCardinal
    (show E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker from
        inf_le_inf E.below le_rfl)

/-- The cardinal-valued fundamental identity for an arbitrary abstract
extension.  The residue cardinal is lifted from the universe of `ZHat`; no
finiteness assumption or infinite-index convention is involved. -/
theorem degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal
    (E : AbstractExtension G) (D : DegreeData G) :
    E.degreeCardinal =
      Cardinal.lift.{NT0317univ23_u} (E.relativeResidueDegreeCardinal D) *
        E.relativeRamificationIndexCardinal D := by
  simpa [degreeCardinal, relativeResidueDegreeCardinal,
    relativeRamificationIndexCardinal] using
    (relativeIndexCardinal_eq_map_mul_inf_ker
      D.degree.toMonoidHom E.below)

/-- Cardinal Frobenius residue-degree compatibility: the relative residue
cardinal times the absolute residue cardinal of the base is the absolute
residue cardinal of the extension field. -/
theorem relativeResidueDegreeCardinal_mul_residueDegreeCardinal
    (E : AbstractExtension G) (D : DegreeData G) :
    E.relativeResidueDegreeCardinal D * D.residueDegreeCardinal E.base =
      D.residueDegreeCardinal E.field := by
  change
    intersectionIndexCardinal
        (E.field.toSubgroup.map D.degree.toMonoidHom)
        (E.base.toSubgroup.map D.degree.toMonoidHom) *
      intersectionIndexCardinal (D.fieldImage E.base) (⊤ : Subgroup ZHatMul) =
        intersectionIndexCardinal (D.fieldImage E.field) (⊤ : Subgroup ZHatMul)
  rw [D.fieldImage_eq_map,
    D.fieldImage_eq_map]
  simpa only [relativeIndexCardinal] using
    (relativeIndexCardinal_mul
      (Subgroup.map_mono (f := D.degree.toMonoidHom) E.below)
      (show E.base.toSubgroup.map D.degree.toMonoidHom ≤
        (⊤ : Subgroup ZHatMul) from le_top))

/-- A composable tower of abstract extensions, represented by three closed
subgroups and the two adjacent containments. -/
structure Tower (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The closed subgroup representing the top field. -/
  top : ClosedSubgroup G
  /-- The closed subgroup representing the middle field. -/
  middle : ClosedSubgroup G
  /-- The closed subgroup representing the base field. -/
  base : ClosedSubgroup G
  /-- Contravariant containment for the top-to-middle extension. -/
  top_le_middle : top.toSubgroup ≤ middle.toSubgroup
  /-- Contravariant containment for the middle-to-base extension. -/
  middle_le_base : middle.toSubgroup ≤ base.toSubgroup

namespace Tower

variable (T : Tower G)

/-- The upper extension in a tower. -/
def topExtension : AbstractExtension G where
  field := T.top
  base := T.middle
  below := T.top_le_middle

/-- The lower extension in a tower. -/
def baseExtension : AbstractExtension G where
  field := T.middle
  base := T.base
  below := T.middle_le_base

/-- The composite extension in a tower. -/
def totalExtension : AbstractExtension G where
  field := T.top
  base := T.base
  below := T.top_le_middle.trans T.middle_le_base

/-- Cardinal degrees multiply in an arbitrary abstract-extension tower. -/
theorem degreeCardinal_mul :
    T.topExtension.degreeCardinal * T.baseExtension.degreeCardinal =
      T.totalExtension.degreeCardinal := by
  exact relativeIndexCardinal_mul T.top_le_middle T.middle_le_base

/-- Cardinal residue degrees multiply in an arbitrary abstract-extension
tower. -/
theorem relativeResidueDegreeCardinal_mul (D : DegreeData G) :
    T.topExtension.relativeResidueDegreeCardinal D *
        T.baseExtension.relativeResidueDegreeCardinal D =
      T.totalExtension.relativeResidueDegreeCardinal D := by
  exact relativeIndexCardinal_mul
    (Subgroup.map_mono (f := D.degree.toMonoidHom) T.top_le_middle)
    (Subgroup.map_mono (f := D.degree.toMonoidHom) T.middle_le_base)

/-- Cardinal ramification indices multiply in an arbitrary
abstract-extension tower. -/
theorem relativeRamificationIndexCardinal_mul (D : DegreeData G) :
    T.topExtension.relativeRamificationIndexCardinal D *
        T.baseExtension.relativeRamificationIndexCardinal D =
      T.totalExtension.relativeRamificationIndexCardinal D := by
  exact relativeIndexCardinal_mul
    (show T.top.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      T.middle.toSubgroup ⊓ D.degree.toMonoidHom.ker from
        inf_le_inf T.top_le_middle le_rfl)
    (show T.middle.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      T.base.toSubgroup ⊓ D.degree.toMonoidHom.ker from
        inf_le_inf T.middle_le_base le_rfl)

end Tower

/-- An abstract extension is unramified when the inertia subgroup of its base
is already contained in the subgroup representing its field.  This
containment is the definition; it does not pass through a natural-valued index
that would encode an infinite index as zero. -/
def IsUnramified (E : AbstractExtension G) (D : DegreeData G) : Prop :=
  E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ E.field.toSubgroup

/-- An abstract extension is totally ramified when the degree image of its
base is contained in the degree image of its field. -/
def IsTotallyRamified (E : AbstractExtension G) (D : DegreeData G) : Prop :=
  E.base.toSubgroup.map D.degree.toMonoidHom ≤
    E.field.toSubgroup.map D.degree.toMonoidHom

/-- An extension is unramified exactly when the inertia subgroup of its base
is contained in the subgroup representing its field.  The containment needed
to form the extension is carried by `E`. -/
theorem isUnramified_iff_inertia_le (E : AbstractExtension G) (D : DegreeData G) :
    E.IsUnramified D ↔
      E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ E.field.toSubgroup :=
  Iff.rfl

/-- An extension is totally ramified exactly when the degree image of its
base is contained in the degree image of its field. -/
theorem isTotallyRamified_iff_image_le (E : AbstractExtension G) (D : DegreeData G) :
    E.IsTotallyRamified D ↔
      E.base.toSubgroup.map D.degree.toMonoidHom ≤
        E.field.toSubgroup.map D.degree.toMonoidHom :=
  Iff.rfl

/-- An unramified extension has cardinal ramification index one. -/
theorem relativeRamificationIndexCardinal_eq_one_of_isUnramified
    (E : AbstractExtension G) (D : DegreeData G) (hE : E.IsUnramified D) :
    E.relativeRamificationIndexCardinal D = 1 := by
  have heq :
      E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker =
        E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker := by
    apply le_antisymm
    · exact inf_le_inf E.below le_rfl
    · intro x hx
      exact ⟨hE hx, hx.2⟩
  change
    intersectionIndexCardinal
      (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker)
      (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) = 1
  rw [heq]
  exact relativeIndexCardinal_self _

/-- A totally ramified extension has cardinal residue degree one. -/
theorem relativeResidueDegreeCardinal_eq_one_of_isTotallyRamified
    (E : AbstractExtension G) (D : DegreeData G)
    (hE : E.IsTotallyRamified D) :
    E.relativeResidueDegreeCardinal D = 1 := by
  have heq :
      E.field.toSubgroup.map D.degree.toMonoidHom =
        E.base.toSubgroup.map D.degree.toMonoidHom :=
    le_antisymm (Subgroup.map_mono (f := D.degree.toMonoidHom) E.below) hE
  change
    intersectionIndexCardinal
      (E.field.toSubgroup.map D.degree.toMonoidHom)
      (E.base.toSubgroup.map D.degree.toMonoidHom) = 1
  rw [heq]
  exact relativeIndexCardinal_self _

/-- For an unramified extension, its cardinal degree is its lifted residue
degree. -/
theorem degreeCardinal_eq_lift_relativeResidueDegreeCardinal_of_isUnramified
    (E : AbstractExtension G) (D : DegreeData G) (hE : E.IsUnramified D) :
    E.degreeCardinal =
      Cardinal.lift.{NT0317univ23_u} (E.relativeResidueDegreeCardinal D) := by
  rw [E.degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal D,
    E.relativeRamificationIndexCardinal_eq_one_of_isUnramified D hE, mul_one]

/-- For a totally ramified extension, its cardinal degree is its
ramification cardinal. -/
theorem degreeCardinal_eq_relativeRamificationIndexCardinal_of_isTotallyRamified
    (E : AbstractExtension G) (D : DegreeData G)
    (hE : E.IsTotallyRamified D) :
    E.degreeCardinal = E.relativeRamificationIndexCardinal D := by
  rw [E.degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal D,
    E.relativeResidueDegreeCardinal_eq_one_of_isTotallyRamified D hE]
  simp

end AbstractExtension

/-- A (not necessarily finite) Galois extension above `K`.  Normality and
the inclusion of the upper field are carried by the object, while no
finiteness assumption is introduced. -/
structure GaloisSubextension (K : ClosedSubgroup G) where
  /-- The closed subgroup representing the top field. -/
  field : ClosedSubgroup G
  /-- The top-field subgroup is contained in the base-field subgroup. -/
  below : field.toSubgroup ≤ K.toSubgroup
  /-- The relative subgroup is normal in the base-field subgroup. -/
  normal : (extensionSubgroup K field below).Normal

namespace GaloisSubextension

variable {K : ClosedSubgroup G}

/-- Forget normality while retaining the underlying abstract extension. -/
def toAbstractExtension (L : GaloisSubextension K) :
    DegreeData.AbstractExtension G where
  field := L.field
  base := K
  below := L.below

/-- The actual quotient represented by a Galois subextension.  This is a
named object boundary rather than a transparent abbreviation. -/
def extensionQuotient (L : GaloisSubextension K) : Type NT0317univ23_u :=
  K.toSubgroup ⧸ extensionSubgroup K L.field L.below

/-- Structural unramifiedness of a Galois subextension. -/
def IsUnramified (L : GaloisSubextension K) (D : DegreeData G) : Prop :=
  L.toAbstractExtension.IsUnramified D

/-- Structural total ramification of a Galois subextension. -/
def IsTotallyRamified (L : GaloisSubextension K) (D : DegreeData G) : Prop :=
  L.toAbstractExtension.IsTotallyRamified D

/-- A Galois subextension has a normal subgroup inside its base subgroup. -/
instance extensionSubgroup_normalInstance (L : GaloisSubextension K) :
    (extensionSubgroup K L.field L.below).Normal :=
  L.normal

/-- The group structure transported across the named quotient boundary. -/
instance extensionQuotient_groupInstance (L : GaloisSubextension K) :
    Group L.extensionQuotient := by
  change Group
    (K.toSubgroup ⧸ extensionSubgroup K L.field L.below)
  infer_instance

/-- Comparison with the quotient presentation used by the underlying group
library. -/
def extensionQuotientMulEquiv (L : GaloisSubextension K) :
    L.extensionQuotient ≃*
      (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  MulEquiv.refl _

/-- The canonical quotient projection for a Galois subextension. -/
def extensionQuotientMk (L : GaloisSubextension K) :
    K.toSubgroup →* L.extensionQuotient :=
  QuotientGroup.mk' (extensionSubgroup K L.field L.below)

/-- The named quotient projection agrees with `QuotientGroup.mk` under the
comparison equivalence. -/
@[simp]
theorem extensionQuotientMk_apply (L : GaloisSubextension K)
    (k : K.toSubgroup) :
    L.extensionQuotientMulEquiv (L.extensionQuotientMk k) =
      (QuotientGroup.mk k :
        K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  rfl

/-- Eliminate a Galois quotient without exposing a chosen representative. -/
protected theorem extensionQuotient_inductionOn
    (L : GaloisSubextension K) {motive : L.extensionQuotient → Prop}
    (q : L.extensionQuotient)
    (mk : ∀ k : K.toSubgroup, motive (L.extensionQuotientMk k)) :
    motive q := by
  exact @Quotient.inductionOn' K.toSubgroup
    (QuotientGroup.leftRel (extensionSubgroup K L.field L.below))
    motive q mk

/-- Unramifiedness is the canonical inertia-containment condition. -/
theorem isUnramified_iff_inertia_le (L : GaloisSubextension K)
    (D : DegreeData G) :
    L.IsUnramified D ↔
      K.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.field.toSubgroup :=
  L.toAbstractExtension.isUnramified_iff_inertia_le D

/-- Total ramification is the canonical equality of degree images. -/
theorem isTotallyRamified_iff_image_le (L : GaloisSubextension K)
    (D : DegreeData G) :
    L.IsTotallyRamified D ↔
      K.toSubgroup.map D.degree.toMonoidHom ≤
        L.field.toSubgroup.map D.degree.toMonoidHom :=
  L.toAbstractExtension.isTotallyRamified_iff_image_le D

end GaloisSubextension

/-- A finite abstract extension.  Finiteness is carried by the extension
object, so its public numerical invariants can be positive naturals rather than
using the raw subgroup-index convention in which an infinite index is encoded
as `0`. -/
structure FiniteAbstractExtension (G : Type*) [Group G] [TopologicalSpace G]
    extends AbstractExtension G where
  /-- The relative quotient of the base subgroup by the extension subgroup is finite. -/
  finiteQuotient :
    Finite
      (toAbstractExtension.base.toSubgroup ⧸
        extensionSubgroup toAbstractExtension.base toAbstractExtension.field
          toAbstractExtension.below)

namespace FiniteAbstractExtension

variable (E : FiniteAbstractExtension G)

/-- The subgroup of the base represented by a finite extension. -/
def subgroup : Subgroup E.base.toSubgroup :=
  extensionSubgroup E.base E.field E.below

/-- The finite extension's actual relative coset space. -/
def quotient : Type NT0317univ23_u :=
  E.base.toSubgroup ⧸ E.subgroup

/-- Bundle an inclusion once its actual relative coset type is known to be
finite.  This is the canonical boundary from subgroup data to the finite
extension API; numerical invariants are obtained only from the resulting
object. -/
def ofInclusion (field base : ClosedSubgroup G)
    (below : field.toSubgroup ≤ base.toSubgroup)
    [hfinite : Finite
      (base.toSubgroup ⧸ extensionSubgroup base field below)] :
    FiniteAbstractExtension G where
  field := field
  base := base
  below := below
  finiteQuotient := hfinite

/-- The field endpoint of an extension bundled from an inclusion is the supplied field. -/
@[simp] theorem ofInclusion_field (field base : ClosedSubgroup G)
    (below : field.toSubgroup ≤ base.toSubgroup)
    [Finite (base.toSubgroup ⧸ extensionSubgroup base field below)] :
    (ofInclusion field base below).field = field :=
  rfl

/-- The base endpoint of an extension bundled from an inclusion is the supplied base. -/
@[simp] theorem ofInclusion_base (field base : ClosedSubgroup G)
    (below : field.toSubgroup ≤ base.toSubgroup)
    [Finite (base.toSubgroup ⧸ extensionSubgroup base field below)] :
    (ofInclusion field base below).base = base :=
  rfl

/-- The unramified predicate for a finite extension is the predicate on its
underlying abstract extension. -/
def IsUnramified (D : DegreeData G) : Prop :=
  E.toAbstractExtension.IsUnramified D

/-- The totally ramified predicate for a finite extension is the predicate on
its underlying abstract extension. -/
def IsTotallyRamified (D : DegreeData G) : Prop :=
  E.toAbstractExtension.IsTotallyRamified D

/-- Finite-extension unramifiedness is exactly unramifiedness of the underlying
abstract extension. -/
@[simp] theorem isUnramified_iff (D : DegreeData G) :
    E.IsUnramified D ↔ E.toAbstractExtension.IsUnramified D :=
  Iff.rfl

/-- Finite-extension total ramification is inherited from the underlying abstract extension. -/
@[simp] theorem isTotallyRamified_iff (D : DegreeData G) :
    E.IsTotallyRamified D ↔ E.toAbstractExtension.IsTotallyRamified D :=
  Iff.rfl

/-- Finite unramified extensions satisfy the same inertia-containment
characterization as their underlying abstract extensions. -/
theorem isUnramified_iff_inertia_le (D : DegreeData G) :
    E.IsUnramified D ↔
      E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ E.field.toSubgroup :=
  E.toAbstractExtension.isUnramified_iff_inertia_le D

/-- Finite totally ramified extensions satisfy the same degree-image
characterization as their underlying abstract extensions. -/
theorem isTotallyRamified_iff_image_le (D : DegreeData G) :
    E.IsTotallyRamified D ↔
      E.base.toSubgroup.map D.degree.toMonoidHom ≤
        E.field.toSubgroup.map D.degree.toMonoidHom :=
  E.toAbstractExtension.isTotallyRamified_iff_image_le D

/-- The coset space carried by a finite abstract extension is finite. -/
instance quotientFinite :
    Finite E.quotient := by
  simpa [quotient, subgroup] using E.finiteQuotient

/-- The finite instance in the concrete quotient presentation used by norm
maps. -/
instance representedQuotientFinite :
    Finite
      (E.base.toSubgroup ⧸
        extensionSubgroup E.base E.field E.below) :=
  E.finiteQuotient

private theorem degreeCardinal_lt_aleph0 :
    E.toAbstractExtension.degreeCardinal < Cardinal.aleph0 := by
  change Cardinal.mk
      (E.base.toSubgroup ⧸ extensionSubgroup E.base E.field E.below) <
    Cardinal.aleph0
  exact Cardinal.lt_aleph0_of_finite _

private theorem relativeDegreeCardinals_lt_aleph0 (D : DegreeData G) :
    Cardinal.lift.{NT0317univ23_u}
          (E.toAbstractExtension.relativeResidueDegreeCardinal D) <
        Cardinal.aleph0 ∧
      E.toAbstractExtension.relativeRamificationIndexCardinal D <
        Cardinal.aleph0 := by
  have hresidueUnlifted :
      E.toAbstractExtension.relativeResidueDegreeCardinal D ≠ 0 := by
    rw [AbstractExtension.relativeResidueDegreeCardinal,
      relativeIndexCardinal, intersectionIndexCardinal]
    exact Cardinal.mk_ne_zero _
  have hresidue :
      Cardinal.lift.{NT0317univ23_u}
          (E.toAbstractExtension.relativeResidueDegreeCardinal D) ≠ 0 := by
    intro hzero
    exact hresidueUnlifted (Cardinal.lift_eq_zero.mp hzero)
  have hramification :
      E.toAbstractExtension.relativeRamificationIndexCardinal D ≠ 0 := by
    rw [AbstractExtension.relativeRamificationIndexCardinal,
      relativeIndexCardinal, intersectionIndexCardinal]
    exact Cardinal.mk_ne_zero _
  apply (Cardinal.mul_lt_aleph0_iff_of_ne_zero
    hresidue hramification).mp
  rw [← E.toAbstractExtension.degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal D]
  exact E.degreeCardinal_lt_aleph0

private theorem relativeResidueDegreeCardinal_lt_aleph0
    (D : DegreeData G) :
    E.toAbstractExtension.relativeResidueDegreeCardinal D <
      Cardinal.aleph0 :=
  Cardinal.lift_lt_aleph0.mp (E.relativeDegreeCardinals_lt_aleph0 D).1

private theorem relativeRamificationIndexCardinal_lt_aleph0
    (D : DegreeData G) :
    E.toAbstractExtension.relativeRamificationIndexCardinal D <
      Cardinal.aleph0 :=
  (E.relativeDegreeCardinals_lt_aleph0 D).2

/-- The residue coset type of a finite extension is finite.  This is derived
from the cardinal fundamental identity, rather than from a natural-valued
index whose infinite case would be represented by zero. -/
noncomputable instance residueQuotientFinite (D : DegreeData G) :
    Finite
      (↥(E.base.toSubgroup.map D.degree.toMonoidHom) ⧸
        (E.field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
          (E.base.toSubgroup.map D.degree.toMonoidHom)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [AbstractExtension.relativeResidueDegreeCardinal,
    relativeIndexCardinal, intersectionIndexCardinal] using
      E.relativeResidueDegreeCardinal_lt_aleph0 D

/-- The inertia coset type of a finite extension is finite.  As for the
residue quotient, this is a consequence of the cardinal fundamental identity. -/
noncomputable instance ramificationQuotientFinite (D : DegreeData G) :
    Finite
      (↥(E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⧸
        (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).subgroupOf
          (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [AbstractExtension.relativeRamificationIndexCardinal,
    relativeIndexCardinal, intersectionIndexCardinal] using
      E.relativeRamificationIndexCardinal_lt_aleph0 D

/-- The positive degree of a finite abstract extension. -/
def degree : ℕ+ :=
  by
    letI : Nonempty E.quotient :=
      ⟨QuotientGroup.mk 1⟩
    exact ⟨Nat.card E.quotient, Nat.card_pos⟩

/-- The positive relative residue degree of a finite abstract extension. -/
def residueDegree (D : DegreeData G) : ℕ+ :=
  ⟨Nat.card
      (↥(E.base.toSubgroup.map D.degree.toMonoidHom) ⧸
        (E.field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
          (E.base.toSubgroup.map D.degree.toMonoidHom)),
    Nat.card_pos⟩

/-- The positive relative ramification index of a finite abstract extension. -/
def ramificationIndex (D : DegreeData G) : ℕ+ :=
  ⟨Nat.card
      (↥(E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⧸
        (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).subgroupOf
          (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker)),
    Nat.card_pos⟩

/-- The natural value of the positive extension degree is the cardinality of its quotient. -/
@[simp] theorem degree_coe :
    (E.degree : ℕ) = Nat.card E.quotient :=
  rfl

/-- The positive residue degree coerces to the cardinality of the mapped-subgroup quotient. -/
@[simp] theorem residueDegree_coe (D : DegreeData G) :
    (E.residueDegree D : ℕ) =
      Nat.card
        (↥(E.base.toSubgroup.map D.degree.toMonoidHom) ⧸
          (E.field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
            (E.base.toSubgroup.map D.degree.toMonoidHom)) :=
  rfl

/-- The positive ramification index coerces to the cardinality of the inertia quotient. -/
@[simp] theorem ramificationIndex_coe (D : DegreeData G) :
    (E.ramificationIndex D : ℕ) =
      Nat.card
        (↥(E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⧸
          (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).subgroupOf
            (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker)) :=
  rfl

/-- The underlying subgroup index of a finite extension is the natural
coercion of its positive degree.  This theorem is a finite-only bridge, not a
general natural-valued degree definition. -/
@[simp] theorem relIndex_eq_degree :
    E.field.toSubgroup.relIndex E.base.toSubgroup = (E.degree : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.degree_coe]
  rfl

/-- The index of the represented extension subgroup is the finite extension
degree. -/
@[simp] theorem extensionSubgroup_index_eq_degree :
    (extensionSubgroup E.base E.field E.below).index = (E.degree : ℕ) := by
  rw [Subgroup.index, E.degree_coe]
  rfl

/-- The relative index of the mapped field subgroups is the positive residue
degree of a finite extension. -/
@[simp] theorem mapped_relIndex_eq_residueDegree (D : DegreeData G) :
    (E.field.toSubgroup.map D.degree.toMonoidHom).relIndex
        (E.base.toSubgroup.map D.degree.toMonoidHom) =
      (E.residueDegree D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.residueDegree_coe]

/-- The relative index inside the degree kernel is the positive ramification
index of a finite extension. -/
@[simp] theorem inertia_relIndex_eq_ramificationIndex (D : DegreeData G) :
    (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).relIndex
        (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) =
      (E.ramificationIndex D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.ramificationIndex_coe]

/-- The finite fundamental identity, stated only in terms of the positive
invariants carried by a finite extension object. -/
theorem degree_eq_residueDegree_mul_ramificationIndex (D : DegreeData G) :
    (E.degree : ℕ) =
      (E.residueDegree D : ℕ) * (E.ramificationIndex D : ℕ) := by
  rw [← E.relIndex_eq_degree, ← E.mapped_relIndex_eq_residueDegree D,
    ← E.inertia_relIndex_eq_ramificationIndex D]
  exact relIndex_eq_map_relIndex_mul_inf_ker_relIndex
    D.degree.toMonoidHom E.below

/-- An unramified finite extension has ramification index one. -/
theorem ramificationIndex_eq_one_of_isUnramified (D : DegreeData G)
    (hE : E.IsUnramified D) :
    (E.ramificationIndex D : ℕ) = 1 := by
  rw [← E.inertia_relIndex_eq_ramificationIndex D,
    Subgroup.relIndex_eq_one]
  intro x hx
  exact ⟨hE hx, hx.2⟩

/-- A totally ramified finite extension has residue degree one. -/
theorem residueDegree_eq_one_of_isTotallyRamified (D : DegreeData G)
    (hE : E.IsTotallyRamified D) :
    (E.residueDegree D : ℕ) = 1 := by
  rw [← E.mapped_relIndex_eq_residueDegree D,
    Subgroup.relIndex_eq_one]
  exact hE

/-- A finite extension has residue degree one exactly when it is totally
ramified.  This keeps callers on the structural predicate API instead of
unfolding the image-index implementation. -/
theorem isTotallyRamified_iff_residueDegree_eq_one (D : DegreeData G) :
    E.IsTotallyRamified D ↔ (E.residueDegree D : ℕ) = 1 := by
  constructor
  · exact E.residueDegree_eq_one_of_isTotallyRamified D
  · intro h
    rw [isTotallyRamified_iff_image_le]
    rw [← E.mapped_relIndex_eq_residueDegree D,
      Subgroup.relIndex_eq_one] at h
    exact h

/-- Converse form convenient for constructing the structural predicate from
the positive finite invariant. -/
theorem isTotallyRamified_of_residueDegree_eq_one (D : DegreeData G)
    (h : (E.residueDegree D : ℕ) = 1) : E.IsTotallyRamified D :=
  (E.isTotallyRamified_iff_residueDegree_eq_one D).2 h

/-- In an unramified finite extension, residue degree equals extension
degree. -/
theorem residueDegree_eq_degree_of_isUnramified (D : DegreeData G)
    (hE : E.IsUnramified D) :
    (E.residueDegree D : ℕ) = (E.degree : ℕ) := by
  rw [E.degree_eq_residueDegree_mul_ramificationIndex D,
    E.ramificationIndex_eq_one_of_isUnramified D hE, mul_one]

/-- In a totally ramified finite extension, ramification index equals
extension degree. -/
theorem ramificationIndex_eq_degree_of_isTotallyRamified (D : DegreeData G)
    (hE : E.IsTotallyRamified D) :
    (E.ramificationIndex D : ℕ) = (E.degree : ℕ) := by
  rw [E.degree_eq_residueDegree_mul_ramificationIndex D,
    E.residueDegree_eq_one_of_isTotallyRamified D hE, one_mul]

/-- For a finite extension, its cardinal-valued degree is the cardinal cast
of its positive natural degree. -/
@[simp] theorem degreeCardinal_eq_coe :
    E.toAbstractExtension.degreeCardinal =
      ((E.degree : ℕ) : Cardinal) := by
  change Cardinal.mk
      (E.base.toSubgroup ⧸ extensionSubgroup E.base E.field E.below) =
    (Nat.card
      (E.base.toSubgroup ⧸ extensionSubgroup E.base E.field E.below) : Cardinal)
  simpa [quotient, subgroup] using
    ((Nat.cast_card :
      (Nat.card E.quotient : Cardinal) = Cardinal.mk E.quotient).symm)

/-- For a finite extension, the cardinal-valued relative residue degree is
the cardinal cast of the positive natural residue degree. -/
@[simp] theorem relativeResidueDegreeCardinal_eq_coe (D : DegreeData G) :
    E.toAbstractExtension.relativeResidueDegreeCardinal D =
      ((E.residueDegree D : ℕ) : Cardinal) := by
  change Cardinal.mk
    (↥(E.base.toSubgroup.map D.degree.toMonoidHom) ⧸
      (E.field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
        (E.base.toSubgroup.map D.degree.toMonoidHom)) =
      (Nat.card
        (↥(E.base.toSubgroup.map D.degree.toMonoidHom) ⧸
          (E.field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
            (E.base.toSubgroup.map D.degree.toMonoidHom)) : Cardinal)
  exact (Nat.cast_card).symm

/-- For a finite extension, the cardinal-valued relative ramification index
is the cardinal cast of the positive natural ramification index. -/
@[simp] theorem relativeRamificationIndexCardinal_eq_coe (D : DegreeData G) :
    E.toAbstractExtension.relativeRamificationIndexCardinal D =
      ((E.ramificationIndex D : ℕ) : Cardinal) := by
  change Cardinal.mk
    (↥(E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⧸
      (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).subgroupOf
        (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker)) =
      (Nat.card
        (↥(E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⧸
          (E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker).subgroupOf
            (E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker)) : Cardinal)
  exact (Nat.cast_card).symm

end FiniteAbstractExtension

/-- A finite composable tower of abstract extensions.  The two adjacent
finite quotient proofs belong to the tower object, so downstream norm and
degree laws do not thread subgroup containments and finiteness instances as
independent arguments. -/
structure FiniteTower (G : Type*) [Group G] [TopologicalSpace G]
    extends AbstractExtension.Tower G where
  /-- The quotient for the top-to-middle extension is finite. -/
  finiteTopQuotient : Finite toTower.topExtension.quotient
  /-- The quotient for the middle-to-base extension is finite. -/
  finiteBaseQuotient : Finite toTower.baseExtension.quotient

namespace FiniteTower

variable (T : FiniteTower G)

/-- The upper relative quotient in a finite tower is finite. -/
instance topQuotientFinite :
    Finite (T.middle.toSubgroup ⧸
      extensionSubgroup T.middle T.top T.top_le_middle) :=
  T.finiteTopQuotient

/-- The lower relative quotient in a finite tower is finite. -/
instance baseQuotientFinite :
    Finite (T.base.toSubgroup ⧸
      extensionSubgroup T.base T.middle T.middle_le_base) :=
  T.finiteBaseQuotient

/-- The upper finite extension represented by a finite tower. -/
def topExtension : FiniteAbstractExtension G where
  toAbstractExtension := T.toTower.topExtension
  finiteQuotient := T.finiteTopQuotient

/-- The lower finite extension represented by a finite tower. -/
def baseExtension : FiniteAbstractExtension G where
  toAbstractExtension := T.toTower.baseExtension
  finiteQuotient := T.finiteBaseQuotient

end FiniteTower

namespace FiniteResidueAbstractField

variable {D : DegreeData G}

/-- If the relative residue quotient over a field with finite absolute
residue quotient is finite, then the upper field also has finite absolute
residue quotient.  This is the minimal honest boundary constructor: it uses
the actual quotient types and the cardinal tower identity. -/
noncomputable def ofRelativeInclusion (D : DegreeData G)
    (field : ClosedSubgroup G) (base : FiniteResidueAbstractField D)
    (below : field.toSubgroup ≤ base.field.toSubgroup)
    [finiteRelativeResidueQuotient : Finite
      (↥(base.field.toSubgroup.map D.degree.toMonoidHom) ⧸
        (field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
          (base.field.toSubgroup.map D.degree.toMonoidHom))] :
    FiniteResidueAbstractField D where
  field := field
  finiteResidueQuotient := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    rw [← D.residueDegreeCardinal_eq_mk_residueQuotient]
    let E : AbstractExtension G := {
      field := field
      base := base.field
      below := below
    }
    rw [← E.relativeResidueDegreeCardinal_mul_residueDegreeCardinal D]
    apply Cardinal.mul_lt_aleph0_iff.mpr
    exact Or.inr (Or.inr ⟨by
      change Cardinal.mk
          (↥(base.field.toSubgroup.map D.degree.toMonoidHom) ⧸
            (field.toSubgroup.map D.degree.toMonoidHom).subgroupOf
              (base.field.toSubgroup.map D.degree.toMonoidHom)) <
        Cardinal.aleph0
      exact Cardinal.lt_aleph0_of_finite _, by
      rw [D.residueDegreeCardinal_eq_mk_residueQuotient]
      exact Cardinal.lt_aleph0_of_finite _⟩)

end FiniteResidueAbstractField

/-- A finite extension whose base and field both carry their honest finite
absolute residue quotients.  The proof-dependent relative quotient is stored
once in the object and exposed through `toFiniteAbstractExtension`. -/
structure FiniteResidueAbstractExtension (D : DegreeData G) where
  /-- The top endpoint with its finite residue quotient. -/
  field : FiniteResidueAbstractField D
  /-- The base endpoint with its finite residue quotient. -/
  base : FiniteResidueAbstractField D
  /-- The top-field subgroup is contained in the base-field subgroup. -/
  below : field.field.toSubgroup ≤ base.field.toSubgroup
  /-- The relative extension quotient is finite. -/
  finiteQuotient :
    Finite
      (base.field.toSubgroup ⧸
        extensionSubgroup base.field field.field below)

namespace FiniteResidueAbstractExtension

variable {D : DegreeData G}

/-- Enrich a finite extension of a field with finite absolute residue quotient
with the corresponding honest residue data on its upper endpoint.  Finiteness
of the upper absolute residue quotient is deduced from the cardinal-valued
tower identity, which is the source of truth for arbitrary-index data. -/
noncomputable def ofInclusion (D : DegreeData G)
    (field : ClosedSubgroup G) (base : FiniteResidueAbstractField D)
    (below : field.toSubgroup ≤ base.field.toSubgroup)
    [finiteQuotient : Finite
      (base.field.toSubgroup ⧸
        extensionSubgroup base.field field below)] :
    FiniteResidueAbstractExtension D where
  field := {
    field := field
    finiteResidueQuotient := by
      apply Cardinal.lt_aleph0_iff_finite.mp
      rw [← D.residueDegreeCardinal_eq_mk_residueQuotient]
      let E : FiniteAbstractExtension G := {
        field := field
        base := base.field
        below := below
        finiteQuotient := finiteQuotient
      }
      rw [← E.toAbstractExtension.relativeResidueDegreeCardinal_mul_residueDegreeCardinal D]
      apply Cardinal.mul_lt_aleph0_iff.mpr
      exact Or.inr (Or.inr ⟨E.relativeResidueDegreeCardinal_lt_aleph0 D, by
        rw [D.residueDegreeCardinal_eq_mk_residueQuotient]
        exact Cardinal.lt_aleph0_of_finite (D.residueQuotient base.field)⟩) }
  base := base
  below := below
  finiteQuotient := finiteQuotient

/-- Forget only the endpoint residue-finiteness data. -/
def toFiniteAbstractExtension (E : FiniteResidueAbstractExtension D) :
    FiniteAbstractExtension G where
  field := E.field.field
  base := E.base.field
  below := E.below
  finiteQuotient := E.finiteQuotient

/-- A finite-residue extension supplies finiteness of its represented relative quotient. -/
instance (E : FiniteResidueAbstractExtension D) :
    Finite
      (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below) :=
  E.finiteQuotient

/-- The positive relative degree. -/
noncomputable def degree (E : FiniteResidueAbstractExtension D) : ℕ+ :=
  E.toFiniteAbstractExtension.degree

/-- The positive relative residue degree. -/
noncomputable def residueDegree (E : FiniteResidueAbstractExtension D) : ℕ+ :=
  E.toFiniteAbstractExtension.residueDegree D

/-- The positive relative ramification index. -/
noncomputable def ramificationIndex
    (E : FiniteResidueAbstractExtension D) : ℕ+ :=
  E.toFiniteAbstractExtension.ramificationIndex D

/-- The residue-enriched extension degree agrees with the underlying finite-extension degree. -/
@[simp] theorem degree_coe (E : FiniteResidueAbstractExtension D) :
    (E.degree : ℕ) = (E.toFiniteAbstractExtension.degree : ℕ) :=
  rfl

/-- The residue-enriched residue degree agrees with the underlying finite-extension invariant. -/
@[simp] theorem residueDegree_coe (E : FiniteResidueAbstractExtension D) :
    (E.residueDegree : ℕ) =
      (E.toFiniteAbstractExtension.residueDegree D : ℕ) :=
  rfl

/-- The residue-enriched ramification index agrees with the underlying
finite-extension invariant. -/
@[simp] theorem ramificationIndex_coe
    (E : FiniteResidueAbstractExtension D) :
    (E.ramificationIndex : ℕ) =
      (E.toFiniteAbstractExtension.ramificationIndex D : ℕ) :=
  rfl

end FiniteResidueAbstractExtension

end DegreeData

/-! ## Fields finite over the distinguished base -/

/-- An abstract field finite over the distinguished base field. -/
structure FiniteAbstractField (G : Type NT0317univ23_u) [Group G] [TopologicalSpace G] where
  /-- The closed subgroup representing the abstract field. -/
  field : ClosedSubgroup G
  /-- The field has finite degree over the distinguished base. -/
  finite : Finite ((baseField G).toSubgroup ⧸
    extensionSubgroup (baseField G) field (le_baseField field))

namespace FiniteAbstractField

/-- A finite abstract field is determined by its underlying closed subgroup;
the finiteness component is proof-irrelevant. -/
theorem eq_of_field_eq (K L : FiniteAbstractField G)
    (h : K.field = L.field) : K = L := by
  cases K with
  | mk K hK =>
    cases L with
    | mk L hL =>
      cases h
      rfl

/-- The distinguished base field, bundled with its trivial finite quotient. -/
noncomputable def base (G : Type NT0317univ23_u) [Group G] [TopologicalSpace G] :
    FiniteAbstractField G where
  field := baseField G
  finite := by
    let : (extensionSubgroup (baseField G) (baseField G)
        (le_baseField (baseField G))).Normal := by
      rw [show extensionSubgroup (baseField G) (baseField G)
          (le_baseField (baseField G)) = ⊤ by
        ext x
        exact Iff.rfl]
      infer_instance
    let : Subsingleton
        ((baseField G).toSubgroup ⧸
          extensionSubgroup (baseField G) (baseField G)
            (le_baseField (baseField G))) := by
      constructor
      intro x y
      refine Quotient.inductionOn₂' x y ?_
      intro a b
      apply QuotientGroup.eq_iff_div_mem.mpr
      exact Subgroup.mem_top _
    infer_instance

/-- Regard a finite abstract field as its finite extension of the
distinguished base field. -/
def toFiniteAbstractExtension (K : FiniteAbstractField G) :
    DegreeData.FiniteAbstractExtension G where
  field := K.field
  base := baseField G
  below := le_baseField K.field
  finiteQuotient := K.finite

/-- A finite abstract field supplies finiteness of its quotient over the distinguished base. -/
instance (K : FiniteAbstractField G) :
    Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) K.field (le_baseField K.field)) :=
  K.finite

/-- A finite field over the distinguished base has a finite absolute residue
quotient.  This is derived from the finite relative quotient and the
surjectivity of the ambient degree map. -/
@[implicit_reducible]
noncomputable def toFiniteResidueAbstractField
    (K : FiniteAbstractField G) (D : DegreeData G) :
    DegreeData.FiniteResidueAbstractField D where
  field := K.field
  finiteResidueQuotient := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    change
      intersectionIndexCardinal (D.fieldImage K.field)
        (⊤ : Subgroup ZHatMul) < Cardinal.aleph0
    rw [D.fieldImage_eq_map]
    have htop :
        (baseField G).toSubgroup.map D.degree.toMonoidHom = ⊤ := by
      rw [baseField_toSubgroup]
      exact Subgroup.map_top_of_surjective _ D.degree_surjective
    rw [← htop]
    simpa only [FiniteAbstractField.toFiniteAbstractExtension,
      DegreeData.AbstractExtension.relativeResidueDegreeCardinal, relativeIndexCardinal] using
      K.toFiniteAbstractExtension.relativeResidueDegreeCardinal_lt_aleph0 D

/-- The positive absolute residue degree of a field finite over the
distinguished base. -/
noncomputable def residueDegree (K : FiniteAbstractField G)
    (D : DegreeData G) : ℕ+ :=
  (K.toFiniteResidueAbstractField D).residueDegree

/-- Positive-natural specialization of the base-field residue degree. -/
@[simp] theorem base_residueDegree (D : DegreeData G) :
    (FiniteAbstractField.base G).residueDegree D = 1 := by
  apply Subtype.ext
  change (((FiniteAbstractField.base G).toFiniteResidueAbstractField D).residueDegree : ℕ) = 1
  apply Nat.cast_injective (R := Cardinal)
  rw [← DegreeData.FiniteResidueAbstractField.residueDegreeCardinal_eq_coe]
  exact D.residueDegreeCardinal_baseField

/-- The field residue degree is inherited from its finite-residue-field enrichment. -/
@[simp] theorem residueDegree_coe (K : FiniteAbstractField G)
    (D : DegreeData G) :
    (K.residueDegree D : ℕ) =
      ((K.toFiniteResidueAbstractField D).residueDegree : ℕ) :=
  rfl

end FiniteAbstractField

/-- A finite extension between two fields that are themselves finite over the
distinguished base.  Both endpoint finiteness proofs and the relative quotient
belong to the object. -/
structure FiniteAbstractFieldExtension (G : Type NT0317univ23_u)
    [Group G] [TopologicalSpace G] where
  /-- The top endpoint, finite over the distinguished base. -/
  field : FiniteAbstractField G
  /-- The base endpoint, finite over the distinguished base. -/
  base : FiniteAbstractField G
  /-- The top-field subgroup is contained in the base-field subgroup. -/
  below : field.field.toSubgroup ≤ base.field.toSubgroup
  /-- The relative extension quotient is finite. -/
  finiteQuotient :
    Finite
      (base.field.toSubgroup ⧸
        extensionSubgroup base.field field.field below)

namespace FiniteAbstractFieldExtension

/-- Canonically bundle a finite relative extension of a field already finite
over the distinguished base.  Finiteness of the upper field follows from the
actual quotient tower. -/
@[implicit_reducible]
noncomputable def ofInclusion (field : ClosedSubgroup G)
    (base : FiniteAbstractField G)
    (below : field.toSubgroup ≤ base.field.toSubgroup)
    [finiteQuotient : Finite
      (base.field.toSubgroup ⧸
        extensionSubgroup base.field field below)] :
    FiniteAbstractFieldExtension G where
  field := {
    field := field
    finite := by
      apply Cardinal.lt_aleph0_iff_finite.mp
      let T : DegreeData.AbstractExtension.Tower G := {
        top := field
        middle := base.field
        base := baseField G
        top_le_middle := below
        middle_le_base := le_baseField base.field }
      change T.totalExtension.degreeCardinal < Cardinal.aleph0
      rw [← T.degreeCardinal_mul]
      apply Cardinal.mul_lt_aleph0
      · change Cardinal.mk
          (base.field.toSubgroup ⧸
            extensionSubgroup base.field field below) < Cardinal.aleph0
        exact Cardinal.lt_aleph0_of_finite _
      · change Cardinal.mk
          ((baseField G).toSubgroup ⧸
            extensionSubgroup (baseField G) base.field
              (le_baseField base.field)) < Cardinal.aleph0
        exact Cardinal.lt_aleph0_of_finite _ }
  base := base
  below := below
  finiteQuotient := finiteQuotient

/-- Forget endpoint finiteness over the distinguished base. -/
@[implicit_reducible]
def toFiniteAbstractExtension (E : FiniteAbstractFieldExtension G) :
    DegreeData.FiniteAbstractExtension G where
  field := E.field.field
  base := E.base.field
  below := E.below
  finiteQuotient := E.finiteQuotient

/-- Structural unramifiedness of the represented relative extension. -/
@[implicit_reducible]
def IsUnramified (E : FiniteAbstractFieldExtension G) (D : DegreeData G) : Prop :=
  E.toFiniteAbstractExtension.IsUnramified D

/-- Structural total ramification of the represented relative extension. -/
def IsTotallyRamified (E : FiniteAbstractFieldExtension G)
    (D : DegreeData G) : Prop :=
  E.toFiniteAbstractExtension.IsTotallyRamified D

/-- The positive relative degree. -/
noncomputable def degree (E : FiniteAbstractFieldExtension G) : ℕ+ :=
  E.toFiniteAbstractExtension.degree

/-- The positive relative residue degree. -/
noncomputable def residueDegree (E : FiniteAbstractFieldExtension G)
    (D : DegreeData G) : ℕ+ :=
  E.toFiniteAbstractExtension.residueDegree D

/-- The positive relative ramification index. -/
noncomputable def ramificationIndex (E : FiniteAbstractFieldExtension G)
    (D : DegreeData G) : ℕ+ :=
  E.toFiniteAbstractExtension.ramificationIndex D

/-- In an unramified finite field extension, the positive relative residue
degree is the positive extension degree. -/
theorem residueDegree_eq_degree_of_isUnramified
    (E : FiniteAbstractFieldExtension G) (D : DegreeData G)
    (hE : E.IsUnramified D) :
    (E.residueDegree D : ℕ) = (E.degree : ℕ) :=
  E.toFiniteAbstractExtension.residueDegree_eq_degree_of_isUnramified D hE

/-- A finite abstract field extension supplies finiteness of its relative quotient. -/
instance (E : FiniteAbstractFieldExtension G) :
    Finite
      (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below) :=
  E.finiteQuotient

/-- Canonically enrich both endpoints with their finite residue quotients. -/
noncomputable def toFiniteResidueAbstractExtension
    (E : FiniteAbstractFieldExtension G) (D : DegreeData G) :
    DegreeData.FiniteResidueAbstractExtension D where
  field := E.field.toFiniteResidueAbstractField D
  base := E.base.toFiniteResidueAbstractField D
  below := E.below
  finiteQuotient := E.finiteQuotient

end FiniteAbstractFieldExtension

end
end ClassFormation


end NT0317Module23

/- Inlined from Common/LocalClassField/AbstractDegreeFrobenius.lean (Common.LocalClassField.AbstractDegreeFrobenius). -/
section NT0317Module24
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# normalized degree and Frobenius theory: normalized degree maps and Frobenius

For a field of finite residue degree, this file constructs the map
`d_K = (1 / f_K) d`; division is performed only after proving that
`d(G_K) = f_K ℤ̂`.  The Frobenius is then the unique class mapping to `1`.
-/

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The image `d(G_K)`, written additively inside `ℤ̂`. -/
def fieldImageAdd (D : DegreeData G) (K : ClosedSubgroup G) : AddSubgroup ZHat :=
  Subgroup.toAddSubgroup' (D.fieldImage K)

/-- The additive degree image has index equal to the field's positive residue degree. -/
@[simp]
theorem fieldImageAdd_index (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    (D.fieldImageAdd K.field).index = (K.residueDegree : ℕ) := by
  change (D.fieldImage K.field).index = (K.residueDegree : ℕ)
  rw [← Subgroup.relIndex_top_right]
  change Nat.card (D.residueQuotient K.field) = (K.residueDegree : ℕ)
  exact K.residueDegree_coe.symm

/-- Finite residue degree identifies `d(G_K)` with `f_K ℤ̂`. -/
theorem fieldImageAdd_eq_mulNat_range (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    D.fieldImageAdd K.field =
      (zHatMulNat (K.residueDegree : ℕ)).toAddMonoidHom.range := by
  apply zHatAddSubgroup_eq_mulNat_range_of_index_eq
  · exact K.residueDegree.property
  · exact D.fieldImageAdd_index K

/-- The raw value `d(k)` regarded as an element of the subgroup `f_K ℤ̂`. -/
def restrictedDegreeInMulNatRange (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    (zHatMulNat (K.residueDegree : ℕ)).toAddMonoidHom.range := by
  refine ⟨(D.degree k.1).toAdd, ?_⟩
  rw [← D.fieldImageAdd_eq_mulNat_range K]
  change D.degree k.1 ∈ D.fieldImage K.field
  exact ⟨k, rfl⟩

/-- The restricted degree in the natural-multiple range has the original additive value. -/
@[simp]
theorem restrictedDegreeInMulNatRange_coe (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.toSubgroup) :
    (D.restrictedDegreeInMulNatRange K k).1 = (D.degree k.1).toAdd :=
  rfl

/-- The normalized degree map `d_K = (1 / f_K)d`. -/
def normalizedDegree (D : DegreeData G) (K : FiniteResidueAbstractField D) :
    K.field.toSubgroup →ₜ* ZHatMul where
  toFun k := Multiplicative.ofAdd
    (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
      (D.restrictedDegreeInMulNatRange K k))
  map_one' := by
    apply Multiplicative.ext
    change zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
      (D.restrictedDegreeInMulNatRange K 1) = 0
    rw [show D.restrictedDegreeInMulNatRange K 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd (map_one D.degree)]
    exact map_zero (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property)
  map_mul' x y := by
    apply Multiplicative.ext
    change zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
        (D.restrictedDegreeInMulNatRange K (x * y)) =
      zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
          (D.restrictedDegreeInMulNatRange K x) +
        zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
          (D.restrictedDegreeInMulNatRange K y)
    rw [show D.restrictedDegreeInMulNatRange K (x * y) =
        D.restrictedDegreeInMulNatRange K x +
          D.restrictedDegreeInMulNatRange K y by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul D.degree x.1 y.1)]
    exact map_add (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property) _ _
  continuous_toFun := by
    apply (map_continuous
      (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property)).comp
    exact Continuous.subtype_mk
      (D.restrictedDegree K.field).continuous_toFun
      (fun k => (D.restrictedDegreeInMulNatRange K k).2)

/-- The additive coordinate of normalized degree is obtained by dividing by the residue degree. -/
@[simp]
theorem normalizedDegree_apply_toAdd (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    (D.normalizedDegree K k).toAdd =
      zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
        (D.restrictedDegreeInMulNatRange K k) :=
  rfl

/-- The defining identity `f_K d_K = d`. -/
theorem residueDegree_nsmul_normalizedDegree (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
      (D.degree k.1).toAdd := by
  exact zHatMulNat_zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
    (D.restrictedDegreeInMulNatRange K k)

/-- The normalized map is surjective, exactly as asserted before the normalized Frobenius definition. -/
theorem normalizedDegree_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    Function.Surjective (D.normalizedDegree K) := by
  intro z
  have hzImageAdd : (K.residueDegree : ℕ) • z.toAdd ∈
      D.fieldImageAdd K.field := by
    rw [D.fieldImageAdd_eq_mulNat_range K]
    exact ⟨z.toAdd, rfl⟩
  have hzImage : Multiplicative.ofAdd ((K.residueDegree : ℕ) • z.toAdd) ∈
      D.fieldImage K.field := hzImageAdd
  obtain ⟨k, hk⟩ := hzImage
  refine ⟨k, ?_⟩
  apply Multiplicative.ext
  apply zHatMulNat_injective K.residueDegree.property
  change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
    (K.residueDegree : ℕ) • z.toAdd
  rw [D.residueDegree_nsmul_normalizedDegree K k]
  exact congrArg Multiplicative.toAdd hk

/-- The kernel of `d_K` is the inertia group `I_K`. -/
theorem normalizedDegree_ker (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    (D.normalizedDegree K).toMonoidHom.ker = D.fieldInertiaWithin K.field := by
  ext k
  constructor
  · intro hk
    change D.degree k.1 = 1
    apply Multiplicative.ext
    rw [← D.residueDegree_nsmul_normalizedDegree K k]
    change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd = 0
    rw [show D.normalizedDegree K k = 1 from hk]
    simp
  · intro hk
    apply Multiplicative.ext
    apply zHatMulNat_injective K.residueDegree.property
    change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
      (K.residueDegree : ℕ) • (1 : ZHatMul).toAdd
    rw [D.residueDegree_nsmul_normalizedDegree K k]
    rw [show D.degree k.1 = 1 from hk]
    simp

private theorem fieldInertiaWithin_le_normalizedDegree_ker
    (D : DegreeData G) (K : FiniteResidueAbstractField D) :
    D.fieldInertiaWithin K.field ≤ (D.normalizedDegree K).toMonoidHom.ker := by
  rw [D.normalizedDegree_ker K]

/-- The isomorphism `d_K : G(\widetilde K|K) ≃ ℤ̂`. -/
def maximalUnramifiedDegreeEquiv (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) ≃* ZHatMul := by
  let dquot : (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) →* ZHatMul :=
    QuotientGroup.lift (D.fieldInertiaWithin K.field)
      (D.normalizedDegree K).toMonoidHom
      (D.fieldInertiaWithin_le_normalizedDegree_ker K)
  apply MulEquiv.ofBijective dquot
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂' x y ?_ hxy
    intro a b hab
    apply QuotientGroup.eq.mpr
    change a⁻¹ * b ∈ D.fieldInertiaWithin K.field
    rw [← D.normalizedDegree_ker K]
    change D.normalizedDegree K (a⁻¹ * b) = 1
    rw [map_mul, map_inv]
    have hab' : D.normalizedDegree K a = D.normalizedDegree K b := by
      simpa [dquot] using hab
    rw [hab', inv_mul_cancel]
  · exact QuotientGroup.lift_surjective_of_surjective
      (D.fieldInertiaWithin K.field)
      (D.normalizedDegree K).toMonoidHom
      (D.normalizedDegree_surjective K)
      (D.fieldInertiaWithin_le_normalizedDegree_ker K)

/-- On quotient representatives, the maximal-unramified degree equivalence is normalized degree. -/
@[simp]
theorem maximalUnramifiedDegreeEquiv_mk (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    D.maximalUnramifiedDegreeEquiv K (QuotientGroup.mk k) =
      D.normalizedDegree K k := by
  rfl

/-- **the normalized Frobenius definition.** The Frobenius over `K`, characterized by
`d_K(φ_K)=1`. -/
def frobenius (D : DegreeData G) (K : FiniteResidueAbstractField D) :
    K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field :=
  (D.maximalUnramifiedDegreeEquiv K).symm
    (Multiplicative.ofAdd (1 : ZHat))

/-- The maximal-unramified degree equivalence sends Frobenius to the generator one. -/
@[simp]
theorem maximalUnramifiedDegreeEquiv_frobenius (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    D.maximalUnramifiedDegreeEquiv K (D.frobenius K) =
      Multiplicative.ofAdd (1 : ZHat) := by
  exact (D.maximalUnramifiedDegreeEquiv K).apply_symm_apply _

/-- Uniqueness clause in the normalized Frobenius definition. -/
theorem eq_frobenius_iff (D : DegreeData G)
    (K : FiniteResidueAbstractField D)
    (σ : K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) :
    σ = D.frobenius K ↔
      D.maximalUnramifiedDegreeEquiv K σ =
        Multiplicative.ofAdd (1 : ZHat) := by
  constructor
  · rintro rfl
    exact D.maximalUnramifiedDegreeEquiv_frobenius K
  · intro h
    exact (D.maximalUnramifiedDegreeEquiv K).injective
      (h.trans (D.maximalUnramifiedDegreeEquiv_frobenius K).symm)

/-- For a finite extension, its positive residue degree times the absolute
residue degree of the base is the absolute residue degree of the field. -/
theorem FiniteResidueAbstractExtension.residueDegree_mul_absoluteResidueDegree
    (D : DegreeData G) (E : FiniteResidueAbstractExtension D) :
    (E.residueDegree : ℕ) * (E.base.residueDegree : ℕ) =
      (E.field.residueDegree : ℕ) := by
  have h :=
    AbstractExtension.relativeResidueDegreeCardinal_mul_residueDegreeCardinal
      E.toFiniteAbstractExtension.toAbstractExtension D
  rw [E.toFiniteAbstractExtension.relativeResidueDegreeCardinal_eq_coe D] at h
  change ((E.residueDegree : ℕ) : Cardinal) *
      D.residueDegreeCardinal E.base.field =
    D.residueDegreeCardinal E.field.field at h
  rw [E.base.residueDegreeCardinal_eq_coe,
    E.field.residueDegreeCardinal_eq_coe] at h
  exact_mod_cast h

/-- **Frobenius residue-degree compatibility (residue degrees).** If `f_K` and `f_L` are finite,
then `f_{L|K} = f_L / f_K`. -/
theorem frobeniusRestrictionNaturality_residueDegree (D : DegreeData G)
    (E : FiniteResidueAbstractExtension D) :
    (E.residueDegree : ℕ) =
      (E.field.residueDegree : ℕ) / (E.base.residueDegree : ℕ) := by
  rw [← E.residueDegree_mul_absoluteResidueDegree D]
  rw [Nat.mul_comm (E.residueDegree : ℕ) (E.base.residueDegree : ℕ)]
  exact (Nat.mul_div_cancel_left _ E.base.residueDegree.property).symm

/-- **Frobenius residue-degree compatibility (commutative square).** On `G_L`, the normalized
degree maps satisfy `d_K = f_{L|K} d_L`. -/
theorem frobeniusRestrictionNaturality_normalizedDegree (D : DegreeData G)
    (E : FiniteResidueAbstractExtension D)
    (l : E.field.field.toSubgroup) :
    (D.normalizedDegree E.base (Subgroup.inclusion E.below l)).toAdd =
      (E.residueDegree : ℕ) •
        (D.normalizedDegree E.field l).toAdd := by
  apply zHatMulNat_injective E.base.residueDegree.property
  change (E.base.residueDegree : ℕ) •
      (D.normalizedDegree E.base (Subgroup.inclusion E.below l)).toAdd =
    (E.base.residueDegree : ℕ) •
      ((E.residueDegree : ℕ) •
        (D.normalizedDegree E.field l).toAdd)
  rw [D.residueDegree_nsmul_normalizedDegree E.base]
  change (D.degree l.1).toAdd = _
  rw [smul_smul, Nat.mul_comm (E.base.residueDegree : ℕ),
    E.residueDegree_mul_absoluteResidueDegree D,
    D.residueDegree_nsmul_normalizedDegree E.field]

private theorem fieldInertiaWithin_le_comap_inclusion
    (D : DegreeData G) {L K : ClosedSubgroup G}
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    D.fieldInertiaWithin L ≤
      (D.fieldInertiaWithin K).comap (Subgroup.inclusion hLK) := by
  intro l hl
  exact hl

/-- Restriction `G(\widetilde L/L) → G(\widetilde K/K)` for `L | K`. -/
def maximalUnramifiedRestriction (D : DegreeData G) {L K : ClosedSubgroup G}
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    (L.toSubgroup ⧸ D.fieldInertiaWithin L) →*
      (K.toSubgroup ⧸ D.fieldInertiaWithin K) :=
  QuotientGroup.map (D.fieldInertiaWithin L) (D.fieldInertiaWithin K)
    (Subgroup.inclusion hLK) (D.fieldInertiaWithin_le_comap_inclusion hLK)

/-- Maximal-unramified restriction sends a quotient representative to its
restricted representative. -/
@[simp]
theorem maximalUnramifiedRestriction_mk (D : DegreeData G)
    {L K : ClosedSubgroup G} (hLK : L.toSubgroup ≤ K.toSubgroup)
    (l : L.toSubgroup) :
    D.maximalUnramifiedRestriction hLK (QuotientGroup.mk l) =
      QuotientGroup.mk (Subgroup.inclusion hLK l) := by
  rfl

/-- The quotient form of the commutative square in Frobenius residue-degree compatibility. -/
theorem frobeniusRestrictionNaturality_quotient_square (D : DegreeData G)
    (E : FiniteResidueAbstractExtension D)
    (σ : E.field.field.toSubgroup ⧸ D.fieldInertiaWithin E.field.field) :
    (D.maximalUnramifiedDegreeEquiv E.base
      (D.maximalUnramifiedRestriction E.below σ)).toAdd =
      (E.residueDegree : ℕ) •
        (D.maximalUnramifiedDegreeEquiv E.field σ).toAdd := by
  refine Quotient.inductionOn' σ ?_
  intro l
  simpa using D.frobeniusRestrictionNaturality_normalizedDegree E l

/-- The final assertion of Frobenius residue-degree compatibility:
`φ_L|_{\widetilde K} = φ_K ^ f_{L|K}`. -/
theorem frobenius_restriction_eq_power (D : DegreeData G)
    (E : FiniteResidueAbstractExtension D) :
    D.maximalUnramifiedRestriction E.below (D.frobenius E.field) =
      (D.frobenius E.base) ^ (E.residueDegree : ℕ) := by
  apply (D.maximalUnramifiedDegreeEquiv E.base).injective
  apply Multiplicative.ext
  rw [map_pow]
  change (D.maximalUnramifiedDegreeEquiv E.base
      (D.maximalUnramifiedRestriction E.below
        (D.frobenius E.field))).toAdd =
    (E.residueDegree : ℕ) •
      (D.maximalUnramifiedDegreeEquiv E.base
        (D.frobenius E.base)).toAdd
  rw [D.frobeniusRestrictionNaturality_quotient_square E,
    D.maximalUnramifiedDegreeEquiv_frobenius,
    D.maximalUnramifiedDegreeEquiv_frobenius]

end DegreeData

end
end ClassFormation


end NT0317Module24

/- Inlined from Common/LocalClassField/AbstractDegreeFrobeniusLift.lean (Common.LocalClassField.AbstractDegreeFrobeniusLift). -/
section NT0317Module25
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

open CyclicCohomology

/-!
# normalized degree and Frobenius theory: lifting finite Galois automorphisms

This file defines the Frobenius semigroup in `G(\widetilde L|K)` and proves
the lifting statement of the finite degree-quotient decomposition.  Positivity is explicit, so the
convention `0 ∉ ℕ` is not lost in Lean's natural numbers.
-/

noncomputable section

universe NT0317univ25_u

variable {G : Type NT0317univ25_u} [Group G] [TopologicalSpace G]

/-- In a finite cyclic quotient of `ℤ̂`, every class is represented by a
strictly positive natural multiple of `1`. -/
theorem exists_positive_nsmul_one_sub_mem_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) (z : ZHat) :
    ∃ n : ℕ, 0 < n ∧ z - n • (1 : ZHat) ∈ H := by
  let m := H.index
  have hm : 0 < m := Nat.pos_of_ne_zero hH
  let r : ZMod m := zHatReduction m hm z
  let n : ℕ := r.val + m
  refine ⟨n, Nat.add_pos_right r.val hm, ?_⟩
  rw [zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H hH,
    zHatMulNat_range_eq_ker_reduction m hm]
  change zHatReduction m hm (z - n • (1 : ZHat)) = 0
  rw [map_sub, map_nsmul]
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  rw [hredOne]
  change zHatReduction m hm z - n • (1 : ZMod m) = 0
  rw [nsmul_eq_mul, mul_one]
  change r - (n : ZMod m) = 0
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hn : (n : ZMod m) = r := by
    change ((r.val + m : ℕ) : ZMod m) = r
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [hn, sub_self]

namespace DegreeData

/-- `I_L`, viewed inside `G_K`; this is `G_{\widetilde L}`. -/
def extensionInertiaWithin (D : DegreeData G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) : Subgroup K.toSubgroup :=
  extensionSubgroup K L hLK ⊓ D.fieldInertiaWithin K

/--
The relative inertia subgroup is normal whenever the full extension subgroup is normal.
-/
instance extensionInertiaWithin_normal (D : DegreeData G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (D.extensionInertiaWithin K L hLK).Normal := by
  rw [extensionInertiaWithin]
  infer_instance

private theorem extensionInertiaWithin_le_normalizedDegree_ker
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) :
    D.extensionInertiaWithin K.field L hLK ≤
      (D.normalizedDegree K).toMonoidHom.ker := by
  intro x hx
  rw [D.normalizedDegree_ker K]
  exact hx.2

/-- The factorized map `d_K : G(\widetilde L|K) → ℤ̂`. -/
def extensionNormalizedDegree (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) →* ZHatMul :=
  QuotientGroup.lift (D.extensionInertiaWithin K.field L hLK)
    (D.normalizedDegree K).toMonoidHom
    (D.extensionInertiaWithin_le_normalizedDegree_ker K L hLK)

/--
Establishes the identity `D.extensionNormalizedDegree K L hLK (QuotientGroup.mk k) =
D.normalizedDegree K k`.
-/
@[simp]
theorem extensionNormalizedDegree_mk (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (k : K.field.toSubgroup) :
    D.extensionNormalizedDegree K L hLK (QuotientGroup.mk k) =
      D.normalizedDegree K k :=
  rfl

/-- Restriction from `G(\widetilde L|K)` to `G(L|K)`. -/
def extensionRestriction (D : DegreeData G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (K.toSubgroup ⧸ D.extensionInertiaWithin K L hLK) →*
      (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
  QuotientGroup.map (D.extensionInertiaWithin K L hLK)
    (extensionSubgroup K L hLK) (MonoidHom.id K.toSubgroup) inf_le_left

/--
Establishes the identity `D.extensionRestriction K L hLK (QuotientGroup.mk k) = QuotientGroup.mk
k`.
-/
@[simp]
theorem extensionRestriction_mk (D : DegreeData G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    (k : K.toSubgroup) :
    D.extensionRestriction K L hLK (QuotientGroup.mk k) =
      QuotientGroup.mk k :=
  rfl

/-- The semigroup `Frob(\widetilde L|K)`: elements whose normalized
degree is a strictly positive natural. -/
def FrobeniusElements (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] : Type NT0317univ25_u :=
  {σ : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK //
    ∃ n : ℕ, 0 < n ∧
      D.extensionNormalizedDegree K L hLK σ =
        (Multiplicative.ofAdd (1 : ZHat)) ^ n}

/-- The restriction map occurring in the finite degree-quotient decomposition. -/
def frobeniusRestriction (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    D.FrobeniusElements K L hLK →
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
  fun σ => D.extensionRestriction K.field L hLK σ.1

private def normalizedExtensionImageAdd (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) : AddSubgroup ZHat :=
  Subgroup.toAddSubgroup'
    ((extensionSubgroup K.field L hLK).map
      (D.normalizedDegree K).toMonoidHom)

private theorem normalizedExtensionImageAdd_index_ne_zero
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    (D.normalizedExtensionImageAdd K L hLK).index ≠ 0 := by
  let E := extensionSubgroup K.field L hLK
  let dK := (D.normalizedDegree K).toMonoidHom
  let H := E.map dK
  have hE : E ≤ H.comap dK := Subgroup.le_comap_map dK E
  have hdvd : (H.comap dK).index ∣ E.index :=
    Subgroup.index_dvd_of_le hE
  have hcomap : (H.comap dK).index = H.index :=
    Subgroup.index_comap_of_surjective H (D.normalizedDegree_surjective K)
  have hHdvd : H.index ∣ E.index := hcomap ▸ hdvd
  have hE0 : E.index ≠ 0 := E.index_ne_zero_of_finite
  have hH0 : H.index ≠ 0 := by
    intro hzero
    rw [hzero] at hHdvd
    exact hE0 (zero_dvd_iff.mp hHdvd)
  exact hH0

/-- **the finite degree-quotient decomposition.** For a finite Galois extension `L | K`, restriction
maps the Frobenius semigroup onto `G(L|K)`. -/
theorem frobeniusRestriction_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Function.Surjective (D.frobeniusRestriction K L hLK) := by
  intro σ
  refine Quotient.inductionOn' σ ?_
  intro s
  let H := D.normalizedExtensionImageAdd K L hLK
  have hH0 : H.index ≠ 0 :=
    D.normalizedExtensionImageAdd_index_ne_zero K L hLK
  obtain ⟨n, hn, hmem⟩ :=
    exists_positive_nsmul_one_sub_mem_of_index_ne_zero H hH0
      (D.normalizedDegree K s).toAdd
  have hneg : n • (1 : ZHat) - (D.normalizedDegree K s).toAdd ∈ H := by
    simpa [sub_eq_add_neg, add_comm] using H.neg_mem hmem
  change Multiplicative.ofAdd
      (n • (1 : ZHat) - (D.normalizedDegree K s).toAdd) ∈
    (extensionSubgroup K.field L hLK).map
      (D.normalizedDegree K).toMonoidHom at hneg
  obtain ⟨l, hlE, hdl⟩ := hneg
  let t : K.field.toSubgroup := s * l
  let q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK :=
    QuotientGroup.mk t
  have hdq : D.extensionNormalizedDegree K L hLK q =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
    apply Multiplicative.ext
    change (D.normalizedDegree K (s * l)).toAdd =
      n • (1 : ZHat)
    rw [map_mul]
    change (D.normalizedDegree K s).toAdd +
        (D.normalizedDegree K l).toAdd = n • (1 : ZHat)
    have hdl' := congrArg Multiplicative.toAdd hdl
    change (D.normalizedDegree K l).toAdd =
      n • (1 : ZHat) - (D.normalizedDegree K s).toAdd at hdl'
    rw [hdl']
    abel
  let qF : D.FrobeniusElements K L hLK := ⟨q, n, hn, hdq⟩
  refine ⟨qF, ?_⟩
  change QuotientGroup.mk (s * l) = QuotientGroup.mk s
  apply QuotientGroup.eq.mpr
  change (s * l)⁻¹ * s ∈ extensionSubgroup K.field L hLK
  simpa [mul_inv_rev, mul_assoc] using
    (extensionSubgroup K.field L hLK).inv_mem hlE

end DegreeData

end
end ClassFormation


end NT0317Module25

/- Inlined from Common/LocalClassField/TotallyDisconnectedQuotients.lean (Common.LocalClassField.TotallyDisconnectedQuotients). -/
section NT0317Module26
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

/-!
# Totally disconnected quotient groups

This file proves that a closed normal quotient of a compact Hausdorff totally
disconnected topological group is totally disconnected.
-/

namespace QuotientGroup

/-- A closed normal quotient of a compact Hausdorff totally disconnected
topological group is totally disconnected. -/
theorem totallyDisconnectedSpace_of_isClosed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hsep : Pairwise (fun a b : G ⧸ N =>
      ∃ U : Set (G ⧸ N), IsClopen U ∧ a ∈ U ∧ b ∈ Uᶜ) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
    let g : G := x⁻¹ * y
    have hgN : g ∉ N := by
      intro hgN
      apply hab
      apply inv_mul_eq_one.mp
      change q g = 1
      exact (QuotientGroup.eq_one_iff g).2 hgN
    let W : Set G := {u | g * u⁻¹ ∉ N}
    have hWopen : IsOpen W := by
      change IsOpen ((fun u : G => g * u⁻¹) ⁻¹' ((N : Set G)ᶜ))
      exact hN.isOpen_compl.preimage (continuous_const.mul continuous_inv)
    have hWone : (1 : G) ∈ W := by
      simpa only [W, Set.mem_setOf_eq, inv_one, mul_one] using hgN
    obtain ⟨V, hVW⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (G := G) hWopen hWone
    let K : Subgroup G := N ⊔ (V : Subgroup G)
    have hKopen : IsOpen (K : Set G) :=
      Subgroup.isOpen_of_openSubgroup K
        (show (V : Subgroup G) ≤ K from le_sup_right)
    have hNK : N ≤ K := le_sup_left
    have hgK : g ∉ K := by
      intro hgK
      rcases (Subgroup.mem_sup_of_normal_right
          (s := N) (t := (V : Subgroup G))).1 hgK with
        ⟨n, hnN, v, hvV, hnv⟩
      have hvW : v ∈ W := hVW hvV
      have hgn : g * v⁻¹ = n := by
        calc
          g * v⁻¹ = (n * v) * v⁻¹ := by rw [hnv]
          _ = n := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      apply hvW
      simpa only [hgn] using hnN
    let Kbar : Subgroup (G ⧸ N) := K.map q
    have hKbarOpen : IsOpen (Kbar : Set (G ⧸ N)) := by
      change IsOpen (((↑) : G → G ⧸ N) '' (K : Set G))
      exact QuotientGroup.isOpenMap_coe (K : Set G) hKopen
    have hqgKbar : q g ∉ Kbar := by
      intro hqgKbar
      have hgComap : g ∈ Kbar.comap q := hqgKbar
      have hker : q.ker ≤ K := by
        simpa only [q, QuotientGroup.ker_mk'] using hNK
      have hcomap : Kbar.comap q = K := by
        simpa only [Kbar] using Subgroup.comap_map_eq_self hker
      rw [hcomap] at hgComap
      exact hgK hgComap
    let U : Set (G ⧸ N) := {z | (q x)⁻¹ * z ∈ Kbar}
    have hUclopen : IsClopen U := by
      have hcont : Continuous (fun z : G ⧸ N => (q x)⁻¹ * z) :=
        (continuous_const :
          Continuous (fun _ : G ⧸ N => (q x)⁻¹)).mul continuous_id
      exact
        ⟨(Subgroup.isClosed_of_isOpen Kbar hKbarOpen).preimage hcont,
          hKbarOpen.preimage hcont⟩
    refine ⟨U, hUclopen, ?_, ?_⟩
    · change (q x)⁻¹ * q x ∈ Kbar
      rw [inv_mul_cancel]
      exact Kbar.one_mem
    · change (q x)⁻¹ * q y ∉ Kbar
      change q (x⁻¹ * y) ∉ Kbar at hqgKbar
      simpa only [map_mul, map_inv] using hqgKbar
  let : TotallySeparatedSpace (G ⧸ N) :=
    totallySeparatedSpace_iff_exists_isClopen.2 hsep
  infer_instance

end QuotientGroup

namespace QuotientGroup

/-- The identity component of a topological group is a normal subgroup. -/
instance Subgroup.Normal.connectedComponentOfOne
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem x hx g := by
    change g * x * g⁻¹ ∈ connectedComponent (1 : G)
    simpa only [mul_one, mul_inv_cancel] using
      (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent
        (1 : G) hx

/-- Quotienting a topological group by its identity component produces a
totally disconnected topological group. -/
theorem totallyDisconnectedSpace_quotient_connectedComponentOfOne
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TotallyDisconnectedSpace
      (G ⧸ Subgroup.connectedComponentOfOne G) := by
  let N : Subgroup G := Subgroup.connectedComponentOfOne G
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hfibers : ∀ y : G ⧸ N, IsConnected (q ⁻¹' {y}) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hfiber :
        q ⁻¹' {q g} =
          (fun x : G ↦ x * g) '' connectedComponent (1 : G) := by
      ext x
      constructor
      · intro hx
        change q x = q g at hx
        have hxN : x / g ∈ N := QuotientGroup.eq_iff_div_mem.mp hx
        exact ⟨x / g, hxN, div_mul_cancel x g⟩
      · rintro ⟨n, hn, rfl⟩
        change q (n * g) = q g
        rw [map_mul]
        have hnN : n ∈ N := hn
        have hqn : q n = 1 := by
          change (n : G ⧸ N) = 1
          exact (QuotientGroup.eq_one_iff n).2 hnN
        rw [hqn, one_mul]
    rw [hfiber]
    exact
      isConnected_connectedComponent.image _
        (continuous_id.mul continuous_const).continuousOn
  apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
  apply (QuotientGroup.mk'_surjective N).preimage_injective
  change
    (QuotientGroup.mk ⁻¹'
        connectedComponent (1 : G ⧸ N)) =
      QuotientGroup.mk ⁻¹' {1}
  calc
    QuotientGroup.mk ⁻¹'
        connectedComponent (1 : G ⧸ N) =
        connectedComponent (1 : G) := by
      simpa only [QuotientGroup.mk_one] using
        (QuotientGroup.isQuotientMap_mk N).preimage_connectedComponent
          hfibers (1 : G)
    _ = (N : Set G) := rfl
    _ = QuotientGroup.mk ⁻¹' {1} := by
      ext x
      change x ∈ N ↔ (QuotientGroup.mk x : G ⧸ N) = 1
      exact (QuotientGroup.eq_one_iff x).symm

end QuotientGroup

namespace ContinuousMonoidHom

/-- A continuous homomorphism from a topological group to a totally disconnected
topological group vanishes on the identity component. -/
theorem connectedComponentOfOne_le_ker
    {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) :
    Subgroup.connectedComponentOfOne G ≤ f.ker := by
  intro g hg
  have hfg : f g ∈ connectedComponent (1 : H) := by
    have hmap : f g ∈ connectedComponent (f (1 : G)) :=
      f.continuous_toFun.mapsTo_connectedComponent (1 : G) hg
    simpa only [map_one] using hmap
  have hcomponent : connectedComponent (1 : H) = {1} :=
    totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance 1
  change f g = 1
  simpa only [hcomponent, Set.mem_singleton_iff] using hfg

end ContinuousMonoidHom


end NT0317Module26

/- Inlined from Common/LocalClassField/AbstractDegreeFrobeniusFixedField.lean (Common.LocalClassField.AbstractDegreeFrobeniusFixedField). -/
section NT0317Module27
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

open CyclicCohomology

/-!
# normalized degree and Frobenius theory: the fixed field of a Frobenius lift

This file gives the group-dual form of the Frobenius fixed-field theorem.  If `σ` is a
Frobenius lift in `G(\widetilde L | K)`, the subgroup `Γ` fixing the
field `Σ` is the closed subgroup topologically generated by `σ`.
-/

noncomputable section

universe NT0317univ27_u

variable {G : Type NT0317univ27_u} [Group G] [TopologicalSpace G]
/-- The quotient projection with its quotient topology, used locally below. -/
private def continuousQuotientMk
    {A : Type*} [Group A] [TopologicalSpace A]
    (N : Subgroup A) [N.Normal] : A →ₜ* A ⧸ N where
  toMonoidHom := QuotientGroup.mk' N
  continuous_toFun := continuous_quotient_mk'

/-- The continuous lift of a homomorphism through a quotient, used locally
below. -/
private def continuousQuotientLift
    {A : Type*} {B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) : A ⧸ N →ₜ* B := by
  let φ : A ⧸ N →* B := QuotientGroup.lift N f.toMonoidHom hN
  have hcomp : Continuous (fun x : A => φ (QuotientGroup.mk' N x)) := by
    simpa [φ, QuotientGroup.lift_mk'] using f.continuous_toFun
  exact
    { toMonoidHom := φ
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (G := A) (N := N)).continuous_iff.2 hcomp }

/-- Inclusion of a subgroup with its subtype topology, used locally below. -/
private def continuousSubgroupSubtype
    {A : Type*} [Group A] [TopologicalSpace A]
    (H : Subgroup A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val

/-- A bijective continuous homomorphism from a compact group to a Hausdorff
group is a continuous multiplicative equivalence. -/
private noncomputable def continuousMulEquivOfBijectiveCompactToT2
    {A : Type*} {B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [CompactSpace A] [T2Space B]
    (φ : A →* B) (hφcont : Continuous φ) (hφ : Function.Bijective φ) :
    A ≃ₜ* B := by
  let e : A ≃ B := Equiv.ofBijective φ hφ
  let eh : A ≃ₜ B :=
    e.toHomeomorphOfContinuousClosed hφcont (Continuous.isClosedMap hφcont)
  exact ContinuousMulEquiv.mk' eh φ.map_mul

/-- A nonidentity element of a profinite group is omitted by some open normal
subgroup. -/
private theorem exists_openNormalSubgroup_not_mem
    {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {x : A} (hx : x ≠ 1) :
    ∃ U : OpenNormalSubgroup A, x ∉ (U : Subgroup A) := by
  let W : Set A := ({x} : Set A)ᶜ
  have hWopen : IsOpen W := isClosed_singleton.isOpen_compl
  have hWone : (1 : A) ∈ W := by
    simpa [W] using hx.symm
  obtain ⟨U, hUW⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := A) hWopen hWone
  refine ⟨U, ?_⟩
  intro hxU
  have hxW : x ∈ W := hUW hxU
  change x ∉ ({x} : Set A) at hxW
  exact hxW (by simp)


/-- Multiplication by `n` on `ℤ̂`, in the multiplicative presentation. -/
def zHatPowNat (n : ℕ) : ZHatMul →ₜ* ZHatMul where
  toFun z := Multiplicative.ofAdd (zHatMulNat n z.toAdd)
  map_one' := by
    apply Multiplicative.ext
    simp [zHatMulNat]
  map_mul' x y := by
    apply Multiplicative.ext
    exact nsmul_add x.toAdd y.toAdd n
  continuous_toFun := map_continuous (zHatMulNat n)

/-- The additive coordinate of a natural profinite power is multiplication by that natural. -/
@[simp]
theorem zHatPowNat_apply_toAdd (n : ℕ) (z : ZHatMul) :
    (zHatPowNat n z).toAdd = n • z.toAdd :=
  rfl

/-- The natural profinite power map sends one to the multiplicative generator. -/
@[simp]
theorem zHatPowNat_one (n : ℕ) :
    zHatPowNat n
        (Multiplicative.ofAdd (1 : ZHat)) =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
  apply Multiplicative.ext
  rfl

/-- Reduction modulo `n`, in the multiplicative presentation. -/
def zHatReductionMul (n : ℕ) (hn : 0 < n) :
    ZHatMul →ₜ* Multiplicative (ZMod n) where
  toFun z := Multiplicative.ofAdd (zHatReduction n hn z.toAdd)
  map_one' := by
    apply Multiplicative.ext
    exact map_zero (zHatReduction n hn)
  map_mul' x y := by
    apply Multiplicative.ext
    exact map_add (zHatReduction n hn) x.toAdd y.toAdd
  continuous_toFun := map_continuous (zHatReduction n hn)

/-- Reduction followed by multiplication has the expected additive-coordinate formula. -/
@[simp]
theorem zHatReductionMul_apply_toAdd (n : ℕ) (hn : 0 < n)
    (z : ZHatMul) :
    (zHatReductionMul n hn z).toAdd = zHatReduction n hn z.toAdd :=
  rfl

/-- The cardinal comparison used in the classical proof of the Frobenius fixed-field theorem:
a continuous map from a profinite procyclic group to `ℤ̂` which sends a
topological generator to `1` is injective. -/
private theorem injective_of_topologicallyGenerates_zHat_one
    {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A]
    (f : A →ₜ* ZHatMul) (x : A)
    (hxgen : TopologicallyGenerates ({x} : Set A))
    (hfx : f x = Multiplicative.ofAdd (1 : ZHat)) :
    Function.Injective f := by
  intro a b hab
  suffices h : a⁻¹ * b = 1 by
    exact inv_mul_eq_one.mp h
  let y := a⁻¹ * b
  have hfy : f y = 1 := by
    dsimp [y]
    rw [map_mul, map_inv, hab, inv_mul_cancel]
  by_contra hy
  obtain ⟨U, hyU⟩ := exists_openNormalSubgroup_not_mem hy
  let : Finite (A ⧸ (U : Subgroup A)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup A)
      U.toOpenSubgroup.isOpen'
  let : DiscreteTopology (A ⧸ (U : Subgroup A)) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen'
  let m := Nat.card (A ⧸ (U : Subgroup A))
  have hm : 0 < m := by
    dsimp [m]
    exact Nat.card_pos
  let : NeZero m := ⟨hm.ne'⟩
  let q : A →ₜ* (A ⧸ (U : Subgroup A)) :=
    continuousQuotientMk (U : Subgroup A)
  have hqx :
      q x = QuotientGroup.mk' (U : Subgroup A) x := rfl
  have hqgen : TopologicallyGenerates ({q x} : Set
      (A ⧸ (U : Subgroup A))) := by
    have h := topologicallyGenerates_quotient_image (U : Subgroup A) hxgen
    simpa only [Set.image_singleton, hqx] using h
  have hqpow : (q x) ^ m = 1 := by
    exact pow_card_eq_one'
  let H : ClosedSubgroup A :=
    closedSubgroupGenerated ({x ^ m} : Set A)
  have hHU : H.toSubgroup ≤ (U : Subgroup A) := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      apply (QuotientGroup.eq_one_iff (x ^ m)).mp
      change q (x ^ m) = 1
      rw [map_pow]
      simpa only [hqx] using hqpow
    · exact Subgroup.isClosed_of_isOpen (U : Subgroup A) U.isOpen'
  let : IsClosed (H.toSubgroup : Set A) := H.isClosed'
  let B := A ⧸ H.toSubgroup
  let qH : A →ₜ* B := continuousQuotientMk H.toSubgroup
  have hqHx :
      qH x = QuotientGroup.mk' H.toSubgroup x := rfl
  have hqHgen : TopologicallyGenerates ({qH x} : Set B) := by
    have h := topologicallyGenerates_quotient_image H.toSubgroup hxgen
    simpa only [Set.image_singleton, hqHx] using h
  have hqHpow : (qH x) ^ m = 1 := by
    rw [← map_pow]
    change (QuotientGroup.mk' H.toSubgroup) (x ^ m) = 1
    apply (QuotientGroup.eq_one_iff (N := H.toSubgroup) (x ^ m)).2
    change x ^ m ∈
      (closedSubgroupGenerated ({x ^ m} : Set A) : Subgroup A)
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simp))
  have hqHfiniteOrder : IsOfFinOrder (qH x) := by
    rw [← orderOf_pos_iff]
    have hdvd : orderOf (qH x) ∣ m :=
      orderOf_dvd_of_pow_eq_one hqHpow
    exact Nat.pos_of_dvd_of_pos hdvd hm
  have hzpowersClosed :
      IsClosed ((Subgroup.zpowers (qH x) : Subgroup B) : Set B) :=
    (Set.finite_coe_iff.mp (finite_zpowers.mpr hqHfiniteOrder)).isClosed
  have hzpowersTopologicalClosure :
      (Subgroup.zpowers (qH x)).topologicalClosure =
        Subgroup.zpowers (qH x) := by
    apply SetLike.ext'
    rw [Subgroup.topologicalClosure_coe]
    rw [hzpowersClosed.closure_eq]
  have hzpowersTop : Subgroup.zpowers (qH x) = ⊤ := by
    rw [TopologicallyGenerates, ← Subgroup.zpowers_eq_closure,
      hzpowersTopologicalClosure] at hqHgen
    exact hqHgen
  let : Finite (Subgroup.zpowers (qH x)) :=
    finite_zpowers.mpr hqHfiniteOrder
  let : Finite B :=
    Finite.of_injective
      (fun b : B =>
        (⟨b, by rw [hzpowersTop]; trivial⟩ : Subgroup.zpowers (qH x)))
      (by
        intro a b hab
        exact congrArg Subtype.val hab)
  have hcardB : Nat.card B = orderOf (qH x) :=
    (orderOf_eq_card_of_zpowers_eq_top hzpowersTop).symm
  have hcardBle : Nat.card B ≤ m := by
    rw [hcardB]
    exact orderOf_le_of_pow_eq_one hm hqHpow
  let r : A →ₜ* Multiplicative (ZMod m) :=
    (zHatReductionMul m hm).comp f
  have hrx : r x = Multiplicative.ofAdd (1 : ZMod m) := by
    apply Multiplicative.ext
    change zHatReduction m hm (f x).toAdd = 1
    rw [hfx]
    simp
  have hHker : H.toSubgroup ≤ r.toMonoidHom.ker := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      change r (x ^ m) = 1
      rw [map_pow, hrx]
      apply Multiplicative.ext
      simp
    · change IsClosed {z : A | r z = 1}
      let : T2Space (Multiplicative (ZMod m)) := by
        change T2Space (ZMod m)
        infer_instance
      exact isClosed_eq r.continuous_toFun continuous_const
  let rbar : B →ₜ* Multiplicative (ZMod m) :=
    continuousQuotientLift H.toSubgroup r hHker
  have hrbarSurj : Function.Surjective rbar := by
    intro z
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨(qH x) ^ k, ?_⟩
    apply Multiplicative.ext
    rw [map_zpow]
    change ((r x) ^ k).toAdd = z.toAdd
    rw [hrx]
    simpa using hk
  have hcodCard : Nat.card (Multiplicative (ZMod m)) = m := by
    calc
      Nat.card (Multiplicative (ZMod m)) =
          Nat.card (ZMod m) :=
        Nat.card_congr Multiplicative.toAdd
      _ = m := Nat.card_zmod m
  have hcardLower : m ≤ Nat.card B := by
    rw [← hcodCard]
    exact Nat.card_le_card_of_surjective rbar hrbarSurj
  have hcardEq : Nat.card B =
      Nat.card (Multiplicative (ZMod m)) := by
    rw [hcodCard]
    exact le_antisymm hcardBle hcardLower
  have hrbarInj : Function.Injective rbar :=
    (Nat.bijective_iff_surjective_and_card rbar).mpr
      ⟨hrbarSurj, hcardEq⟩ |>.1
  have hry : r y = 1 := by
    change zHatReductionMul m hm (f y) = 1
    rw [hfy, map_one]
  have hqy : qH y = 1 := by
    apply hrbarInj
    change r y = r 1
    rw [hry, map_one]
  change (QuotientGroup.mk' H.toSubgroup) y = 1 at hqy
  have hyH : y ∈ H.toSubgroup :=
    (QuotientGroup.eq_one_iff (N := H.toSubgroup) y).mp hqy
  exact hyU (hHU hyH)

namespace DegreeData

/-- The positive integer `d_K(σ)` attached to a Frobenius lift. -/
def frobeniusExponent (D : DegreeData G) (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : ℕ :=
  Exists.choose σ.2

/-- The Frobenius exponent attached to a finite extension is strictly positive. -/
theorem frobeniusExponent_pos (D : DegreeData G) (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    0 < D.frobeniusExponent K L hLK σ :=
  (Exists.choose_spec σ.2).1

/-- The normalized degree of Frobenius is the corresponding natural profinite power. -/
theorem extensionNormalizedDegree_frobenius_eq_pow (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.extensionNormalizedDegree K L hLK σ.1 =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ :=
  (Exists.choose_spec σ.2).2

/-- The normalized-degree equation uniquely determines the natural Frobenius
exponent. -/
theorem frobeniusExponent_unique (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) (n : ℕ)
    (hn :
      D.extensionNormalizedDegree K L hLK σ.1 =
        (Multiplicative.ofAdd (1 : ZHat)) ^ n) :
    n = D.frobeniusExponent K L hLK σ := by
  apply proCIntegerOne_pow_nat_injective
  exact hn.symm.trans
    (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ)

/-- The factorized normalized degree as a continuous homomorphism. -/
def extensionNormalizedDegreeContinuous (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) →ₜ* ZHatMul :=
  { toMonoidHom := D.extensionNormalizedDegree K L hLK
    continuous_toFun :=
      (continuousQuotientLift (D.extensionInertiaWithin K.field L hLK)
        (D.normalizedDegree K)
        (by
          intro x hx
          rw [D.normalizedDegree_ker K]
          exact hx.2)).continuous_toFun }

/-- The continuous normalized-degree map evaluates as the algebraic normalized-degree map. -/
@[simp]
theorem extensionNormalizedDegreeContinuous_apply (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (x : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :
    D.extensionNormalizedDegreeContinuous K L hLK x =
      D.extensionNormalizedDegree K L hLK x :=
  rfl

/-- Forgetting continuity recovers the underlying normalized-degree monoid homomorphism. -/
@[simp]
theorem extensionNormalizedDegreeContinuous_toMonoidHom (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom =
      D.extensionNormalizedDegree K L hLK :=
  rfl

/-- The continuous normalized-degree map of the extension is surjective. -/
theorem extensionNormalizedDegreeContinuous_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    Function.Surjective
      (D.extensionNormalizedDegreeContinuous K L hLK) := by
  intro z
  obtain ⟨k, hk⟩ := D.normalizedDegree_surjective K z
  refine ⟨QuotientGroup.mk k, ?_⟩
  simpa using hk

/-- Restriction embeds the kernel of `d_K` on `G(\widetilde L|K)` into
the finite group `G(L|K)`. -/
def extensionDegreeKernelRestriction (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker →*
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
  (D.extensionRestriction K.field L hLK).comp
    (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker.subtype

/-- Restriction to the degree kernel is injective on the extension subgroup. -/
theorem extensionDegreeKernelRestriction_injective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    Function.Injective
      (D.extensionDegreeKernelRestriction K L hLK) := by
  intro a b hab
  let c := (a.1 : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)⁻¹ * b.1
  have hcRestriction : D.extensionRestriction K.field L hLK c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.extensionDegreeKernelRestriction K L hLK a)⁻¹ *
        D.extensionDegreeKernelRestriction K L hLK b = 1
    rw [hab, inv_mul_cancel]
  have hcDegree :
      D.extensionNormalizedDegreeContinuous K L hLK c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.extensionNormalizedDegreeContinuous K L hLK a.1)⁻¹ *
        D.extensionNormalizedDegreeContinuous K L hLK b.1 = 1
    have ha : D.extensionNormalizedDegreeContinuous K L hLK a.1 = 1 := a.2
    have hb : D.extensionNormalizedDegreeContinuous K L hLK b.1 = 1 := b.2
    rw [ha, hb, inv_one, one_mul]
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective
    (D.extensionInertiaWithin K.field L hLK) c
  have hkE : k ∈ extensionSubgroup K.field L hLK := by
    apply (QuotientGroup.eq_one_iff k).mp
    rw [← hk] at hcRestriction
    simpa using hcRestriction
  have hkI : k ∈ D.fieldInertiaWithin K.field := by
    rw [← D.normalizedDegree_ker K]
    change D.normalizedDegree K k = 1
    rw [← hk] at hcDegree
    simpa using hcDegree
  have hkc : k ∈ D.extensionInertiaWithin K.field L hLK :=
    ⟨hkE, hkI⟩
  have hcOne : c = 1 := by
    rw [← hk]
    exact (QuotientGroup.eq_one_iff k).mpr hkc
  apply Subtype.ext
  exact inv_mul_eq_one.mp hcOne

/-- The extension's inertia subgroup is closed inside its base subgroup. -/
theorem extensionInertiaWithin_isClosed (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) :
    IsClosed (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) := by
  have hE : IsClosed (extensionSubgroup K.field L hLK : Set K.field.toSubgroup) := by
    change IsClosed ((fun x : K.field.toSubgroup => (x : G)) ⁻¹' (L : Set G))
    exact L.isClosed'.preimage continuous_subtype_val
  have hI : IsClosed (D.fieldInertiaWithin K.field : Set K.field.toSubgroup) := by
    let : T2Space ZHatMul := by
      change T2Space ZHat
      infer_instance
    change IsClosed {x : K.field.toSubgroup | D.degree x.1 = 1}
    exact isClosed_eq
      (D.restrictedDegree K.field).continuous_toFun continuous_const
  change IsClosed
    ((extensionSubgroup K.field L hLK ⊓ D.fieldInertiaWithin K.field) : Set K.field.toSubgroup)
  exact hE.inter hI

/-- The closed cyclic subgroup `Γ = closure ⟨σ⟩` fixing the field `Σ`
of the Frobenius fixed-field theorem. -/
def frobeniusClosure (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    ClosedSubgroup
      (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :=
  closedSubgroupGenerated
    (Set.range (fun _ : Unit => σ.1))

/-- The chosen Frobenius lift, regarded as an element of `Γ`. -/
def frobeniusInClosure (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ :=
  closedSubgroupGeneratedMap (fun _ : Unit => σ.1) ()

/-- The closure of the Frobenius-generated subgroup inherits a topological group structure. -/
instance frobeniusClosure_isTopologicalGroup
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    IsTopologicalGroup (D.frobeniusClosure K L hLK σ) := by
  change IsTopologicalGroup
    ↑((D.frobeniusClosure K L hLK σ).toSubgroup)
  infer_instance

/-- Defines `frobeniusClosureCommGroup`. -/
@[reducible] def frobeniusClosureCommGroup
    (D : DegreeData G) [IsTopologicalGroup G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    CommGroup (D.frobeniusClosure K L hLK σ) := by
  letI : IsClosed
      (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed K L hLK
  let Q := K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK
  let s : Subgroup Q :=
    Subgroup.closure (Set.range (fun _ : Unit => σ.1))
  letI : IsMulCommutative ↑s :=
    ⟨⟨by
      intro a b
      have hrange : Set.range (fun _ : Unit => σ.1) = ({σ.1} : Set Q) := by
        ext y
        simp
      have ha : (a : Q) ∈ Subgroup.zpowers σ.1 := by
        simpa [s, hrange, Subgroup.zpowers_eq_closure] using a.2
      have hb : (b : Q) ∈ Subgroup.zpowers σ.1 := by
        simpa [s, hrange, Subgroup.zpowers_eq_closure] using b.2
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hb
      apply Subtype.ext
      change (a : Q) * (b : Q) = (b : Q) * (a : Q)
      rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]⟩⟩
  let c : CommGroup ↑s.topologicalClosure :=
    s.commGroupTopologicalClosure
      (fun a b => IsMulCommutative.is_comm.comm a b)
  letI : IsMulCommutative (D.frobeniusClosure K L hLK σ) := by
    change IsMulCommutative ↑s.topologicalClosure
    exact ⟨⟨c.mul_comm⟩⟩
  exact open scoped IsMulCommutative in inferInstance

/-- By construction, `σ` topologically generates `Γ`. -/
theorem frobeniusInClosure_topologicallyGenerates
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    TopologicallyGenerates
      ({D.frobeniusInClosure K L hLK σ} : Set
        (D.frobeniusClosure K L hLK σ)) := by
  let φ : Unit →
      (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :=
    fun _ => σ.1
  have hgen := closedSubgroupGeneratedMap_topologicallyGenerates φ
  have hrange : Set.range (closedSubgroupGeneratedMap φ) =
      ({closedSubgroupGeneratedMap φ ()} : Set
        (closedSubgroupGenerated (Set.range φ))) := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨NT0317univ27_u, rfl⟩
      cases NT0317univ27_u
      rfl
    · intro hx
      exact ⟨(), hx.symm⟩
  rw [hrange] at hgen
  change TopologicallyGenerates
    ({closedSubgroupGeneratedMap φ ()} : Set
      (closedSubgroupGenerated (Set.range φ) : Subgroup _))
  exact hgen

/-- The normalized degree restricted to `Γ`. -/
def frobeniusClosureDegree (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ →ₜ* ZHatMul :=
  (D.extensionNormalizedDegreeContinuous K L hLK).comp
    (continuousSubgroupSubtype
      (D.frobeniusClosure K L hLK σ).toSubgroup)

/-- The degree map sends the canonical Frobenius-closure generator to its expected value. -/
@[simp]
theorem frobeniusClosureDegree_generator (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosureDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ) =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ := by
  change D.extensionNormalizedDegree K L hLK
      (D.frobeniusInClosure K L hLK σ).1 =
    (Multiplicative.ofAdd (1 : ZHat)) ^
      D.frobeniusExponent K L hLK σ
  have hval :
      (D.frobeniusInClosure K L hLK σ).1 = σ.1 := rfl
  rw [hval]
  exact D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ

/-- The image of `d_K` on `Γ` is precisely `n ℤ̂`, where
`n = d_K(σ)`.  This is the group-dual residue-degree calculation in
the Frobenius fixed-field residue-degree formula. -/
theorem frobeniusClosureDegree_range (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range =
      AddSubgroup.toSubgroup
        ((zHatMulNat (D.frobeniusExponent K L hLK σ)).toAddMonoidHom.range) := by
  let : CompactSpace K.field.toSubgroup := by
    change CompactSpace K.field
    infer_instance
  let Γ := D.frobeniusClosure K L hLK σ
  let x : Γ := D.frobeniusInClosure K L hLK σ
  let f : Γ →ₜ* ZHatMul :=
    D.frobeniusClosureDegree K L hLK σ
  let n := D.frobeniusExponent K L hLK σ
  let R : Subgroup ZHatMul :=
    AddSubgroup.toSubgroup ((zHatMulNat n).toAddMonoidHom.range)
  have hn : 0 < n := D.frobeniusExponent_pos K L hLK σ
  have hxgen : TopologicallyGenerates ({x} : Set Γ) := by
    simpa [Γ, x] using
      D.frobeniusInClosure_topologicallyGenerates K L hLK σ
  have hfx : f x =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
    change D.frobeniusClosureDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ) =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ
    exact D.frobeniusClosureDegree_generator K L hLK σ
  have hRclosed : IsClosed (R : Set ZHatMul) := by
    exact isClosed_zHatMulNat_range n
  have hclosed_le_R :
      (closedSubgroupGenerated ({f x} : Set ZHatMul) : Subgroup ZHatMul) ≤ R := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      rw [hfx]
      change n • (1 : ZHat) ∈
        (zHatMulNat n).toAddMonoidHom.range
      exact ⟨(1 : ZHat), rfl⟩
    · exact hRclosed
  apply le_antisymm
  · rintro y ⟨a, rfl⟩
    have ha : a ∈
        (closedSubgroupGenerated ({x} : Set Γ) : Subgroup Γ) := by
      rw [show (closedSubgroupGenerated ({x} : Set Γ) : Subgroup Γ) = ⊤ by
        simpa [TopologicallyGenerates, closedSubgroupGenerated] using hxgen]
      trivial
    exact hclosed_le_R
      (map_mem_closedSubgroupGenerated_singleton f x ha)
  · intro y hy
    change y.toAdd ∈ (zHatMulNat n).toAddMonoidHom.range at hy
    obtain ⟨z, hz⟩ := hy
    have hzgen : z ∈
        (closedSubgroupGenerated
          ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) := by
      rw [show (closedSubgroupGenerated
          ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) = ⊤ by
        simpa [TopologicallyGenerates, closedSubgroupGenerated] using
          zHatOne_topologicallyGenerates]
      trivial
    have hmap := map_mem_closedSubgroupGenerated_singleton
      (zHatPowNat n)
      (Multiplicative.ofAdd (1 : ZHat)) hzgen
    have hclosed_le_range :
        (closedSubgroupGenerated
          ({(Multiplicative.ofAdd (1 : ZHat)) ^ n} : Set ZHatMul) :
          Subgroup ZHatMul) ≤ f.toMonoidHom.range := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.closure_le]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst w
        exact ⟨x, hfx⟩
      · have hcompact : IsCompact (Set.range f) :=
          isCompact_range f.continuous_toFun
        have hrange : Set.range f = (f.toMonoidHom.range : Set ZHatMul) := by
          ext w
          constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, rfl⟩
        let : T2Space ZHatMul := by
          change T2Space ZHat
          infer_instance
        exact (hrange ▸ hcompact).isClosed
    have hzmap : zHatPowNat n z ∈ f.toMonoidHom.range := by
      apply hclosed_le_range
      simpa using hmap
    have hzy : zHatPowNat n z = y := by
      apply Multiplicative.ext
      exact hz
    exact hzy ▸ hzmap

/-- The Frobenius fixed-field residue-degree formula, stated as the index of the normalized degree image:
the relative residue degree of the fixed field `Σ` over `K` is `d_K(σ)`. -/
theorem frobeniusClosureDegree_range_index (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (Subgroup.toAddSubgroup'
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range).index =
      D.frobeniusExponent K L hLK σ := by
  rw [D.frobeniusClosureDegree_range K L hLK σ]
  exact zHatMulNat_range_index _
    (D.frobeniusExponent_pos K L hLK σ)

/-- The value of `d_K` on `Γ`, regarded in the subgroup `n ℤ̂`. -/
def frobeniusClosureDegreeInMulNatRange (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : D.frobeniusClosure K L hLK σ) :
    (zHatMulNat (D.frobeniusExponent K L hLK σ)).toAddMonoidHom.range := by
  refine ⟨(D.frobeniusClosureDegree K L hLK σ a).toAdd, ?_⟩
  have ha : D.frobeniusClosureDegree K L hLK σ a ∈
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range :=
    ⟨a, rfl⟩
  rw [D.frobeniusClosureDegree_range K L hLK σ] at ha
  exact ha

/-- The restricted Frobenius-closure degree has the stated underlying profinite value. -/
@[simp]
theorem frobeniusClosureDegreeInMulNatRange_coe (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : D.frobeniusClosure K L hLK σ) :
    (D.frobeniusClosureDegreeInMulNatRange K L hLK σ a).1 =
      (D.frobeniusClosureDegree K L hLK σ a).toAdd :=
  rfl

/-- The normalized degree `d_Σ = (1/n)d_K` on `Γ`. -/
def fixedFieldNormalizedDegree (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ →ₜ* ZHatMul where
  toFun a := Multiplicative.ofAdd
    (zHatDivide (D.frobeniusExponent K L hLK σ)
      (D.frobeniusExponent_pos K L hLK σ)
      (D.frobeniusClosureDegreeInMulNatRange K L hLK σ a))
  map_one' := by
    apply Multiplicative.ext
    rw [show D.frobeniusClosureDegreeInMulNatRange K L hLK σ 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_one (D.frobeniusClosureDegree K L hLK σ))]
    exact map_zero (zHatDivide
      (D.frobeniusExponent K L hLK σ)
      (D.frobeniusExponent_pos K L hLK σ))
  map_mul' a b := by
    apply Multiplicative.ext
    rw [show D.frobeniusClosureDegreeInMulNatRange K L hLK σ (a * b) =
        D.frobeniusClosureDegreeInMulNatRange K L hLK σ a +
          D.frobeniusClosureDegreeInMulNatRange K L hLK σ b by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul (D.frobeniusClosureDegree K L hLK σ) a b)]
    exact map_add (zHatDivide
      (D.frobeniusExponent K L hLK σ)
      (D.frobeniusExponent_pos K L hLK σ)) _ _
  continuous_toFun := by
    apply (map_continuous (zHatDivide
      (D.frobeniusExponent K L hLK σ)
      (D.frobeniusExponent_pos K L hLK σ))).comp
    exact Continuous.subtype_mk
      (D.frobeniusClosureDegree K L hLK σ).continuous_toFun
      (fun a =>
        (D.frobeniusClosureDegreeInMulNatRange K L hLK σ a).2)

/-- The defining identity `n d_Σ = d_K` on `Γ`. -/
theorem frobeniusExponent_nsmul_fixedFieldNormalizedDegree
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : D.frobeniusClosure K L hLK σ) :
    D.frobeniusExponent K L hLK σ •
        (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd =
      (D.frobeniusClosureDegree K L hLK σ a).toAdd := by
  exact zHatMulNat_zHatDivide
    (D.frobeniusExponent K L hLK σ)
    (D.frobeniusExponent_pos K L hLK σ)
    (D.frobeniusClosureDegreeInMulNatRange K L hLK σ a)

/-- The chosen lift has normalized degree `1` over its fixed field. -/
@[simp]
theorem fixedFieldNormalizedDegree_generator (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.fixedFieldNormalizedDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ) =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply Multiplicative.ext
  apply zHatMulNat_injective
    (D.frobeniusExponent_pos K L hLK σ)
  change D.frobeniusExponent K L hLK σ •
      (D.fixedFieldNormalizedDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ)).toAdd =
    D.frobeniusExponent K L hLK σ •
      (Multiplicative.ofAdd (1 : ZHat)).toAdd
  rw [D.frobeniusExponent_nsmul_fixedFieldNormalizedDegree]
  change (D.frobeniusClosureDegree K L hLK σ
      (D.frobeniusInClosure K L hLK σ)).toAdd =
    D.frobeniusExponent K L hLK σ • (1 : ZHat)
  rw [D.frobeniusClosureDegree_generator]
  rfl

/-- The normalized degree on `Γ` is onto. -/
theorem fixedFieldNormalizedDegree_surjective (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    Function.Surjective
      (D.fixedFieldNormalizedDegree K L hLK σ) := by
  intro z
  have hz : Multiplicative.ofAdd
      (D.frobeniusExponent K L hLK σ • z.toAdd) ∈
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range := by
    rw [D.frobeniusClosureDegree_range K L hLK σ]
    exact ⟨z.toAdd, rfl⟩
  obtain ⟨a, ha⟩ := hz
  refine ⟨a, ?_⟩
  apply Multiplicative.ext
  apply zHatMulNat_injective
    (D.frobeniusExponent_pos K L hLK σ)
  change D.frobeniusExponent K L hLK σ •
      (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd =
    D.frobeniusExponent K L hLK σ • z.toAdd
  rw [D.frobeniusExponent_nsmul_fixedFieldNormalizedDegree]
  exact congrArg Multiplicative.toAdd ha

/-- The closed cyclic group `Γ` is totally disconnected. -/
theorem frobeniusClosure_totallyDisconnectedSpace (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    TotallyDisconnectedSpace (D.frobeniusClosure K L hLK σ) := by
  let : CompactSpace K.field.toSubgroup := by
    change CompactSpace K.field
    infer_instance
  let Q := K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK
  let : TotallyDisconnectedSpace Q :=
    QuotientGroup.totallyDisconnectedSpace_of_isClosed
      (D.extensionInertiaWithin K.field L hLK)
      (D.extensionInertiaWithin_isClosed K L hLK)
  infer_instance

/-- finiteness of the Frobenius fixed field, in the Galois-dual form: the closed subgroup
`Γ = closure ⟨σ⟩` has finite index in `G(\widetilde L|K)`, hence its
fixed field `Σ` is finite over `K`. -/
theorem frobeniusFixedField_finiteIndex (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    Finite
      ((K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) ⧸
        (D.frobeniusClosure K L hLK σ).toSubgroup) := by
  let Q := K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let dQ : Q →ₜ* ZHatMul :=
    D.extensionNormalizedDegreeContinuous K L hLK
  have hΓmap : Γ.map dQ.toMonoidHom =
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have htopmap : (Subgroup.map dQ.toMonoidHom (⊤ : Subgroup Q)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, rfl⟩ :=
      D.extensionNormalizedDegreeContinuous_surjective K L hLK z
    exact ⟨q, trivial, rfl⟩
  have himage : (Γ.map dQ.toMonoidHom).relIndex
      ((⊤ : Subgroup Q).map dQ.toMonoidHom) ≠ 0 := by
    rw [hΓmap, htopmap, Subgroup.relIndex_top_right,
      D.frobeniusClosureDegree_range K L hLK σ,
      AddSubgroup.index_toSubgroup,
      zHatMulNat_range_index _
        (D.frobeniusExponent_pos K L hLK σ)]
    exact (D.frobeniusExponent_pos K L hLK σ).ne'
  let j := D.extensionDegreeKernelRestriction K L hLK
  let : Finite dQ.toMonoidHom.ker :=
    Finite.of_injective j
      (D.extensionDegreeKernelRestriction_injective K L hLK)
  let T : Subgroup Q := (⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker
  let toKer : T → dQ.toMonoidHom.ker :=
    fun t => ⟨t.1, t.2.2⟩
  let : Finite T := Finite.of_injective toKer (by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : dQ.toMonoidHom.ker => x.1) hab)
  have hkernel : (Γ ⊓ dQ.toMonoidHom.ker).relIndex
      ((⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    change ((Γ ⊓ dQ.toMonoidHom.ker).subgroupOf T).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hrel : Γ.relIndex (⊤ : Subgroup Q) ≠ 0 := by
    rw [relIndex_eq_map_relIndex_mul_inf_ker_relIndex
      dQ.toMonoidHom le_top]
    exact Nat.mul_ne_zero himage hkernel
  apply (Subgroup.index_ne_zero_iff_finite).mp
  simpa [Γ, Q, Subgroup.relIndex_top_right] using hrel

/-- The procyclic degree isomorphism, kernel form: `d_Σ` has trivial kernel.  The
proof is the comparison of the finite quotients `Γ/Γ^m` with
`ℤ̂/mℤ̂`. -/
theorem frobeniusFixedField_normalizedDegree_injective (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    Function.Injective
      (D.fixedFieldNormalizedDegree K L hLK σ) := by
  let Γ := D.frobeniusClosure K L hLK σ
  let : CompactSpace K.field.toSubgroup := by
    change CompactSpace K.field
    infer_instance
  let : IsClosed
      (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed K L hLK
  let : TotallyDisconnectedSpace Γ :=
    D.frobeniusClosure_totallyDisconnectedSpace K L hLK σ
  let : CommGroup Γ :=
    D.frobeniusClosureCommGroup K L hLK σ
  apply injective_of_topologicallyGenerates_zHat_one
    (D.fixedFieldNormalizedDegree K L hLK σ)
    (D.frobeniusInClosure K L hLK σ)
  · exact D.frobeniusInClosure_topologicallyGenerates K L hLK σ
  · exact D.fixedFieldNormalizedDegree_generator K L hLK σ

/-- The index estimate in the proof of finiteness of the Frobenius fixed field.  When the chosen
Frobenius lift has degree one, the degree of its fixed field is at most the
degree of the finite Galois extension from which the lift was chosen. -/
theorem frobeniusClosure_index_le_extensionIndex_of_exponent_eq_one
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK)
    (hσ : D.frobeniusExponent K L hLK σ = 1) :
    (D.frobeniusClosure K L hLK σ).toSubgroup.index ≤
      (extensionSubgroup K.field L hLK).index := by
  let Q := K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK
  let dQ : Q →ₜ* ZHatMul :=
    D.extensionNormalizedDegreeContinuous K L hLK
  let H : Subgroup Q := dQ.toMonoidHom.ker
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let j := D.extensionDegreeKernelRestriction K L hLK
  let : Finite H :=
    Finite.of_injective j
      (D.extensionDegreeKernelRestriction_injective K L hLK)
  have hΓmap : Γ.map dQ.toMonoidHom =
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have htopmap : (⊤ : Subgroup Q).map dQ.toMonoidHom = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, hq⟩ :=
      D.extensionNormalizedDegreeContinuous_surjective K L hLK z
    exact ⟨q, trivial, hq⟩
  have himage : (Γ.map dQ.toMonoidHom).relIndex
      ((⊤ : Subgroup Q).map dQ.toMonoidHom) = 1 := by
    rw [hΓmap, htopmap, Subgroup.relIndex_top_right,
      D.frobeniusClosureDegree_range K L hLK σ,
      AddSubgroup.index_toSubgroup,
      zHatMulNat_range_index _
        (D.frobeniusExponent_pos K L hLK σ), hσ]
  have hΓker : Γ ⊓ dQ.toMonoidHom.ker = ⊥ := by
    apply le_antisymm
    · intro q hq
      let γ : D.frobeniusClosure K L hLK σ := ⟨q, hq.1⟩
      have hγDegreeOne :
          D.frobeniusClosureDegree K L hLK σ γ = 1 := by
        change dQ q = 1
        exact hq.2
      have hγNormalizedOne :
          D.fixedFieldNormalizedDegree K L hLK σ γ = 1 := by
        apply Multiplicative.ext
        have hrel :=
          D.frobeniusExponent_nsmul_fixedFieldNormalizedDegree
            K L hLK σ γ
        rw [hσ, one_nsmul, hγDegreeOne] at hrel
        simpa using hrel
      have hγone : γ = 1 :=
        D.frobeniusFixedField_normalizedDegree_injective K L hLK σ (by
          rw [map_one]
          exact hγNormalizedOne)
      change q = 1
      exact congrArg Subtype.val hγone
    · exact bot_le
  have hkernel : (Γ ⊓ dQ.toMonoidHom.ker).relIndex
      ((⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker) =
      Nat.card H := by
    rw [hΓker]
    have htopker : (⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker =
        dQ.toMonoidHom.ker := inf_eq_right.mpr le_top
    rw [htopker]
    change (⊥ : Subgroup Q).relIndex H = Nat.card H
    rw [Subgroup.relIndex_bot_left]
  have hindex : Γ.index = Nat.card H := by
    rw [← Subgroup.relIndex_top_right]
    rw [relIndex_eq_map_relIndex_mul_inf_ker_relIndex dQ.toMonoidHom le_top,
      himage, hkernel, one_mul]
  have hcard_le : Nat.card H ≤
      Nat.card
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
    Nat.card_le_card_of_injective j
      (D.extensionDegreeKernelRestriction_injective K L hLK)
  calc
    (D.frobeniusClosure K L hLK σ).toSubgroup.index =
        Nat.card H := hindex
    _ ≤ Nat.card
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) := hcard_le
    _ = (extensionSubgroup K.field L hLK).index :=
      (Subgroup.index_eq_card (extensionSubgroup K.field L hLK)).symm

/-- The procyclic degree isomorphism: `d_Σ` identifies `Γ` continuously with `ℤ̂`.
On the field side its trivial kernel says exactly
`\widetilde Σ = \widetilde L`. -/
def frobeniusFixedField_normalizedDegreeEquiv (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ ≃ₜ* ZHatMul := by
  letI : CompactSpace K.field.toSubgroup := by
    change CompactSpace K.field
    infer_instance
  letI : IsClosed
      (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed K L hLK
  letI : T2Space ZHatMul := by
    change T2Space ZHat
    infer_instance
  exact continuousMulEquivOfBijectiveCompactToT2
    (D.fixedFieldNormalizedDegree K L hLK σ).toMonoidHom
    (D.fixedFieldNormalizedDegree K L hLK σ).continuous_toFun
    ⟨D.frobeniusFixedField_normalizedDegree_injective K L hLK σ,
      D.fixedFieldNormalizedDegree_surjective K L hLK σ⟩

/-- The normalized-degree equivalence on the Frobenius fixed field evaluates by restriction. -/
@[simp]
theorem frobeniusFixedField_normalizedDegreeEquiv_apply (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : D.frobeniusClosure K L hLK σ) :
    D.frobeniusFixedField_normalizedDegreeEquiv K L hLK σ a =
      D.fixedFieldNormalizedDegree K L hLK σ a :=
  rfl

/-- The explicit kernel-triviality form of the procyclic degree isomorphism. -/
theorem frobeniusFixedField_kernel (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.fixedFieldNormalizedDegree K L hLK σ).toMonoidHom.ker = ⊥ := by
  exact (D.fixedFieldNormalizedDegree K L hLK σ).toMonoidHom.ker_eq_bot_iff.mpr
    (D.frobeniusFixedField_normalizedDegree_injective K L hLK σ)

/-- The Frobenius over the fixed field `Σ`, defined by `d_Σ(φ_Σ)=1`. -/
def fixedFieldFrobenius (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ :=
  (D.frobeniusFixedField_normalizedDegreeEquiv K L hLK σ).symm
    (Multiplicative.ofAdd (1 : ZHat))

/-- The Frobenius characterization of the chosen lift: the original lift `σ` is the Frobenius of its
fixed field `Σ`. -/
theorem frobeniusFixedField_frobenius (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusInClosure K L hLK σ =
      D.fixedFieldFrobenius K L hLK σ := by
  apply (D.frobeniusFixedField_normalizedDegreeEquiv K L hLK σ).injective
  rw [D.frobeniusFixedField_normalizedDegreeEquiv_apply]
  rw [D.fixedFieldNormalizedDegree_generator]
  exact
    ((D.frobeniusFixedField_normalizedDegreeEquiv K L hLK σ).apply_symm_apply _).symm

end DegreeData

end
end ClassFormation


end NT0317Module27

/- Inlined from Common/LocalClassField/AbstractReciprocityFrobeniusField.lean (Common.LocalClassField.AbstractReciprocityFrobeniusField). -/
section NT0317Module28
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

open CyclicCohomology

/-!
# The abstract reciprocity construction: the field fixed by a Frobenius lift

This file passes from the group-dual `Γ` of the Frobenius fixed-field theorem to the actual
abstract field `Σ`.  Thus `G_Σ` is the inverse image of `Γ` under
`G_K → G_K / I_L`, embedded back into the ambient profinite group.
-/

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The subgroup `G_Σ ≤ G_K`: the inverse image of
`Γ = closure ⟨σ⟩` under `G_K → G_K / I_L`. -/
def frobeniusFixedSubgroupWithin (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : Subgroup K.field.toSubgroup :=
  (D.frobeniusClosure K L hLK σ).toSubgroup.comap
    (QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK))

/-- Membership in the internal Frobenius-fixed subgroup is characterized by
fixedness under Frobenius. -/
@[simp]
theorem mem_frobeniusFixedSubgroupWithin_iff (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) (k : K.field.toSubgroup) :
    k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ ↔
      QuotientGroup.mk k ∈
        (D.frobeniusClosure K L hLK σ).toSubgroup :=
  Iff.rfl

/-- The Frobenius-fixed subgroup inside the extension subgroup is closed. -/
theorem frobeniusFixedSubgroupWithin_isClosed (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    IsClosed
      (D.frobeniusFixedSubgroupWithin K L hLK σ : Set K.field.toSubgroup) := by
  change IsClosed
    ((QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) ⁻¹'
      ((D.frobeniusClosure K L hLK σ).toSubgroup : Set
        (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)))
  exact (D.frobeniusClosure K L hLK σ).isClosed'.preimage
    continuous_quotient_mk'

/-- The actual abstract field `Σ` fixed by the chosen Frobenius lift.
Its absolute Galois subgroup is the inverse image of `Γ`, now regarded as
a closed subgroup of the ambient group `G`. -/
def frobeniusFixedField (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : ClosedSubgroup G where
  toSubgroup :=
    (D.frobeniusFixedSubgroupWithin K L hLK σ).map
      K.field.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      (Subtype.val ''
        (D.frobeniusFixedSubgroupWithin K L hLK σ : Set K.field.toSubgroup))
    exact K.field.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (D.frobeniusFixedSubgroupWithin_isClosed K L hLK σ)

/-- An element lies in the Frobenius fixed field exactly when Frobenius fixes its restriction. -/
@[simp]
theorem mem_frobeniusFixedField_iff (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) (g : G) :
    g ∈ D.frobeniusFixedField K L hLK σ ↔
      ∃ k : K.field.toSubgroup,
        k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ ∧ k.1 = g := by
  rfl

/-- The field `Σ` extends `K`, i.e. `G_Σ ≤ G_K`. -/
theorem frobeniusFixedField_le (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusFixedField K L hLK σ).toSubgroup ≤ K.field.toSubgroup := by
  rintro g ⟨k, _, rfl⟩
  exact k.2

/-- Inside `G_K`, the subgroup attached to the actual field `Σ` is
literally the quotient-projection inverse image used in its definition. -/
theorem extensionSubgroup_frobeniusFixedField (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField_le K L hLK σ) =
      D.frobeniusFixedSubgroupWithin K L hLK σ := by
  ext k
  change
    (k.1 ∈ D.frobeniusFixedField K L hLK σ) ↔
      k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ
  rw [D.mem_frobeniusFixedField_iff K L hLK σ]
  constructor
  · rintro ⟨t, ht, htk⟩
    have : t = k := by
      apply Subtype.ext
      exact htk
    simpa [this] using ht
  · intro hk
    exact ⟨k, hk, rfl⟩

/-- The subgroup `I_L = G_{\widetilde L}` lies in `G_Σ`. -/
theorem extensionInertiaWithin_le_frobeniusFixedSubgroupWithin
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.extensionInertiaWithin K.field L hLK ≤
      D.frobeniusFixedSubgroupWithin K L hLK σ := by
  intro k hk
  change QuotientGroup.mk k ∈
    (D.frobeniusClosure K L hLK σ).toSubgroup
  rw [(QuotientGroup.eq_one_iff k).2 hk]
  exact Subgroup.one_mem _

/-- Ambient form of `I_L ≤ G_Σ`. -/
theorem fieldInertia_le_frobeniusFixedField (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.fieldInertia L).toSubgroup ≤
      (D.frobeniusFixedField K L hLK σ).toSubgroup := by
  intro g hg
  let k : K.field.toSubgroup := ⟨g, hLK hg.1⟩
  have hkE : k ∈ extensionSubgroup K.field L hLK := hg.1
  have hkI : k ∈ D.fieldInertiaWithin K.field := hg.2
  exact ⟨k,
    D.extensionInertiaWithin_le_frobeniusFixedSubgroupWithin
      K L hLK σ ⟨hkE, hkI⟩,
    rfl⟩

/-- finiteness of the Frobenius fixed field on the actual field side: `Σ | K` is finite. -/
theorem frobeniusFixedField_finite (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField_le K L hLK σ)) := by
  let N := D.extensionInertiaWithin K.field L hLK
  let Q := K.field.toSubgroup ⧸ N
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let S : Subgroup K.field.toSubgroup :=
    D.frobeniusFixedSubgroupWithin K L hLK σ
  let : Finite (Q ⧸ Γ) := by
    simpa [Q, Γ, N] using
      D.frobeniusFixedField_finiteIndex K L hLK σ
  have hΓ : Γ.index ≠ 0 := Γ.index_ne_zero_of_finite
  have hS : S.index ≠ 0 := by
    rw [show S = Γ.comap (QuotientGroup.mk' N) by rfl]
    rw [Subgroup.index_comap_of_surjective Γ
      (QuotientGroup.mk'_surjective N)]
    exact hΓ
  apply Nat.finite_of_card_ne_zero
  change
    (extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
      (D.frobeniusFixedField_le K L hLK σ)).index ≠ 0
  rw [D.extensionSubgroup_frobeniusFixedField K L hLK σ]
  exact hS

/-- The Frobenius fixed field bundled with its finite extension data. -/
def frobeniusFixedFiniteExtension (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    FiniteAbstractExtension G where
  field := D.frobeniusFixedField K L hLK σ
  base := K.field
  below := D.frobeniusFixedField_le K L hLK σ
  finiteQuotient := D.frobeniusFixedField_finite K L hLK σ

/-- finiteness of the Frobenius fixed field, with the index estimate from the proof exposed on
the actual-field side.  For a degree-one lift, `[Σ : K] ≤ [L : K]`. -/
theorem frobeniusFixedField_index_le_extensionIndex_of_exponent_eq_one
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK)
    (hσ : D.frobeniusExponent K L hLK σ = 1) :
    (extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField_le K L hLK σ)).index ≤
      (extensionSubgroup K.field L hLK).index := by
  let N := D.extensionInertiaWithin K.field L hLK
  let Q := K.field.toSubgroup ⧸ N
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let S : Subgroup K.field.toSubgroup :=
    D.frobeniusFixedSubgroupWithin K L hLK σ
  rw [D.extensionSubgroup_frobeniusFixedField K L hLK σ]
  change S.index ≤ (extensionSubgroup K.field L hLK).index
  rw [show S = Γ.comap (QuotientGroup.mk' N) by rfl]
  rw [Subgroup.index_comap_of_surjective Γ
    (QuotientGroup.mk'_surjective N)]
  exact D.frobeniusClosure_index_le_extensionIndex_of_exponent_eq_one
    K L hLK σ hσ

/-- The procyclic degree isomorphism, faithfully pulled back along
`G_K → G_K / I_L`: `G_Σ ∩ I_K = I_L`.  This is the subgroup form of
the equality `\widetilde Σ = \widetilde L`. -/
theorem frobeniusFixedSubgroupWithin_inf_fieldInertiaWithin
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusFixedSubgroupWithin K L hLK σ ⊓
        D.fieldInertiaWithin K.field =
      D.extensionInertiaWithin K.field L hLK := by
  apply le_antisymm
  · intro k hk
    let a : D.frobeniusClosure K L hLK σ :=
      ⟨QuotientGroup.mk k, hk.1⟩
    have hda : D.fixedFieldNormalizedDegree K L hLK σ a = 1 := by
      apply Multiplicative.ext
      apply zHatMulNat_injective
        (D.frobeniusExponent_pos K L hLK σ)
      change D.frobeniusExponent K L hLK σ •
          (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd =
        D.frobeniusExponent K L hLK σ • (1 : ZHatMul).toAdd
      rw [D.frobeniusExponent_nsmul_fixedFieldNormalizedDegree]
      change (D.normalizedDegree K k).toAdd =
        D.frobeniusExponent K L hLK σ • (1 : ZHatMul).toAdd
      have hdk : D.normalizedDegree K k = 1 := by
        change k ∈ (D.normalizedDegree K).toMonoidHom.ker
        rw [D.normalizedDegree_ker K]
        exact hk.2
      rw [hdk]
      simp
    have ha : a = 1 := by
      apply D.frobeniusFixedField_normalizedDegree_injective K L hLK σ
      simpa using hda
    apply (QuotientGroup.eq_one_iff k).mp
    exact congrArg Subtype.val ha
  · intro k hk
    exact
      ⟨D.extensionInertiaWithin_le_frobeniusFixedSubgroupWithin
          K L hLK σ hk,
        hk.2⟩

/-- Ambient version of the procyclic degree isomorphism: the maximal unramified
extensions of `Σ` and `L` have the same absolute Galois subgroup. -/
theorem frobeniusFixedField_fieldInertia (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.fieldInertia (D.frobeniusFixedField K L hLK σ) =
      D.fieldInertia L := by
  ext g
  constructor
  · intro hg
    obtain ⟨k, hkS, hkg⟩ := hg.1
    have hgdeg : D.degree g = 1 := hg.2
    have hkI : k ∈ D.fieldInertiaWithin K.field := by
      change D.degree k.1 = 1
      exact (congrArg D.degree hkg).trans hgdeg
    have hkN : k ∈ D.extensionInertiaWithin K.field L hLK := by
      rw [← D.frobeniusFixedSubgroupWithin_inf_fieldInertiaWithin
        K L hLK σ]
      exact ⟨hkS, hkI⟩
    exact ⟨hkg ▸ hkN.1, hg.2⟩
  · intro hg
    let k : K.field.toSubgroup := ⟨g, hLK hg.1⟩
    have hgdeg : D.degree g = 1 := hg.2
    have hkE : k ∈ extensionSubgroup K.field L hLK := hg.1
    have hkI : k ∈ D.fieldInertiaWithin K.field := hgdeg
    have hkS : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ :=
      D.extensionInertiaWithin_le_frobeniusFixedSubgroupWithin
        K L hLK σ ⟨hkE, hkI⟩
    exact ⟨⟨k, hkS, rfl⟩, hg.2⟩

/-- The normalized-degree image of the actual subgroup `G_Σ ≤ G_K` is
the image already computed on the group-dual `Γ`. -/
theorem frobeniusFixedSubgroupWithin_normalizedDegree_image
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusFixedSubgroupWithin K L hLK σ).map
        (D.normalizedDegree K).toMonoidHom =
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range := by
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨QuotientGroup.mk k, hk⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective
      (D.extensionInertiaWithin K.field L hLK) a.1
    have hkS : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ := by
      change (QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) k ∈
        (D.frobeniusClosure K L hLK σ).toSubgroup
      exact hk.symm ▸ a.2
    refine ⟨k, hkS, ?_⟩
    calc
      D.normalizedDegree K k =
          D.extensionNormalizedDegree K L hLK
            ((QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) k) :=
        (D.extensionNormalizedDegree_mk K L hLK k).symm
      _ = D.extensionNormalizedDegree K L hLK a.1 :=
        congrArg (D.extensionNormalizedDegree K L hLK) hk

private theorem frobeniusFixedField_mappedRelIndex (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    ((D.frobeniusFixedField K L hLK σ).toSubgroup.map
        D.degree.toMonoidHom).relIndex
      (K.field.toSubgroup.map D.degree.toMonoidHom) =
      D.frobeniusExponent K L hLK σ := by
  let S : Subgroup K.field.toSubgroup :=
    D.frobeniusFixedSubgroupWithin K L hLK σ
  let dK : K.field.toSubgroup →* ZHatMul :=
    (D.normalizedDegree K).toMonoidHom
  let scale : ZHatMul →* ZHatMul :=
    (zHatPowNat (K.residueDegree : ℕ)).toMonoidHom
  have hraw : (D.restrictedDegree K.field).toMonoidHom = scale.comp dK := by
    apply MonoidHom.ext
    intro k
    apply Multiplicative.ext
    exact (D.residueDegree_nsmul_normalizedDegree K k).symm
  have hSigmaImage :
      (D.frobeniusFixedField K L hLK σ).toSubgroup.map
          D.degree.toMonoidHom =
        S.map (D.restrictedDegree K.field).toMonoidHom := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨k, hk, hkg⟩ := hg
      refine ⟨k, hk, ?_⟩
      exact congrArg D.degree hkg
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.1, ⟨k, hk, rfl⟩, rfl⟩
  have hKimage :
      K.field.toSubgroup.map D.degree.toMonoidHom =
        (⊤ : Subgroup K.field.toSubgroup).map
          (D.restrictedDegree K.field).toMonoidHom := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, trivial, rfl⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.1, k.2, rfl⟩
  have hscale : Function.Injective scale := by
    intro x y hxy
    apply Multiplicative.ext
    apply zHatMulNat_injective K.residueDegree.property
    exact congrArg Multiplicative.toAdd hxy
  have htop : (⊤ : Subgroup K.field.toSubgroup).map dK = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨k, hk⟩ := D.normalizedDegree_surjective K z
    exact ⟨k, trivial, hk⟩
  rw [hSigmaImage, hKimage, hraw]
  rw [← Subgroup.map_map, ← Subgroup.map_map]
  rw [Subgroup.relIndex_map_map_of_injective _ _ hscale]
  rw [show S.map dK =
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range by
        simpa [S, dK] using
          D.frobeniusFixedSubgroupWithin_normalizedDegree_image
            K L hLK σ]
  rw [htop, Subgroup.relIndex_top_right,
    D.frobeniusClosureDegree_range K L hLK σ,
    AddSubgroup.index_toSubgroup,
    zHatMulNat_range_index _
      (D.frobeniusExponent_pos K L hLK σ)]

/-- The Frobenius fixed-field residue-degree formula on the finite extension
object: `f_{Σ|K} = d_K(σ)`. -/
theorem frobeniusFixedField_residueDegreeOverBase (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    ((D.frobeniusFixedFiniteExtension K L hLK σ).residueDegree D : ℕ) =
      D.frobeniusExponent K L hLK σ := by
  let E := D.frobeniusFixedFiniteExtension K L hLK σ
  rw [← E.mapped_relIndex_eq_residueDegree D]
  simpa [E, frobeniusFixedFiniteExtension] using
    D.frobeniusFixedField_mappedRelIndex K L hLK σ

/-- The actual relative residue quotient of the Frobenius fixed field over
`K` is finite.  Positivity of the computed mapped relative index gives an
honest finite-index witness before any natural-valued cardinality is formed. -/
theorem frobeniusFixedField_relativeResidueQuotientFinite
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    Finite
      (↥(K.field.toSubgroup.map D.degree.toMonoidHom) ⧸
        ((D.frobeniusFixedField K L hLK σ).toSubgroup.map
            D.degree.toMonoidHom).subgroupOf
          (K.field.toSubgroup.map D.degree.toMonoidHom)) := by
  apply (Subgroup.index_ne_zero_iff_finite).mp
  change ((D.frobeniusFixedField K L hLK σ).toSubgroup.map
      D.degree.toMonoidHom).relIndex
        (K.field.toSubgroup.map D.degree.toMonoidHom) ≠ 0
  rw [D.frobeniusFixedField_mappedRelIndex K L hLK σ]
  exact (D.frobeniusExponent_pos K L hLK σ).ne'

/-- The Frobenius fixed field equipped with its actual finite absolute
residue quotient. -/
noncomputable def frobeniusFixedResidueField (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    FiniteResidueAbstractField D := by
  letI := D.frobeniusFixedField_relativeResidueQuotientFinite K L hLK σ
  exact FiniteResidueAbstractField.ofRelativeInclusion D
    (D.frobeniusFixedField K L hLK σ) K
    (D.frobeniusFixedField_le K L hLK σ)

/-- Absolute residue-degree formula, now stated only through positive
natural invariants of honest finite quotient bundles. -/
theorem frobeniusFixedResidueField_residueDegree (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    ((D.frobeniusFixedResidueField K L hLK σ).residueDegree : ℕ) =
      D.frobeniusExponent K L hLK σ * (K.residueDegree : ℕ) := by
  let Sigma := D.frobeniusFixedResidueField K L hLK σ
  let E : AbstractExtension G := {
    field := D.frobeniusFixedField K L hLK σ
    base := K.field
    below := D.frobeniusFixedField_le K L hLK σ
  }
  let := D.frobeniusFixedField_relativeResidueQuotientFinite K L hLK σ
  have hrelative :
      E.relativeResidueDegreeCardinal D =
        (D.frobeniusExponent K L hLK σ : Cardinal) := by
    rw [AbstractExtension.relativeResidueDegreeCardinal]
    change Cardinal.mk
        (↥(K.field.toSubgroup.map D.degree.toMonoidHom) ⧸
          ((D.frobeniusFixedField K L hLK σ).toSubgroup.map
              D.degree.toMonoidHom).subgroupOf
            (K.field.toSubgroup.map D.degree.toMonoidHom)) = _
    rw [← Nat.cast_card]
    exact_mod_cast D.frobeniusFixedField_mappedRelIndex K L hLK σ
  have hcard :=
    E.relativeResidueDegreeCardinal_mul_residueDegreeCardinal D
  change E.relativeResidueDegreeCardinal D *
      D.residueDegreeCardinal K.field =
    D.residueDegreeCardinal Sigma.field at hcard
  rw [hrelative, K.residueDegreeCardinal_eq_coe,
    Sigma.residueDegreeCardinal_eq_coe] at hcard
  exact_mod_cast hcard.symm

/-- Restriction from the actual group `G_Σ` to the group-dual `Γ`. -/
def frobeniusFixedFieldToClosure (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusFixedField K L hLK σ).toSubgroup →*
      D.frobeniusClosure K L hLK σ where
  toFun s := by
    let k : K.field.toSubgroup :=
      Subgroup.inclusion (D.frobeniusFixedField_le K L hLK σ) s
    refine ⟨QuotientGroup.mk k, ?_⟩
    have hk : k ∈
        extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField_le K L hLK σ) := s.2
    rw [D.extensionSubgroup_frobeniusFixedField K L hLK σ] at hk
    exact hk
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' := by
    intro a b
    apply Subtype.ext
    rfl

/-- The map from the Frobenius fixed field to the closure evaluates by the underlying inclusion. -/
@[simp]
theorem frobeniusFixedFieldToClosure_apply (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (s : (D.frobeniusFixedField K L hLK σ).toSubgroup) :
    (D.frobeniusFixedFieldToClosure K L hLK σ s).1 =
      QuotientGroup.mk
        (Subgroup.inclusion
          (D.frobeniusFixedField_le K L hLK σ) s) :=
  rfl

/-- Every element of the Frobenius closure lifts from the Frobenius fixed field. -/
theorem frobeniusFixedFieldToClosure_surjective (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    Function.Surjective (D.frobeniusFixedFieldToClosure K L hLK σ) := by
  intro a
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective
    (D.extensionInertiaWithin K.field L hLK) a.1
  have hkS : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ := by
    change (QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) k ∈
      (D.frobeniusClosure K L hLK σ).toSubgroup
    exact hk.symm ▸ a.2
  let s : (D.frobeniusFixedField K L hLK σ).toSubgroup :=
    ⟨k.1, ⟨k, hkS, rfl⟩⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  exact hk

/-- The kernel of restriction `G_Σ → Γ` is precisely `I_Σ`; by
the procyclic degree isomorphism, this is also `I_L`. -/
theorem frobeniusFixedFieldToClosure_ker (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusFixedFieldToClosure K L hLK σ).ker =
      D.fieldInertiaWithin (D.frobeniusFixedField K L hLK σ) := by
  ext s
  let k : K.field.toSubgroup :=
    Subgroup.inclusion (D.frobeniusFixedField_le K L hLK σ) s
  have hkS : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ := by
    have hk : k ∈
        extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField_le K L hLK σ) := s.2
    rw [D.extensionSubgroup_frobeniusFixedField K L hLK σ] at hk
    exact hk
  constructor
  · intro hs
    have hq : QuotientGroup.mk k = 1 :=
      congrArg Subtype.val hs
    have hkN : k ∈ D.extensionInertiaWithin K.field L hLK :=
      (QuotientGroup.eq_one_iff k).mp hq
    exact hkN.2
  · intro hs
    have hkI : k ∈ D.fieldInertiaWithin K.field := hs
    have hkN : k ∈ D.extensionInertiaWithin K.field L hLK := by
      rw [← D.frobeniusFixedSubgroupWithin_inf_fieldInertiaWithin
        K L hLK σ]
      exact ⟨hkS, hkI⟩
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff k).mpr hkN

/-- The canonical identification
`G_Σ / I_Σ ≃ Γ = Gal(\widetilde L / Σ)`. -/
def frobeniusFixedFieldQuotientEquiv (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    ((D.frobeniusFixedField K L hLK σ).toSubgroup ⧸
        D.fieldInertiaWithin (D.frobeniusFixedField K L hLK σ)) ≃*
      D.frobeniusClosure K L hLK σ :=
  (QuotientGroup.quotientMulEquivOfEq
      (D.frobeniusFixedFieldToClosure_ker K L hLK σ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (D.frobeniusFixedFieldToClosure K L hLK σ)
      (D.frobeniusFixedFieldToClosure_surjective K L hLK σ))

/-- The Frobenius fixed-field quotient equivalence has the expected value on representatives. -/
@[simp]
theorem frobeniusFixedFieldQuotientEquiv_mk (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (s : (D.frobeniusFixedField K L hLK σ).toSubgroup) :
    D.frobeniusFixedFieldQuotientEquiv K L hLK σ
        (QuotientGroup.mk s) =
      D.frobeniusFixedFieldToClosure K L hLK σ s := by
  rfl

/-- The normalized degree constructed on `Γ` in the Frobenius fixed-field theorem is exactly
the intrinsic normalized degree of the actual field `Σ`. -/
theorem frobeniusFixedField_normalizedDegree_compatibility (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (s : (D.frobeniusFixedField K L hLK σ).toSubgroup) :
    D.fixedFieldNormalizedDegree K L hLK σ
        (D.frobeniusFixedFieldToClosure K L hLK σ s) =
      D.normalizedDegree (D.frobeniusFixedResidueField K L hLK σ) s := by
  let Sigma := D.frobeniusFixedResidueField K L hLK σ
  let a : D.frobeniusClosure K L hLK σ :=
    D.frobeniusFixedFieldToClosure K L hLK σ s
  let k : K.field.toSubgroup :=
    Subgroup.inclusion (D.frobeniusFixedField_le K L hLK σ) s
  let n := D.frobeniusExponent K L hLK σ
  apply Multiplicative.ext
  apply zHatMulNat_injective Sigma.residueDegree.property
  change (Sigma.residueDegree : ℕ) •
      (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd =
    (Sigma.residueDegree : ℕ) • (D.normalizedDegree Sigma s).toAdd
  calc
    (Sigma.residueDegree : ℕ) •
        (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd =
      (K.residueDegree : ℕ) •
        (n • (D.fixedFieldNormalizedDegree K L hLK σ a).toAdd) := by
          rw [show (Sigma.residueDegree : ℕ) =
              n * (K.residueDegree : ℕ) by
            simpa [Sigma, n] using
              D.frobeniusFixedResidueField_residueDegree K L hLK σ]
          rw [smul_smul, Nat.mul_comm]
    _ = (K.residueDegree : ℕ) •
        (D.frobeniusClosureDegree K L hLK σ a).toAdd := by
          rw [D.frobeniusExponent_nsmul_fixedFieldNormalizedDegree]
    _ = (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd := by
          rfl
    _ = (D.degree s.1).toAdd := by
          exact D.residueDegree_nsmul_normalizedDegree K k
    _ = (Sigma.residueDegree : ℕ) •
        (D.normalizedDegree Sigma s).toAdd := by
          exact (D.residueDegree_nsmul_normalizedDegree Sigma s).symm

/-- Quotient-level form of normalized-degree compatibility. -/
theorem frobeniusFixedFieldQuotientEquiv_degree (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : (D.frobeniusFixedField K L hLK σ).toSubgroup ⧸
      D.fieldInertiaWithin (D.frobeniusFixedField K L hLK σ)) :
    D.fixedFieldNormalizedDegree K L hLK σ
        (D.frobeniusFixedFieldQuotientEquiv K L hLK σ q) =
      D.maximalUnramifiedDegreeEquiv
        (D.frobeniusFixedResidueField K L hLK σ) q := by
  refine Quotient.inductionOn' q ?_
  intro s
  exact D.frobeniusFixedField_normalizedDegree_compatibility
    K L hLK σ s

/-- The Frobenius characterization of the chosen lift for the fixed field `Σ`: under the canonical
identification with `Γ`, its Frobenius is the originally chosen lift `σ`. -/
theorem frobeniusFixedField_frobenius_eq_inClosure (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusFixedFieldQuotientEquiv K L hLK σ
        (D.frobenius (D.frobeniusFixedResidueField K L hLK σ)) =
      D.frobeniusInClosure K L hLK σ := by
  apply D.frobeniusFixedField_normalizedDegree_injective K L hLK σ
  exact (D.frobeniusFixedFieldQuotientEquiv_degree K L hLK σ
    (D.frobenius (D.frobeniusFixedResidueField K L hLK σ))).trans
      ((D.maximalUnramifiedDegreeEquiv_frobenius
        (D.frobeniusFixedResidueField K L hLK σ)).trans
        (D.fixedFieldNormalizedDegree_generator K L hLK σ).symm)

end DegreeData

end
end ClassFormation


end NT0317Module28

/- Inlined from .workspace/tmp/NT0317DegreeBridge.lean (NT0317DegreeBridge). -/
section NT0317Module29
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory ClassFormation

namespace NT0317DegreeBridge
universe NT0317univ29_u
variable (G : Type NT0317univ29_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem modelZHatEquiv_continuous :
    Continuous (NT0315ZHatClassification.modelZHatEquiv : ZHatModel → ZHat) := by
  change Continuous (fun z : ZHatModel => zpZHatEquiv
    (NT0315ZHatClassification.modelZPEquiv z))
  apply zpZHatEquiv.continuous.comp
  exact continuous_pi (fun p => continuous_apply p.1)

noncomputable def degreeData
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    DegreeData G where
  degree := {
    toFun := fun g => Multiplicative.ofAdd
      (NT0315ZHatClassification.modelZHatEquiv (d g))
    map_one' := by
      have h := hd 1 1
      rw [one_mul] at h
      have hd1 : d 1 = 0 := add_left_cancel (a := d 1) (by simpa using h.symm)
      simp [hd1]
    map_mul' := by
      intro a b
      apply Multiplicative.ext
      change NT0315ZHatClassification.modelZHatEquiv (d (a * b)) = _
      rw [hd, map_add]
      rfl
    continuous_toFun := modelZHatEquiv_continuous.comp hd_cont }
  degree_surjective := by
    intro z
    obtain ⟨g, hg⟩ := hd_surj
      (NT0315ZHatClassification.modelZHatEquiv.symm z.toAdd)
    refine ⟨g, ?_⟩
    apply Multiplicative.ext
    change NT0315ZHatClassification.modelZHatEquiv (d g) = z.toAdd
    rw [hg, NT0315ZHatClassification.modelZHatEquiv.apply_symm_apply]

end NT0317DegreeBridge


end NT0317Module29

/- Inlined from .workspace/tmp/NT0317FieldBridge.lean (NT0317FieldBridge). -/
section NT0317Module30
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317FieldBridge

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory ClassFormation

universe NT0317univ30_u
variable (G : Type NT0317univ30_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

def closedStabilizer {X : BSet G} (x : X.carrier) : ClosedSubgroup G where
  toSubgroup := MulAction.stabilizer G x
  isClosed' := Subgroup.isClosed_of_isOpen _ (X.cont x)

instance closedStabilizer_finite {X : BSet G} (x : X.carrier) :
    Finite ((baseField G).toSubgroup ⧸
      CyclicCohomology.extensionSubgroup
        (baseField G) (closedStabilizer G x)
          (le_baseField (closedStabilizer G x))) := by
  apply Subgroup.quotient_finite_of_isOpen'
  · exact isOpen_univ
  · exact (X.cont x).preimage continuous_subtype_val

noncomputable def finiteStabilizerField {X : BSet G} (x : X.carrier) :
    FiniteAbstractField G where
  field := closedStabilizer G x
  finite := closedStabilizer_finite G x

theorem fieldImage_index
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) :
    ((NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj).fieldImage
      (closedStabilizer G x)).index = (dImg G d x).index := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let e := NT0315ZHatClassification.modelZHatEquiv
  have hmap :
      D.fieldImage (closedStabilizer G x) =
        (AddSubgroup.toSubgroup (dImg G d x)).map e.toMultiplicative.toMonoidHom := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      change ∃ y, y ∈ AddSubgroup.toSubgroup (dImg G d x) ∧
        e.toMultiplicative y = Multiplicative.ofAdd (e (d g.1))
      refine ⟨Additive.toMul (d g.1), ?_, rfl⟩
      change d g.1 ∈ dImg G d x
      exact AddSubgroup.subset_closure ⟨g.1, g.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      change z.toAdd ∈ dImg G d x at hz
      let dh : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
        toFun := fun g => d g.toMul
        map_zero' := by
          have h := hd 1 1
          rw [one_mul] at h
          exact add_left_cancel (a := d 1) (by simpa using h.symm)
        map_add' := fun a b => hd a.toMul b.toMul }
      have hrange : dh.range = dImg G d x := by
        change dh.range = AddSubgroup.closure
          (d '' (MulAction.stabilizer G x : Set G))
        rw [← AddSubgroup.closure_eq (K := dh.range)]
        apply congrArg AddSubgroup.closure
        ext y
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨g.toMul, g.toMul.2, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          exact ⟨Additive.ofMul ⟨g, hg⟩, rfl⟩
      rw [← hrange] at hz
      obtain ⟨g, hg, rfl⟩ := hz
      exact ⟨g.toMul, rfl⟩
  rw [hmap]
  exact (Subgroup.index_map_equiv _ e.toMultiplicative).trans
    (AddSubgroup.index_toSubgroup _)

theorem stabilizer_residueDegree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) :
    let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
    let K := finiteStabilizerField G x
    (((K.toFiniteResidueAbstractField D).residueDegree : ℕ)) =
      DegreeModulation.absoluteDegree G d x := by
  dsimp [DegreeModulation.absoluteDegree]
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := finiteStabilizerField G x
  change Nat.card (D.residueQuotient K.field) = (dImg G d x).index
  change ((D.fieldImage K.field).subgroupOf (⊤ : Subgroup ZHatMul)).index =
    (dImg G d x).index
  change (D.fieldImage K.field).relIndex ⊤ = (dImg G d x).index
  rw [Subgroup.relIndex_top_right]
  exact fieldImage_index G d hd hd_cont hd_surj x

theorem normalizedDegree_of_positive
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G y)
    (n : ℕ)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d y : ℕ) : ZHatModel)) :
    let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
    let K := finiteStabilizerField G y
    D.normalizedDegree (K.toFiniteResidueAbstractField D) ⟨σ, hσ⟩ =
      Multiplicative.ofAdd (n : ZHat) := by
  dsimp only
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := finiteStabilizerField G y
  let KR := K.toFiniteResidueAbstractField D
  apply Multiplicative.toAdd.injective
  apply zHatMulNat_injective KR.residueDegree.property
  change (KR.residueDegree : ℕ) •
      (D.normalizedDegree KR (⟨σ, hσ⟩ : K.field.toSubgroup)).toAdd =
    (KR.residueDegree : ℕ) • (n : ZHat)
  rw [D.residueDegree_nsmul_normalizedDegree KR]
  change NT0315ZHatClassification.modelZHatEquiv (d σ) =
    (KR.residueDegree : ℕ) • (n : ZHat)
  rw [hdσ, stabilizer_residueDegree G d hd hd_cont hd_surj y]
  rw [NT0315ZHatClassification.modelZHatEquiv_natCast]
  simp [nsmul_eq_mul, mul_comm]

end NT0317FieldBridge


end NT0317Module30

/- Inlined from .workspace/tmp/NT0317Kernel.lean (NT0317Kernel). -/
section NT0317Module31
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317Kernel

theorem quotient_cyclic_closure_preimage_local
    {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (N : Subgroup B) [N.Normal] (s : B) :
    (ClassFormation.closedSubgroupGenerated ({(QuotientGroup.mk s : B ⧸ N)} : Set (B ⧸ N)) :
        Subgroup (B ⧸ N)).comap (QuotientGroup.mk' N) =
      (Subgroup.zpowers s ⊔ N).topologicalClosure := by
  apply Subgroup.ext
  intro x
  change QuotientGroup.mk x ∈
      (ClassFormation.closedSubgroupGenerated ({QuotientGroup.mk s} : Set (B ⧸ N)) :
        Subgroup (B ⧸ N)) ↔ x ∈ (Subgroup.zpowers s ⊔ N).topologicalClosure
  simp only [ClassFormation.closedSubgroupGenerated, ← Subgroup.zpowers_eq_closure]
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, ← Set.mem_preimage]
  rw [QuotientGroup.isOpenMap_coe.preimage_closure_eq_closure_preimage
    QuotientGroup.continuous_mk]
  change x ∈ (Subgroup.comap (QuotientGroup.mk' N)
      (Subgroup.zpowers (QuotientGroup.mk s))).topologicalClosure ↔ _
  have hz := MonoidHom.map_zpowers (QuotientGroup.mk' N) s
  change x ∈ (Subgroup.comap (QuotientGroup.mk' N)
      (Subgroup.zpowers ((QuotientGroup.mk' N) s))).topologicalClosure ↔ _
  rw [← hz, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory ClassFormation

universe NT0317univ31_u
variable (G : Type NT0317univ31_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem kernel_inter_auxiliary_le_stabilizer
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    dKernel G d hd ⊓ (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ≤
      MulAction.stabilizer G x := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := NT0317FieldBridge.finiteStabilizerField G (f.1 x)
  let L := NT0317FieldBridge.closedStabilizer G x
  have hLK : L.toSubgroup ≤ K.field.toSubgroup := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg)]
  letI : (CyclicCohomology.extensionSubgroup K.field L hLK).Normal := by
    let H := MulAction.stabilizer G x
    let B := MulAction.stabilizer G (f.1 x)
    have hnormal : (H.subgroupOf B).Normal := by
      apply (Subgroup.normal_subgroupOf_iff hLK).mpr
      intro a b ha hb
      have hbx : f.1 (b⁻¹ • x) = f.1 x := by
        rw [f.2, (MulAction.mem_stabilizer_iff.mp (B.inv_mem hb))]
      obtain ⟨e, he, hex⟩ := hf.2.2 x (b⁻¹ • x) hbx.symm
      apply MulAction.mem_stabilizer_iff.mpr
      have hfix : a • (b⁻¹ • x) = b⁻¹ • x := by
        calc
          a • (b⁻¹ • x) = a • e x := congrArg (a • ·) hex.symm
          _ = e (a • x) := (he.1 a x).symm
          _ = e x := congrArg e (MulAction.mem_stabilizer_iff.mp ha)
          _ = b⁻¹ • x := hex
      simpa [mul_smul] using congrArg (b • ·) hfix
    exact hnormal
  have hI : D.extensionInertiaWithin K.field L hLK =
      (inertiaSub G d hd x).subgroupOf K.field.toSubgroup := by
    ext g
    change (g.1 ∈ MulAction.stabilizer G x ∧ D.degree g.1 = 1) ↔
      (d g.1 = 0 ∧ g.1 ∈ MulAction.stabilizer G x)
    constructor
    · rintro ⟨hg, hdg⟩
      refine ⟨?_, hg⟩
      apply NT0315ZHatClassification.modelZHatEquiv.injective
      have hh := congrArg Multiplicative.toAdd hdg
      change NT0315ZHatClassification.modelZHatEquiv (d g.1) = 0 at hh
      simpa using hh
    · rintro ⟨hdg, hg⟩
      refine ⟨hg, ?_⟩
      change Multiplicative.ofAdd
        (NT0315ZHatClassification.modelZHatEquiv (d g.1)) = 1
      simp [hdg]
  let q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK :=
    QuotientGroup.mk (⟨σ, hσ⟩ : K.field.toSubgroup)
  have hqdeg : D.extensionNormalizedDegree (K.toFiniteResidueAbstractField D) L hLK q =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
    rw [show q = QuotientGroup.mk (⟨σ, hσ⟩ : K.field.toSubgroup) by rfl,
      D.extensionNormalizedDegree_mk]
    rw [NT0317FieldBridge.normalizedDegree_of_positive G d hd hd_cont hd_surj
      (f.1 x) σ hσ n hdσ]
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  let qs : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK :=
    ⟨q, n, hn, hqdeg⟩
  have hfixed : D.frobeniusFixedSubgroupWithin
      (K.toFiniteResidueAbstractField D) L hLK qs =
      ((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure).subgroupOf
        K.field.toSubgroup := by
    dsimp only [DegreeData.frobeniusFixedSubgroupWithin, DegreeData.frobeniusClosure, qs]
    have hrange : Set.range (fun _ : Unit => q) = ({q} : Set _) := by
      ext z
      constructor
      · rintro ⟨NT0317univ31_u, rfl⟩
        simp
      · intro hz
        exact ⟨(), by simpa using hz.symm⟩
    rw [hrange]
    change (ClassFormation.closedSubgroupGenerated ({q} : Set _)).toSubgroup.comap
        (QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) = _
    rw [show q = QuotientGroup.mk (⟨σ, hσ⟩ : K.field.toSubgroup) by rfl]
    rw [quotient_cyclic_closure_preimage_local]
    rw [hI]
    let J : Subgroup K.field.toSubgroup :=
      Subgroup.zpowers (⟨σ, hσ⟩ : K.field.toSubgroup) ⊔
        (inertiaSub G d hd x).subgroupOf K.field.toSubgroup
    have hmapJ : Subgroup.map K.field.toSubgroup.subtype J =
        Subgroup.zpowers σ ⊔ inertiaSub G d hd x := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers]
      congr 1
      ext a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro ha
        exact ⟨⟨a, hLK ha.2⟩, ha, rfl⟩
    ext g
    change g ∈ J.topologicalClosure ↔
      g.1 ∈ (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
    change g ∈ closure (J : Set K.field.toSubgroup) ↔
      g.1 ∈ closure ((Subgroup.zpowers σ ⊔ inertiaSub G d hd x : Subgroup G) : Set G)
    rw [← hmapJ]
    change g ∈ closure (J : Set K.field.toSubgroup) ↔
      g.1 ∈ closure (Subtype.val '' (J : Set K.field.toSubgroup))
    exact closure_subtype
  intro g hg
  have hauxK : (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ≤
      K.field.toSubgroup := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr hσ
      · intro a ha
        exact hLK ha.2
    · exact Subgroup.isClosed_of_isOpen _ (Y.cont (f.1 x))
  have hgK : g ∈ K.field.toSubgroup := hauxK hg.2
  let gK : K.field.toSubgroup := ⟨g, hgK⟩
  have hgFixed : gK ∈ D.frobeniusFixedSubgroupWithin
      (K.toFiniteResidueAbstractField D) L hLK qs := by
    rw [hfixed]
    exact hg.2
  have hgInertia : gK ∈ D.fieldInertiaWithin K.field := by
    apply (D.mem_fieldInertiaWithin_iff K.field gK).2
    change Multiplicative.ofAdd (NT0315ZHatClassification.modelZHatEquiv (d g)) = 1
    have hdg : d g = 0 := hg.1
    simp [hdg]
  have hgExt : gK ∈ D.extensionInertiaWithin K.field L hLK := by
    have heq := D.frobeniusFixedSubgroupWithin_inf_fieldInertiaWithin
      (K.toFiniteResidueAbstractField D) L hLK qs
    exact heq ▸ (show gK ∈ D.frobeniusFixedSubgroupWithin
      (K.toFiniteResidueAbstractField D) L hLK qs ⊓
      D.fieldInertiaWithin (K.toFiniteResidueAbstractField D).field from
        ⟨hgFixed, hgInertia⟩)
  rw [hI] at hgExt
  exact hgExt.2

end NT0317Kernel


end NT0317Module31

/- Inlined from .workspace/tmp/NT0317Valuation.lean (NT0317Valuation). -/
section NT0317Module32
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317Valuation

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory

universe NT0317univ32_u
variable (G : Type NT0317univ32_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem valuation_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : A.obj X) :
    ιZ Y hY (v.app Y (A.push f a)) =
      (inertiaDeg G d f x) • ιZ X hX (v.app X a) := by
  have hn := congrArg (fun q => q a) (v.natural_push f)
  simp only [AddMonoidHom.comp_apply] at hn
  rw [hn]
  exact (hZ X Y hX hY f x).2 (v.app X a)

theorem valuation_push_prime
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : A.obj X)
    (ha : ιZ X hX (v.app X a) = 1) :
    ιZ Y hY (v.app Y (A.push f a)) =
      (inertiaDeg G d f x : ZHatModel) := by
  rw [valuation_push G d hd Zmod ιZ hZ A v hX hY f x a, ha]
  simp

theorem prime_choice_independent_of_unramified_common_cover
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    {W S X Y : BSet G} (hW : IsConn G W) (hS : IsConn G S)
    (t : W ⟶ S) (NT0317univ32_u : W ⟶ X) (q : S ⟶ Y) (f : X ⟶ Y)
    (hcomm : t ≫ q = NT0317univ32_u ≫ f)
    (w : W.carrier) (hunram : Unramified G d hd t w)
    (φ : ↥(deck G t)) (hφ : ∀ ε : ↥(deck G t), ∃ k : ℕ, ε = φ ^ k)
    (π π' : A.obj S)
    (hπ : ιZ S hS (v.app S π) = 1)
    (hπ' : ιZ S hS (v.app S π') = 1) :
    (QuotientAddGroup.mk (A.push q π) : A.obj Y ⧸ (A.push f).range) =
      QuotientAddGroup.mk (A.push q π') := by
  have hval : v.app S π = v.app S π' := by
    apply (ιZ S hS).injective
    rw [hπ, hπ']
  have hunit : v.app S (π - π') = 0 := by
    rw [map_sub, hval, sub_self]
  obtain ⟨c, _, hc⟩ :=
    (hyp.1 W S hW hS t w hunram φ hφ).2.2.2 (π - π') hunit
  apply QuotientAddGroup.eq.mpr
  refine ⟨-(A.push NT0317univ32_u c), ?_⟩
  have hpush := congrArg (fun m => m c) (A.push_comp t q)
  have hpush' := congrArg (fun m => m c) (A.push_comp NT0317univ32_u f)
  simp only [AddMonoidHom.comp_apply] at hpush hpush'
  have hmaps : A.push q (A.push t c) = A.push f (A.push NT0317univ32_u c) := by
    rw [← hpush, ← hpush', hcomm]
  rw [map_neg, ← hmaps, hc, map_sub]
  abel

def intersectionOpenSubgroup (S : OpenSubgroup G) {X : BSet G}
    (x : X.carrier) : OpenSubgroup G where
  toSubgroup := S.toSubgroup ⊓ MulAction.stabilizer G x
  isOpen' := S.isOpen.inter (X.cont x)

theorem auxiliary_intersection_square
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)) :
    let W := intersectionOpenSubgroup G S x
    let t := quotientPointMor G W.toSubgroup W.isOpen
      (QuotientGroup.mk 1 : (quotObj G S S.isOpen).carrier) (by
        intro g hg
        apply MulAction.mem_stabilizer_iff.mpr
        have hq : (QuotientGroup.mk g : G ⧸ S.toSubgroup) =
            QuotientGroup.mk 1 := QuotientGroup.eq.mpr (by simpa using hg.1)
        have hz : g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) =
            QuotientGroup.mk g := by simp
        exact hz.trans hq)
    let NT0317univ32_u := quotientPointMor G W.toSubgroup W.isOpen x inf_le_right
    let q := quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS
    t ≫ q = NT0317univ32_u ≫ f := by
  dsimp
  apply Subtype.ext
  funext z
  induction z using QuotientGroup.induction_on with
  | _ g =>
      change (quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS).1
          ((quotientPointMor G
            (intersectionOpenSubgroup G S x).toSubgroup
            (intersectionOpenSubgroup G S x).isOpen
            (QuotientGroup.mk 1 : (quotObj G S S.isOpen).carrier) (by
              intro a ha
              apply MulAction.mem_stabilizer_iff.mpr
              apply QuotientGroup.eq.mpr
              simpa using ha.1)).1
            (QuotientGroup.mk g)) =
        f.1 ((quotientPointMor G
          (intersectionOpenSubgroup G S x).toSubgroup
          (intersectionOpenSubgroup G S x).isOpen x _).1 (QuotientGroup.mk g))
      simp only [quotientPointMor, quotientPointMap_mk]
      have hz : g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) =
          QuotientGroup.mk g := by simp
      calc
        quotientPointMap G S.toSubgroup (f.1 x) hS
            (g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup)) =
            quotientPointMap G S.toSubgroup (f.1 x) hS
              (QuotientGroup.mk g) := congrArg _ hz
        _ = g • f.1 x := quotientPointMap_mk G S.toSubgroup (f.1 x) hS g
        _ = f.1 (g • x) := (f.2 g x).symm

end NT0317Valuation


end NT0317Module32

/- Inlined from .workspace/tmp/NT0317Unram.lean (NT0317Unram). -/
section NT0317Module33
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317Unram
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ModulationReciprocity

universe NT0317univ33_u
variable (G : Type NT0317univ33_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem auxiliary_cover_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    let hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj f x σ hσ n hn hdσ
    let S : OpenSubgroup G :=
      ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩
    let W := NT0317Valuation.intersectionOpenSubgroup G S x
    let t := @quotientPointMor G _ _ _ _ W.toSubgroup W.isOpen
      (quotObj G S.toSubgroup S.isOpen)
      (QuotientGroup.mk 1 : (quotObj G S.toSubgroup S.isOpen).carrier) (show W.toSubgroup ≤ MulAction.stabilizer G (QuotientGroup.mk 1 : (quotObj G S.toSubgroup S.isOpen).carrier) from by
        intro g hg
        apply MulAction.mem_stabilizer_iff.mpr
        have hq : (QuotientGroup.mk g : G ⧸ S.toSubgroup) =
            QuotientGroup.mk 1 := QuotientGroup.eq.mpr (by simpa using hg.1)
        have hz : g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) =
            QuotientGroup.mk g := by simp
        exact hz.trans hq)
    Unramified G d hd t (QuotientGroup.mk 1 : (quotObj G W.toSubgroup W.isOpen).carrier) := by
  let hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj f x σ hσ n hn hdσ
  let S : OpenSubgroup G :=
    ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩
  let W := NT0317Valuation.intersectionOpenSubgroup G S x
  dsimp only [Unramified, ramIdx]
  have hker := NT0317Kernel.kernel_inter_auxiliary_le_stabilizer
    G d hd hd_cont hd_surj f hf x σ hσ n hn hdσ
  have hsub : @inertiaSub G _ _ d hd (quotObj G S.toSubgroup S.isOpen)
      (QuotientGroup.mk 1 : (quotObj G S.toSubgroup S.isOpen).carrier) ≤
      @inertiaSub G _ _ d hd (quotObj G W.toSubgroup W.isOpen)
      (QuotientGroup.mk 1 : (quotObj G W.toSubgroup W.isOpen).carrier) := by
    intro g hg
    change d g = 0 ∧ g ∈ MulAction.stabilizer G
      (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) at hg
    change d g = 0 ∧ g ∈ MulAction.stabilizer G
      (QuotientGroup.mk 1 : G ⧸ W.toSubgroup)
    rcases hg with ⟨hdg, hgs⟩
    rw [MulAction.stabilizer_quotient] at hgs ⊢
    exact ⟨hdg, ⟨hgs, hker ⟨hdg, hgs⟩⟩⟩
  apply Subgroup.relIndex_eq_one.mpr
  simpa only [quotientPointMor, quotientPointMap_mk, one_smul] using hsub

end NT0317Unram


end NT0317Module33

/- Inlined from .workspace/tmp/NT0317CyclicCore.lean (NT0317CyclicCore). -/
section NT0317Module34
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317CyclicCore
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ModulationReciprocity
universe NT0317univ34_u
variable {G : Type NT0317univ34_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- An open subgroup detects every point in the closure of a subset by a coset neighborhood.
theorem closure_coset_rep
    (S W : Subgroup G) (hW : IsOpen (W : Set G)) (T : Subgroup G)
    (hTW : T ≤ W) {g : G} (hg : g ∈ T.topologicalClosure) :
    ∃ t ∈ T, g⁻¹ * t ∈ W := by
  have hopen : IsOpen ((fun t : G => g⁻¹ * t) ⁻¹' (W : Set G)) :=
    hW.preimage (continuous_const.mul continuous_id)
  have hgopen : g ∈ (fun t : G => g⁻¹ * t) ⁻¹' (W : Set G) := by simp
  have hmeet := mem_closure_iff.1 hg _ hopen hgopen
  rcases hmeet with ⟨t, htW, htT⟩
  exact ⟨t, htT, htW⟩

end NT0317CyclicCore

namespace NT0317CyclicCore
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ModulationReciprocity
universe NT0317univ34_u
variable {G : Type NT0317univ34_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem auxiliary_quotient_cyclic
    (S W I : Subgroup G) (σ : G)
    (hS : S = (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    (hI : I ≤ W) (hWS : W ≤ S) (hWopen : IsOpen (W : Set G))
    [hNormal : (W.subgroupOf S).Normal] :
    ∀ q : S ⧸ W.subgroupOf S,
      ∃ k : ℕ, q = (QuotientGroup.mk (⟨σ, by
        rw [hS]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))⟩ : S)) ^ k := by
  let T := Subgroup.zpowers σ ⊔ W
  have hST : S ≤ T := by
    rw [hS]
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le le_sup_left (hI.trans le_sup_right)
    · exact Subgroup.isClosed_of_isOpen T (Subgroup.isOpen_mono le_sup_right hWopen)
  have hTS : T ≤ S := by
    apply sup_le
    · rw [hS]
      exact (le_sup_left : Subgroup.zpowers σ ≤ Subgroup.zpowers σ ⊔ I).trans
        (Subgroup.le_topologicalClosure _)
    · exact hWS
  have hT : S = T := le_antisymm hST hTS
  let σS : S := ⟨σ, by rw [hT]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)⟩
  let N : Subgroup S := W.subgroupOf S
  have htop : (⊤ : Subgroup S) = Subgroup.zpowers σS ⊔ N := by
    symm
    apply top_unique
    intro s _
    have hs : s.1 ∈ T := hST s.2
    change s.1 ∈ Subgroup.zpowers σ ⊔ W at hs
    -- Show the subgroup generated by sigma and W lifts to S.
    have hmap : Subgroup.map S.subtype (Subgroup.zpowers σS ⊔ N) = T := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers]
      congr 1
      ext g
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hw
        exact ⟨⟨g, hWS hw⟩, hw, rfl⟩
    change s.1 ∈ T at hs
    rw [← hmap] at hs
    rcases hs with ⟨r, hr, hre⟩
    have hrs : r = s := Subtype.ext hre
    exact hrs ▸ hr
  intro q
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hmaptop : Subgroup.map (QuotientGroup.mk' N) (⊤ : Subgroup S) = ⊤ :=
    Subgroup.map_top_of_surjective (QuotientGroup.mk' N) hsurj
  have hq : q ∈ Subgroup.zpowers (QuotientGroup.mk σS) := by
    have hmem : q ∈ Subgroup.map (QuotientGroup.mk' N) (⊤ : Subgroup S) := by rw [hmaptop]; trivial
    rw [htop, Subgroup.map_sup, MonoidHom.map_zpowers] at hmem
    have hmapN : Subgroup.map (QuotientGroup.mk' N) N = ⊥ := by
      apply le_antisymm
      · rintro q ⟨n, hn, rfl⟩
        change QuotientGroup.mk n = 1
        exact (QuotientGroup.eq_one_iff n).2 hn
      · exact bot_le
    rw [hmapN, sup_bot_eq] at hmem
    exact hmem
  haveI : Finite (S ⧸ N) := by
    apply Subgroup.quotient_finite_of_isOpen'
    · exact Subgroup.isOpen_mono hWS hWopen
    · exact hWopen.preimage continuous_subtype_val
  obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (QuotientGroup.mk σS)).mem_powers_iff_mem_zpowers.mpr hq
  exact ⟨k, hk.symm⟩

end NT0317CyclicCore


end NT0317Module34

/- Inlined from .workspace/tmp/NT0317DeckGen.lean (NT0317DeckGen). -/
section NT0317Module35
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317DeckGen
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ModulationReciprocity
universe NT0317univ35_u
variable (G : Type NT0317univ35_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]


def cosetProj (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup) :
    quotObj G W.toSubgroup W.isOpen ⟶ quotObj G S.toSubgroup S.isOpen :=
  ⟨fun q => Quotient.liftOn' q
      (fun g : G => (QuotientGroup.mk g : G ⧸ S.toSubgroup))
      (fun a b hab => QuotientGroup.eq.mpr (hWS (QuotientGroup.leftRel_apply.mp hab))),
    fun g q => by
      induction q using QuotientGroup.induction_on with
      | _ a => rfl⟩

private noncomputable def cosetRight (W S : Subgroup G) (hWS : W ≤ S)
    [hN : (W.subgroupOf S).Normal] (t : G) (ht : t ∈ S) : G ⧸ W → G ⧸ W :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ W))
    (by
    intro a b hab
    have habW : a⁻¹ * b ∈ W := QuotientGroup.leftRel_apply.mp hab
    have habS : a⁻¹ * b ∈ S := hWS habW
    have hq : (⟨a⁻¹ * b, habS⟩ : S) ∈ W.subgroupOf S := habW
    have hc := hN.conj_mem (⟨a⁻¹ * b, habS⟩ : S) hq (⟨t, ht⟩ : S)
    have hcW : t * (a⁻¹ * b) * t⁻¹ ∈ W := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    apply QuotientGroup.eq.mpr
    convert hcW using 1 <;> group)

private theorem cosetRight_smul (W S : Subgroup G) (hWS : W ≤ S)
    [hN : (W.subgroupOf S).Normal] (t : G) (ht : t ∈ S) (g : G) (q : G ⧸ W) :
    cosetRight G W S hWS t ht (g • q) = g • cosetRight G W S hWS t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_bijective (W S : Subgroup G) (hWS : W ≤ S)
    [hN : (W.subgroupOf S).Normal] (t : G) (ht : t ∈ S) :
    Function.Bijective (cosetRight G W S hWS t ht) := by
  let r := cosetRight G W S hWS t ht
  let s := cosetRight G W S hWS t⁻¹ (S.inv_mem ht)
  have hs (q : G ⧸ W) : s (r q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * t⁻¹) * (t⁻¹)⁻¹) = QuotientGroup.mk a
    congr 1
    group
  have hr (q : G ⧸ W) : r (s q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * (t⁻¹)⁻¹) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group
  exact ⟨Function.LeftInverse.injective hs, Function.RightInverse.surjective hr⟩

noncomputable def deckGenerator
    (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (σ : G) (hσ : σ ∈ S.toSubgroup) :
    ↥(deck G (cosetProj G S W hWS)) := by
  let f := cosetProj G S W hWS
  let e : Equiv.Perm (G ⧸ W.toSubgroup) := Equiv.ofBijective
    (cosetRight G W.toSubgroup S.toSubgroup hWS σ hσ)
    (cosetRight_bijective G W.toSubgroup S.toSubgroup hWS σ hσ)
  refine ⟨e, ?_, ?_⟩
  · intro g q
    exact cosetRight_smul G W.toSubgroup S.toSubgroup hWS σ hσ g q
  · intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change (QuotientGroup.mk (g * σ⁻¹) : G ⧸ S.toSubgroup) = QuotientGroup.mk g
      apply QuotientGroup.eq.mpr
      have : (g * σ⁻¹)⁻¹ * g = σ := by group
      rw [this]
      exact hσ

private theorem deck_ext_base
    (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    (a b : ↥(deck G (cosetProj G S W hWS)))
    (h : a.1 (QuotientGroup.mk 1) = b.1 (QuotientGroup.mk 1)) : a = b := by
  apply Subtype.ext
  apply Equiv.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    have hq : (QuotientGroup.mk g : G ⧸ W.toSubgroup) =
        g • (QuotientGroup.mk 1 : G ⧸ W.toSubgroup) := by simp
    rw [hq]
    calc
      a.1 (g • QuotientGroup.mk 1) = g • a.1 (QuotientGroup.mk 1) := a.2.1 g _
      _ = g • b.1 (QuotientGroup.mk 1) := congrArg (g • ·) h
      _ = b.1 (g • QuotientGroup.mk 1) := (b.2.1 g _).symm


private theorem deckGenerator_pow_base
    (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (σ : G) (hσ : σ ∈ S.toSubgroup) (k : ℕ) :
    ((deckGenerator G S W hWS σ hσ) ^ k).1 (QuotientGroup.mk 1) =
      (QuotientGroup.mk (σ⁻¹ ^ k) : G ⧸ W.toSubgroup) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((deckGenerator G S W hWS σ hσ) ^ k).1
      ((deckGenerator G S W hWS σ hσ).1 (QuotientGroup.mk 1)) = _
    have hbase : (deckGenerator G S W hWS σ hσ).1 (QuotientGroup.mk 1) =
        (QuotientGroup.mk σ⁻¹ : G ⧸ W.toSubgroup) := by
      change cosetRight G W.toSubgroup S.toSubgroup hWS σ hσ
        (QuotientGroup.mk 1) = _
      change QuotientGroup.mk (1 * σ⁻¹) = _
      rw [one_mul]
    rw [hbase]
    have heq := ((deckGenerator G S W hWS σ hσ) ^ k).2.1 σ⁻¹
      (QuotientGroup.mk 1)
    rw [ih] at heq
    have hsmul : σ⁻¹ • (QuotientGroup.mk 1 : G ⧸ W.toSubgroup) =
        QuotientGroup.mk σ⁻¹ := by simp
    have heq' : ((deckGenerator G S W hWS σ hσ) ^ k).1
        (QuotientGroup.mk σ⁻¹) = σ⁻¹ •
          (QuotientGroup.mk (σ⁻¹ ^ k) : G ⧸ W.toSubgroup) := by
      rw [← hsmul]
      exact heq
    rw [heq']
    simp [smul_eq_mul, pow_succ']

theorem deckGenerator_generates
    (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (σ : G) (hσ : σ ∈ S.toSubgroup)
    (hcyc : ∀ q : S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup,
      ∃ k : ℕ, q = (QuotientGroup.mk (⟨σ, hσ⟩ : S.toSubgroup)) ^ k) :
    ∀ ε : ↥(deck G (cosetProj G S W hWS)),
      ∃ k : ℕ, ε = (deckGenerator G S W hWS σ hσ) ^ k := by
  intro ε
  obtain ⟨g, hg'⟩ := QuotientGroup.mk_surjective (ε.1 (QuotientGroup.mk 1))
  have hg : ε.1 (QuotientGroup.mk 1) = QuotientGroup.mk g := hg'.symm
  have hgS : g ∈ S.toSubgroup := by
    have hf := ε.2.2 (QuotientGroup.mk 1)
    change (cosetProj G S W hWS).1 (ε.1 (QuotientGroup.mk 1)) =
      (cosetProj G S W hWS).1 (QuotientGroup.mk 1) at hf
    rw [hg] at hf
    change (QuotientGroup.mk g : G ⧸ S.toSubgroup) = QuotientGroup.mk 1 at hf
    have hm := QuotientGroup.eq.mp hf
    simpa using hm
  obtain ⟨k, hk⟩ := hcyc
    (QuotientGroup.mk (⟨g⁻¹, S.toSubgroup.inv_mem hgS⟩ : S.toSubgroup))
  refine ⟨k, deck_ext_base G S W hWS ε _ ?_⟩
  rw [hg, deckGenerator_pow_base]
  apply QuotientGroup.eq.mpr
  have hkmem := QuotientGroup.eq.mp hk
  change (⟨g⁻¹, S.toSubgroup.inv_mem hgS⟩ : S.toSubgroup)⁻¹ *
      (⟨σ, hσ⟩ : S.toSubgroup) ^ k ∈ W.toSubgroup.subgroupOf S.toSubgroup at hkmem
  have hraw : g * σ ^ k ∈ W.toSubgroup := by
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.coe_pow, inv_inv] using hkmem
  have hinv : σ⁻¹ ^ k * g⁻¹ ∈ W.toSubgroup := by
    simpa [mul_inv_rev] using W.toSubgroup.inv_mem hraw
  have hconj := hN.conj_mem
    (⟨σ⁻¹ ^ k * g⁻¹, hWS hinv⟩ : S.toSubgroup) hinv
    (⟨σ ^ k, S.toSubgroup.pow_mem hσ k⟩ : S.toSubgroup)
  have hW : σ ^ k * (σ⁻¹ ^ k * g⁻¹) * (σ ^ k)⁻¹ ∈ W.toSubgroup := hconj
  convert hW using 1 <;> group

end NT0317DeckGen


end NT0317Module35

/- Inlined from .workspace/tmp/NT0317ActualEventualNormzeroStage.lean (NT0317ActualEventualNormzeroStage). -/
section NT0317Module36
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317RelativeUnramifiedColimit

noncomputable section

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe NT0317univ36_u

variable {G : Type NT0317univ36_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- At a relative unramified stage between the inertia subgroup of `H` and `H`,
the inertia subgroup of the distinguished quotient point is exactly the
inertia subgroup of `H`. -/
theorem inertiaSub_quotient_eq
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (H : OpenSubgroup G)
    (U : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right) :
    @inertiaSub G _ _ d hd
      (stageObj (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right U)
      (QuotientGroup.mk 1 :
        (stageObj (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right U).carrier) =
      dKernel G d hd ⊓ H.toSubgroup := by
  ext g
  change (g ∈ dKernel G d hd ∧ g ∈ MulAction.stabilizer G
    (QuotientGroup.mk 1 : G ⧸ U.subgroup.toSubgroup)) ↔
    g ∈ dKernel G d hd ∧ g ∈ H.toSubgroup
  change (d g = 0 ∧ g ∈ MulAction.stabilizer G
    (QuotientGroup.mk 1 : G ⧸ U.subgroup.toSubgroup)) ↔
    d g = 0 ∧ g ∈ H.toSubgroup
  rw [MulAction.stabilizer_quotient]
  constructor
  · rintro ⟨hdg, hgU⟩
    exact ⟨hdg, U.subgroup_le hgU⟩
  · rintro ⟨hdg, hgH⟩
    exact ⟨hdg, U.inertia_le ⟨hdg, hgH⟩⟩

/-- Every transition in the relative tower over `H`, when indexed above the
inertia subgroup `ker(d) ∩ H`, is unramified. -/
theorem stageMor_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (H : OpenSubgroup G)
    {U V : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right}
    (hUV : U ≤ V) :
    Unramified G d hd
      (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV)
      (QuotientGroup.mk 1) := by
  unfold Unramified ramIdx
  change (@inertiaSub G _ _ d hd
      (stageObj (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right V)
      (QuotientGroup.mk 1)).relIndex
    (@inertiaSub G _ _ d hd
      (stageObj (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right U)
      ((stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV).1
        (QuotientGroup.mk 1))) = 1
  rw [stageMor_mk, inertiaSub_quotient_eq d hd H V,
    inertiaSub_quotient_eq d hd H U]
  exact Subgroup.relIndex_self _

/-- Relative normality supplies the normal subgroup required to identify a
stage deck group with the quotient of two stages. -/
instance stage_subgroup_normal
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V) :
    (V.subgroup.toSubgroup.subgroupOf U.subgroup.toSubgroup).Normal := by
  rw [Subgroup.normal_subgroupOf_iff hUV]
  intro a b ha hb
  exact (V.normalized b (U.subgroup_le hb) a).mp ha

/-- The right-translation deck transformation attached to an element of the
coarser stage. -/
noncomputable def stageDeckGenerator
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσU : σ ∈ U.subgroup.toSubgroup) :
    ↥(deck G (stageMor (G := G) I H hIH hUV)) := by
  letI := stage_subgroup_normal (G := G) I H hIH hUV
  let e := NT0317DeckGen.deckGenerator G U.subgroup V.subgroup hUV σ hσU
  have hproj : stageMor (G := G) I H hIH hUV =
      NT0317DeckGen.cosetProj G U.subgroup V.subgroup hUV := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g => rw [stageMor_mk]; rfl
  refine ⟨e.1, e.2.1, ?_⟩
  intro q
  rw [hproj]
  exact e.2.2 q

/-- The deck morphism of the canonical stage generator is the stagewise
Frobenius morphism. -/
theorem deckMor_stageDeckGenerator
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    (hσU : σ ∈ U.subgroup.toSubgroup) :
    deckMor G (stageMor (G := G) I H hIH hUV)
        (stageDeckGenerator (G := G) I H hIH hUV σ hσU) =
      frobeniusMor (G := G) I H hIH σ hσH V := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      change
        (stageDeckGenerator (G := G) I H hIH hUV σ hσU).1
            (QuotientGroup.mk g) = QuotientGroup.mk (g * σ⁻¹)
      rfl



/-- Cyclicity of the quotient between two relative stages, expressed using
the canonical class of `σ`. -/
def StageCyclic
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσU : σ ∈ U.subgroup.toSubgroup) : Prop := by
  letI := stage_subgroup_normal (G := G) I H hIH hUV
  exact ∀ q : U.subgroup.toSubgroup ⧸
      V.subgroup.toSubgroup.subgroupOf U.subgroup.toSubgroup,
    ∃ k : ℕ, q =
      (QuotientGroup.mk' (V.subgroup.toSubgroup.subgroupOf
        U.subgroup.toSubgroup) (⟨σ, hσU⟩ : U.subgroup.toSubgroup)) ^ k

/-- If the relative stage quotient is generated by `σ`, the canonical stage
deck transformation is a generator of the full deck group. -/
theorem stageDeckGenerator_generates
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσU : σ ∈ U.subgroup.toSubgroup)
    (hcyc : StageCyclic (G := G) I H hIH hUV σ hσU) :
    ∀ ε : ↥(deck G (stageMor (G := G) I H hIH hUV)),
      ∃ k : ℕ, ε = (stageDeckGenerator (G := G) I H hIH hUV σ hσU) ^ k := by
  letI := stage_subgroup_normal (G := G) I H hIH hUV
  have hproj : stageMor (G := G) I H hIH hUV =
      NT0317DeckGen.cosetProj G U.subgroup V.subgroup hUV := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g => rw [stageMor_mk]; rfl
  intro ε
  let ε' : ↥(deck G (NT0317DeckGen.cosetProj G U.subgroup V.subgroup hUV)) :=
    ⟨ε.1, ε.2.1, by intro q; rw [← hproj]; exact ε.2.2 q⟩
  unfold StageCyclic at hcyc
  obtain ⟨k, hk⟩ := NT0317DeckGen.deckGenerator_generates
    G U.subgroup V.subgroup hUV σ hσU hcyc ε'
  refine ⟨k, ?_⟩
  apply Subtype.ext
  change ε'.1 =
    (NT0317DeckGen.deckGenerator G U.subgroup V.subgroup hUV σ hσU ^ k).1
  exact congrArg Subtype.val hk

/-- Complete finite-stage Frobenius coboundary step for the actual relative
unramified tower.  The only remaining input is the vanishing of the pushed
corrected unit produced by the power-fixed calculation. -/
theorem exists_unit_frobenius_sub_eq_of_push_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (H : OpenSubgroup G)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    {U V : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right}
    (hUV : U ≤ V) (hσU : σ ∈ U.subgroup.toSubgroup)
    (hcyc : StageCyclic (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
      inf_le_right hUV σ hσU)
    (a : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod v U)
    (hpush : A.push
      (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV)
      (unitTransition A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
        Zmod v hUV a).1 = 0) :
    ∃ b : UnitColimit A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod v,
      unitColimitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod v σ hσH b - b =
        unitIncl A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod v U a := by
  let φ := stageDeckGenerator (G := G)
    (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV σ hσU
  apply exists_unit_frobenius_sub_eq_of_eventual_push_zero
    Zmod A v (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
    d hd hyp σ hσH U V hUV a φ
  · exact stageMor_unramified d hd H hUV
  · exact stageDeckGenerator_generates
      (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV σ hσU hcyc
  · exact deckMor_stageDeckGenerator
      (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right hUV σ hσH hσU
  · exact hpush

end

end NT0317RelativeUnramifiedColimit


end NT0317Module36

/- Inlined from .workspace/tmp/NT0317FixedTowerUnitDescent.lean (NT0317FixedTowerUnitDescent). -/
section NT0317Module37
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: the finite fixed-tower unit calculation

This is the modulation form of the cohomological calculation used inside
universal norm descent.  The fourth exactness clause of `Hyp18` lifts the
lower units through an unramified norm.  Mackey compatibility makes the
resulting correction have norm zero, and the third exactness clause writes
that correction as a Frobenius coboundary.
-/

namespace NT0317FixedTowerUnitDescent

noncomputable section

open scoped BigOperators
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe NT0317univ37_u NT0317univ37_v

variable {G : Type NT0317univ37_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Pullback along an endomorphism preserves the unit subgroup. -/
private def unitPull
    {Zmod A : GModulation G} (NT0317univ37_v : GModulationHom G A Zmod)
    {X : BSet G} (e : X ⟶ X) :
    (NT0317univ37_v.app X).ker →+ (NT0317univ37_v.app X).ker where
  toFun a := ⟨A.pull e a.1, by
    change NT0317univ37_v.app X (A.pull e a.1) = 0
    have hn := DFunLike.congr_fun (NT0317univ37_v.natural_pull e) a.1
    change NT0317univ37_v.app X (A.pull e a.1) = Zmod.pull e (NT0317univ37_v.app X a.1) at hn
    rw [hn, a.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

/-- The finite cyclic cohomology calculation underlying universal norm
descent for a modulation.

The equations `hcomm` are the Mackey compatibilities between norm and the
specified actions.  In applications they come from Cartesian squares. -/
theorem fixedTower_solution
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (NT0317univ37_v : GModulationHom G A Zmod)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A NT0317univ37_v)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hunramified : Unramified G d hd f x)
    (φ : ↥(deck G f))
    (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k)
    {ι : Type NT0317univ37_v} (s : Finset ι)
    (e₀Y : Y ⟶ Y) (e₀X : X ⟶ X)
    (eY : ι → (Y ⟶ Y)) (eX : ι → (X ⟶ X))
    (hcomm₀ : (A.push f).comp (A.pull e₀X) =
      (A.pull e₀Y).comp (A.push f))
    (hcomm : ∀ i, (A.push f).comp (A.pull (eX i)) =
      (A.pull (eY i)).comp (A.push f))
    (a : (NT0317univ37_v.app Y).ker) (aᵢ : ι → (NT0317univ37_v.app Y).ker)
    (hstar : unitPull NT0317univ37_v e₀Y a - a =
      ∑ i ∈ s, (unitPull NT0317univ37_v (eY i) (aᵢ i) - aᵢ i)) :
    ∃ (aBar : (NT0317univ37_v.app X).ker) (aBarᵢ : ι → (NT0317univ37_v.app X).ker)
        (y : (NT0317univ37_v.app X).ker),
      A.push f aBar.1 = a.1 ∧
      (∀ i, A.push f (aBarᵢ i).1 = (aᵢ i).1) ∧
      unitPull NT0317univ37_v (deckMor G f φ) y - y =
        unitPull NT0317univ37_v e₀X aBar - aBar -
          ∑ i ∈ s, (unitPull NT0317univ37_v (eX i) (aBarᵢ i) - aBarᵢ i) := by
  have hexact := hyp.1 X Y hX hY f x hunramified φ hφ
  obtain ⟨aBarVal, haBarUnit, haBar⟩ := hexact.2.2.2 a.1 a.2
  let aBar : (NT0317univ37_v.app X).ker := ⟨aBarVal, haBarUnit⟩
  have haBarᵢ_exists (i : ι) :
      ∃ z : A.obj X, NT0317univ37_v.app X z = 0 ∧ A.push f z = (aᵢ i).1 :=
    hexact.2.2.2 (aᵢ i).1 (aᵢ i).2
  choose aBarᵢVal haBarᵢUnit haBarᵢ using haBarᵢ_exists
  let aBarᵢ : ι → (NT0317univ37_v.app X).ker := fun i ↦ ⟨aBarᵢVal i, haBarᵢUnit i⟩
  let δ : (NT0317univ37_v.app X).ker :=
    unitPull NT0317univ37_v e₀X aBar - aBar -
      ∑ i ∈ s, (unitPull NT0317univ37_v (eX i) (aBarᵢ i) - aBarᵢ i)
  have hpushδ : A.push f δ.1 = 0 := by
    have hc₀ := DFunLike.congr_fun hcomm₀ aBar.1
    have hc (i : ι) := DFunLike.congr_fun (hcomm i) (aBarᵢ i).1
    have hδcoe : δ.1 =
        A.pull e₀X aBar.1 - aBar.1 -
          ∑ i ∈ s, (A.pull (eX i) (aBarᵢ i).1 - (aBarᵢ i).1) := by
      simp [δ, unitPull]
    rw [hδcoe]
    rw [map_sub, map_sub, map_sum]
    simp_rw [map_sub]
    simp only [AddMonoidHom.comp_apply] at hc₀ hc
    rw [hc₀, haBar]
    have hterm (i : ι) :
        A.push f (A.pull (eX i) (aBarᵢ i).1) - A.push f (aBarᵢ i).1 =
          A.pull (eY i) (aᵢ i).1 - (aᵢ i).1 := by
      rw [hc i, haBarᵢ i]
    simp_rw [hterm]
    have hstarVal := congrArg Subtype.val hstar
    have hstarVal' : A.pull e₀Y a.1 - a.1 =
        ∑ i ∈ s, (A.pull (eY i) (aᵢ i).1 - (aᵢ i).1) := by
      simpa [unitPull] using hstarVal
    rw [hstarVal', sub_self]
  have hdelta := (hexact.2.2.1 δ.1 δ.2).mp hpushδ
  obtain ⟨yVal, hyUnit, hy⟩ := hdelta
  let y : (NT0317univ37_v.app X).ker := ⟨yVal, hyUnit⟩
  refine ⟨aBar, aBarᵢ, y, haBar, ?_, ?_⟩
  · intro i
    exact haBarᵢ i
  · apply Subtype.ext
    exact hy

end

end NT0317FixedTowerUnitDescent


end NT0317Module37

/- Inlined from .workspace/tmp/NT0317PowerFixedCorrectedUnit.lean (NT0317PowerFixedCorrectedUnit). -/
section NT0317Module38
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: the corrected unit on an actual power-fixed stage

This specializes the finite fixed-tower calculation to the relative
unramified tower.  In particular, the norm-zero condition on the corrected
upper unit is proved inside `fixedTower_solution`; it is not an additional
hypothesis.
-/

namespace NT0317PowerFixedCorrectedUnit

noncomputable section

open scoped BigOperators
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ38_u NT0317univ38_v

variable {G : Type NT0317univ38_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem frobeniusMor_bijective
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (U : Stage G I H hIH) :
    Function.Bijective
      (frobeniusMor (G := G) I H hIH σ hσH U).1 := by
  let e := frobeniusMor (G := G) I H hIH σ hσH U
  let eInv := frobeniusMor (G := G) I H hIH σ⁻¹ (H.toSubgroup.inv_mem hσH) U
  have hleft : ∀ q, eInv.1 (e.1 q) = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
        change QuotientGroup.mk ((g * σ⁻¹) * (σ⁻¹)⁻¹) = QuotientGroup.mk g
        congr 1
        group
  have hright : ∀ q, e.1 (eInv.1 q) = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
        change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
        congr 1
        group
  exact ⟨fun a b hab => by
    rw [← hleft a, ← hleft b, hab], fun b => ⟨eInv.1 b, hright b⟩⟩

/-- The square consisting of a relative-stage projection and right
translation by the same element is cartesian. -/
private theorem frobeniusMor_cartesian
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσH : σ ∈ H.toSubgroup) :
    IsCartesianSq G
      (stageObj (G := G) I H hIH V) (stageObj (G := G) I H hIH U)
      (stageObj (G := G) I H hIH V) (stageObj (G := G) I H hIH U)
      (frobeniusMor (G := G) I H hIH σ hσH V)
      (stageMor (G := G) I H hIH hUV)
      (stageMor (G := G) I H hIH hUV)
      (frobeniusMor (G := G) I H hIH σ hσH U) := by
  constructor
  · intro w
    exact congrArg (fun e => e.1 w)
      (frobeniusMor_natural (G := G) I H hIH σ hσH hUV)
  · intro a b hab
    let eV := frobeniusMor (G := G) I H hIH σ hσH V
    let eU := frobeniusMor (G := G) I H hIH σ hσH U
    let eVInv := frobeniusMor (G := G) I H hIH σ⁻¹
      (H.toSubgroup.inv_mem hσH) V
    refine ⟨eVInv.1 a, ?_, ?_⟩
    · constructor
      · induction a using QuotientGroup.induction_on with
        | _ g =>
            change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
            congr 1
            group
      · apply (frobeniusMor_bijective I H hIH σ hσH U).1
        rw [← hab]
        have hinv :
            (frobeniusMor (G := G) I H hIH σ hσH V).1 (eVInv.1 a) = a := by
          induction a using QuotientGroup.induction_on with
          | _ g =>
              change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
              congr 1
              group
        have hnat := congrArg (fun e => e.1 (eVInv.1 a))
          (frobeniusMor_natural (G := G) I H hIH σ hσH hUV)
        change
          (stageMor (G := G) I H hIH hUV).1
              ((frobeniusMor (G := G) I H hIH σ hσH V).1 (eVInv.1 a)) =
            (frobeniusMor (G := G) I H hIH σ hσH U).1
              ((stageMor (G := G) I H hIH hUV).1 (eVInv.1 a)) at hnat
        rw [← hnat, hinv]
    · intro w hw
      apply (frobeniusMor_bijective I H hIH σ hσH V).1
      rw [hw.1]
      symm
      induction a using QuotientGroup.induction_on with
      | _ g =>
          change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
          congr 1
          group

/-- Mackey commutation for a relative-stage norm and any element of the
decomposition subgroup. -/
theorem push_stageMor_comp_pull_frobeniusMor
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G) (hσH : σ ∈ H.toSubgroup) :
    (A.push (stageMor (G := G) I H hIH hUV)).comp
        (A.pull (frobeniusMor (G := G) I H hIH σ hσH V)) =
      (A.pull (frobeniusMor (G := G) I H hIH σ hσH U)).comp
        (A.push (stageMor (G := G) I H hIH hUV)) := by
  exact A.mackey _ _ _ _
    (frobeniusMor_cartesian I H hIH hUV σ hσH)

/-- The actual power-fixed corrected-unit calculation on two stages of the
relative unramified tower.  All action/norm commutations are consequences of
the Mackey axiom.  The conclusion includes the norm lifts and the Frobenius
coboundary for their correction, with no assumed norm-zero premise. -/
theorem powerFixed_correctedUnit
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (H : OpenSubgroup G)
    {U V : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right}
    (hUV : U ≤ V)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (hσU : σ ∈ U.subgroup.toSubgroup)
    (hcyc : StageCyclic (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
      inf_le_right hUV σ hσU)
    {ι : Type NT0317univ38_v} (s : Finset ι)
    (τ : ι → G) (hτH : ∀ i, τ i ∈ H.toSubgroup)
    (a : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod val U)
    (aᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
      Zmod val U)
    (hstar :
      stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val σ hσH U a - a =
        ∑ i ∈ s,
          (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val (τ i) (hτH i) U (aᵢ i) - aᵢ i)) :
    ∃ (aBar : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val V)
      (aBarᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right Zmod val V)
      (y : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
        Zmod val V),
      A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right hUV) aBar.1 = a.1 ∧
      (∀ i, A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right hUV) (aBarᵢ i).1 = (aᵢ i).1) ∧
      stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val σ hσH V y - y =
        stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val σ hσH V aBar - aBar -
          ∑ i ∈ s,
            (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H
              inf_le_right Zmod val (τ i) (hτH i) V (aBarᵢ i) - aBarᵢ i) := by
  let I := dKernel G d hd ⊓ H.toSubgroup
  let f := stageMor (G := G) I H inf_le_right hUV
  let eσU := frobeniusMor (G := G) I H inf_le_right σ hσH U
  let eσV := frobeniusMor (G := G) I H inf_le_right σ hσH V
  let eτU : ι → (stageObj (G := G) I H inf_le_right U ⟶
      stageObj (G := G) I H inf_le_right U) :=
    fun i => frobeniusMor (G := G) I H inf_le_right (τ i) (hτH i) U
  let eτV : ι → (stageObj (G := G) I H inf_le_right V ⟶
      stageObj (G := G) I H inf_le_right V) :=
    fun i => frobeniusMor (G := G) I H inf_le_right (τ i) (hτH i) V
  have hconnU : IsConn G (stageObj (G := G) I H inf_le_right U) :=
    ModulationReciprocity.quotient_connected G U.subgroup
  have hconnV : IsConn G (stageObj (G := G) I H inf_le_right V) :=
    ModulationReciprocity.quotient_connected G V.subgroup
  have hunram : Unramified G d hd f (QuotientGroup.mk 1) :=
    stageMor_unramified d hd H hUV
  let φ := stageDeckGenerator (G := G) I H inf_le_right hUV σ hσU
  have hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k :=
    stageDeckGenerator_generates I H inf_le_right hUV σ hσU hcyc
  have heσ : deckMor G f φ = eσV :=
    deckMor_stageDeckGenerator I H inf_le_right hUV σ hσH hσU
  have hcommσ : (A.push f).comp (A.pull eσV) =
      (A.pull eσU).comp (A.push f) :=
    push_stageMor_comp_pull_frobeniusMor A I H inf_le_right hUV σ hσH
  have hcommτ : ∀ i, (A.push f).comp (A.pull (eτV i)) =
      (A.pull (eτU i)).comp (A.push f) := fun i =>
    push_stageMor_comp_pull_frobeniusMor A I H inf_le_right hUV (τ i) (hτH i)
  simpa [I, f, eσU, eσV, eτU, eτV, heσ,
    NT0317RelativeUnramifiedColimit.stageUnitFrobenius] using
    (NT0317FixedTowerUnitDescent.fixedTower_solution d hd Zmod A val hyp
      hconnV hconnU f (QuotientGroup.mk 1) hunram φ hφ s
      eσU eσV eτU eτV hcommσ hcommτ a aᵢ hstar)

end

end NT0317PowerFixedCorrectedUnit


end NT0317Module38

/- Inlined from .workspace/tmp/NT0317GlobalPowerStageAssembly.lean (NT0317GlobalPowerStageAssembly). -/
section NT0317Module39
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: global assembly of a power-fixed stage

The finite corrected-unit calculation needs one cyclic relative transition.
This file supplies it after placing three finite representatives on a common
relative stage.  Cyclicity is derived from the topological generation of the
coarse stage by Frobenius and inertia; it is not an extra hypothesis on the
chosen common refinement.
-/

namespace NT0317GlobalPowerStageAssembly

noncomputable section

open scoped BigOperators
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ39_u NT0317univ39_v

variable {G : Type NT0317univ39_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Three relative stages admit a single common refinement. -/
def commonStage₃
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (V₁ V₂ V₃ : Stage G I H hIH) : Stage G I H hIH :=
  Stage.sup (Stage.sup V₁ V₂) V₃

theorem le_commonStage₃_first
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (V₁ V₂ V₃ : Stage G I H hIH) :
    V₁ ≤ commonStage₃ I H hIH V₁ V₂ V₃ :=
  (Stage.le_sup_left V₁ V₂).trans (Stage.le_sup_left (Stage.sup V₁ V₂) V₃)

theorem le_commonStage₃_second
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (V₁ V₂ V₃ : Stage G I H hIH) :
    V₂ ≤ commonStage₃ I H hIH V₁ V₂ V₃ :=
  (Stage.le_sup_right V₁ V₂).trans (Stage.le_sup_left (Stage.sup V₁ V₂) V₃)

theorem le_commonStage₃_third
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (V₁ V₂ V₃ : Stage G I H hIH) :
    V₃ ≤ commonStage₃ I H hIH V₁ V₂ V₃ :=
  Stage.le_sup_right (Stage.sup V₁ V₂) V₃

/-- A common refinement still lies above a coarse stage if each input does. -/
theorem le_commonStage₃
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (U V₁ V₂ V₃ : Stage G I H hIH)
    (h₁ : U ≤ V₁) (h₂ : U ≤ V₂) (h₃ : U ≤ V₃) :
    U ≤ commonStage₃ I H hIH V₁ V₂ V₃ := by
  change
    ((V₁.subgroup.toSubgroup ⊓ V₂.subgroup.toSubgroup) ⊓
        V₃.subgroup.toSubgroup) ≤ U.subgroup.toSubgroup
  exact inf_le_of_left_le (inf_le_of_left_le h₁)

/-- If the coarse relative stage is generated by Frobenius and inertia, the
quotient by every finer relative stage is cyclic, generated by Frobenius. -/
theorem stageCyclic_of_generated
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (σ : G)
    (hgen : U.subgroup.toSubgroup =
      (Subgroup.zpowers σ ⊔ I).topologicalClosure) :
    StageCyclic (G := G) I H hIH hUV σ
      (by
        rw [hgen]
        exact Subgroup.le_topologicalClosure _
          (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))) := by
  letI := stage_subgroup_normal (G := G) I H hIH hUV
  exact NT0317CyclicCore.auxiliary_quotient_cyclic
    U.subgroup.toSubgroup V.subgroup.toSubgroup I σ hgen
      V.inertia_le hUV V.subgroup.isOpen

/-- Global finite-stage assembly for the corrected unit.  The three stages
may contain independently chosen representatives.  Their intersection is a
single stage carrying all representatives, and its cyclicity is proved from
the generated coarse stage before applying the finite `Hyp18` calculation. -/
theorem powerFixed_correctedUnit_on_commonStage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (H : OpenSubgroup G)
    (U V₁ V₂ V₃ : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right)
    (h₁ : U ≤ V₁) (h₂ : U ≤ V₂) (h₃ : U ≤ V₃)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    (hgen : U.subgroup.toSubgroup =
      (Subgroup.zpowers σ ⊔ (dKernel G d hd ⊓ H.toSubgroup)).topologicalClosure)
    {ι : Type NT0317univ39_v} (s : Finset ι)
    (τ : ι → G) (hτH : ∀ i, τ i ∈ H.toSubgroup)
    (a : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod val U)
    (aᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
      Zmod val U)
    (hstar :
      stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val σ hσH U a - a =
        ∑ i ∈ s,
          (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val (τ i) (hτH i) U (aᵢ i) - aᵢ i)) :
    let V := commonStage₃ (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right V₁ V₂ V₃
    ∃ (aBar : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H
          inf_le_right Zmod val V)
      (aBarᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right Zmod val V)
      (y : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
        Zmod val V),
      A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right (le_commonStage₃ _ _ _ U V₁ V₂ V₃ h₁ h₂ h₃)) aBar.1 = a.1 ∧
      (∀ i, A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right (le_commonStage₃ _ _ _ U V₁ V₂ V₃ h₁ h₂ h₃))
          (aBarᵢ i).1 = (aᵢ i).1) ∧
      stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val σ hσH V y - y =
        stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val σ hσH V aBar - aBar -
          ∑ i ∈ s,
            (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H
              inf_le_right Zmod val (τ i) (hτH i) V (aBarᵢ i) - aBarᵢ i) := by
  dsimp only
  let hUV := le_commonStage₃ (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
    U V₁ V₂ V₃ h₁ h₂ h₃
  have hσU : σ ∈ U.subgroup.toSubgroup := by
    rw [hgen]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
  have hcyc : StageCyclic (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
      inf_le_right hUV σ hσU :=
    stageCyclic_of_generated (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
      hUV σ hgen
  exact NT0317PowerFixedCorrectedUnit.powerFixed_correctedUnit
    d hd Zmod A val hyp H hUV σ hσH hσU hcyc s τ hτH a aᵢ hstar

end

end NT0317GlobalPowerStageAssembly


end NT0317Module39

/- Inlined from .workspace/tmp/NT0317UniversalNormRangeFinal.lean (NT0317UniversalNormRangeFinal). -/
section NT0317Module40
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: transport of the corrected finite-stage relation to the unit colimit

This is the interface between the global common-stage construction and the
universal norm-range argument.  The finite calculation produces a corrected
unit as a Frobenius coboundary at the common stage.  Here that identity is
transported through the canonical map to the relative unramified unit
colimit, while retaining the finite norm lifts which produced the correction.
-/

namespace NT0317UniversalNormRangeFinal

noncomputable section

open scoped BigOperators
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ40_u NT0317univ40_v

variable {G : Type NT0317univ40_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Every relative unit-colimit element is represented at a finite stage. -/
theorem unitColimit_exists_stage
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (z : UnitColimit A I H hIH Zmod val) :
    ∃ (U : Stage G I H hIH) (a : stageUnits A I H hIH Zmod val U),
      unitIncl A I H hIH Zmod val U a = z := by
  letI : DecidableEq (Stage G I H hIH) := Classical.decEq _
  exact Module.DirectLimit.exists_of z

/-- Equality of two units represented at one relative stage is witnessed on
a finite refinement.  This is the finite-stage extraction used after a
colimit Frobenius coboundary has been constructed. -/
theorem unitIncl_eq_refines
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (U : Stage G I H hIH) (a b : stageUnits A I H hIH Zmod val U)
    (h : unitIncl A I H hIH Zmod val U a =
      unitIncl A I H hIH Zmod val U b) :
    ∃ (V : Stage G I H hIH) (hUV : U ≤ V),
      unitTransition A I H hIH Zmod val hUV a =
        unitTransition A I H hIH Zmod val hUV b := by
  letI : DecidableEq (Stage G I H hIH) := Classical.decEq _
  letI : DirectedSystem
      (fun U => (stageUnits A I H hIH Zmod val U : Type NT0317univ40_u))
      (fun ⦃_ _⦄ h => ⇑(unitTransition A I H hIH Zmod val h).toNatLinearMap) :=
    unitTransitionSystem A I H hIH Zmod val
  exact Module.DirectLimit.exists_eq_of_of_eq h

/-- The corrected unit supplied by the global power-stage calculation is a
Frobenius coboundary in the relative unramified unit colimit.  The statement
also retains the norm lifts of all terms, since these are the data used by the
subsequent norm-range descent. -/
theorem correctedUnit_colimit_coboundary_on_commonStage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (H : OpenSubgroup G)
    (U V₁ V₂ V₃ : Stage G (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right)
    (h₁ : U ≤ V₁) (h₂ : U ≤ V₂) (h₃ : U ≤ V₃)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    (hgen : U.subgroup.toSubgroup =
      (Subgroup.zpowers σ ⊔ (dKernel G d hd ⊓ H.toSubgroup)).topologicalClosure)
    {ι : Type NT0317univ40_v} (s : Finset ι)
    (τ : ι → G) (hτH : ∀ i, τ i ∈ H.toSubgroup)
    (a : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod val U)
    (aᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
      Zmod val U)
    (hstar :
      stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
          Zmod val σ hσH U a - a =
        ∑ i ∈ s,
          (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val (τ i) (hτH i) U (aᵢ i) - aᵢ i)) :
    let V := NT0317GlobalPowerStageAssembly.commonStage₃
      (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right V₁ V₂ V₃
    let hUV := NT0317GlobalPowerStageAssembly.le_commonStage₃
      (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right U V₁ V₂ V₃ h₁ h₂ h₃
    ∃ (aBar : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H
          inf_le_right Zmod val V)
      (aBarᵢ : ι → stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right Zmod val V)
      (y : stageUnits A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
        Zmod val V),
      A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right hUV) aBar.1 = a.1 ∧
      (∀ i, A.push (stageMor (G := G) (dKernel G d hd ⊓ H.toSubgroup) H
        inf_le_right hUV) (aBarᵢ i).1 = (aᵢ i).1) ∧
      unitIncl A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right Zmod val V
          (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H
              inf_le_right Zmod val σ hσH V aBar - aBar -
            ∑ i ∈ s,
              (stageUnitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H
                inf_le_right Zmod val (τ i) (hτH i) V (aBarᵢ i) -
                  aBarᵢ i)) =
        unitColimitFrobenius A (dKernel G d hd ⊓ H.toSubgroup) H
            inf_le_right Zmod val σ hσH
            (unitIncl A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
              Zmod val V y) -
          unitIncl A (dKernel G d hd ⊓ H.toSubgroup) H inf_le_right
            Zmod val V y := by
  dsimp only
  obtain ⟨aBar, aBarᵢ, y, haBar, haBarᵢ, hy⟩ :=
    NT0317GlobalPowerStageAssembly.powerFixed_correctedUnit_on_commonStage
      d hd Zmod A val hyp H U V₁ V₂ V₃ h₁ h₂ h₃ σ hσH hgen
        s τ hτH a aᵢ hstar
  refine ⟨aBar, aBarᵢ, y, haBar, haBarᵢ, ?_⟩
  rw [unitColimitFrobenius_unitIncl, ← map_sub, hy]

end

end NT0317UniversalNormRangeFinal


end NT0317Module40

/- Inlined from .workspace/tmp/NT0317ActualUniversalNormDescentConstruction.lean (NT0317ActualUniversalNormDescentConstruction). -/
section NT0317Module41
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: finite extraction of a colimit Frobenius coboundary

The universal norm descent calculation produces an equality in the relative
unramified unit colimit.  This file extracts that equality on an actual finite
refinement and proves that its norm to the coarse Frobenius-fixed stage is
zero.  Thus the colimit statement gives a genuine finite norm-zero witness,
rather than merely an equality in an abstract direct limit.
-/

namespace NT0317ActualUniversalNormDescentConstruction

noncomputable section

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ41_u

variable {G : Type NT0317univ41_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Right translation by an element of a stage subgroup acts trivially on
that stage's quotient. -/
theorem frobeniusMor_eq_id_of_mem
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (U : Stage G I H hIH)
    (hσU : σ ∈ U.subgroup.toSubgroup) :
    frobeniusMor (G := G) I H hIH σ hσH U = 𝟙 _ := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      rw [frobeniusMor_mk]
      change QuotientGroup.mk (g * σ⁻¹) = QuotientGroup.mk g
      apply QuotientGroup.eq.mpr
      simpa using U.subgroup.toSubgroup.inv_mem hσU

/-- Consequently the stagewise Frobenius pullback is the identity. -/
theorem stageUnitFrobenius_eq_id_of_mem
    (A Zmod : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (U : Stage G I H hIH)
    (hσU : σ ∈ U.subgroup.toSubgroup) :
    stageUnitFrobenius A I H hIH Zmod v σ hσH U = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change A.pull (frobeniusMor (G := G) I H hIH σ hσH U) a.1 = a.1
  rw [frobeniusMor_eq_id_of_mem I H hIH σ hσH U hσU, A.pull_id]
  rfl

/-- A finite Frobenius coboundary has zero norm to every coarser stage on
which Frobenius is trivial. -/
theorem push_frobenius_sub_eq_zero
    (A Zmod : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    {U W : Stage G I H hIH} (hUW : U ≤ W)
    (hσU : σ ∈ U.subgroup.toSubgroup)
    (y : stageUnits A I H hIH Zmod v W) :
    A.push (stageMor (G := G) I H hIH hUW)
        ((stageUnitFrobenius A I H hIH Zmod v σ hσH W y - y).1) = 0 := by
  have hcomm := NT0317PowerFixedCorrectedUnit.push_stageMor_comp_pull_frobeniusMor
    A I H hIH hUW σ hσH
  have hσid := stageUnitFrobenius_eq_id_of_mem A Zmod v I H hIH
    σ hσH U hσU
  have hcomm_apply := DFunLike.congr_fun hcomm y.1
  change A.push (stageMor (G := G) I H hIH hUW)
      (A.pull (frobeniusMor (G := G) I H hIH σ hσH W) y.1) =
    A.pull (frobeniusMor (G := G) I H hIH σ hσH U)
      (A.push (stageMor (G := G) I H hIH hUW) y.1) at hcomm_apply
  change A.push (stageMor (G := G) I H hIH hUW)
      (A.pull (frobeniusMor (G := G) I H hIH σ hσH W) y.1 - y.1) = 0
  rw [map_sub, hcomm_apply]
  have hmor := frobeniusMor_eq_id_of_mem I H hIH σ hσH U hσU
  rw [hmor, A.pull_id]
  exact sub_self _

/-- Extract a colimit coboundary at a finite common refinement and prove
that the extracted corrected unit has zero norm to the coarse stage.

This is the actual finite witness required before applying the finite
`Hyp18` exactness and norm-to-base descent machinery. -/
theorem exists_finite_normZero_of_colimit_coboundary
    (A Zmod : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V)
    (hσU : σ ∈ U.subgroup.toSubgroup)
    (delta y : stageUnits A I H hIH Zmod v V)
    (hcol : unitIncl A I H hIH Zmod v V delta =
      unitColimitFrobenius A I H hIH Zmod v σ hσH
          (unitIncl A I H hIH Zmod v V y) -
        unitIncl A I H hIH Zmod v V y) :
    ∃ (W : Stage G I H hIH) (hVW : V ≤ W),
      unitTransition A I H hIH Zmod v hVW delta =
        stageUnitFrobenius A I H hIH Zmod v σ hσH W
            (unitTransition A I H hIH Zmod v hVW y) -
          unitTransition A I H hIH Zmod v hVW y ∧
      A.push (stageMor (G := G) I H hIH (hUV.trans hVW))
        ((unitTransition A I H hIH Zmod v hVW delta).1) = 0 := by
  rw [unitColimitFrobenius_unitIncl, ← map_sub] at hcol
  obtain ⟨W, hVW, hW⟩ :=
    NT0317UniversalNormRangeFinal.unitIncl_eq_refines
      Zmod A v I H hIH V delta
        (stageUnitFrobenius A I H hIH Zmod v σ hσH V y - y) hcol
  refine ⟨W, hVW, ?_, ?_⟩
  · rw [hW, map_sub]
    have hnat := DFunLike.congr_fun
      (stageUnitFrobenius_natural A I H hIH Zmod v σ hσH hVW) y
    exact congrArg (fun z => z - unitTransition A I H hIH Zmod v hVW y)
      hnat.symm
  · rw [hW, map_sub]
    have hnat := DFunLike.congr_fun
      (stageUnitFrobenius_natural A I H hIH Zmod v σ hσH hVW) y
    have hnat' := congrArg Subtype.val hnat
    change
      (stageUnitFrobenius A I H hIH Zmod v σ hσH W
        (unitTransition A I H hIH Zmod v hVW y)).1 =
      (unitTransition A I H hIH Zmod v hVW
        (stageUnitFrobenius A I H hIH Zmod v σ hσH V y)).1 at hnat'
    change A.push (stageMor (G := G) I H hIH (hUV.trans hVW))
      ((unitTransition A I H hIH Zmod v hVW
        (stageUnitFrobenius A I H hIH Zmod v σ hσH V y)).1 -
        (unitTransition A I H hIH Zmod v hVW y).1) = 0
    rw [← hnat']
    exact push_frobenius_sub_eq_zero A Zmod v I H hIH σ hσH
      (hUV.trans hVW) hσU
        (unitTransition A I H hIH Zmod v hVW y)

end

end NT0317ActualUniversalNormDescentConstruction


end NT0317Module41

/- Inlined from .workspace/tmp/NT0317SourceInertiaFrobeniusNorm.lean (NT0317SourceInertiaFrobeniusNorm). -/
section NT0317Module42
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317SourceInertiaFrobeniusNorm

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit
open NT0317RelativeStagesOverSourceInertiaConstruct

universe NT0317univ42_u
variable {G : Type NT0317univ42_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A relative Frobenius coboundary has zero push to the original target
whenever Frobenius belongs to the pinned subgroup. The relevant relative
stage is based on source inertia, so its map to the target factors through
`X`, even if the pinned subgroup is not normal in the ambient group. -/
theorem source_inertia_frobenius_difference_push_zero
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (σ : G) (hσ : σ ∈ S.toSubgroup)
    (W : Stage G (inertiaSub G d hd x) S hIS)
    (hUW : sourceStage d hd f hf x S hS hIS ≤ W)
    (a : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS W)) :
    A.push (stageMor (G := G) (inertiaSub G d hd x) S hIS
      ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
        sourceStage d hd f hf x S hS hIS from
          (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW) ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS)
      (A.pull (frobeniusMor (G := G) (inertiaSub G d hd x) S hIS σ hσ W) a - a) = 0 := by
  let P := pinnedStage (inertiaSub G d hd x) S hIS
  let hPW : P ≤ W :=
    (show P ≤ sourceStage d hd f hf x S hS hIS from
      (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW
  let q := stageMor (G := G) (inertiaSub G d hd x) S hIS hPW
  let t := quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS
  have hzero : A.push q
      (A.pull (frobeniusMor (G := G) (inertiaSub G d hd x) S hIS σ hσ W) a - a) = 0 := by
    have hcomm := NT0317PowerFixedCorrectedUnit.push_stageMor_comp_pull_frobeniusMor
      A (inertiaSub G d hd x) S hIS hPW σ hσ
    have hcomm_apply := DFunLike.congr_fun hcomm a
    change A.push q
        (A.pull (frobeniusMor (G := G) (inertiaSub G d hd x) S hIS σ hσ W) a - a) = 0
    rw [map_sub]
    change A.push q (A.pull _ a) - A.push q a = 0
    change A.push q (A.pull _ a) = A.pull _ (A.push q a) at hcomm_apply
    rw [hcomm_apply]
    have hid := NT0317ActualUniversalNormDescentConstruction.frobeniusMor_eq_id_of_mem
      (inertiaSub G d hd x) S hIS σ hσ P hσ
    rw [hid, A.pull_id]
    exact sub_self _
  change A.push (q ≫ t)
      (A.pull (frobeniusMor (G := G) (inertiaSub G d hd x) S hIS σ hσ W) a - a) = 0
  rw [A.push_comp]
  change A.push t (A.push q _) = 0
  rw [hzero]
  exact map_zero _

/-- At a source-inertia refinement, two representatives that differ by a
Frobenius coboundary give the same class in the original norm quotient. -/
theorem source_inertia_frobenius_related_push_classes_eq
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (σ : G) (hσ : σ ∈ S.toSubgroup)
    (W : Stage G (inertiaSub G d hd x) S hIS)
    (hUW : sourceStage d hd f hf x S hS hIS ≤ W)
    (a b z : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS W))
    (hab : a - b =
      A.pull (frobeniusMor (G := G) (inertiaSub G d hd x) S hIS σ hσ W) z - z) :
    let q := stageMor (G := G) (inertiaSub G d hd x) S hIS
      ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
        sourceStage d hd f hf x S hS hIS from
          (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW) ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS
    (QuotientAddGroup.mk (A.push q a) : A.obj Y ⧸ (A.push f).range) =
      QuotientAddGroup.mk (A.push q b) := by
  dsimp only
  let q := stageMor (G := G) (inertiaSub G d hd x) S hIS
      ((show pinnedStage (inertiaSub G d hd x) S hIS ≤
        sourceStage d hd f hf x S hS hIS from
          (sourceStage d hd f hf x S hS hIS).subgroup_le).trans hUW) ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS
  have hzero := source_inertia_frobenius_difference_push_zero
    A d hd f hf x S hS hIS σ hσ W hUW z
  have hpush : A.push q a - A.push q b = 0 := by
    rw [← map_sub, hab]
    exact hzero
  have heq : A.push q a = A.push q b := sub_eq_zero.mp hpush
  rw [heq]

end NT0317SourceInertiaFrobeniusNorm


end NT0317Module42

/- Inlined from .workspace/tmp/NT0317CommonFinitePrimeRepresentative.lean (NT0317CommonFinitePrimeRepresentative). -/
section NT0317Module43
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Common finite representatives for three classes in the tower over source inertia. -/

namespace NT0317CommonFinitePrimeRepresentative

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit
open NT0317RelativeStagesOverSourceInertiaConstruct

universe NT0317univ43_u
variable {G : Type NT0317univ43_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Three elements of the source-inertia colimit have representatives at a
single finite stage refining the pointed source cover. -/
theorem three_classes_common_source_stage
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (c₁ c₂ c₃ : Colimit A (inertiaSub G d hd x) S hIS) :
    ∃ (W : Stage G (inertiaSub G d hd x) S hIS)
      (hUW : sourceStage d hd f hf x S hS hIS ≤ W)
      (a₁ a₂ a₃ : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS W)),
      incl A (inertiaSub G d hd x) S hIS W a₁ = c₁ ∧
      incl A (inertiaSub G d hd x) S hIS W a₂ = c₂ ∧
      incl A (inertiaSub G d hd x) S hIS W a₃ = c₃ := by
  let I := inertiaSub G d hd x
  let U := sourceStage d hd f hf x S hS hIS
  obtain ⟨W₁, a₁, h₁⟩ : ∃ W₁ : Stage G I S hIS,
      ∃ a₁ : A.obj (stageObj (G := G) I S hIS W₁),
        incl A I S hIS W₁ a₁ = c₁ := by
    letI : DecidableEq (Stage G I S hIS) := Classical.decEq _
    exact Module.DirectLimit.exists_of c₁
  obtain ⟨W₂, a₂, h₂⟩ : ∃ W₂ : Stage G I S hIS,
      ∃ a₂ : A.obj (stageObj (G := G) I S hIS W₂),
        incl A I S hIS W₂ a₂ = c₂ := by
    letI : DecidableEq (Stage G I S hIS) := Classical.decEq _
    exact Module.DirectLimit.exists_of c₂
  obtain ⟨W₃, a₃, h₃⟩ : ∃ W₃ : Stage G I S hIS,
      ∃ a₃ : A.obj (stageObj (G := G) I S hIS W₃),
        incl A I S hIS W₃ a₃ = c₃ := by
    letI : DecidableEq (Stage G I S hIS) := Classical.decEq _
    exact Module.DirectLimit.exists_of c₃
  let W := Stage.sup (Stage.sup (Stage.sup U W₁) W₂) W₃
  have hUW : U ≤ W :=
    ((Stage.le_sup_left U W₁).trans
      (Stage.le_sup_left (Stage.sup U W₁) W₂)).trans
        (Stage.le_sup_left (Stage.sup (Stage.sup U W₁) W₂) W₃)
  have hW₁ : W₁ ≤ W :=
    ((Stage.le_sup_right U W₁).trans
      (Stage.le_sup_left (Stage.sup U W₁) W₂)).trans
        (Stage.le_sup_left (Stage.sup (Stage.sup U W₁) W₂) W₃)
  have hW₂ : W₂ ≤ W :=
    (Stage.le_sup_right (Stage.sup U W₁) W₂).trans
      (Stage.le_sup_left (Stage.sup (Stage.sup U W₁) W₂) W₃)
  have hW₃ : W₃ ≤ W :=
    Stage.le_sup_right (Stage.sup (Stage.sup U W₁) W₂) W₃
  refine ⟨W, hUW, transition (G := G) A I S hIS hW₁ a₁,
    transition (G := G) A I S hIS hW₂ a₂,
    transition (G := G) A I S hIS hW₃ a₃, ?_, ?_, ?_⟩
  · rw [incl_transition, h₁]
  · rw [incl_transition, h₂]
  · rw [incl_transition, h₃]

/-- A particular pinned prime and two further colimit classes can be put
on one finite source stage without changing which pinned prime was chosen.
The pullback of the prime is retained as an explicit transition image. -/
theorem pinned_prime_and_two_classes_common_source_stage
    (A : GModulation G)
    (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (π : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS
      (pinnedStage (inertiaSub G d hd x) S hIS)))
    (c₂ c₃ : Colimit A (inertiaSub G d hd x) S hIS) :
    ∃ (W : Stage G (inertiaSub G d hd x) S hIS)
      (hUW : sourceStage d hd f hf x S hS hIS ≤ W)
      (hPW : pinnedStage (inertiaSub G d hd x) S hIS ≤ W)
      (a₂ a₃ : A.obj (stageObj (G := G) (inertiaSub G d hd x) S hIS W)),
      incl A (inertiaSub G d hd x) S hIS W
        (transition (G := G) A (inertiaSub G d hd x) S hIS hPW π) =
          incl A (inertiaSub G d hd x) S hIS
            (pinnedStage (inertiaSub G d hd x) S hIS) π ∧
      incl A (inertiaSub G d hd x) S hIS W a₂ = c₂ ∧
      incl A (inertiaSub G d hd x) S hIS W a₃ = c₃ := by
  let I := inertiaSub G d hd x
  let U := sourceStage d hd f hf x S hS hIS
  obtain ⟨W₂, a₂, h₂⟩ : ∃ W₂ : Stage G I S hIS,
      ∃ a₂ : A.obj (stageObj (G := G) I S hIS W₂),
        incl A I S hIS W₂ a₂ = c₂ := by
    letI : DecidableEq (Stage G I S hIS) := Classical.decEq _
    exact Module.DirectLimit.exists_of c₂
  obtain ⟨W₃, a₃, h₃⟩ : ∃ W₃ : Stage G I S hIS,
      ∃ a₃ : A.obj (stageObj (G := G) I S hIS W₃),
        incl A I S hIS W₃ a₃ = c₃ := by
    letI : DecidableEq (Stage G I S hIS) := Classical.decEq _
    exact Module.DirectLimit.exists_of c₃
  let W := Stage.sup (Stage.sup U W₂) W₃
  have hUW : U ≤ W :=
    (Stage.le_sup_left U W₂).trans
      (Stage.le_sup_left (Stage.sup U W₂) W₃)
  have hPU : pinnedStage I S hIS ≤ U := U.subgroup_le
  have hPW : pinnedStage I S hIS ≤ W := hPU.trans hUW
  have hW₂ : W₂ ≤ W :=
    (Stage.le_sup_right U W₂).trans
      (Stage.le_sup_left (Stage.sup U W₂) W₃)
  have hW₃ : W₃ ≤ W := Stage.le_sup_right (Stage.sup U W₂) W₃
  refine ⟨W, hUW, hPW, transition (G := G) A I S hIS hW₂ a₂,
    transition (G := G) A I S hIS hW₃ a₃, ?_, ?_, ?_⟩
  · exact incl_transition A I S hIS hPW π
  · rw [incl_transition, h₂]
  · rw [incl_transition, h₃]

end NT0317CommonFinitePrimeRepresentative


end NT0317Module43

/- Inlined from .workspace/tmp/NT0317PrimeFixed.lean (NT0317PrimeFixed). -/
section NT0317Module44
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option maxHeartbeats 800000
namespace NT0317PrimeFixed
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ44_u
variable (G : Type NT0317univ44_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem auxiliary_prime_independent
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S W : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hWS : W.toSubgroup = S.toSubgroup ⊓ MulAction.stabilizer G x)
    (t : quotObj G W.toSubgroup W.isOpen ⟶ quotObj G S.toSubgroup S.isOpen)
    (ht : t = NT0317DeckGen.cosetProj G S W (by rw [hWS]; exact inf_le_left))
    (NT0317univ44_u : quotObj G W.toSubgroup W.isOpen ⟶ X)
    (q : quotObj G S.toSubgroup S.isOpen ⟶ Y)
    (hcomm : t ≫ q = NT0317univ44_u ≫ f)
    (hunram : Unramified G d hd t (QuotientGroup.mk 1))
    (φ : ↥(deck G t)) (hφ : ∀ ε : ↥(deck G t), ∃ k : ℕ, ε = φ ^ k)
    (π π' : A.obj (quotObj G S.toSubgroup S.isOpen))
    (hπ : ιZ _ (quotient_connected G S) (v.app _ π) = 1)
    (hπ' : ιZ _ (quotient_connected G S) (v.app _ π') = 1) :
    (QuotientAddGroup.mk (A.push q π) : A.obj Y ⧸ (A.push f).range) =
      QuotientAddGroup.mk (A.push q π') := by
  exact NT0317Valuation.prime_choice_independent_of_unramified_common_cover
    G d hd Zmod ιZ A v hyp (quotient_connected G W) (quotient_connected G S)
      t NT0317univ44_u q f hcomm (QuotientGroup.mk 1) hunram φ hφ π π' hπ hπ'

end NT0317PrimeFixed


end NT0317Module44

/- Inlined from .workspace/tmp/NT0317AuxData.lean (NT0317AuxData). -/
section NT0317Module45
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option maxHeartbeats 1000000
namespace NT0317AuxData
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ45_u
variable (G : Type NT0317univ45_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

structure PositiveAuxData
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (σ : G) where
  S : OpenSubgroup G
  hS : S.toSubgroup =
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
  le_base : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)
  W : OpenSubgroup G
  hW : W.toSubgroup = S.toSubgroup ⊓ MulAction.stabilizer G x
  t : quotObj G W.toSubgroup W.isOpen ⟶ quotObj G S.toSubgroup S.isOpen
  sourceMap : quotObj G W.toSubgroup W.isOpen ⟶ X
  q : quotObj G S.toSubgroup S.isOpen ⟶ Y
  comm : t ≫ q = sourceMap ≫ f
  unramified : Unramified G d hd t (QuotientGroup.mk 1)
  phi : ↥(deck G t)
  phi_generates : ∀ e : ↥(deck G t), ∃ k : ℕ, e = phi ^ k
  prime : A.obj (quotObj G S.toSubgroup S.isOpen)
  prime_val : ιZ _ (quotient_connected G S) (v.app _ prime) = 1

noncomputable def makePositiveAuxData
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    PositiveAuxData G d hd Zmod A v ιZ f x σ := by
  let hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj f x σ hσ n hn hdσ
  let S : OpenSubgroup G :=
    ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩
  let W := NT0317Valuation.intersectionOpenSubgroup G S x
  have hWS : W.toSubgroup ≤ S.toSubgroup := inf_le_left
  let t := NT0317DeckGen.cosetProj G S W hWS
  let NT0317univ45_u := quotientPointMor G W.toSubgroup W.isOpen x inf_le_right
  have hSbase : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x) := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr hσ
      · intro g hg
        apply MulAction.mem_stabilizer_iff.mpr
        rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg.2)]
    · exact Subgroup.isClosed_of_isOpen _ (Y.cont (f.1 x))
  let q := quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hSbase
  have hcomm : t ≫ q = NT0317univ45_u ≫ f := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change g • f.1 x = f.1 (g • x)
      exact (f.2 g x).symm
  have hunram : Unramified G d hd t (QuotientGroup.mk 1) := by
    dsimp only [Unramified, ramIdx]
    apply Subgroup.relIndex_eq_one.mpr
    intro g hg
    change d g = 0 ∧ g ∈ MulAction.stabilizer G
      (QuotientGroup.mk 1 : G ⧸ W.toSubgroup)
    have hdg : d g = 0 := hg.1
    have htg : t.1 (QuotientGroup.mk 1) =
        (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) := by rfl
    have hgS : g ∈ S.toSubgroup := by
      have hgst : g ∈ MulAction.stabilizer G (t.1 (QuotientGroup.mk 1)) := hg.2
      rw [htg] at hgst
      change (QuotientGroup.mk (g * 1) : G ⧸ S.toSubgroup) =
        QuotientGroup.mk 1 at hgst
      simp only [mul_one] at hgst
      have hi := QuotientGroup.eq.mp hgst
      have hi' := S.toSubgroup.inv_mem hi
      simpa using hi' 
    rw [MulAction.stabilizer_quotient]
    exact ⟨hdg, ⟨hgS,
      NT0317Kernel.kernel_inter_auxiliary_le_stabilizer
        G d hd hd_cont hd_surj f hf x σ hσ n hn hdσ ⟨hdg, hgS⟩⟩⟩
  letI : (W.toSubgroup.subgroupOf S.toSubgroup).Normal := by
    rw [Subgroup.normal_subgroupOf_iff hWS]
    intro a b ha hb
    refine ⟨S.toSubgroup.mul_mem (S.toSubgroup.mul_mem hb ha.1)
      (S.toSubgroup.inv_mem hb), ?_⟩
    have hn := NT0317Prereqs.stabilizer_normal_of_galois G f hf x
    have hc := hn.conj_mem
      (⟨a, hSbase (hWS ha)⟩ : MulAction.stabilizer G (f.1 x)) ha.2
      (⟨b, hSbase hb⟩ : MulAction.stabilizer G (f.1 x))
    simpa [Subgroup.mem_subgroupOf] using hc
  have hσS : σ ∈ S.toSubgroup :=
    Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
  let φ := NT0317DeckGen.deckGenerator G S W hWS σ hσS
  have hI_le_W : inertiaSub G d hd x ≤ W.toSubgroup := by
    intro g hg
    exact ⟨Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right hg), hg.2⟩
  have hcycQ := NT0317CyclicCore.auxiliary_quotient_cyclic
    S.toSubgroup W.toSubgroup (inertiaSub G d hd x) σ rfl hI_le_W inf_le_left W.isOpen
  have hφ : ∀ e : ↥(deck G t), ∃ k : ℕ, e = φ ^ k :=
    NT0317DeckGen.deckGenerator_generates G S W hWS σ hσS hcycQ
  let hex := NT0317Prereqs.prime_exists G d hd Zmod ιZ hZ A v hv S
  let π := Classical.choose hex
  have hπ := Classical.choose_spec hex
  exact {
    S := S
    hS := rfl
    le_base := hSbase
    W := W
    hW := rfl
    t := t
    sourceMap := NT0317univ45_u
    q := q
    comm := hcomm
    unramified := hunram
    phi := φ
    phi_generates := hφ
    prime := π
    prime_val := hπ }

end NT0317AuxData


end NT0317Module45

/- Inlined from .workspace/tmp/NT0317ActualRamificationPrimeNormalization.lean (NT0317ActualRamificationPrimeNormalization). -/
section NT0317Module46
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
The valuation of an actual prime representative after pullback to a common
source-inertia stage.  The ramification index is retained explicitly.
-/

namespace NT0317ActualRamificationPrimeNormalization

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit
open NT0317RelativeStagesOverSourceInertiaConstruct
open ModulationReciprocity

universe NT0317univ46_u

variable {G : Type NT0317univ46_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Pulling a valuation-one representative to a finite refinement gives the
ramification index as its valuation. -/
theorem valuation_pulled_prime
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (π : A.obj Y)
    (hπ : ιZ Y hY (v.app Y π) = 1) :
    ιZ X hX (v.app X (A.pull f π)) =
      (ramIdx G d hd f x : ZHatModel) := by
  have hn := congrArg (fun q => q π) (v.natural_pull f)
  simp only [AddMonoidHom.comp_apply] at hn
  rw [hn, (hZ X Y hX hY f x).1, hπ]
  simp

/-- The same calculation for a source-inertia stage.  This is the actual
valuation of the pinned prime on a common finite refinement. -/
theorem valuation_pinned_prime_at_stage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (S : OpenSubgroup G) (hIS : I ≤ S.toSubgroup)
    (W : Stage G I S hIS)
    (hPW : pinnedStage I S hIS ≤ W)
    (π : A.obj (stageObj (G := G) I S hIS (pinnedStage I S hIS)))
    (hπ : ιZ _ (quotient_connected G S) (v.app _ π) = 1) :
    ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (stageMor (G := G) I S hIS hPW) π)) =
      (ramIdx G d hd (stageMor (G := G) I S hIS hPW)
        (QuotientGroup.mk 1) : ZHatModel) := by
  exact valuation_pulled_prime d hd Zmod ιZ hZ A v
    (quotient_connected G W.subgroup) (quotient_connected G S)
    (stageMor (G := G) I S hIS hPW) (QuotientGroup.mk 1) π hπ

/-- If the pinned subgroup has exactly the source inertia, all stages over
that inertia remain unramified over the pinned stage. -/
theorem stageMor_unramified_of_pinned_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (I : Subgroup G) (S : OpenSubgroup G) (hIS : I ≤ S.toSubgroup)
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (W : Stage G I S hIS)
    (hPW : pinnedStage I S hIS ≤ W) :
    Unramified G d hd (stageMor (G := G) I S hIS hPW)
      (QuotientGroup.mk 1) := by
  unfold Unramified ramIdx
  apply Subgroup.relIndex_eq_one.mpr
  intro g hg
  have hgS : g ∈ S.toSubgroup := by
    have hgs := hg.2
    rw [stageMor_mk] at hgs
    change g ∈ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) at hgs
    rw [MulAction.stabilizer_quotient] at hgs
    exact hgs
  have hgI : g ∈ I := by
    rw [← hSI]
    exact ⟨hg.1, hgS⟩
  change d g = 0 ∧ g ∈ MulAction.stabilizer G
    (QuotientGroup.mk 1 : G ⧸ W.subgroup.toSubgroup)
  refine ⟨hg.1, ?_⟩
  rw [MulAction.stabilizer_quotient]
  exact W.inertia_le hgI

/-- A practical form using the source stabilizer containment already proved
for Neukirch's auxiliary subgroup. -/
theorem sourceStage_unramified_of_kernel_containment
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier)
    (S : OpenSubgroup G)
    (hIS : inertiaSub G d hd x ≤ S.toSubgroup)
    (hker : dKernel G d hd ⊓ S.toSubgroup ≤ MulAction.stabilizer G x)
    (W : Stage G (inertiaSub G d hd x) S hIS)
    (hPW : pinnedStage (inertiaSub G d hd x) S hIS ≤ W) :
    Unramified G d hd
      (stageMor (G := G) (inertiaSub G d hd x) S hIS hPW)
      (QuotientGroup.mk 1) := by
  have hSI : dKernel G d hd ⊓ S.toSubgroup = inertiaSub G d hd x := by
    apply le_antisymm
    · intro g hg
      exact ⟨hg.1, hker hg⟩
    · intro g hg
      exact ⟨hg.1, hIS hg⟩
  exact stageMor_unramified_of_pinned_inertia d hd
    (inertiaSub G d hd x) S hIS hSI W hPW

/-- The unramified auxiliary cover already records the kernel containment
needed for all source-inertia refinements. -/
theorem auxiliary_kernel_containment
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (σ : G)
    (aux : NT0317AuxData.PositiveAuxData G d hd Zmod A v ιZ f x σ)
    (ht : aux.t.1 (QuotientGroup.mk 1 : G ⧸ aux.W.toSubgroup) =
      (QuotientGroup.mk 1 : G ⧸ aux.S.toSubgroup)) :
    dKernel G d hd ⊓ aux.S.toSubgroup ≤ MulAction.stabilizer G x := by
  intro g hg
  have hgAux : g ∈ dKernel G d hd ⊓
      MulAction.stabilizer G (aux.t.1 (QuotientGroup.mk 1)) := by
    refine ⟨hg.1, ?_⟩
    rw [ht]
    change g ∈ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ aux.S.toSubgroup)
    rw [MulAction.stabilizer_quotient]
    exact hg.2
  have hindex := Subgroup.relIndex_eq_one.mp aux.unramified
  have hgW := (hindex hgAux).2
  change g ∈ MulAction.stabilizer G
    (QuotientGroup.mk 1 : G ⧸ aux.W.toSubgroup) at hgW
  rw [MulAction.stabilizer_quotient, aux.hW] at hgW
  exact hgW.2

/-- The pulled pinned prime retains valuation one at every finite stage
when its pinned subgroup has source inertia. -/
theorem valuation_pinned_prime_eq_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (S : OpenSubgroup G) (hIS : I ≤ S.toSubgroup)
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (W : Stage G I S hIS)
    (hPW : pinnedStage I S hIS ≤ W)
    (π : A.obj (stageObj (G := G) I S hIS (pinnedStage I S hIS)))
    (hπ : ιZ _ (quotient_connected G S) (v.app _ π) = 1) :
    ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (stageMor (G := G) I S hIS hPW) π)) = 1 := by
  rw [valuation_pinned_prime_at_stage d hd Zmod ιZ hZ A v I S hIS W hPW π hπ]
  rw [show ramIdx G d hd (stageMor (G := G) I S hIS hPW)
    (QuotientGroup.mk 1) = 1 from
      stageMor_unramified_of_pinned_inertia d hd I S hIS hSI W hPW]
  rfl

/-- In the positive-degree auxiliary construction, the pinned prime remains
valuation one on every common finite source-inertia stage. -/
theorem auxiliary_prime_val_at_stage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ : G)
    (aux : NT0317AuxData.PositiveAuxData G d hd Zmod A v ιZ f x σ)
    (hker : dKernel G d hd ⊓ aux.S.toSubgroup ≤ MulAction.stabilizer G x)
    (hIS : inertiaSub G d hd x ≤ aux.S.toSubgroup)
    (W : Stage G (inertiaSub G d hd x) aux.S hIS)
    (hPW : pinnedStage (inertiaSub G d hd x) aux.S hIS ≤ W) :
    ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (stageMor (G := G)
        (inertiaSub G d hd x) aux.S hIS hPW) aux.prime)) = 1 := by
  apply valuation_pinned_prime_eq_one d hd Zmod ιZ hZ A v
    (inertiaSub G d hd x) aux.S hIS
  · apply le_antisymm
    · intro g hg
      exact ⟨hg.1, hker hg⟩
    · intro g hg
      exact ⟨hg.1, hIS hg⟩
  · exact aux.prime_val

end NT0317ActualRamificationPrimeNormalization


end NT0317Module46

/- Inlined from .workspace/tmp/NT0317AmbientSourceInertiaStages.lean (NT0317AmbientSourceInertiaStages). -/
section NT0317Module47
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Normal refinements of arbitrary pinned covers inside one source-inertia tower. -/

namespace NT0317AmbientSourceInertiaStages

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ47_u

variable {G : Type NT0317univ47_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def normalCoreStage
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    Stage G I H hIH := by
  let J : Subgroup H.toSubgroup := S.toSubgroup.subgroupOf H.toSubgroup
  have hJopen : IsOpen (J : Set H.toSubgroup) := by
    change IsOpen (Subtype.val ⁻¹' (S.toSubgroup : Set G))
    exact S.isOpen.preimage continuous_subtype_val
  letI : CompactSpace H.toSubgroup :=
    isCompact_iff_compactSpace.mp H.isClosed.isCompact
  letI : J.FiniteIndex := by
    haveI : Finite (H.toSubgroup ⧸ J) :=
      Subgroup.quotient_finite_of_isOpen J hJopen
    exact Subgroup.finiteIndex_of_finite_quotient
  have hCoreOpen : IsOpen (J.normalCore : Set H.toSubgroup) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex J.normalCore
      (J.normalCore_isClosed (J.isClosed_of_isOpen hJopen))
  let C : Subgroup G := J.normalCore.map H.toSubgroup.subtype
  have hCopen : IsOpen (C : Set G) := by
    have hCeq : (C : Set G) = Subtype.val '' (J.normalCore : Set H.toSubgroup) := rfl
    rw [hCeq]
    exact (H.isOpen.isOpenMap_subtype_val _ hCoreOpen)
  refine {
    subgroup := ⟨C, hCopen⟩
    inertia_le := ?_
    subgroup_le := ?_
    normalized := ?_ }
  · intro g hg
    have hIcore : I.subgroupOf H.toSubgroup ≤ J.normalCore := by
      apply Subgroup.normal_le_normalCore.mpr
      intro z hz
      exact hIS hz
    exact ⟨⟨g, hIH hg⟩, hIcore hg, rfl⟩
  · intro g hg
    obtain ⟨z, _, rfl⟩ := hg
    exact z.2
  · intro g hg s
    constructor
    · intro hs
      obtain ⟨z, hz, rfl⟩ := hs
      let gH : H.toSubgroup := ⟨g, hg⟩
      haveI : J.normalCore.Normal := inferInstance
      exact ⟨gH * z * gH⁻¹, (inferInstance : J.normalCore.Normal).conj_mem z hz gH, rfl⟩
    · intro hs
      obtain ⟨z, hz, heq⟩ := hs
      let gH : H.toSubgroup := ⟨g, hg⟩
      have hsH : s ∈ H.toSubgroup := by
        have hzG : g * s * g⁻¹ ∈ H.toSubgroup := heq ▸ z.2
        have h := H.toSubgroup.mul_mem
          (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem hg) hzG) hg
        convert h using 1 <;> group
      let sH : H.toSubgroup := ⟨s, hsH⟩
      have hzEq : z = gH * sH * gH⁻¹ := Subtype.ext heq
      have hsCore : sH ∈ J.normalCore := by
        haveI : J.normalCore.Normal := inferInstance
        have hh := (inferInstance : J.normalCore.Normal).conj_mem z hz gH⁻¹
        rw [hzEq] at hh
        convert hh using 1 <;> group
      exact ⟨sH, hsCore, rfl⟩

theorem normalCoreStage_le_pinned
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    (normalCoreStage I H S hIH hIS).subgroup.toSubgroup ≤ S.toSubgroup := by
  intro g hg
  change g ∈ (Subgroup.map H.toSubgroup.subtype
    ((S.toSubgroup.subgroupOf H.toSubgroup).normalCore)) at hg
  obtain ⟨z, hz, rfl⟩ := hg
  exact (Subgroup.normalCore_le _ hz : z ∈ S.toSubgroup.subgroupOf H.toSubgroup)

noncomputable def normalCoreStageToPinned
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    stageObj (G := G) I H hIH (normalCoreStage I H S hIH hIS) ⟶
      quotObj G S.toSubgroup S.isOpen :=
  quotientPointMor G
    (normalCoreStage I H S hIH hIS).subgroup.toSubgroup
    (normalCoreStage I H S hIH hIS).subgroup.isOpen
    (QuotientGroup.mk 1) (by
      intro g hg
      apply MulAction.mem_stabilizer_iff.mpr
      apply QuotientGroup.eq.mpr
      simpa using normalCoreStage_le_pinned I H S hIH hIS hg)

@[simp] theorem normalCoreStageToPinned_mk
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal]
    (g : G) :
    (normalCoreStageToPinned I H S hIH hIS).1 (QuotientGroup.mk g) =
      (QuotientGroup.mk g : G ⧸ S.toSubgroup) := by
  change g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) = _
  simp

/-- The original norm through a pinned auxiliary cover agrees with the
route through its normal refinement in the ambient source-inertia tower. -/
theorem normalCoreStage_pinned_triangle
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal]
    {Y : BSet G} (y : Y.carrier)
    (hSH : S.toSubgroup ≤ MulAction.stabilizer G y) :
    normalCoreStageToPinned I H S hIH hIS ≫
      quotientPointMor G S.toSubgroup S.isOpen y hSH =
      quotientPointMor G
        (normalCoreStage I H S hIH hIS).subgroup.toSubgroup
        (normalCoreStage I H S hIH hIS).subgroup.isOpen y
        ((normalCoreStage_le_pinned I H S hIH hIS).trans hSH) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change (quotientPointMor G S.toSubgroup S.isOpen y hSH).1
      ((normalCoreStageToPinned I H S hIH hIS).1 (QuotientGroup.mk g)) =
      (quotientPointMor G
        (normalCoreStage I H S hIH hIS).subgroup.toSubgroup
        (normalCoreStage I H S hIH hIS).subgroup.isOpen y
        ((normalCoreStage_le_pinned I H S hIH hIS).trans hSH)).1
          (QuotientGroup.mk g)
    rw [normalCoreStageToPinned_mk]
    rfl

/-- A normal-core stage retains valuation one for a prime on an actual
pinned cover. The relevant projection is unramified because source inertia
is precisely the degree kernel inside the pinned subgroup. -/
theorem pinned_prime_val_at_normalCoreStage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal]
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen))
    (hπ : ιZ _ (ModulationReciprocity.quotient_connected G S) (v.app _ π) = 1) :
    ιZ _ (ModulationReciprocity.quotient_connected G
      (normalCoreStage I H S hIH hIS).subgroup)
      (v.app _ (A.pull (normalCoreStageToPinned I H S hIH hIS) π)) = 1 := by
  have hu : Unramified G d hd (normalCoreStageToPinned I H S hIH hIS)
      (QuotientGroup.mk 1) := by
    unfold Unramified ramIdx
    apply Subgroup.relIndex_eq_one.mpr
    intro g hg
    have hgS : g ∈ S.toSubgroup := by
      have hs := hg.2
      change g ∈ MulAction.stabilizer G
        ((normalCoreStageToPinned I H S hIH hIS).1 (QuotientGroup.mk 1)) at hs
      rw [normalCoreStageToPinned_mk] at hs
      change g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) = QuotientGroup.mk 1 at hs
      simpa [QuotientGroup.eq] using hs
    have hgI : g ∈ I := by
      rw [← hSI]
      exact ⟨hg.1, hgS⟩
    refine ⟨hg.1, ?_⟩
    change g ∈ MulAction.stabilizer G
      (QuotientGroup.mk 1 : G ⧸
        (normalCoreStage I H S hIH hIS).subgroup.toSubgroup)
    rw [MulAction.stabilizer_quotient]
    exact (normalCoreStage I H S hIH hIS).inertia_le hgI
  have hp := NT0317ActualRamificationPrimeNormalization.valuation_pulled_prime
    d hd Zmod ιZ hZ A v
      (ModulationReciprocity.quotient_connected G
        (normalCoreStage I H S hIH hIS).subgroup)
      (ModulationReciprocity.quotient_connected G S)
      (normalCoreStageToPinned I H S hIH hIS) (QuotientGroup.mk 1) π hπ
  rw [hu] at hp
  exact hp

/-- Every further normal refinement of a pinned subgroup retains the
valuation of its prime, since its map to the pinned cover is unramified. -/
theorem pinned_prime_val_at_refinement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (S : OpenSubgroup G) (hIS : I ≤ S.toSubgroup)
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (W : OpenSubgroup G) (hIW : I ≤ W.toSubgroup)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen))
    (hπ : ιZ _ (ModulationReciprocity.quotient_connected G S) (v.app _ π) = 1) :
    let t : quotObj G W.toSubgroup W.isOpen ⟶
        quotObj G S.toSubgroup S.isOpen :=
      quotientPointMor G W.toSubgroup W.isOpen
      (QuotientGroup.mk 1 : (quotObj G S.toSubgroup S.isOpen).carrier)
      (by
        intro g hg
        apply MulAction.mem_stabilizer_iff.mpr
        apply QuotientGroup.eq.mpr
        simpa using hWS hg)
    ιZ _ (ModulationReciprocity.quotient_connected G W)
      (v.app _ (A.pull t π)) = 1 := by
  dsimp only
  let t : quotObj G W.toSubgroup W.isOpen ⟶
      quotObj G S.toSubgroup S.isOpen :=
    quotientPointMor G W.toSubgroup W.isOpen
    (QuotientGroup.mk 1 : (quotObj G S.toSubgroup S.isOpen).carrier)
    (by
      intro g hg
      show g ∈ MulAction.stabilizer G
        (QuotientGroup.mk (1 : G) : G ⧸ S.toSubgroup)
      apply MulAction.mem_stabilizer_iff.mpr
      apply QuotientGroup.eq.mpr
      simpa using hWS hg)
  have ht : t.1 (QuotientGroup.mk 1) =
      (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) := by
    change (1 : G) • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) = _
    simp
  have hu : Unramified G d hd t (QuotientGroup.mk 1) := by
    unfold Unramified ramIdx
    apply Subgroup.relIndex_eq_one.mpr
    intro g hg
    have hgS : g ∈ S.toSubgroup := by
      have hs := hg.2
      rw [ht] at hs
      change g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) = QuotientGroup.mk 1 at hs
      simpa [QuotientGroup.eq] using hs
    have hgI : g ∈ I := by
      rw [← hSI]
      exact ⟨hg.1, hgS⟩
    refine ⟨hg.1, ?_⟩
    change g ∈ MulAction.stabilizer G
      (QuotientGroup.mk 1 : G ⧸ W.toSubgroup)
    rw [MulAction.stabilizer_quotient]
    exact hIW hgI
  have hp := NT0317ActualRamificationPrimeNormalization.valuation_pulled_prime
    d hd Zmod ιZ hZ A v
      (ModulationReciprocity.quotient_connected G W)
      (ModulationReciprocity.quotient_connected G S)
      t (QuotientGroup.mk 1) π hπ
  rw [hu] at hp
  exact hp

/-- Three pinned covers at the same source point admit one normal
source-inertia refinement inside the base stabilizer. -/
noncomputable def commonPinnedStage₃
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    Stage G I H hIH :=
  Stage.sup (Stage.sup
    (normalCoreStage I H S₁ hIH hI₁)
    (normalCoreStage I H S₂ hIH hI₂))
    (normalCoreStage I H S₃ hIH hI₃)

theorem normalCoreStage_le_commonPinnedStage₃_first
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    normalCoreStage I H S₁ hIH hI₁ ≤
      commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃ := by
  exact (Stage.le_sup_left _ _).trans (Stage.le_sup_left _ _)

theorem normalCoreStage_le_commonPinnedStage₃_second
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    normalCoreStage I H S₂ hIH hI₂ ≤
      commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃ := by
  exact (Stage.le_sup_right _ _).trans (Stage.le_sup_left _ _)

theorem normalCoreStage_le_commonPinnedStage₃_third
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    normalCoreStage I H S₃ hIH hI₃ ≤
      commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃ := by
  exact Stage.le_sup_right _ _

theorem commonPinnedStage₃_le_pinned_first
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      S₁.toSubgroup :=
  (show (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      (normalCoreStage I H S₁ hIH hI₁).subgroup.toSubgroup from
    normalCoreStage_le_commonPinnedStage₃_first I H S₁ S₂ S₃
      hIH hI₁ hI₂ hI₃).trans
      (normalCoreStage_le_pinned I H S₁ hIH hI₁)

theorem commonPinnedStage₃_le_pinned_second
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      S₂.toSubgroup :=
  (show (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      (normalCoreStage I H S₂ hIH hI₂).subgroup.toSubgroup from
    normalCoreStage_le_commonPinnedStage₃_second I H S₁ S₂ S₃
      hIH hI₁ hI₂ hI₃).trans
      (normalCoreStage_le_pinned I H S₂ hIH hI₂)

theorem commonPinnedStage₃_le_pinned_third
    (I : Subgroup G) (H S₁ S₂ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      S₃.toSubgroup :=
  (show (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup ≤
      (normalCoreStage I H S₃ hIH hI₃).subgroup.toSubgroup from
    normalCoreStage_le_commonPinnedStage₃_third I H S₁ S₂ S₃
      hIH hI₁ hI₂ hI₃).trans
      (normalCoreStage_le_pinned I H S₃ hIH hI₃)

/-- Add the source stabilizer to the common pinned refinement. The resulting
stage maps both to every pinned cover and to the original source cover. -/
noncomputable def commonPinnedSourceStage
    (I : Subgroup G) (H S₁ S₂ S₃ Sₓ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    (hIₓ : I ≤ Sₓ.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    Stage G I H hIH :=
  Stage.sup (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃)
    (normalCoreStage I H Sₓ hIH hIₓ)

theorem commonPinnedSourceStage_le_pinned
    (I : Subgroup G) (H S₁ S₂ S₃ Sₓ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₁ : I ≤ S₁.toSubgroup)
    (hI₂ : I ≤ S₂.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    (hIₓ : I ≤ Sₓ.toSubgroup)
    [hInormal : (I.subgroupOf H.toSubgroup).Normal] :
    (commonPinnedSourceStage I H S₁ S₂ S₃ Sₓ hIH hI₁ hI₂ hI₃ hIₓ).subgroup.toSubgroup ≤
      S₁.toSubgroup ⊓ S₂.toSubgroup ⊓ S₃.toSubgroup ⊓ Sₓ.toSubgroup := by
  let C := commonPinnedSourceStage I H S₁ S₂ S₃ Sₓ hIH hI₁ hI₂ hI₃ hIₓ
  have hC₃ : C.subgroup.toSubgroup ≤
      (commonPinnedStage₃ I H S₁ S₂ S₃ hIH hI₁ hI₂ hI₃).subgroup.toSubgroup :=
    Stage.le_sup_left _ _
  have hCₓ : C.subgroup.toSubgroup ≤
      (normalCoreStage I H Sₓ hIH hIₓ).subgroup.toSubgroup :=
    Stage.le_sup_right _ _
  intro g hg
  exact ⟨⟨⟨commonPinnedStage₃_le_pinned_first I H S₁ S₂ S₃
    hIH hI₁ hI₂ hI₃ (hC₃ hg),
    commonPinnedStage₃_le_pinned_second I H S₁ S₂ S₃
      hIH hI₁ hI₂ hI₃ (hC₃ hg)⟩,
    commonPinnedStage₃_le_pinned_third I H S₁ S₂ S₃
      hIH hI₁ hI₂ hI₃ (hC₃ hg)⟩,
    normalCoreStage_le_pinned I H Sₓ hIH hIₓ (hCₓ hg)⟩


end NT0317AmbientSourceInertiaStages


end NT0317Module47

/- Inlined from .workspace/tmp/NT0317PowerPinnedInsidePrescribed.lean (NT0317PowerPinnedInsidePrescribed). -/
section NT0317Module48
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! A positive Frobenius power whose pinned subgroup lies in any prescribed
finite open stage containing inertia. This is the group setup used before
finite universal norm descent. -/

namespace NT0317PowerPinnedInsidePrescribed

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common

universe NT0317univ48_u
variable {G : Type NT0317univ48_u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem exists_positive_power_pinned_le
    (I : Subgroup G) (P : OpenSubgroup G) (hIP : I ≤ P.toSubgroup)
    (σ : G) :
    ∃ n : ℕ, 0 < n ∧
      (Subgroup.zpowers (σ ^ n) ⊔ I).topologicalClosure ≤ P.toSubgroup := by
  letI : Fintype (G ⧸ P.toSubgroup) := Fintype.ofFinite _
  let n := Nat.card (Equiv.Perm (G ⧸ P.toSubgroup))
  have hn : 0 < n := Nat.card_pos
  have hpow : (MulAction.toPerm σ : Equiv.Perm (G ⧸ P.toSubgroup)) ^ n = 1 :=
    pow_card_eq_one'
  have hσn : σ ^ n ∈ P.toSubgroup := by
    have hp := Equiv.congr_fun hpow (QuotientGroup.mk (1 : G) : G ⧸ P.toSubgroup)
    change ((MulAction.toPermHom G (G ⧸ P.toSubgroup) σ) ^ n)
      (QuotientGroup.mk 1) = QuotientGroup.mk 1 at hp
    rw [← map_pow (MulAction.toPermHom G (G ⧸ P.toSubgroup)) σ n] at hp
    have hquot : (QuotientGroup.mk (σ ^ n) : G ⧸ P.toSubgroup) =
        QuotientGroup.mk 1 := by simpa using hp
    have hm : (1 : G)⁻¹ * σ ^ n ∈ P.toSubgroup :=
      QuotientGroup.eq.mp hquot.symm
    simpa using hm
  refine ⟨n, hn, ?_⟩
  apply Subgroup.topologicalClosure_minimal
  · exact sup_le (Subgroup.zpowers_le.mpr hσn) hIP
  · exact P.isClosed

/-- Keep the original lift and its degree while choosing a deeper
power-fixed subgroup in the prescribed stage. -/
theorem exists_positive_multiple_power_pinned_le
    (I : Subgroup G) (P : OpenSubgroup G) (hIP : I ≤ P.toSubgroup)
    (σ : G) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧
      (Subgroup.zpowers (σ ^ n) ⊔ I).topologicalClosure ≤ P.toSubgroup := by
  obtain ⟨k, hk, hS⟩ := exists_positive_power_pinned_le I P hIP (σ ^ m)
  refine ⟨m * k, ?_, ⟨k, rfl⟩, ?_⟩
  · exact Nat.mul_pos hm hk
  · simpa only [pow_mul] using hS

/-- Starting from a degree-one lift in the target stabilizer, the power
chosen for an arbitrary prescribed stage is again a positive-degree lift
whose pinned subgroup lies inside that stage. -/
theorem exists_positive_power_auxiliary_le
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (P : OpenSubgroup G)
    (hIP : inertiaSub G d hd x ≤ P.toSubgroup)
    (σ : G)
    (hσY : σ ∈ MulAction.stabilizer G (f.1 x))
    (hdegree : d σ = DegreeModulation.absoluteDegree G d (f.1 x)) :
    ∃ n : ℕ, 0 < n ∧
      σ ^ n ∈ MulAction.stabilizer G (f.1 x) ∧
      d (σ ^ n) = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) ∧
      (Subgroup.zpowers (σ ^ n) ⊔ inertiaSub G d hd x).topologicalClosure ≤
        P.toSubgroup := by
  obtain ⟨n, hn, hS⟩ :=
    exists_positive_power_pinned_le (inertiaSub G d hd x) P hIP σ
  refine ⟨n, hn, (MulAction.stabilizer G (f.1 x)).pow_mem hσY n, ?_, hS⟩
  have hpow (k : ℕ) : d (σ ^ k) = k • d σ := by
    induction k with
    | zero =>
      have hOne : d 1 = 0 := by
        have h := hd 1 1
        simpa using h.symm
      simp [hOne]
    | succ k ih => rw [pow_succ, hd, ih, succ_nsmul]
  rw [hpow, hdegree]
  simp [nsmul_eq_mul]

end NT0317PowerPinnedInsidePrescribed


end NT0317Module48

/- Inlined from .workspace/tmp/NT0317RestrictedSourceStage.lean (NT0317RestrictedSourceStage). -/
section NT0317Module49
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317RestrictedSourceStage

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ49_u

variable {G : Type NT0317univ49_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def restrictStage
    (I : Subgroup G) (H K : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIK : I ≤ K.toSubgroup)
    (hKH : K.toSubgroup ≤ H.toSubgroup)
    (hKnormal : H.toSubgroup ≤ Subgroup.normalizer K.toSubgroup)
    (U : Stage G I H hIH) : Stage G I H hIH where
  subgroup :=
    { toSubgroup := U.subgroup.toSubgroup ⊓ K.toSubgroup
      isOpen' := U.subgroup.isOpen.inter K.isOpen }
  inertia_le g hg := ⟨U.inertia_le hg, hIK hg⟩
  subgroup_le g hg := U.subgroup_le hg.1
  normalized g hg s := by
    have hUnorm := U.normalized g hg s
    have hKnorm : s ∈ K.toSubgroup ↔ g * s * g⁻¹ ∈ K.toSubgroup := by
      haveI : (K.toSubgroup.subgroupOf H.toSubgroup).Normal :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).mpr hKnormal
      have hh := (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).mp inferInstance
      exact hh hg s
    rw [Subgroup.mem_inf, Subgroup.mem_inf, hUnorm, hKnorm]

theorem restrictStage_le
    (I : Subgroup G) (H K : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIK : I ≤ K.toSubgroup)
    (hKH : K.toSubgroup ≤ H.toSubgroup)
    (hKnormal : H.toSubgroup ≤ Subgroup.normalizer K.toSubgroup)
    (U : Stage G I H hIH) :
    U ≤ restrictStage I H K hIH hIK hKH hKnormal U := by
  change U.subgroup.toSubgroup ⊓ K.toSubgroup ≤ U.subgroup.toSubgroup
  exact inf_le_left

theorem restrictStage_mono
    (I : Subgroup G) (H K : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIK : I ≤ K.toSubgroup)
    (hKH : K.toSubgroup ≤ H.toSubgroup)
    (hKnormal : H.toSubgroup ≤ Subgroup.normalizer K.toSubgroup)
    {U V : Stage G I H hIH} (hUV : U ≤ V) :
    restrictStage I H K hIH hIK hKH hKnormal U ≤
      restrictStage I H K hIH hIK hKH hKnormal V := by
  change V.subgroup.toSubgroup ⊓ K.toSubgroup ≤
    U.subgroup.toSubgroup ⊓ K.toSubgroup
  exact inf_le_inf_right _ hUV

theorem restrictStage_le_K
    (I : Subgroup G) (H K : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIK : I ≤ K.toSubgroup)
    (hKH : K.toSubgroup ≤ H.toSubgroup)
    (hKnormal : H.toSubgroup ≤ Subgroup.normalizer K.toSubgroup)
    (U : Stage G I H hIH) :
    (restrictStage I H K hIH hIK hKH hKnormal U).subgroup.toSubgroup ≤
      K.toSubgroup := inf_le_right

noncomputable def sourceStabilizerOpen
    {X : BSet G} (x : X.carrier) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G x, X.cont x⟩

noncomputable def targetStabilizerOpen
    {Y : BSet G} (y : Y.carrier) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G y, Y.cont y⟩

noncomputable def sourceRestrictedStage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (U : Stage G (inertiaSub G d hd x)
      (targetStabilizerOpen (f.1 x)) (by
        intro g hg
        exact stabilizer_le_map (G := G) f x hg.2)) :
    Stage G (inertiaSub G d hd x)
      (targetStabilizerOpen (f.1 x)) (by
        intro g hg
        exact stabilizer_le_map (G := G) f x hg.2) := by
  let H := targetStabilizerOpen (f.1 x)
  let K := sourceStabilizerOpen x
  have hIH : inertiaSub G d hd x ≤ H.toSubgroup := by
    intro g hg
    exact stabilizer_le_map (G := G) f x hg.2
  have hIK : inertiaSub G d hd x ≤ K.toSubgroup := inf_le_right
  have hKH : K.toSubgroup ≤ H.toSubgroup :=
    stabilizer_le_map (G := G) f x
  haveI : (K.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    NT0317Prereqs.stabilizer_normal_of_galois (G := G) f hf x
  have hKnormal : H.toSubgroup ≤ Subgroup.normalizer K.toSubgroup :=
    Subgroup.le_normalizer_of_normal_subgroupOf hKH
  exact restrictStage (inertiaSub G d hd x) H K hIH hIK hKH hKnormal U

end NT0317RestrictedSourceStage


end NT0317Module49

/- Inlined from .workspace/tmp/NT0317FiniteInertiaQuotient.lean (NT0317FiniteInertiaQuotient). -/
section NT0317Module50
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317FiniteInertiaQuotient

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory

universe NT0317univ50_u

variable {G : Type NT0317univ50_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem source_inertia_eq_target_inf_source_stabilizer
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    inertiaSub G d hd x =
      inertiaSub G d hd (f.1 x) ⊓ MulAction.stabilizer G x := by
  ext g
  constructor
  · intro hg
    exact ⟨⟨hg.1, stabilizer_le_map (G := G) f x hg.2⟩, hg.2⟩
  · intro hg
    exact ⟨hg.1.1, hg.2⟩

theorem target_source_inertia_quotient_finite
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    let I := inertiaSub G d hd x
    let J := inertiaSub G d hd (f.1 x)
    Finite (J ⧸ I.subgroupOf J) := by
  dsimp only
  let I := inertiaSub G d hd x
  let J := inertiaSub G d hd (f.1 x)
  let K := MulAction.stabilizer G x
  have hKopen : IsOpen (K : Set G) := X.cont x
  letI : Finite (G ⧸ K) := K.quotient_finite_of_isOpen hKopen
  letI : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hIK : I.subgroupOf J = K.subgroupOf J := by
    ext g
    change (g.1 ∈ I) ↔ (g.1 ∈ K)
    have hI : I = J ⊓ K := source_inertia_eq_target_inf_source_stabilizer d hd f x
    rw [hI]
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  rw [hIK]
  letI : (K.subgroupOf J).FiniteIndex := inferInstance
  exact Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance

theorem target_source_inertia_quotient_normal
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    ((inertiaSub G d hd x).subgroupOf
      (inertiaSub G d hd (f.1 x))).Normal := by
  let J := inertiaSub G d hd (f.1 x)
  let K := MulAction.stabilizer G x
  have hKJ : K ≤ MulAction.stabilizer G (f.1 x) :=
    stabilizer_le_map (G := G) f x
  have hIJK : inertiaSub G d hd x = J ⊓ K :=
    source_inertia_eq_target_inf_source_stabilizer d hd f x
  haveI : (K.subgroupOf (MulAction.stabilizer G (f.1 x))).Normal :=
    NT0317Prereqs.stabilizer_normal_of_galois (G := G) f hf x
  have hKnormal : MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer K :=
    Subgroup.le_normalizer_of_normal_subgroupOf hKJ
  have hJnormal : J ≤ Subgroup.normalizer K :=
    (inf_le_right : J ≤ MulAction.stabilizer G (f.1 x)).trans hKnormal
  rw [hIJK]
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr
    ((le_inf J.le_normalizer hJnormal).trans
      Subgroup.inf_normalizer_le_normalizer_inf)

/-- A Frobenius power in the source stabilizer commutes with every target
stabilizer element modulo source inertia. -/
theorem power_commutes_mod_source_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ τ : G)
    (hτH : τ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hσnK : σ ^ n ∈ MulAction.stabilizer G x) :
    τ * σ ^ n * τ⁻¹ * (σ ^ n)⁻¹ ∈ inertiaSub G d hd x := by
  let K := MulAction.stabilizer G x
  let H := MulAction.stabilizer G (f.1 x)
  have hKH : K ≤ H := stabilizer_le_map (G := G) f x
  haveI : (K.subgroupOf H).Normal :=
    NT0317Prereqs.stabilizer_normal_of_galois (G := G) f hf x
  have hconj : τ * σ ^ n * τ⁻¹ ∈ K := by
    have h := (inferInstance : (K.subgroupOf H).Normal).conj_mem
      (⟨σ ^ n, hKH hσnK⟩ : H) hσnK (⟨τ, hτH⟩ : H)
    simpa [Subgroup.mem_subgroupOf] using h
  have hK : τ * σ ^ n * τ⁻¹ * (σ ^ n)⁻¹ ∈ K :=
    K.mul_mem hconj (K.inv_mem hσnK)
  have hone : d 1 = 0 := by
    have h := hd 1 1
    simpa using h.symm
  have hinv (g : G) : d g⁻¹ = -d g := by
    have h := hd g g⁻¹
    rw [mul_inv_cancel, hone] at h
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)
  refine ⟨?_, hK⟩
  change d (τ * σ ^ n * τ⁻¹ * (σ ^ n)⁻¹) = 0
  simp only [hd, hinv]
  abel

/-- A positive Frobenius power can be placed in an arbitrary prescribed
source stage while simultaneously centralizing target inertia modulo the
source inertia. -/
theorem exists_power_pinned_le_and_commutes_mod_source_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (P : OpenSubgroup G)
    (hIP : inertiaSub G d hd x ≤ P.toSubgroup)
    (σ : G) :
    ∃ n : ℕ, 0 < n ∧
      (Subgroup.zpowers (σ ^ n) ⊔ inertiaSub G d hd x).topologicalClosure ≤
        P.toSubgroup ∧
      ∀ τ : G, τ ∈ MulAction.stabilizer G (f.1 x) →
        τ * σ ^ n * τ⁻¹ * (σ ^ n)⁻¹ ∈ inertiaSub G d hd x := by
  let K := NT0317RestrictedSourceStage.sourceStabilizerOpen x
  let Q : OpenSubgroup G :=
    { toSubgroup := K.toSubgroup ⊓ P.toSubgroup
      isOpen' := K.isOpen.inter P.isOpen }
  have hIQ : inertiaSub G d hd x ≤ Q.toSubgroup :=
    le_inf inf_le_right hIP
  obtain ⟨n, hn, hS⟩ :=
    NT0317PowerPinnedInsidePrescribed.exists_positive_power_pinned_le
      (inertiaSub G d hd x) Q hIQ σ
  refine ⟨n, hn, hS.trans inf_le_right, ?_⟩
  intro τ hτH
  have hσnK : σ ^ n ∈ MulAction.stabilizer G x :=
    (hS (Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers (σ ^ n))))).1
  exact power_commutes_mod_source_inertia d hd f hf x σ τ hτH n hσnK


end NT0317FiniteInertiaQuotient


end NT0317Module50

/- Inlined from .workspace/tmp/NT0317InertiaSaturationMackey.lean (NT0317InertiaSaturationMackey). -/
section NT0317Module51
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Finite source stages and their target-inertia saturations. -/

namespace NT0317InertiaSaturationMackey

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory

universe NT0317univ51_u
variable {G : Type NT0317univ51_u} [Group G]

/-- The pullback stabilizer for a source refinement and an inertia-saturated
coarse stage is exactly the refined source stabilizer. -/
theorem inf_sup_eq_of_inertia_intersection
    (W V J : Subgroup G) (hVW : V ≤ W)
    (hWnormalizesJ : W ≤ Subgroup.normalizer J)
    (hWJ : W ⊓ J ≤ V) :
    W ⊓ (V ⊔ J) = V := by
  apply le_antisymm
  · intro g hg
    obtain ⟨v, hv, j, hj, hvj⟩ := by
      have hVnormalizesJ : V ≤ Subgroup.normalizer J := hVW.trans hWnormalizesJ
      have hmul := Subgroup.coe_mul_of_left_le_normalizer_right
        V J hVnormalizesJ
      have hsup : g ∈ (V ⊔ J : Subgroup G) := hg.2
      have hset : g ∈ ((V ⊔ J : Subgroup G) : Set G) := hsup
      exact hmul ▸ hset
    have hjW : j ∈ W := by
      have hh := W.mul_mem (W.inv_mem (hVW hv)) hg.1
      rw [← hvj] at hh
      simpa only [inv_mul_cancel_left] using hh
    have hjV : j ∈ V := hWJ ⟨hjW, hj⟩
    rw [← hvj]
    exact V.mul_mem hv hjV
  · intro g hg
    exact ⟨hVW hg, Subgroup.mem_sup_left hg⟩

section QuotientSquare

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

noncomputable def saturation
    (W : OpenSubgroup G) (J : Subgroup G) : OpenSubgroup G where
  toSubgroup := W.toSubgroup ⊔ J
  isOpen' := by
    exact Subgroup.isOpen_mono le_sup_left W.isOpen

theorem saturation_mono
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup) :
    (saturation V J).toSubgroup ≤ (saturation W J).toSubgroup :=
  sup_le_sup_right hVW J

theorem saturation_inf_source
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup)
    (hWnormalizesJ : W.toSubgroup ≤ Subgroup.normalizer J)
    (hWJ : W.toSubgroup ⊓ J ≤ V.toSubgroup) :
    W.toSubgroup ⊓ (saturation V J).toSubgroup = V.toSubgroup :=
  inf_sup_eq_of_inertia_intersection W.toSubgroup V.toSubgroup J
    hVW hWnormalizesJ hWJ

noncomputable def quotientProj
    (V W : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup) :
    quotObj G V.toSubgroup V.isOpen ⟶ quotObj G W.toSubgroup W.isOpen :=
  quotientPointMor G V.toSubgroup V.isOpen
    (QuotientGroup.mk 1) (by
      intro g hg
      apply MulAction.mem_stabilizer_iff.mpr
      apply QuotientGroup.eq.mpr
      simpa using hVW hg)

@[simp] theorem quotientProj_mk
    (V W : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup)
    (g : G) :
    (quotientProj V W hVW).1 (QuotientGroup.mk g) =
      (QuotientGroup.mk g : G ⧸ W.toSubgroup) := by
  change g • (QuotientGroup.mk 1 : G ⧸ W.toSubgroup) = _
  simp

theorem saturation_square_commutes
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup) :
    quotientProj V W hVW ≫
      quotientProj W (saturation W J) le_sup_left =
    quotientProj V (saturation V J) le_sup_left ≫
      quotientProj (saturation V J) (saturation W J)
        (saturation_mono W V J hVW) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
      change (quotientProj W (saturation W J) le_sup_left).1
          ((quotientProj V W hVW).1 (QuotientGroup.mk g)) =
        (quotientProj (saturation V J) (saturation W J)
          (saturation_mono W V J hVW)).1
          ((quotientProj V (saturation V J) le_sup_left).1
            (QuotientGroup.mk g))
      simp only [quotientProj_mk]

theorem saturation_square_cartesian
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup)
    (hWnormalizesJ : W.toSubgroup ≤ Subgroup.normalizer J)
    (hWJ : W.toSubgroup ⊓ J ≤ V.toSubgroup) :
    IsCartesianSq G
      (quotObj G W.toSubgroup W.isOpen)
      (quotObj G (saturation W J).toSubgroup (saturation W J).isOpen)
      (quotObj G V.toSubgroup V.isOpen)
      (quotObj G (saturation V J).toSubgroup (saturation V J).isOpen)
      (quotientProj V W hVW)
      (quotientProj V (saturation V J) le_sup_left)
      (quotientProj W (saturation W J) le_sup_left)
      (quotientProj (saturation V J) (saturation W J)
        (saturation_mono W V J hVW)) := by
  constructor
  · intro q
    exact congrArg (fun m => m.1 q)
      (saturation_square_commutes W V J hVW)
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        have hrel : g⁻¹ * h ∈ (saturation W J).toSubgroup := by
          apply QuotientGroup.eq.mp
          simpa only [quotientProj_mk] using hab
        obtain ⟨w, hw, j, hj, hwj⟩ := by
          have hmul := Subgroup.coe_mul_of_left_le_normalizer_right
            W.toSubgroup J hWnormalizesJ
          have hsup : g⁻¹ * h ∈ (W.toSubgroup ⊔ J : Subgroup G) := hrel
          have hset : g⁻¹ * h ∈ ((W.toSubgroup ⊔ J : Subgroup G) : Set G) := hsup
          exact hmul ▸ hset
        let k : G := g * w
        have hkW : (QuotientGroup.mk k : G ⧸ W.toSubgroup) =
            QuotientGroup.mk g := by
          apply QuotientGroup.eq.mpr
          change k⁻¹ * g ∈ W.toSubgroup
          have hs : k⁻¹ * g = w⁻¹ := by simp [k]
          rw [hs]
          exact W.toSubgroup.inv_mem hw
        have hkVJ : (QuotientGroup.mk k : G ⧸
            (saturation V J).toSubgroup) = QuotientGroup.mk h := by
          apply QuotientGroup.eq.mpr
          change k⁻¹ * h ∈ (saturation V J).toSubgroup
          have hs : k⁻¹ * h = j := by
            have hh : h = g * (w * j) := by
              calc
                h = g * (g⁻¹ * h) := by group
                _ = g * (w * j) := by exact congrArg (fun z : G => g * z) hwj.symm
            rw [hh]
            dsimp [k]
            group
          rw [hs]
          exact Subgroup.mem_sup_right hj
        refine ⟨QuotientGroup.mk k, ?_, ?_⟩
        · constructor
          · simpa only [quotientProj_mk] using hkW
          · simpa only [quotientProj_mk] using hkVJ
        · intro z hz
          induction z using QuotientGroup.induction_on with
          | _ t =>
              apply QuotientGroup.eq.mpr
              change t⁻¹ * k ∈ V.toSubgroup
              have htW : t⁻¹ * k ∈ W.toSubgroup := by
                have htk : (QuotientGroup.mk t : G ⧸ W.toSubgroup) =
                    QuotientGroup.mk k := by
                  calc
                    _ = QuotientGroup.mk g := by simpa only [quotientProj_mk] using hz.1
                    _ = QuotientGroup.mk k := hkW.symm
                exact QuotientGroup.eq.mp htk
              have htVJ : t⁻¹ * k ∈ (saturation V J).toSubgroup := by
                have htk : (QuotientGroup.mk t : G ⧸
                    (saturation V J).toSubgroup) = QuotientGroup.mk k := by
                  calc
                    _ = QuotientGroup.mk h := by simpa only [quotientProj_mk] using hz.2
                    _ = QuotientGroup.mk k := hkVJ.symm
                exact QuotientGroup.eq.mp htk
              rw [← saturation_inf_source W V J hVW hWnormalizesJ hWJ]
              exact ⟨htW, htVJ⟩

/-- Mackey base change for the inertia-saturation square.  The equality has
no scalar refinement factor. -/
theorem saturation_push_pull
    (A : GModulation G)
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup)
    (hWnormalizesJ : W.toSubgroup ≤ Subgroup.normalizer J)
    (hWJ : W.toSubgroup ⊓ J ≤ V.toSubgroup) :
    (A.push (quotientProj V (saturation V J) le_sup_left)).comp
      (A.pull (quotientProj V W hVW)) =
    (A.pull (quotientProj (saturation V J) (saturation W J)
      (saturation_mono W V J hVW))).comp
      (A.push (quotientProj W (saturation W J) le_sup_left)) := by
  exact A.mackey _ _ _ _
    (saturation_square_cartesian W V J hVW hWnormalizesJ hWJ)

theorem saturation_push_pull_apply
    (A : GModulation G)
    (W V : OpenSubgroup G) (J : Subgroup G)
    (hVW : V.toSubgroup ≤ W.toSubgroup)
    (hWnormalizesJ : W.toSubgroup ≤ Subgroup.normalizer J)
    (hWJ : W.toSubgroup ⊓ J ≤ V.toSubgroup)
    (a : A.obj (quotObj G W.toSubgroup W.isOpen)) :
    A.push (quotientProj V (saturation V J) le_sup_left)
      (A.pull (quotientProj V W hVW) a) =
    A.pull (quotientProj (saturation V J) (saturation W J)
      (saturation_mono W V J hVW))
      (A.push (quotientProj W (saturation W J) le_sup_left) a) := by
  exact DFunLike.congr_fun
    (saturation_push_pull A W V J hVW hWnormalizesJ hWJ) a

end QuotientSquare

section SourceInertia

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G]

theorem source_stage_inter_target_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (W : Subgroup G) (hWx : W ≤ MulAction.stabilizer G x)
    (hIxW : inertiaSub G d hd x ≤ W) :
    W ⊓ inertiaSub G d hd (f.1 x) = inertiaSub G d hd x := by
  apply le_antisymm
  · intro g hg
    exact ⟨hg.2.1, hWx hg.1⟩
  · intro g hg
    refine ⟨hIxW hg, hg.1, ?_⟩
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg.2)]

theorem source_refinement_inter_target_inertia_le
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (W V : Subgroup G) (hVW : V ≤ W)
    (hWx : W ≤ MulAction.stabilizer G x)
    (hIxV : inertiaSub G d hd x ≤ V) :
    W ⊓ inertiaSub G d hd (f.1 x) ≤ V := by
  rw [source_stage_inter_target_inertia d hd f x W hWx
    (hIxV.trans hVW)]
  exact hIxV

theorem source_stage_normalizes_target_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (W : Subgroup G) (hWy : W ≤ MulAction.stabilizer G (f.1 x)) :
    W ≤ Subgroup.normalizer (inertiaSub G d hd (f.1 x)) := by
  let J := inertiaSub G d hd (f.1 x)
  have hJy : J ≤ MulAction.stabilizer G (f.1 x) := inf_le_right
  haveI : (J.subgroupOf (MulAction.stabilizer G (f.1 x))).Normal := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hJy).mpr
    intro g hg j
    change j ∈ J ↔ g * j * g⁻¹ ∈ J
    constructor
    · intro hj
      have hjker : d (g * j * g⁻¹) = 0 := by
        have h1 : d 1 = 0 := by
          have hh := hd 1 1
          rw [one_mul] at hh
          exact add_left_cancel (a := d 1) (by simpa using hh.symm)
        have hinv : d g⁻¹ = -d g := by
          have hh := hd g g⁻¹
          rw [mul_inv_cancel, h1] at hh
          exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh.symm)
        have hh : d j = 0 := hj.1
        rw [hd, hd, hinv, hh]
        abel
      have hjstab : g * j * g⁻¹ ∈ MulAction.stabilizer G (f.1 x) :=
        (MulAction.stabilizer G (f.1 x)).mul_mem
          ((MulAction.stabilizer G (f.1 x)).mul_mem hg hj.2)
          ((MulAction.stabilizer G (f.1 x)).inv_mem hg)
      exact ⟨hjker, hjstab⟩
    · intro hj
      have hginv : g⁻¹ ∈ MulAction.stabilizer G (f.1 x) :=
        (MulAction.stabilizer G (f.1 x)).inv_mem hg
      have hker : d j = 0 := by
        have h1 : d 1 = 0 := by
          have hh := hd 1 1
          rw [one_mul] at hh
          exact add_left_cancel (a := d 1) (by simpa using hh.symm)
        have hinv : d g⁻¹ = -d g := by
          have hh := hd g g⁻¹
          rw [mul_inv_cancel, h1] at hh
          exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh.symm)
        have hh : d (g * j * g⁻¹) = 0 := hj.1
        rw [hd, hd, hinv] at hh
        have hcancel : d g + d j + -d g = d j := by abel
        rw [hcancel] at hh
        exact hh
      have hstab : j ∈ MulAction.stabilizer G (f.1 x) := by
        have hh := (MulAction.stabilizer G (f.1 x)).mul_mem
          ((MulAction.stabilizer G (f.1 x)).mul_mem hginv hj.2) hg
        convert hh using 1 <;> group
      exact ⟨hker, hstab⟩
  exact hWy.trans (Subgroup.le_normalizer_of_normal_subgroupOf hJy)

theorem source_saturation_push_pull_apply
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (W V : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup)
    (hWx : W.toSubgroup ≤ MulAction.stabilizer G x)
    (hIxV : inertiaSub G d hd x ≤ V.toSubgroup)
    (a : A.obj (quotObj G W.toSubgroup W.isOpen)) :
    let J := inertiaSub G d hd (f.1 x)
    A.push (quotientProj V (saturation V J) le_sup_left)
      (A.pull (quotientProj V W hVW) a) =
    A.pull (quotientProj (saturation V J) (saturation W J)
      (saturation_mono W V J hVW))
      (A.push (quotientProj W (saturation W J) le_sup_left) a) := by
  dsimp only
  let J := inertiaSub G d hd (f.1 x)
  have hWy : W.toSubgroup ≤ MulAction.stabilizer G (f.1 x) := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp (hWx hg))]
  have hnorm : W.toSubgroup ≤ Subgroup.normalizer J :=
    source_stage_normalizes_target_inertia d hd f x W.toSubgroup hWy
  have hinter : W.toSubgroup ⊓ J ≤ V.toSubgroup :=
    source_refinement_inter_target_inertia_le d hd f x
      W.toSubgroup V.toSubgroup hVW hWx hIxV
  exact saturation_push_pull_apply A W V J hVW hnorm hinter a

end SourceInertia

end NT0317InertiaSaturationMackey


end NT0317Module51

/- Inlined from .workspace/tmp/NT0317PowerStageNormalizerFixed.lean (NT0317PowerStageNormalizerFixed). -/
section NT0317Module52
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317PowerStageNormalizer

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory

universe NT0317univ52_u

variable {G : Type NT0317univ52_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- If conjugation by τ preserves inertia and sends the chosen Frobenius
generator into its inertia-cyclic subgroup, τ normalizes its closure. -/
theorem normalizes_power_pinned_closure
    (I : Subgroup G) (σ τ : G)
    (hτI : τ ∈ Subgroup.normalizer I)
    (hτinvI : τ⁻¹ ∈ Subgroup.normalizer I)
    (hσ : τ * σ * τ⁻¹ ∈ (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    (hσinv : τ⁻¹ * σ * (τ⁻¹)⁻¹ ∈
      (Subgroup.zpowers σ ⊔ I).topologicalClosure) :
    τ ∈ Subgroup.normalizer (Subgroup.zpowers σ ⊔ I).topologicalClosure := by
  let S := (Subgroup.zpowers σ ⊔ I).topologicalClosure
  have hconj (g : G) (hgI : g ∈ Subgroup.normalizer I)
      (hgσ : g * σ * g⁻¹ ∈ S) :
      ∀ a ∈ S, g * a * g⁻¹ ∈ S := by
    let T : Subgroup G := S.comap (MulAut.conj g).toMonoidHom
    have hTclosed : IsClosed (T : Set G) := by
      change IsClosed ((fun a : G => g * a * g⁻¹) ⁻¹' (S : Set G))
      exact (Subgroup.isClosed_topologicalClosure _).preimage
        (IsTopologicalGroup.continuous_conj g)
    have hgen : Subgroup.zpowers σ ⊔ I ≤ T := by
      apply sup_le
      · apply Subgroup.zpowers_le.mpr
        exact hgσ
      · intro a ha
        change g * a * g⁻¹ ∈ S
        exact Subgroup.le_topologicalClosure _
          (Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp hgI a).mp ha))
    have hST : S ≤ T := Subgroup.topologicalClosure_minimal _ hgen hTclosed
    intro a ha
    exact hST ha
  have hf := hconj τ hτI hσ
  have hb := hconj τ⁻¹ hτinvI hσinv
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · exact hf a
  · intro ha
    have h := hb (τ * a * τ⁻¹) ha
    convert h using 1; group

/-- Every target-stabilizer element normalizes a positive Frobenius power
stage once that power lies in the source stabilizer. -/
theorem target_normalizes_source_power_stage
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (σ : G) (n : ℕ)
    (hσnK : σ ^ n ∈ MulAction.stabilizer G x) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer
        (Subgroup.zpowers (σ ^ n) ⊔ inertiaSub G d hd x).topologicalClosure := by
  intro τ hτH
  let I := inertiaSub G d hd x
  let S := (Subgroup.zpowers (σ ^ n) ⊔ I).topologicalClosure
  have hIH : I ≤ MulAction.stabilizer G (f.1 x) := by
    intro g hg
    exact stabilizer_le_map (G := G) f x hg.2
  have hInormal : MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer I := by
    have hKH : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) :=
      stabilizer_le_map (G := G) f x
    haveI : ((MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x))).Normal :=
      NT0317Prereqs.stabilizer_normal_of_galois (G := G) f hf x
    have hKnormal : MulAction.stabilizer G (f.1 x) ≤
        Subgroup.normalizer (MulAction.stabilizer G x) :=
      Subgroup.le_normalizer_of_normal_subgroupOf hKH
    have hJnormal : MulAction.stabilizer G (f.1 x) ≤
        Subgroup.normalizer (inertiaSub G d hd (f.1 x)) :=
      NT0317InertiaSaturationMackey.source_stage_normalizes_target_inertia
        d hd f x _ le_rfl
    have hI : I = inertiaSub G d hd (f.1 x) ⊓ MulAction.stabilizer G x :=
      NT0317FiniteInertiaQuotient.source_inertia_eq_target_inf_source_stabilizer
        d hd f x
    rw [hI]
    exact (le_inf hJnormal hKnormal).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hτI : τ ∈ Subgroup.normalizer I :=
    hInormal hτH
  have hτinvI : τ⁻¹ ∈ Subgroup.normalizer I :=
    hInormal ((MulAction.stabilizer G (f.1 x)).inv_mem hτH)
  have hσ (t : G) (htH : t ∈ MulAction.stabilizer G (f.1 x)) :
      t * σ ^ n * t⁻¹ ∈ S := by
    have hc := NT0317FiniteInertiaQuotient.power_commutes_mod_source_inertia
      d hd f hf x σ t htH n hσnK
    have hp : σ ^ n ∈ S := Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers (σ ^ n)))
    have hcp : t * σ ^ n * t⁻¹ * (σ ^ n)⁻¹ * σ ^ n ∈ S :=
      S.mul_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right hc)) hp
    simpa [mul_assoc] using hcp
  exact normalizes_power_pinned_closure I (σ ^ n) τ hτI hτinvI
    (hσ τ hτH) (hσ τ⁻¹ ((MulAction.stabilizer G (f.1 x)).inv_mem hτH))

/-- The chosen positive Frobenius power gives a target-normal source-inertia
stage below every prescribed source stage. -/
theorem exists_power_stage_below_prescribed
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (σ : G) (hσH : σ ∈ MulAction.stabilizer G (f.1 x))
    (hσdeg : d σ = (DegreeModulation.absoluteDegree G d (f.1 x) : ℕ))
    (P : OpenSubgroup G)
    (hIP : inertiaSub G d hd x ≤ P.toSubgroup) :
    ∃ n : ℕ, 0 < n ∧
      ∃ U : NT0317RelativeUnramifiedColimit.Stage G
          (inertiaSub G d hd x)
          (NT0317RestrictedSourceStage.targetStabilizerOpen (f.1 x))
          (by intro g hg; exact stabilizer_le_map (G := G) f x hg.2),
        U.subgroup.toSubgroup =
          (Subgroup.zpowers (σ ^ n) ⊔ inertiaSub G d hd x).topologicalClosure ∧
        U.subgroup.toSubgroup ≤ P.toSubgroup ∧
        U.subgroup.toSubgroup ≤ MulAction.stabilizer G x := by
  let P' : OpenSubgroup G :=
    { toSubgroup := (MulAction.stabilizer G x) ⊓ P.toSubgroup
      isOpen' := (X.cont x).inter P.isOpen }
  have hIP' : inertiaSub G d hd x ≤ P'.toSubgroup :=
    le_inf inf_le_right hIP
  obtain ⟨n, hn, hSP, _⟩ :=
    NT0317FiniteInertiaQuotient.exists_power_pinned_le_and_commutes_mod_source_inertia
      d hd f hf x P' hIP' σ
  have hσnH : σ ^ n ∈ MulAction.stabilizer G (f.1 x) :=
    (MulAction.stabilizer G (f.1 x)).pow_mem hσH n
  have hdeg : d (σ ^ n) =
      ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
    have hpow (k : ℕ) : d (σ ^ k) = k • d σ := by
      induction k with
      | zero =>
        have hOne : d 1 = 0 := by
          have hh := hd 1 1
          simpa using hh.symm
        simp [hOne]
      | succ k ih => rw [pow_succ, hd, ih, succ_nsmul]
    rw [hpow, hσdeg]
    simp [nsmul_eq_mul]
  have hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj
    f x (σ ^ n) hσnH n hn hdeg
  let S : OpenSubgroup G :=
    ⟨(Subgroup.zpowers (σ ^ n) ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩
  let H := NT0317RestrictedSourceStage.targetStabilizerOpen (f.1 x)
  have hSH : S.toSubgroup ≤ H.toSubgroup := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr hσnH
      · intro g hg
        exact stabilizer_le_map (G := G) f x hg.2
    · exact Subgroup.isClosed_of_isOpen _ (Y.cont (f.1 x))
  have hSU : S.toSubgroup ≤ MulAction.stabilizer G x := by
    intro g hg
    have hSsource : S.toSubgroup ≤
        MulAction.stabilizer G x ⊓ P.toSubgroup := hSP
    exact (hSsource hg).1
  have hnorm := target_normalizes_source_power_stage d hd f hf x σ n
    (hSU (Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers (σ ^ n)))))
  let U : NT0317RelativeUnramifiedColimit.Stage G
      (inertiaSub G d hd x) H
      (by intro g hg; exact stabilizer_le_map (G := G) f x hg.2) :=
    ⟨S, (fun g hg => Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_right hg)), hSH, hnorm⟩
  exact ⟨n, hn, U, rfl, hSP.trans inf_le_right, hSU⟩


end NT0317PowerStageNormalizer


end NT0317Module52

/- Inlined from Common/ClassField/TransferLaws.lean (Common.ClassField.TransferLaws). -/
section NT0317Module53
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Functorial laws needed to assemble the concrete stabilizer abelianizations
into the covariant part of the fundamental-group modulation. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {H K L : Type*} [Group H] [Group K] [Group L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup L]

@[simp] theorem topAbelianizationMap_mk (f : H →* K) (hf : Continuous f) (x : H) :
    topAbelianizationMap f hf (QuotientGroup.mk x) = QuotientGroup.mk (f x) := rfl

@[simp] theorem topAbelianizationMap_id :
    topAbelianizationMap (MonoidHom.id H) continuous_id =
      MonoidHom.id (TopologicalAbelianization H) := by
  ext x
  rfl

theorem topAbelianizationMap_comp (f : H →* K) (hf : Continuous f)
    (g : K →* L) (hg : Continuous g) :
    topAbelianizationMap (g.comp f) (hg.comp hf) =
      (topAbelianizationMap g hg).comp (topAbelianizationMap f hf) := by
  ext x
  rfl

/-- Inner conjugation vanishes in the topological abelianization. This
ensures that changing a representative of a pointed orbit is harmless. -/
theorem topAbelianization_mk_conj (a b : H) :
    (QuotientGroup.mk (a * b * a⁻¹) : TopologicalAbelianization H) =
      QuotientGroup.mk b := by
  change (QuotientGroup.mk' ((commutator H).topologicalClosure))
      (a * b * a⁻¹) = _
  simp only [map_mul, map_inv]
  simp [mul_comm, mul_left_comm]

theorem topAbelianizationMap_continuous (f : H →* K) (hf : Continuous f) :
    Continuous (topAbelianizationMap f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp hf

theorem topAbelianizationLift_continuous {B : Type*} [CommGroup B]
    [TopologicalSpace B] [T1Space B] (f : H →* B) (hf : Continuous f) :
    Continuous (topAbelianizationLift f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact hf

/-- A continuous group equivalence with continuous inverse induces the
corresponding equivalence of topological abelianizations. -/
noncomputable def topAbelianizationEquiv (e : H ≃* K)
    (he : Continuous e) (he' : Continuous e.symm) :
    TopologicalAbelianization H ≃* TopologicalAbelianization K where
  toFun := topAbelianizationMap e.toMonoidHom he
  invFun := topAbelianizationMap e.symm.toMonoidHom he'
  left_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
  right_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
  map_mul' := (topAbelianizationMap e.toMonoidHom he).map_mul

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp] theorem orbitTopAbelianizationPush_self (U : Subgroup G) :
    orbitTopAbelianizationPush G U U le_rfl =
      MonoidHom.id (TopologicalAbelianization U) := by
  ext x
  rfl

theorem orbitTopAbelianizationPush_comp (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V) :
    (orbitTopAbelianizationPush G U V hVU).comp
        (orbitTopAbelianizationPush G V W hWV) =
      orbitTopAbelianizationPush G U W (hWV.trans hVU) := by
  ext x
  rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module53

/- Inlined from Common/ClassField/OrbitAbelianization.lean (Common.ClassField.OrbitAbelianization). -/
section NT0317Module54
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! The object part of the fundamental-group abelianization modulation.
For a finite continuous G-set, take the finite product of the topological
abelianizations of stabilizers of chosen orbit representatives. This is an
actual group construction; no modulation or structure equations are inputs. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe NT0317univ54_u
variable (G : Type NT0317univ54_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev orbitIndex (X : BSet G) := MulAction.orbitRel.Quotient G X.carrier

noncomputable def orbitRepresentative (X : BSet G) (o : orbitIndex G X) : X.carrier :=
  Quotient.out o

/-- The orbit map induced by an equivariant map of finite G-sets. -/
def orbitIndexMap {X Y : BSet G} (f : X ⟶ Y) : orbitIndex G X → orbitIndex G Y :=
  Quotient.map f.1 (by
    intro a b hab
    obtain ⟨g, hg⟩ := hab
    exact ⟨g, (f.2 g b).symm.trans (congrArg f.1 hg)⟩)

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_mk {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    orbitIndexMap G f (Quotient.mk _ x) = Quotient.mk _ (f.1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_id (X : BSet G) :
    orbitIndexMap G (𝟙 X) = id := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitIndexMap_comp {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    orbitIndexMap G (f ≫ g) = orbitIndexMap G g ∘ orbitIndexMap G f := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitRepresentative_map_related {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    MulAction.orbitRel G Y.carrier
      (f.1 (orbitRepresentative G X o))
      (orbitRepresentative G Y (orbitIndexMap G f o)) := by
  apply Quotient.exact
  change Quotient.mk _ (f.1 (Quotient.out o)) =
    Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
  rw [Quotient.out_eq]
  change orbitIndexMap G f (Quotient.mk _ (Quotient.out o)) = _
  rw [Quotient.out_eq]

/-- Finite products and sums coincide here, since the underlying G-set is finite. -/
abbrev orbitAbelianization (X : BSet G) :=
  ∀ o : orbitIndex G X,
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o)))

noncomputable def orbitAbelianizationObj (X : BSet G) : AddCommGrpCat.{NT0317univ54_u} :=
  AddCommGrpCat.of (orbitAbelianization G X)

omit [IsTopologicalGroup G] in
theorem orbitIndex_subsingleton (X : BSet G) (hX : IsConn G X) :
    Subsingleton (orbitIndex G X) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply Quotient.sound
      obtain ⟨g, hg⟩ := hX.2 b a
      exact ⟨g, hg⟩

/-- On a connected object, evaluation identifies the product with its sole
stabilizer abelianization. Identifying this representative with any chosen
point is a separate conjugation construction. -/
noncomputable def connectedOrbitEvaluation (X : BSet G) (hX : IsConn G X)
    (o : orbitIndex G X) :
    orbitAbelianization G X ≃+
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G X o))) := by
  letI := orbitIndex_subsingleton G X hX
  letI : Unique (orbitIndex G X) := ⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩
  exact AddEquiv.piUnique (fun o =>
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o))))

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module54

/- Inlined from Common/ClassField/OrbitDecomposition.lean (Common.ClassField.OrbitDecomposition). -/
section NT0317Module55
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe NT0317univ55_u
variable (G : Type NT0317univ55_u) [Group G] [TopologicalSpace G]

theorem orbitIndexMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) : Function.Injective (orbitIndexMap G f) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply Quotient.sound
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact ⟨g, hf ((f.2 g b).trans hg)⟩

theorem orbitIndexMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Function.Surjective (orbitIndexMap G f) := by
  intro o
  induction o using Quotient.inductionOn with | h y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- Disjoint invariant subobjects induce disjoint sets of orbits. -/
theorem orbitIndexMap_disjoint {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (a : orbitIndex G X) (b : orbitIndex G Y) :
    orbitIndexMap G i a ≠ orbitIndexMap G j b := by
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact h.2.2.2 a (g • b) ((j.2 g b).trans hg).symm

/-- Every orbit of a disjoint union comes from one of its two summands. -/
theorem orbitIndexMap_cover {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (o : orbitIndex G Z) :
    (∃ a, orbitIndexMap G i a = o) ∨ (∃ b, orbitIndexMap G j b = o) := by
  induction o using Quotient.inductionOn with | h z =>
    obtain (⟨x, rfl⟩ | ⟨y, rfl⟩) := h.2.2.1 z
    · exact Or.inl ⟨Quotient.mk _ x, rfl⟩
    · exact Or.inr ⟨Quotient.mk _ y, rfl⟩

/-- An equivariant injection preserves the stabilizer exactly. -/
theorem stabilizer_eq_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) = MulAction.stabilizer G x := by
  ext g
  change g • f.1 x = f.1 x ↔ g • x = x
  rw [← f.2]
  exact hf.eq_iff

/-- The orbit set of a disjoint union is the disjoint union of orbit sets. -/
noncomputable def orbitIndexDisjointUnionEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    orbitIndex G X ⊕ orbitIndex G Y ≃ orbitIndex G Z :=
  Equiv.ofBijective (Sum.elim (orbitIndexMap G i) (orbitIndexMap G j)) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (orbitIndexMap_injective G i h.1 hab)
        | inr b => exact False.elim (orbitIndexMap_disjoint G i j h a b hab)
      | inr a =>
        cases b with
        | inl b => exact False.elim (orbitIndexMap_disjoint G i j h b a hab.symm)
        | inr b => exact congrArg Sum.inr (orbitIndexMap_injective G j h.2.1 hab)
    · intro z
      obtain (⟨a, ha⟩ | ⟨b, hb⟩) := orbitIndexMap_cover G i j h z
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module55

/- Inlined from Common/ClassField/OrbitSubobjects.lean (Common.ClassField.OrbitSubobjects). -/
section NT0317Module56
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Connected orbit subobjects of finite continuous G-sets, used to reduce
the concrete modulation's structural identities to pointed connected pieces. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe NT0317univ56_u
variable (G : Type NT0317univ56_u) [Group G] [TopologicalSpace G]

noncomputable def orbitSubobject (X : BSet G) (o : orbitIndex G X) : BSet G where
  carrier := MulAction.orbit G o.out
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

def orbitSubobjectInclusion (X : BSet G) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

theorem orbitSubobject_connected (X : BSet G) (o : orbitIndex G X) :
    IsConn G (orbitSubobject G X o) := by
  constructor
  · exact ⟨⟨o.out, MulAction.mem_orbit_self _⟩⟩
  · intro a b
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    change s • o.out = a.1 at hs
    change t • o.out = b.1 at ht
    refine ⟨t * s⁻¹, Subtype.ext ?_⟩
    change (t * s⁻¹) • a.1 = b.1
    rw [mul_smul, ← hs, inv_smul_smul, ht]

@[simp] theorem orbitSubobjectInclusion_injective (X : BSet G) (o : orbitIndex G X) :
    Function.Injective (orbitSubobjectInclusion G X o).1 := Subtype.val_injective

theorem orbitSubobjectInclusion_orbit (X : BSet G) (o : orbitIndex G X)
    (x : (orbitSubobject G X o).carrier) :
    (Quotient.mk _ ((orbitSubobjectInclusion G X o).1 x) : orbitIndex G X) = o := by
  calc
    Quotient.mk _ x.1 = Quotient.mk _ o.out := Quotient.sound x.2
    _ = o := Quotient.out_eq o

/-- Inclusion of an orbit sends its unique orbit index to the original one. -/
theorem orbitSubobjectInclusion_index (X : BSet G) (o : orbitIndex G X)
    (p : orbitIndex G (orbitSubobject G X o)) :
    orbitIndexMap G (orbitSubobjectInclusion G X o) p = o := by
  induction p using Quotient.inductionOn with | h x =>
    exact orbitSubobjectInclusion_orbit G X o x

/-- Every equivariant map restricts to the corresponding connected orbits. -/
def orbitSubobjectMap {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ orbitSubobject G Y (orbitIndexMap G f o) :=
  ⟨fun x => ⟨f.1 x.1, by
      change MulAction.orbitRel G Y.carrier (f.1 x.1)
        (Quotient.out (orbitIndexMap G f o))
      apply Quotient.exact
      change (Quotient.mk _ (f.1 x.1) : orbitIndex G Y) =
        Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
      rw [Quotient.out_eq]
      change orbitIndexMap G f (Quotient.mk _ x.1) = orbitIndexMap G f o
      exact congrArg (orbitIndexMap G f) (orbitSubobjectInclusion_orbit G X o x)⟩,
    fun s x => Subtype.ext (f.2 s x.1)⟩

theorem orbitSubobjectMap_square {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobjectMap G f o ≫ orbitSubobjectInclusion G Y (orbitIndexMap G f o) =
      orbitSubobjectInclusion G X o ≫ f := rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module56

/- Inlined from .workspace/tmp/NT0317FiniteOrbitDecomposition.lean (NT0317FiniteOrbitDecomposition). -/
section NT0317Module57
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/- Adapted from the finite-orbit comparison proof in
   `solutions/Neukirch_ANT_IV_6_Ex11.lean`. -/
namespace NT0317FiniteOrbitDecomposition
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe NT0317univ57_u
variable {G : Type NT0317univ57_u} [Group G] [TopologicalSpace G]

private noncomputable instance (X : BSet G) : Fintype (orbitIndex G X) :=
  Fintype.ofFinite _

private noncomputable def orbitPartCarrier (X : BSet G) (S : Finset (orbitIndex G X)) :
    SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk _ x : orbitIndex G X) ∈ S}
  smul_mem' g x hx := by
    have h : (Quotient.mk _ (g • x) : orbitIndex G X) = Quotient.mk _ x :=
      Quotient.sound ⟨g, rfl⟩
    change (Quotient.mk _ (g • x) : orbitIndex G X) ∈ S
    rw [h]
    exact hx

private noncomputable def orbitPart (X : BSet G) (S : Finset (orbitIndex G X)) :
    BSet G where
  carrier := orbitPartCarrier X S
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

private def orbitPartInclusion (X : BSet G) (S : Finset (orbitIndex G X)) :
    orbitPart X S ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

private def orbitToPart (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∈ S) :
    orbitSubobject G X o ⟶ orbitPart X S :=
  ⟨fun x => ⟨x.1, by
      change (Quotient.mk _ x.1 : orbitIndex G X) ∈ S
      have h := orbitSubobjectInclusion_orbit G X o x
      change (Quotient.mk _ x.1 : orbitIndex G X) = o at h
      rw [h]
      exact ho⟩,
    fun _ _ => Subtype.ext rfl⟩

private def orbitPartInsertLeft (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitSubobject G X o ⟶ orbitPart X (Finset.cons o S ho) :=
  orbitToPart X (Finset.cons o S ho) o (Finset.mem_cons_self o S)

private def orbitPartInsertRight (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitPart X S ⟶ orbitPart X (Finset.cons o S ho) :=
  ⟨fun x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartInsert_disjoint (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    IsDisjointUnion G (orbitSubobject G X o) (orbitPart X S)
      (orbitPart X (Finset.cons o S ho))
      (orbitPartInsertLeft X S o ho) (orbitPartInsertRight X S o ho) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertLeft, orbitToPart] using congrArg Subtype.val h
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertRight] using congrArg Subtype.val h
  · intro z
    by_cases hz : (Quotient.mk _ z.1 : orbitIndex G X) = o
    · left
      refine ⟨⟨z.1, ?_⟩, Subtype.ext rfl⟩
      exact Quotient.exact (hz.trans (Quotient.out_eq o).symm)
    · right
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      exact (Finset.mem_cons.mp z.2).resolve_left hz
  · intro q y h
    have hq := orbitSubobjectInclusion_orbit G X o q
    have hy : (Quotient.mk _ y.1 : orbitIndex G X) ∈ S := y.2
    apply ho
    have heq : q.1 = y.1 := congrArg Subtype.val h
    change (Quotient.mk _ q.1 : orbitIndex G X) = o at hq
    rw [← heq, hq] at hy
    exact hy

private theorem orbitPart_empty_subsingleton (B : GModulation G) (X : BSet G) :
    Subsingleton (B.obj (orbitPart X ∅)) := by
  constructor
  intro a b
  let E := orbitPart X ∅
  have hempty (x : E.carrier) : False := by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈ (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx
  have hu : IsDisjointUnion G E E E (𝟙 E) (𝟙 E) := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro z; exact False.elim (hempty z)
    · intro x; exact False.elim (hempty x)
  have hs := (B.additive (𝟙 E) (𝟙 E) hu).2 (a, b)
  obtain ⟨c, hc⟩ := hs
  have ha : c = a := by
    have := congrArg Prod.fst hc
    simpa [B.pull_id] using this
  have hb : c = b := by
    have := congrArg Prod.snd hc
    simpa [B.pull_id] using this
  exact ha.symm.trans hb

private noncomputable def orbitPartPullTuple (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    B.obj (orbitPart X S) →
      (∀ o : {o : orbitIndex G X // o ∈ S}, B.obj (orbitSubobject G X o.1)) :=
  fun b o => B.pull (orbitToPart X S o.1 o.2) b

private theorem orbitPartPullTuple_bijective (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    Function.Bijective (orbitPartPullTuple B X S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro a b _
        exact (orbitPart_empty_subsingleton B X).elim a b
      · intro f
        exact ⟨0, by funext o; exact False.elim (Finset.notMem_empty o.1 o.2)⟩
  | @insert o S ho ih =>
      rw [← Finset.cons_eq_insert o S ho]
      let L := orbitPartInsertLeft X S o ho
      let R := orbitPartInsertRight X S o ho
      let split : B.obj (orbitPart X (Finset.cons o S ho)) →
          B.obj (orbitSubobject G X o) × B.obj (orbitPart X S) :=
        fun b => (B.pull L b, B.pull R b)
      have hsplit : Function.Bijective split :=
        B.additive L R (orbitPartInsert_disjoint X S o ho)
      let tail : B.obj (orbitPart X S) →
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) :=
        orbitPartPullTuple B X S
      have htail : Function.Bijective tail := ih
      let pack : B.obj (orbitSubobject G X o) ×
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) →
          (∀ p : {p : orbitIndex G X // p ∈ Finset.cons o S ho},
            B.obj (orbitSubobject G X p.1)) := fun z p =>
        if hpo : p.1 = o then hpo.symm ▸ z.1
        else z.2 ⟨p.1, (Finset.mem_cons.mp p.2).resolve_left hpo⟩
      have hpack : Function.Bijective pack := by
        constructor
        · intro a b hab
          apply Prod.ext
          · have h := congr_fun hab ⟨o, Finset.mem_cons_self o S⟩
            simpa [pack] using h
          · funext p
            have h := congr_fun hab ⟨p.1, Finset.mem_cons_of_mem p.2⟩
            have hne : p.1 ≠ o := fun hp => ho (hp ▸ p.2)
            simpa only [pack, dif_neg hne] using h
        · intro f
          let z0 := f ⟨o, Finset.mem_cons_self o S⟩
          let zS : ∀ p : {p : orbitIndex G X // p ∈ S},
              B.obj (orbitSubobject G X p.1) :=
            fun p => f ⟨p.1, Finset.mem_cons_of_mem p.2⟩
          refine ⟨(z0, zS), ?_⟩
          funext p
          simp only [pack]
          split_ifs with hp
          · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
            subst p
            rfl
          · rfl
      have hcomposite : Function.Bijective
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) :=
        hpack.comp ((Function.bijective_id.prodMap htail).comp hsplit)
      rw [show orbitPartPullTuple B X (Finset.cons o S ho) =
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) from ?_]
      · exact hcomposite
      · funext b p
        simp only [orbitPartPullTuple, split, tail, pack]
        split_ifs with hp
        · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
          subst p
          rfl
        · have hpS : p.1 ∈ S := (Finset.mem_cons.mp p.2).resolve_left hp
          change B.pull (orbitToPart X (Finset.cons o S ho) p.1 p.2) b =
            B.pull (orbitToPart X S p.1 hpS) (B.pull R b)
          have hc : orbitToPart X S p.1 hpS ≫ R =
              orbitToPart X (Finset.cons o S ho) p.1 p.2 := by
            apply Subtype.ext
            rfl
          have hcomp := DFunLike.congr_fun (B.pull_comp (orbitToPart X S p.1 hpS) R) b
          rw [hc] at hcomp
          exact hcomp

private noncomputable def orbitPartFullTo (X : BSet G) : orbitPart X Finset.univ ⟶ X :=
  orbitPartInclusion X Finset.univ

private noncomputable def orbitPartFullFrom (X : BSet G) : X ⟶ orbitPart X Finset.univ :=
  ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartFull_left (X : BSet G) :
    orbitPartFullFrom X ≫ orbitPartFullTo X = 𝟙 X := rfl

private theorem orbitPartFull_right (X : BSet G) :
    orbitPartFullTo X ≫ orbitPartFullFrom X = 𝟙 (orbitPart X Finset.univ) := rfl

private theorem orbitPartFull_pull_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (B.pull (orbitPartFullTo X)) := by
  let f := B.pull (orbitPartFullTo X)
  let g := B.pull (orbitPartFullFrom X)
  have hfg : f.comp g = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullTo X)).comp (B.pull (orbitPartFullFrom X)) = _
    rw [← B.pull_comp, orbitPartFull_right, B.pull_id]
  have hgf : g.comp f = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullFrom X)).comp (B.pull (orbitPartFullTo X)) = _
    rw [← B.pull_comp, orbitPartFull_left, B.pull_id]
  exact ⟨fun a b h => by
      have := congrArg g h
      have ha := DFunLike.congr_fun hgf a
      have hb := DFunLike.congr_fun hgf b
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        ha.symm.trans (this.trans hb),
    fun b => ⟨g b, DFunLike.congr_fun hfg b⟩⟩

noncomputable def allOrbitPullTuple (B : GModulation G) (X : BSet G) :
    B.obj X → (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
  fun b o => B.pull (orbitSubobjectInclusion G X o) b

theorem allOrbitPullTuple_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (allOrbitPullTuple B X) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  let p := B.pull (orbitPartFullTo X)
  let t := orbitPartPullTuple B X Finset.univ
  let drop : (∀ o : {o : orbitIndex G X // o ∈ (Finset.univ : Finset (orbitIndex G X))},
      B.obj (orbitSubobject G X o.1)) →
      (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
    fun a o => a ⟨o, Finset.mem_univ o⟩
  have hdrop : Function.Bijective drop := by
    constructor
    · intro a b h
      funext o
      have := congr_fun h o.1
      simpa only [drop] using this
    · intro a
      exact ⟨fun o => a o.1, by funext o; rfl⟩
  have hc : allOrbitPullTuple B X = fun b => drop (t (p b)) := by
    funext b o
    change B.pull (orbitSubobjectInclusion G X o) b =
      B.pull (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (B.pull (orbitPartFullTo X) b)
    have hp := DFunLike.congr_fun
      (B.pull_comp (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (orbitPartFullTo X)) b
    have hm : orbitToPart X Finset.univ o (Finset.mem_univ o) ≫
        orbitPartFullTo X = orbitSubobjectInclusion G X o := rfl
    rw [hm] at hp
    exact hp
  rw [hc]
  exact hdrop.comp ((orbitPartPullTuple_bijective B X Finset.univ).comp
    (orbitPartFull_pull_bijective B X))

private theorem self_cartesian_of_injective {X Z : BSet G} (i : X ⟶ Z)
    (hi : Function.Injective i.1) :
    IsCartesianSq G X Z X X (𝟙 X) (𝟙 X) i i := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a b hab
  exact ⟨a, ⟨rfl, hi hab ▸ rfl⟩, fun w hw => hw.1⟩

theorem pull_push_self_of_injective (B : GModulation G) {X Z : BSet G}
    (i : X ⟶ Z) (hi : Function.Injective i.1) :
    (B.pull i).comp (B.push i) = AddMonoidHom.id _ := by
  have hm := B.mackey (𝟙 X) (𝟙 X) i i (self_cartesian_of_injective i hi)
  symm
  simpa only [B.pull_id, B.push_id, AddMonoidHom.comp_id,
    AddMonoidHom.id_comp] using hm

private theorem orbitPart_empty_map (B : GModulation G) (X Y : BSet G)
    (f : orbitPart X ∅ ⟶ Y) (a : B.obj (orbitPart X ∅)) :
    B.push f a = 0 := by
  have ha : a = 0 := (orbitPart_empty_subsingleton B X).elim a 0
  rw [ha, map_zero]

private def orbitPartEmptyTo (X Y : BSet G) : orbitPart X ∅ ⟶ Y :=
  ⟨fun x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx),
    fun _ x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx)⟩

private theorem disjoint_cartesian_empty (X : BSet G) {L R Z : BSet G}
    (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) :
    IsCartesianSq G R Z (orbitPart X ∅) L
      (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i := by
  refine ⟨fun x => False.elim (by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
        (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx), ?_⟩
  intro a b hab
  exact False.elim (h b a hab.symm)

theorem pull_push_disjoint_eq_zero (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) (a : B.obj R) :
    B.pull i (B.push j a) = 0 := by
  have hm := DFunLike.congr_fun
    (B.mackey (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i
      (disjoint_cartesian_empty X i j h)) a
  change B.push (orbitPartEmptyTo X L) (B.pull (orbitPartEmptyTo X R) a) =
    B.pull i (B.push j a) at hm
  rw [orbitPart_empty_map B X L _] at hm
  exact hm.symm

theorem allOrbitPullTuple_push_self (B : GModulation G) (X : BSet G)
    (o : orbitIndex G X) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X o)
      (B.push (orbitSubobjectInclusion G X o) a) = a :=
  DFunLike.congr_fun
    (pull_push_self_of_injective B (orbitSubobjectInclusion G X o)
      (orbitSubobjectInclusion_injective G X o)) a

theorem allOrbitPullTuple_push_other (B : GModulation G) (X : BSet G)
    (o p : orbitIndex G X) (h : p ≠ o) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X p)
      (B.push (orbitSubobjectInclusion G X o) a) = 0 := by
  apply pull_push_disjoint_eq_zero B X
  intro x y heq
  apply h
  have hx := orbitSubobjectInclusion_orbit G X p x
  have hy := orbitSubobjectInclusion_orbit G X o y
  change (Quotient.mk _ x.1 : orbitIndex G X) = p at hx
  change (Quotient.mk _ y.1 : orbitIndex G X) = o at hy
  rw [← hx, ← hy]
  exact congrArg (fun z : X.carrier => (Quotient.mk _ z : orbitIndex G X)) heq

theorem sum_orbit_push (B : GModulation G) (X : BSet G) (a : B.obj X) :
    ∑ o : orbitIndex G X,
      B.push (orbitSubobjectInclusion G X o)
        (B.pull (orbitSubobjectInclusion G X o) a) = a := by
  apply (allOrbitPullTuple_bijective B X).1
  funext p
  change B.pull (orbitSubobjectInclusion G X p) _ = _
  rw [map_sum, Finset.sum_eq_single p]
  · exact allOrbitPullTuple_push_self B X p _
  · intro o _ h
    exact allOrbitPullTuple_push_other B X o p (Ne.symm h) _
  · simp

end NT0317FiniteOrbitDecomposition


end NT0317Module57

/- Inlined from .workspace/tmp/NT0317FiniteMackeyTrace.lean (NT0317FiniteMackeyTrace). -/
section NT0317Module58
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Finite disjoint-union form of Mackey base change.
The orbit decomposition used here is adapted, with attribution preserved,
from NT0314 and the NT0310 standalone solution. -/
namespace NT0317FiniteMackeyTrace
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open scoped BigOperators
universe NT0317univ58_u
variable {G : Type NT0317univ58_u} [Group G] [TopologicalSpace G]

noncomputable def copies (ι : Type NT0317univ58_u) [Finite ι] (X : BSet G) : BSet G where
  carrier := ι × X.carrier
  act := { smul := fun g x => (x.1, g • x.2)
           one_smul := fun x => Prod.ext rfl (one_smul G x.2)
           mul_smul := fun g h x => Prod.ext rfl (mul_smul g h x.2) }
  cont x := by
    change IsOpen {g : G | (x.1, g • x.2) = x}
    have he : {g : G | (x.1, g • x.2) = x} = {g : G | g • x.2 = x.2} := by
      ext g
      change (x.1, g • x.2) = (x.1, x.2) ↔ _
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    rw [he]
    exact X.cont x.2

def copyInclusion {ι : Type NT0317univ58_u} [Finite ι] (X : BSet G) (i : ι) :
    X ⟶ copies ι X := ⟨fun x => (i, x), fun _ _ => rfl⟩

theorem copy_pull_ext {ι : Type NT0317univ58_u} [Finite ι] (A : GModulation G)
    (X : BSet G) {a b : A.obj (copies ι X)}
    (h : ∀ i, A.pull (copyInclusion X i) a = A.pull (copyInclusion X i) b) : a = b := by
  apply (NT0317FiniteOrbitDecomposition.allOrbitPullTuple_bijective A (copies ι X)).1
  funext o
  let i : ι := o.out.1
  have hindex (x : (orbitSubobject G (copies ι X) o).carrier) : x.1.1 = i := by
    obtain ⟨g, hg⟩ := x.2
    exact (congrArg Prod.fst hg).symm
  let q : orbitSubobject G (copies ι X) o ⟶ X :=
    ⟨fun x => x.1.2, fun _ _ => rfl⟩
  have hq : q ≫ copyInclusion X i = orbitSubobjectInclusion G (copies ι X) o := by
    apply Subtype.ext
    funext x
    exact Prod.ext (hindex x).symm rfl
  change A.pull (orbitSubobjectInclusion G (copies ι X) o) a =
    A.pull (orbitSubobjectInclusion G (copies ι X) o) b
  rw [← hq, A.pull_comp]
  exact congrArg (A.pull q) (h i)

theorem sum_copy_push_pull {ι : Type NT0317univ58_u} [Fintype ι] (A : GModulation G)
    (X : BSet G) (a : A.obj (copies ι X)) :
    ∑ i, A.push (copyInclusion X i) (A.pull (copyInclusion X i) a) = a := by
  classical
  apply copy_pull_ext A X
  intro j
  rw [map_sum, Finset.sum_eq_single j]
  · exact DFunLike.congr_fun
      (NT0317FiniteOrbitDecomposition.pull_push_self_of_injective A
        (copyInclusion X j) (by intro x y h; exact congrArg Prod.snd h)) _
  · intro i _ hij
    apply NT0317FiniteOrbitDecomposition.pull_push_disjoint_eq_zero A X
    intro x y h
    exact hij (congrArg Prod.fst h).symm
  · simp

def familyMor {ι : Type NT0317univ58_u} [Finite ι] {X Y : BSet G} (f : ι → (X ⟶ Y)) :
    copies ι X ⟶ Y := ⟨fun x => (f x.1).1 x.2, fun g x => (f x.1).2 g x.2⟩

theorem copy_family {ι : Type NT0317univ58_u} [Finite ι] {X Y : BSet G}
    (f : ι → (X ⟶ Y)) (i : ι) : copyInclusion X i ≫ familyMor f = f i := rfl

/-- A finite decomposition of the Cartesian square gives the undivided
Mackey sum. No refinement or fibre-cardinality factor is introduced. -/
theorem mackey_family {ι : Type NT0317univ58_u} [Fintype ι] (A : GModulation G)
    {X Y P Q : BSet G} (f : X ⟶ Y) (g : Q ⟶ Y)
    (left : ι → (P ⟶ X)) (right : ι → (P ⟶ Q))
    (hcart : IsCartesianSq G X Y (copies ι P) Q
      (familyMor left) (familyMor right) f g) (a : A.obj X) :
    A.pull g (A.push f a) = ∑ i, A.push (right i) (A.pull (left i) a) := by
  have hm := DFunLike.congr_fun (A.mackey _ _ _ _ hcart) a
  change A.push (familyMor right) (A.pull (familyMor left) a) =
    A.pull g (A.push f a) at hm
  rw [← hm, ← sum_copy_push_pull A P (A.pull (familyMor left) a), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp := DFunLike.congr_fun (A.push_comp (copyInclusion P i) (familyMor right))
    (A.pull (copyInclusion P i) (A.pull (familyMor left) a))
  have hq := DFunLike.congr_fun (A.pull_comp (copyInclusion P i) (familyMor left)) a
  rw [copy_family] at hp hq
  simp only [AddMonoidHom.comp_apply] at hp hq
  exact hp.symm.trans (congrArg (A.push (right i)) hq.symm)

end NT0317FiniteMackeyTrace

namespace NT0317FiniteMackeyTrace
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open scoped BigOperators
universe NT0317univ58_u
variable {G : Type NT0317univ58_u} [Group G] [TopologicalSpace G]

theorem deck_eval_injective {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (x : X.carrier) :
    Function.Injective (fun e : ↥(deck G f) => e.val x) := by
  intro e e' he
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨g, rfl⟩ := hX.2 x z
  exact (e.2.1 g x).trans ((congrArg (g • ·) he).trans (e'.2.1 g x).symm)

/-- A split pullback of a Galois map is the disjoint union indexed by its
actual deck transformations. -/
theorem galois_split_cartesian {X Y Q : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (g : Q ⟶ Y) (h : Q ⟶ X) (hh : h ≫ f = g) :
    IsCartesianSq G X Y (copies ↥(deck G f) Q) Q
      (familyMor (fun e => h ≫ deckMor G f e))
      (familyMor (fun _ : ↥(deck G f) => 𝟙 Q)) f g := by
  constructor
  · intro w
    change f.1 (w.1.val (h.1 w.2)) = g.1 w.2
    rw [w.1.2.2]
    exact congrArg (fun m : Q ⟶ Y => m.1 w.2) hh
  · intro a b hab
    have hfib : f.1 (h.1 b) = f.1 a := by
      exact (congrArg (fun m : Q ⟶ Y => m.1 b) hh).trans hab.symm
    obtain ⟨e, he, hea⟩ := hf.2.2 (h.1 b) a hfib
    refine ⟨(⟨e, he⟩, b), ⟨hea, rfl⟩, ?_⟩
    intro w hw
    apply Prod.ext
    · apply deck_eval_injective f hf.1 (h.1 b)
      change w.1.val (h.1 b) = e (h.1 b)
      have hwb : w.2 = b := hw.2
      have hwa : w.1.val (h.1 w.2) = a := hw.1
      rw [hwb] at hwa
      exact hwa.trans hea.symm
    · exact hw.2

/-- The unscaled norm comparison after any split Galois base change. -/
theorem pull_push_galois_split (A : GModulation G)
    {X Y Q : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (g : Q ⟶ Y) (h : Q ⟶ X) (hh : h ≫ f = g) (a : A.obj X) :
    letI : Fintype ↥(deck G f) := Fintype.ofFinite _
    A.pull g (A.push f a) =
      ∑ e : ↥(deck G f), A.pull (h ≫ deckMor G f e) a := by
  classical
  letI : Fintype ↥(deck G f) := Fintype.ofFinite _
  have hm := mackey_family A f g (fun e => h ≫ deckMor G f e)
    (fun _ : ↥(deck G f) => 𝟙 Q) (galois_split_cartesian f hf g h hh) a
  simpa only [A.push_id, AddMonoidHom.id_apply] using hm

/-- Finite Galois trace in an arbitrary modulation, derived only from
additivity and Mackey base change. -/
theorem pull_push_galois (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (a : A.obj X) :
    letI : Fintype ↥(deck G f) := Fintype.ofFinite _
    A.pull f (A.push f a) = ∑ e : ↥(deck G f), A.pull (deckMor G f e) a := by
  simpa only [Category.id_comp] using
    pull_push_galois_split A f hf f (𝟙 X) (Category.id_comp f) a

end NT0317FiniteMackeyTrace


end NT0317Module58

/- Inlined from .workspace/tmp/NT0317InertiaSaturationAction.lean (NT0317InertiaSaturationAction). -/
section NT0317Module59
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317InertiaSaturationAction

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey

universe NT0317univ59_u
variable {G : Type NT0317univ59_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

def rightTranslation
    (S : OpenSubgroup G) (σ : G)
    (hσnorm : σ ∈ Subgroup.normalizer S.toSubgroup) :
    quotObj G S.toSubgroup S.isOpen ⟶ quotObj G S.toSubgroup S.isOpen :=
  ⟨fun q => Quotient.liftOn' q
      (fun g : G => (QuotientGroup.mk (g * σ⁻¹) : G ⧸ S.toSubgroup))
      (by
        intro a b hab
        apply QuotientGroup.eq.mpr
        have habS : a⁻¹ * b ∈ S.toSubgroup := QuotientGroup.leftRel_apply.mp hab
        have hc := (Subgroup.mem_normalizer_iff.mp hσnorm) (a⁻¹ * b)
        have hconj : σ * (a⁻¹ * b) * σ⁻¹ ∈ S.toSubgroup := hc.mp habS
        convert hconj using 1 <;> group),
    by
      intro g q
      induction q using QuotientGroup.induction_on with
      | _ a =>
        change QuotientGroup.mk (g * a * σ⁻¹) = QuotientGroup.mk (g * (a * σ⁻¹))
        rw [mul_assoc]⟩

@[simp] theorem rightTranslation_mk
    (S : OpenSubgroup G) (σ : G)
    (hσnorm : σ ∈ Subgroup.normalizer S.toSubgroup) (g : G) :
    (rightTranslation S σ hσnorm).1 (QuotientGroup.mk g) =
      (QuotientGroup.mk (g * σ⁻¹) : G ⧸ S.toSubgroup) := rfl

theorem rightTranslation_projection_commutes
    (W V : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup)
    (σ : G) (hσV : σ ∈ Subgroup.normalizer V.toSubgroup)
    (hσW : σ ∈ Subgroup.normalizer W.toSubgroup) :
    rightTranslation V σ hσV ≫ quotientProj V W hVW =
      quotientProj V W hVW ≫ rightTranslation W σ hσW := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change (quotientProj V W hVW).1
        ((rightTranslation V σ hσV).1 (QuotientGroup.mk g)) =
      (rightTranslation W σ hσW).1
        ((quotientProj V W hVW).1 (QuotientGroup.mk g))
    simp only [rightTranslation_mk, quotientProj_mk]

theorem rightTranslation_inertia_saturation_commutes
    (W : OpenSubgroup G) (J : Subgroup G)
    (σ : G) (hσW : σ ∈ Subgroup.normalizer W.toSubgroup)
    (hσJ : σ ∈ Subgroup.normalizer J) :
    rightTranslation W σ hσW ≫
        quotientProj W (saturation W J) le_sup_left =
      quotientProj W (saturation W J) le_sup_left ≫
        rightTranslation (saturation W J) σ
          ((Subgroup.normalizer_inf_normalizer_le_normalizer_sup
            W.toSubgroup J) ⟨hσW, hσJ⟩) := by
  exact rightTranslation_projection_commutes (saturation W J) W
    le_sup_left σ hσW _

theorem rightTranslation_cartesian_projection
    (W V : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup)
    (σ : G) (hσV : σ ∈ Subgroup.normalizer V.toSubgroup)
    (hσW : σ ∈ Subgroup.normalizer W.toSubgroup) :
    IsCartesianSq G
      (quotObj G V.toSubgroup V.isOpen)
      (quotObj G W.toSubgroup W.isOpen)
      (quotObj G V.toSubgroup V.isOpen)
      (quotObj G W.toSubgroup W.isOpen)
      (rightTranslation V σ hσV)
      (quotientProj V W hVW)
      (quotientProj V W hVW)
      (rightTranslation W σ hσW) := by
  constructor
  · intro q
    exact congrArg (fun e => e.1 q)
      (rightTranslation_projection_commutes W V hVW σ hσV hσW)
  · intro a b hab
    have hσVInv : σ⁻¹ ∈ Subgroup.normalizer V.toSubgroup :=
      (Subgroup.normalizer V.toSubgroup).inv_mem (x := σ) hσV
    have hσWInv : σ⁻¹ ∈ Subgroup.normalizer W.toSubgroup :=
      (Subgroup.normalizer W.toSubgroup).inv_mem (x := σ) hσW
    let eVInv := rightTranslation V σ⁻¹ hσVInv
    let eWInv := rightTranslation W σ⁻¹ hσWInv
    have hVleft : ∀ q,
        (rightTranslation V σ hσV).1 (eVInv.1 q) = q := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
        congr 1
        group
    have hVright : ∀ q,
        eVInv.1 ((rightTranslation V σ hσV).1 q) = q := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change QuotientGroup.mk ((g * σ⁻¹) * (σ⁻¹)⁻¹) = QuotientGroup.mk g
        congr 1
        group
    have hWleft : ∀ q,
        (rightTranslation W σ hσW).1 (eWInv.1 q) = q := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change QuotientGroup.mk ((g * (σ⁻¹)⁻¹) * σ⁻¹) = QuotientGroup.mk g
        congr 1
        group
    have hWright : ∀ q,
        eWInv.1 ((rightTranslation W σ hσW).1 q) = q := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change QuotientGroup.mk ((g * σ⁻¹) * (σ⁻¹)⁻¹) = QuotientGroup.mk g
        congr 1
        group
    refine ⟨eVInv.1 a, ?_, ?_⟩
    · constructor
      · exact hVleft a
      · have hcomm := congrArg (fun e => e.1 (eVInv.1 a))
          (rightTranslation_projection_commutes W V hVW σ hσV hσW)
        change (quotientProj V W hVW).1
            ((rightTranslation V σ hσV).1 (eVInv.1 a)) =
          (rightTranslation W σ hσW).1
            ((quotientProj V W hVW).1 (eVInv.1 a)) at hcomm
        rw [hVleft] at hcomm
        have hcommInv := congrArg (fun e => e.1 a)
          (rightTranslation_projection_commutes W V hVW σ⁻¹
            hσVInv hσWInv)
        change (quotientProj V W hVW).1 (eVInv.1 a) =
          eWInv.1 ((quotientProj V W hVW).1 a) at hcommInv
        rw [hcommInv, hab, hWright]
    · intro z hz
      have hz1 := hz.1
      change (rightTranslation V σ hσV).1 z = a at hz1
      calc
        z = eVInv.1 ((rightTranslation V σ hσV).1 z) := (hVright z).symm
        _ = eVInv.1 a := by rw [hz1]

theorem push_rightTranslation_commutes
    (A : GModulation G)
    (W V : OpenSubgroup G) (hVW : V.toSubgroup ≤ W.toSubgroup)
    (σ : G) (hσV : σ ∈ Subgroup.normalizer V.toSubgroup)
    (hσW : σ ∈ Subgroup.normalizer W.toSubgroup) :
    (A.push (quotientProj V W hVW)).comp
      (A.pull (rightTranslation V σ hσV)) =
    (A.pull (rightTranslation W σ hσW)).comp
      (A.push (quotientProj V W hVW)) := by
  exact A.mackey _ _ _ _
    (rightTranslation_cartesian_projection W V hVW σ hσV hσW)

theorem push_saturation_rightTranslation_commutes
    (A : GModulation G) (W : OpenSubgroup G) (J : Subgroup G)
    (σ : G) (hσW : σ ∈ Subgroup.normalizer W.toSubgroup)
    (hσJ : σ ∈ Subgroup.normalizer J) :
    let hσS : σ ∈ Subgroup.normalizer (saturation W J).toSubgroup :=
      (Subgroup.normalizer_inf_normalizer_le_normalizer_sup
        W.toSubgroup J) ⟨hσW, hσJ⟩
    (A.push (quotientProj W (saturation W J) le_sup_left)).comp
      (A.pull (rightTranslation W σ hσW)) =
    (A.pull (rightTranslation (saturation W J) σ hσS)).comp
      (A.push (quotientProj W (saturation W J) le_sup_left)) := by
  dsimp only
  exact push_rightTranslation_commutes A (saturation W J) W
    le_sup_left σ hσW _

theorem rightTranslation_eq_id_of_mem
    (S : OpenSubgroup G) (σ : G) (hσS : σ ∈ S.toSubgroup)
    (hσnorm : σ ∈ Subgroup.normalizer S.toSubgroup) :
    rightTranslation S σ hσnorm = 𝟙 _ := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change (QuotientGroup.mk (g * σ⁻¹) : G ⧸ S.toSubgroup) = QuotientGroup.mk g
    apply QuotientGroup.eq.mpr
    simpa using S.toSubgroup.inv_mem hσS

theorem push_saturation_rightTranslation_fixed
    (A : GModulation G) (W : OpenSubgroup G) (J : Subgroup G)
    (σ : G) (hσW : σ ∈ Subgroup.normalizer W.toSubgroup)
    (hσJ : σ ∈ J) :
    (A.push (quotientProj W (saturation W J) le_sup_left)).comp
      (A.pull (rightTranslation W σ hσW)) =
    A.push (quotientProj W (saturation W J) le_sup_left) := by
  have hσJnorm : σ ∈ Subgroup.normalizer J :=
    Subgroup.le_normalizer hσJ
  have hcomm := push_saturation_rightTranslation_commutes
    A W J σ hσW hσJnorm
  dsimp only at hcomm
  have hσS : σ ∈ (saturation W J).toSubgroup :=
    Subgroup.mem_sup_right hσJ
  rw [rightTranslation_eq_id_of_mem (saturation W J) σ hσS] at hcomm
  rw [A.pull_id] at hcomm
  simpa using hcomm


end NT0317InertiaSaturationAction


end NT0317Module59

/- Inlined from .workspace/tmp/NT0317ModulationPowerSum.lean (NT0317ModulationPowerSum). -/
section NT0317Module60
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-!
# NT-0317: finite power sums in a modulation object

This is the modulation analogue of the elementary Frobenius power-sum
calculation used in the class-formation proof.  It only uses the additive
endomorphism attached to an endomorphism of a finite `G`-set, so no ambient
infinite representation is needed.
-/

namespace NT0317ModulationPowerSum

open scoped BigOperators

noncomputable section

universe NT0317univ60_u NT0317univ60_v

/-- The finite power sum `x + F x + ... + F^(n-1) x`. -/
def powerSum {M : Type NT0317univ60_v} [AddCommGroup M] (F : M →+ M) (n : ℕ) (x : M) : M :=
  ∑ i ∈ Finset.range n, (F : M → M)^[i] x

@[simp]
theorem powerSum_zero {M : Type NT0317univ60_v} [AddCommGroup M] (F : M →+ M) (x : M) :
    powerSum F 0 x = 0 := by
  simp [powerSum]

@[simp]
theorem powerSum_succ {M : Type NT0317univ60_v} [AddCommGroup M] (F : M →+ M)
    (n : ℕ) (x : M) :
    powerSum F (n + 1) x = powerSum F n x + (F : M → M)^[n] x := by
  simp [powerSum, Finset.sum_range_succ]

/-- Applying `F - 1` to a finite power sum telescopes. -/
theorem map_powerSum_sub {M : Type NT0317univ60_v} [AddCommGroup M] (F : M →+ M)
    (n : ℕ) (x : M) :
    F (powerSum F n x) - powerSum F n x = (F : M → M)^[n] x - x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [powerSum_succ, map_add, add_sub_add_comm, ih]
      rw [Function.iterate_succ_apply']
      abel

/-- The three-term power-sum identity used in reciprocity multiplicativity.
The maps `T₄`, `T₁`, and `T₃` record the finite action remainders.
Only their values on the three chosen prime elements are needed. -/
theorem three_powerSums_action_sub
    {M : Type NT0317univ60_v} [AddCommGroup M]
    (F T₄ T₁ T₃ : M →+ M)
    (n₄ n₁ n₃ : ℕ) (p₄ p₁ p₃ : M)
    (h₄ : T₄ p₄ = (F : M → M)^[n₄] p₄)
    (h₁ : T₁ p₁ = (F : M → M)^[n₁] p₁)
    (h₃ : T₃ p₃ = (F : M → M)^[n₃] p₃) :
    let w := powerSum F n₄ p₄ + powerSum F n₁ p₁ -
      powerSum F n₃ p₃
    F w - w =
      (T₄ p₄ - p₄) + (T₁ p₁ - p₁) + (p₃ - T₃ p₃) := by
  dsimp only
  have htel₄ :
    F (powerSum F n₄ p₄) - powerSum F n₄ p₄ =
      (F : M → M)^[n₄] p₄ - p₄ := map_powerSum_sub F n₄ p₄
  have htel₁ :
    F (powerSum F n₁ p₁) - powerSum F n₁ p₁ =
      (F : M → M)^[n₁] p₁ - p₁ := map_powerSum_sub F n₁ p₁
  have htel₃ :
    F (powerSum F n₃ p₃) - powerSum F n₃ p₃ =
      (F : M → M)^[n₃] p₃ - p₃ := map_powerSum_sub F n₃ p₃
  rw [map_sub, map_add]
  rw [← h₄] at htel₄
  rw [← h₁] at htel₁
  rw [← h₃] at htel₃
  calc
    _ =
        (F (powerSum F n₄ p₄) - powerSum F n₄ p₄) +
        (F (powerSum F n₁ p₁) - powerSum F n₁ p₁) -
        (F (powerSum F n₃ p₃) - powerSum F n₃ p₃) := by abel
    _ = (T₄ p₄ - p₄) + (T₁ p₁ - p₁) - (T₃ p₃ - p₃) := by
      rw [htel₄, htel₁, htel₃]
    _ = (T₄ p₄ - p₄) + (T₁ p₁ - p₁) + (p₃ - T₃ p₃) := by abel

namespace Modulation

open LeanNTBench.ClassField
open LeanNTBench.ClassField.Sec6B.IV_6_common
open CategoryTheory

variable {G : Type NT0317univ60_u} [Group G] [TopologicalSpace G]

/-- The power sum in the value of a modulation at a finite `G`-set. -/
def powerSum (A : GModulation G) {X : BSet G} (e : X ⟶ X)
    (n : ℕ) (x : A.obj X) : A.obj X :=
  NT0317ModulationPowerSum.powerSum (A.pull e) n x

/-- Telescoping for a modulation pullback endomorphism. -/
theorem pull_powerSum_sub (A : GModulation G) {X : BSet G} (e : X ⟶ X)
    (n : ℕ) (x : A.obj X) :
    A.pull e (powerSum A e n x) - powerSum A e n x =
      (A.pull e : A.obj X → A.obj X)^[n] x - x :=
  NT0317ModulationPowerSum.map_powerSum_sub (A.pull e) n x

/-- Three-term Frobenius power-sum calculation inside one finite modulation
object.  Subsequent Mackey calculations may push this equality to a base
object along any chosen transition map. -/
theorem three_powerSums_pull_sub
    (A : GModulation G) {X : BSet G}
    (e r₄ r₁ r₃ : X ⟶ X)
    (n₄ n₁ n₃ : ℕ) (p₄ p₁ p₃ : A.obj X)
    (h₄ : A.pull r₄ p₄ = (A.pull e : A.obj X → A.obj X)^[n₄] p₄)
    (h₁ : A.pull r₁ p₁ = (A.pull e : A.obj X → A.obj X)^[n₁] p₁)
    (h₃ : A.pull r₃ p₃ = (A.pull e : A.obj X → A.obj X)^[n₃] p₃) :
    let w := powerSum A e n₄ p₄ + powerSum A e n₁ p₁ -
      powerSum A e n₃ p₃
    A.pull e w - w =
      (A.pull r₄ p₄ - p₄) + (A.pull r₁ p₁ - p₁) +
        (p₃ - A.pull r₃ p₃) := by
  exact NT0317ModulationPowerSum.three_powerSums_action_sub
    (A.pull e) (A.pull r₄) (A.pull r₁) (A.pull r₃)
      n₄ n₁ n₃ p₄ p₁ p₃ h₄ h₁ h₃

/-- Pushing the three-term identity along a finite transition map preserves
the correction sum.  This is the finite norm calculation after the relevant
auxiliary fields have been placed over one common finite cover. -/
theorem push_three_powerSums_pull_sub
    (A : GModulation G) {X Y : BSet G} (q : X ⟶ Y)
    (e r₄ r₁ r₃ : X ⟶ X)
    (n₄ n₁ n₃ : ℕ) (p₄ p₁ p₃ : A.obj X)
    (h₄ : A.pull r₄ p₄ = (A.pull e : A.obj X → A.obj X)^[n₄] p₄)
    (h₁ : A.pull r₁ p₁ = (A.pull e : A.obj X → A.obj X)^[n₁] p₁)
    (h₃ : A.pull r₃ p₃ = (A.pull e : A.obj X → A.obj X)^[n₃] p₃) :
    let w := powerSum A e n₄ p₄ + powerSum A e n₁ p₁ -
      powerSum A e n₃ p₃
    A.push q (A.pull e w - w) =
      A.push q (A.pull r₄ p₄ - p₄) +
      A.push q (A.pull r₁ p₁ - p₁) +
      A.push q (p₃ - A.pull r₃ p₃) := by
  dsimp only
  rw [three_powerSums_pull_sub A e r₄ r₁ r₃
    n₄ n₁ n₃ p₄ p₁ p₃ h₄ h₁ h₃]
  simp only [map_add]

end Modulation

end

end NT0317ModulationPowerSum


end NT0317Module60

/- Inlined from .workspace/tmp/NT0317FrobeniusMackey.lean (NT0317FrobeniusMackey). -/
section NT0317Module61
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317FrobeniusMackey
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317FiniteMackeyTrace
open scoped BigOperators
universe NT0317univ61_u
variable {G : Type NT0317univ61_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The `i`th component of a Frobenius split pullback. -/
noncomputable def componentLeft (W S : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    (r : G) (hr : r ∈ Subgroup.normalizer W.toSubgroup) :
    quotObj G W.toSubgroup W.isOpen ⟶ quotObj G S.toSubgroup S.isOpen :=
  rightTranslation W r hr ≫ quotientProj W S hWS

@[simp] theorem componentLeft_mk
    (W S : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    (r : G) (hr : r ∈ Subgroup.normalizer W.toSubgroup) (g : G) :
    (componentLeft W S hWS r hr).1 (QuotientGroup.mk g) =
      QuotientGroup.mk (g * r⁻¹) := by
  change (quotientProj W S hWS).1 (QuotientGroup.mk (g * r⁻¹)) = _
  exact quotientProj_mk W S hWS _

/-- A purely finite double-coset decomposition. The representatives enumerate
`H/(V ∨ S)`; `W=V∩S` is normal in H and V is normalized by H. -/
theorem split_cartesian
    {ι : Type NT0317univ61_u} [Finite ι]
    (H S V W : OpenSubgroup G)
    (hSH : S.toSubgroup ≤ H.toSubgroup) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hWS : W.toSubgroup ≤ S.toSubgroup) (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hinter : V.toSubgroup ⊓ S.toSubgroup = W.toSubgroup)
    (hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup)
    (hHW : H.toSubgroup ≤ Subgroup.normalizer W.toSubgroup)
    (r : ι → G) (hr : ∀ i, r i ∈ H.toSubgroup)
    (hrep : ∀ t ∈ H.toSubgroup, ∃! i, r i * t ∈ V.toSubgroup ⊔ S.toSubgroup) :
    IsCartesianSq G
      (quotObj G S.toSubgroup S.isOpen) (quotObj G H.toSubgroup H.isOpen)
      (copies ι (quotObj G W.toSubgroup W.isOpen))
      (quotObj G V.toSubgroup V.isOpen)
      (familyMor (fun i => componentLeft W S hWS (r i) (hHW (hr i))))
      (familyMor (fun _ : ι => quotientProj W V hWV))
      (quotientProj S H hSH) (quotientProj V H hVH) := by
  constructor
  · rintro ⟨i, q⟩
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change (quotientProj S H hSH).1
          ((componentLeft W S hWS (r i) (hHW (hr i))).1 (QuotientGroup.mk g)) =
        (quotientProj V H hVH).1 ((quotientProj W V hWV).1 (QuotientGroup.mk g))
      simp only [componentLeft_mk, quotientProj_mk]
      apply QuotientGroup.eq.mpr
      simpa using hr i
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        have ht : h⁻¹ * g ∈ H.toSubgroup := by
          apply QuotientGroup.eq.mp
          have hh : (QuotientGroup.mk g : G ⧸ H.toSubgroup) = QuotientGroup.mk h := by
            simpa only [quotientProj_mk] using hab
          exact hh.symm
        obtain ⟨i, hi, hui⟩ := hrep (h⁻¹ * g) ht
        have hSV : S.toSubgroup ≤ Subgroup.normalizer V.toSubgroup := hSH.trans hHV
        have hmul := Subgroup.coe_mul_of_left_le_normalizer_right
          S.toSubgroup V.toSubgroup hSV
        have hiswap : r i * (h⁻¹ * g) ∈ S.toSubgroup ⊔ V.toSubgroup := by
          rwa [sup_comm]
        have hiset : r i * (h⁻¹ * g) ∈ ((S.toSubgroup ⊔ V.toSubgroup : Subgroup G) : Set G) := hiswap
        obtain ⟨s, hs, v, hv, hsv⟩ := hmul ▸ hiset
        -- More directly choose the representative g*s⁻¹*r_i; its left
        -- projection is gS, while its right projection is hV.
        let k : G := g * s⁻¹ * r i
        have hkv : h⁻¹ * k ∈ V.toSubgroup := by
          have heq : h⁻¹ * k = (r i)⁻¹ * (s * v * s⁻¹) * r i := by
            dsimp [k]
            have ht' : h⁻¹ * g = (r i)⁻¹ * (s * v) := by
              calc
                h⁻¹ * g = (r i)⁻¹ * (r i * (h⁻¹ * g)) := by group
                _ = (r i)⁻¹ * (s * v) := congrArg ((r i)⁻¹ * ·) hsv.symm
            rw [show h⁻¹ * (g * s⁻¹ * r i) = (h⁻¹ * g) * s⁻¹ * r i by group, ht']
            group
          rw [heq]
          simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp
            (hHV (H.toSubgroup.inv_mem (hr i))) _).mp
              ((Subgroup.mem_normalizer_iff.mp (hHV (hSH hs)) _).mp hv)
        have hkleft : (QuotientGroup.mk (k * (r i)⁻¹) : G ⧸ S.toSubgroup) =
            QuotientGroup.mk g := by
          apply QuotientGroup.eq.mpr
          have heq : (k * (r i)⁻¹)⁻¹ * g = s := by dsimp [k]; group
          rw [heq]
          exact hs
        have hkright : (QuotientGroup.mk k : G ⧸ V.toSubgroup) =
            QuotientGroup.mk h := by
          exact (QuotientGroup.eq.mpr hkv).symm
        refine ⟨(i, QuotientGroup.mk k), ⟨?_, ?_⟩, ?_⟩
        · exact (componentLeft_mk W S hWS (r i) (hHW (hr i)) k).trans hkleft
        · exact (quotientProj_mk W V hWV k).trans hkright
        · rintro ⟨j, q⟩ hq
          induction q using QuotientGroup.induction_on with
          | _ t =>
            have htl : (t * (r j)⁻¹)⁻¹ * g ∈ S.toSubgroup := by
              apply QuotientGroup.eq.mp
              exact (componentLeft_mk W S hWS (r j) (hHW (hr j)) t).symm.trans hq.1
            have htr : h⁻¹ * t ∈ V.toSubgroup := by
              apply QuotientGroup.eq.mp
              exact ((quotientProj_mk W V hWV t).symm.trans hq.2).symm
            have hjrep : r j * (h⁻¹ * g) ∈ V.toSubgroup ⊔ S.toSubgroup := by
              have h1 : r j * (h⁻¹ * t) * (r j)⁻¹ ∈ V.toSubgroup :=
                (Subgroup.mem_normalizer_iff.mp (hHV (hr j)) _).mp htr
              have heq : r j * (h⁻¹ * g) =
                  (r j * (h⁻¹ * t) * (r j)⁻¹) * ((t * (r j)⁻¹)⁻¹ * g) := by group
              rw [heq]
              exact (V.toSubgroup ⊔ S.toSubgroup).mul_mem
                (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right htl)
            have hji : j = i := hui j hjrep
            subst j
            apply Prod.ext
            · rfl
            · apply QuotientGroup.eq.mpr
              have htkV : t⁻¹ * k ∈ V.toSubgroup := by
                have hth : (QuotientGroup.mk t : G ⧸ V.toSubgroup) = QuotientGroup.mk h :=
                  (quotientProj_mk W V hWV t).symm.trans hq.2
                exact QuotientGroup.eq.mp (hth.trans hkright.symm)
              have htkS : r i * (t⁻¹ * k) * (r i)⁻¹ ∈ S.toSubgroup := by
                have htk : (QuotientGroup.mk (t * (r i)⁻¹) : G ⧸ S.toSubgroup) =
                    QuotientGroup.mk (k * (r i)⁻¹) := by
                  exact ((componentLeft_mk W S hWS (r i) (hHW (hr i)) t).symm.trans hq.1).trans hkleft.symm
                have hh := QuotientGroup.eq.mp htk
                convert hh using 1 <;> group
              have hconjV : r i * (t⁻¹ * k) * (r i)⁻¹ ∈ V.toSubgroup :=
                (Subgroup.mem_normalizer_iff.mp (hHV (hr i)) _).mp htkV
              have hconjW : r i * (t⁻¹ * k) * (r i)⁻¹ ∈ W.toSubgroup := by
                rw [← hinter]
                exact ⟨hconjV, htkS⟩
              exact (Subgroup.mem_normalizer_iff.mp (hHW (hr i)) _).mpr hconjW

end NT0317FrobeniusMackey

namespace NT0317FrobeniusMackey
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317FiniteMackeyTrace
open scoped BigOperators
universe NT0317univ61_u
variable {G : Type NT0317univ61_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The exact finite pinned-prime norm comparison. Unlike pushing a pulled
prime back to its pinned field, this Cartesian calculation has no index. -/
theorem pull_pinned_push_eq_sum
    {ι : Type NT0317univ61_u} [Fintype ι] (A : GModulation G)
    (H S V W : OpenSubgroup G)
    (hSH : S.toSubgroup ≤ H.toSubgroup) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hWS : W.toSubgroup ≤ S.toSubgroup) (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hinter : V.toSubgroup ⊓ S.toSubgroup = W.toSubgroup)
    (hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup)
    (hHW : H.toSubgroup ≤ Subgroup.normalizer W.toSubgroup)
    (r : ι → G) (hr : ∀ i, r i ∈ H.toSubgroup)
    (hrep : ∀ t ∈ H.toSubgroup, ∃! i, r i * t ∈ V.toSubgroup ⊔ S.toSubgroup)
    (a : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    A.pull (quotientProj V H hVH) (A.push (quotientProj S H hSH) a) =
      A.push (quotientProj W V hWV)
        (∑ i, A.pull (rightTranslation W (r i) (hHW (hr i)))
          (A.pull (quotientProj W S hWS) a)) := by
  have hm := mackey_family A (quotientProj S H hSH) (quotientProj V H hVH)
    (fun i => componentLeft W S hWS (r i) (hHW (hr i)))
    (fun _ : ι => quotientProj W V hWV)
    (split_cartesian H S V W hSH hVH hWS hWV hinter hHV hHW r hr hrep) a
  rw [hm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change A.push _ (A.pull (rightTranslation W (r i) (hHW (hr i)) ≫
    quotientProj W S hWS) a) = _
  rw [A.pull_comp]
  rfl

end NT0317FrobeniusMackey


end NT0317Module61

/- Inlined from .workspace/tmp/NT0317PinnedCosetRepresentatives.lean (NT0317PinnedCosetRepresentatives). -/
section NT0317Module62
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Group-theoretic degree reduction for the finite Frobenius Mackey square. -/
namespace NT0317PinnedCosetRepresentatives
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open scoped BigOperators
universe NT0317univ62_u
variable {G : Type NT0317univ62_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- The degree image of a compact cyclic-inertia closure is exactly n times
profinite integers. This is the elementary image part of the Frobenius field
construction; the proof follows the topological-generation argument in
Naganori Yamaguchi's AbstractDegreeFrobeniusFixedField. -/
theorem generated_degree_image
    (δ : G →ₜ* ZHatMul) (σ : G) (I : Subgroup G)
    (hI : I ≤ δ.toMonoidHom.ker) (n : ℕ) (hn : 0 < n)
    (hσ : δ σ = Multiplicative.ofAdd (n : ZHat)) :
    ((Subgroup.zpowers σ ⊔ I).topologicalClosure).map δ.toMonoidHom =
      AddSubgroup.toSubgroup (zHatMulNat n).toAddMonoidHom.range := by
  let S := (Subgroup.zpowers σ ⊔ I).topologicalClosure
  let R : Subgroup ZHatMul :=
    AddSubgroup.toSubgroup (zHatMulNat n).toAddMonoidHom.range
  have hSclosed : IsClosed (S : Set G) := Subgroup.isClosed_topologicalClosure _
  have hRclosed : IsClosed (R : Set ZHatMul) := isClosed_zHatMulNat_range n
  have hgen : Subgroup.zpowers σ ⊔ I ≤ R.comap δ.toMonoidHom := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      change δ σ ∈ R
      rw [hσ]
      exact ⟨1, by simp [zHatMulNat_apply]⟩
    · intro g hg
      change δ g ∈ R
      rw [show δ g = 1 from hI hg]
      exact R.one_mem
  have hSR : S ≤ R.comap δ.toMonoidHom :=
    Subgroup.topologicalClosure_minimal _ hgen (hRclosed.preimage δ.continuous)
  apply le_antisymm
  · rintro z ⟨g, hg, rfl⟩
    exact hSR hg
  · intro z hz
    obtain ⟨a, ha⟩ := hz
    let Q : Subgroup ZHatMul := S.map δ.toMonoidHom
    have hQclosed : IsClosed (Q : Set ZHatMul) := by
      have he : (Q : Set ZHatMul) = δ '' (S : Set G) := rfl
      rw [he]
      exact (hSclosed.isCompact.image δ.continuous).isClosed
    have hQgen : (Multiplicative.ofAdd (1 : ZHat)) ^ n ∈ Q := by
      refine ⟨σ, Subgroup.le_topologicalClosure _
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)), ?_⟩
      simpa only [← ofAdd_nsmul, nsmul_eq_mul, mul_one] using hσ
    have hcl : (closedSubgroupGenerated
        ({(Multiplicative.ofAdd (1 : ZHat)) ^ n} : Set ZHatMul) : Subgroup ZHatMul) ≤ Q := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.closure_le]
        intro y hy
        exact (Set.mem_singleton_iff.mp hy) ▸ hQgen
      · exact hQclosed
    have hatop : Multiplicative.ofAdd a ∈
        (closedSubgroupGenerated ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) := by
      rw [show (closedSubgroupGenerated ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) = ⊤ by
        simpa [closedSubgroupGenerated, TopologicallyGenerates] using zHatOne_topologicallyGenerates]
      trivial
    have hmap := map_mem_closedSubgroupGenerated_singleton (zHatPowNat n)
      (Multiplicative.ofAdd (1 : ZHat)) hatop
    have hz' : zHatPowNat n (Multiplicative.ofAdd a) ∈ Q := hcl (by simpa using hmap)
    have he : zHatPowNat n (Multiplicative.ofAdd a) = z := by
      apply Multiplicative.ext
      exact ha
    exact he ▸ hz'

/- A finite degree character with the correct kernel supplies the exact
Frobenius representatives, including uniqueness of the exponent. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem representatives_of_character
    (H K : Subgroup G) (n : ℕ) (hn : 0 < n)
    (χ : H →* Multiplicative (ZMod n))
    (hker : ∀ g : H, χ g = 1 ↔ g.1 ∈ K)
    (φ : G) (hφ : φ ∈ H) (hχ : χ ⟨φ, hφ⟩ = Multiplicative.ofAdd 1) :
    ∀ t ∈ H, ∃! i : Fin n, (φ ^ i.val)⁻¹ * t ∈ K := by
  letI : NeZero n := ⟨hn.ne'⟩
  intro t ht
  let z := Multiplicative.toAdd (χ ⟨t, ht⟩)
  let i : Fin n := ⟨z.val, z.val_lt⟩
  have hv (j : Fin n) :
      Multiplicative.toAdd (χ (⟨(φ ^ j.val)⁻¹ * t,
        H.mul_mem (H.inv_mem (H.pow_mem hφ _)) ht⟩ : H)) =
      -(j.val : ZMod n) + z := by
    have he : (⟨(φ ^ j.val)⁻¹ * t,
        H.mul_mem (H.inv_mem (H.pow_mem hφ _)) ht⟩ : H) =
        ((⟨φ, hφ⟩ : H) ^ j.val)⁻¹ * ⟨t, ht⟩ := rfl
    rw [he, map_mul, map_inv, map_pow, hχ]
    change -(j.val • (1 : ZMod n)) + z = _
    simp
  refine ⟨i, ?_, ?_⟩
  · apply (hker (⟨(φ ^ i.val)⁻¹ * t,
        H.mul_mem (H.inv_mem (H.pow_mem hφ _)) ht⟩ : H)).mp
    apply Multiplicative.toAdd.injective
    rw [hv]
    change -(z.val : ZMod n) + z = 0
    rw [ZMod.natCast_zmod_val, neg_add_cancel]
  · intro j hj
    have hj' := (hker (⟨(φ ^ j.val)⁻¹ * t,
      H.mul_mem (H.inv_mem (H.pow_mem hφ _)) ht⟩ : H)).mpr hj
    have hzj : (j.val : ZMod n) = z := by
      have he := congrArg Multiplicative.toAdd hj'
      rw [hv] at he
      exact neg_add_eq_zero.mp he
    apply Fin.ext
    have he := congrArg ZMod.val hzj
    simpa only [ZMod.val_natCast_of_lt j.isLt] using he

end NT0317PinnedCosetRepresentatives

namespace NT0317PinnedCosetRepresentatives
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
universe NT0317univ62_u
variable {G : Type NT0317univ62_u} [Group G]

theorem representatives_positive_of_character
    (H K : Subgroup G) (n : ℕ) (hn : 0 < n)
    (χ : H →* Multiplicative (ZMod n))
    (hker : ∀ g : H, χ g = 1 ↔ g.1 ∈ K)
    (φ : G) (hφ : φ ∈ H) (hχ : χ ⟨φ, hφ⟩ = Multiplicative.ofAdd 1) :
    ∀ t ∈ H, ∃! i : Fin n, φ ^ i.val * t ∈ K := by
  let χneg : H →* Multiplicative (ZMod n) :=
    { toFun := fun g => (χ g)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_comm] }
  have hk : ∀ g : H, χneg g = 1 ↔ g.1 ∈ K := by
    intro g
    change (χ g)⁻¹ = 1 ↔ _
    rw [inv_eq_one, hker]
  have hc : χneg ⟨φ⁻¹, H.inv_mem hφ⟩ = Multiplicative.ofAdd 1 := by
    change (χ ((⟨φ, hφ⟩ : H)⁻¹))⁻¹ = _
    rw [map_inv, inv_inv, hχ]
  simpa only [inv_pow, inv_inv] using
    representatives_of_character H K n hn χneg hk φ⁻¹ (H.inv_mem hφ) hc
end NT0317PinnedCosetRepresentatives

namespace NT0317PinnedCosetRepresentatives
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
universe NT0317univ62_u
variable {G : Type NT0317univ62_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- Adding the full degree kernel saturates a cyclic-inertia subgroup
precisely to the preimage of its degree image. -/
theorem ker_sup_generated_eq_preimage
    (δ : G →ₜ* ZHatMul) (σ : G) (I : Subgroup G)
    (hI : I ≤ δ.toMonoidHom.ker) (n : ℕ) (hn : 0 < n)
    (hσ : δ σ = Multiplicative.ofAdd (n : ZHat)) :
    δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure =
      (AddSubgroup.toSubgroup (zHatMulNat n).toAddMonoidHom.range).comap
        δ.toMonoidHom := by
  have himg := generated_degree_image δ σ I hI n hn hσ
  rw [← himg, Subgroup.comap_map_eq, sup_comm]

/-- The residue-character kernel for a pinned cyclic-inertia subgroup. -/
theorem pinned_reduction_ker
    (δ : G →ₜ* ZHatMul) (σ : G) (I : Subgroup G)
    (hI : I ≤ δ.toMonoidHom.ker) (n : ℕ) (hn : 0 < n)
    (hσ : δ σ = Multiplicative.ofAdd (n : ZHat)) :
    ((zHatReductionMul n hn).toMonoidHom.comp δ.toMonoidHom).ker =
      δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure := by
  rw [ker_sup_generated_eq_preimage δ σ I hI n hn hσ]
  ext g
  change zHatReduction n hn (δ g).toAdd = 0 ↔
    (δ g).toAdd ∈ (zHatMulNat n).toAddMonoidHom.range
  rw [zHatMulNat_range_eq_ker_reduction]
  rfl

/-- The actual degree-one Frobenius powers enumerate the required double
cosets of a pinned cyclic-inertia subgroup. -/
theorem pinned_frobenius_representatives
    (δ : G →ₜ* ZHatMul) (σ : G) (I : Subgroup G)
    (hI : I ≤ δ.toMonoidHom.ker) (n : ℕ) (hn : 0 < n)
    (hσ : δ σ = Multiplicative.ofAdd (n : ZHat))
    (φ : G) (hφ : δ φ = Multiplicative.ofAdd (1 : ZHat)) :
    ∀ t : G, ∃! i : Fin n,
      φ ^ i.val * t ∈
        δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure := by
  let χ : G →* Multiplicative (ZMod n) :=
    (zHatReductionMul n hn).toMonoidHom.comp δ.toMonoidHom
  have hker : χ.ker =
      δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure :=
    pinned_reduction_ker δ σ I hI n hn hσ
  let χtop : (⊤ : Subgroup G) →* Multiplicative (ZMod n) :=
    χ.comp (⊤ : Subgroup G).subtype
  have hχtop : χtop ⟨φ, trivial⟩ = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (zHatReduction n hn (δ φ).toAdd) = _
    rw [hφ]
    rfl
  have hk : ∀ g : (⊤ : Subgroup G), χtop g = 1 ↔
      g.1 ∈ δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure := by
    intro g
    change χ g.1 = 1 ↔ _
    change g.1 ∈ χ.ker ↔ _
    rw [hker]
  intro t
  exact representatives_positive_of_character ⊤
    (δ.toMonoidHom.ker ⊔ (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    n hn χtop hk φ (by trivial) hχtop t (by trivial)

end NT0317PinnedCosetRepresentatives

namespace NT0317PinnedCosetRepresentatives
open ClassFormation
universe NT0317univ62_u
variable {G : Type NT0317univ62_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

theorem degree_one_generates_with_kernel
    (δ : G →ₜ* ZHatMul) (φ : G)
    (hφ : δ φ = Multiplicative.ofAdd (1 : ZHat)) :
    (Subgroup.zpowers φ ⊔ δ.toMonoidHom.ker).topologicalClosure = ⊤ := by
  have he := pinned_reduction_ker δ φ δ.toMonoidHom.ker le_rfl 1 (by decide) (by simpa using hφ)
  have hk : ((zHatReductionMul 1 (by decide)).toMonoidHom.comp δ.toMonoidHom).ker = ⊤ := by
    ext g
    simp only [Subgroup.mem_top, iff_true]
    apply Subsingleton.elim
  rw [hk, sup_eq_right.mpr ((le_sup_right : δ.toMonoidHom.ker ≤
    Subgroup.zpowers φ ⊔ δ.toMonoidHom.ker).trans (Subgroup.le_topologicalClosure _))] at he
  exact he.symm
end NT0317PinnedCosetRepresentatives


end NT0317Module62

/- Inlined from .workspace/tmp/NT0317ActualFrobeniusRepresentatives.lean (NT0317ActualFrobeniusRepresentatives). -/
section NT0317Module63
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ActualFrobeniusRepresentatives
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
universe NT0317univ63_u
variable {G : Type NT0317univ63_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Transport the closed cyclic-inertia subgroup into an ambient stabilizer. -/
theorem generated_subgroupOf (H I : Subgroup G) (hIH : I ≤ H)
    (σ : G) (hσH : σ ∈ H) :
    (Subgroup.zpowers (⟨σ, hσH⟩ : H) ⊔ I.subgroupOf H).topologicalClosure =
      ((Subgroup.zpowers σ ⊔ I).topologicalClosure).subgroupOf H := by
  let Q : Subgroup H := Subgroup.zpowers (⟨σ, hσH⟩ : H) ⊔ I.subgroupOf H
  have hmap : Q.map H.subtype = Subgroup.zpowers σ ⊔ I := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    congr 1
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      exact ⟨⟨a, hIH ha⟩, ha, rfl⟩
  ext g
  change g ∈ closure (Q : Set H) ↔
    g.1 ∈ closure ((Subgroup.zpowers σ ⊔ I : Subgroup G) : Set G)
  rw [← hmap]
  change g ∈ closure (Q : Set H) ↔ g.1 ∈ closure (Subtype.val '' (Q : Set H))
  exact closure_subtype

/-- The ambient double cosets required by Mackey are actual Frobenius powers. -/
theorem actual_representatives
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (φ : G) (hφ : φ ∈ MulAction.stabilizer G (f.1 x))
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d (f.1 x) : ZHatModel)) :
    ∀ t ∈ MulAction.stabilizer G (f.1 x), ∃! i : Fin n,
      φ ^ i.val * t ∈ inertiaSub G d hd (f.1 x) ⊔
        (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := NT0317FieldBridge.finiteStabilizerField G (f.1 x)
  let KR := K.toFiniteResidueAbstractField D
  letI : CompactSpace KR.field.toSubgroup :=
    isCompact_iff_compactSpace.mp KR.field.isClosed'.isCompact
  let H := MulAction.stabilizer G (f.1 x)
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen H (Y.cont (f.1 x))).isCompact
  let I := inertiaSub G d hd x
  let J := inertiaSub G d hd (f.1 x)
  have hIH : I ≤ H := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg.2)]
  have hJH : J ≤ H := inf_le_right
  have hker : (D.normalizedDegree KR).toMonoidHom.ker = J.subgroupOf H := by
    rw [D.normalizedDegree_ker KR]
    ext g
    rw [D.mem_fieldInertiaWithin_iff]
    change D.degree g.1 = 1 ↔ d g.1 = 0 ∧ g.1 ∈ H
    change Multiplicative.ofAdd (NT0315ZHatClassification.modelZHatEquiv (d g.1)) = 1 ↔ _
    constructor
    · intro he
      have he' := congrArg Multiplicative.toAdd he
      refine ⟨?_, g.2⟩
      exact NT0315ZHatClassification.modelZHatEquiv.injective (by simpa using he')
    · rintro ⟨he, _⟩
      simp [he]
  have hIker : I.subgroupOf H ≤ (D.normalizedDegree KR).toMonoidHom.ker := by
    rw [hker]
    intro g hg
    exact ⟨hg.1, g.2⟩
  have hs := NT0317FieldBridge.normalizedDegree_of_positive G d hd hd_cont hd_surj
    (f.1 x) σ hσ n hdσ
  have hp := NT0317FieldBridge.normalizedDegree_of_positive G d hd hd_cont hd_surj
    (f.1 x) φ hφ 1 (by simpa using hdφ)
  have hgenH : (Subgroup.zpowers σ ⊔ I).topologicalClosure ≤ H := by
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le (Subgroup.zpowers_le.mpr hσ) hIH
    · exact Subgroup.isClosed_of_isOpen _ (Y.cont (f.1 x))
  intro t ht
  have hrep := NT0317PinnedCosetRepresentatives.pinned_frobenius_representatives
    (D.normalizedDegree KR) (⟨σ, hσ⟩ : H) (I.subgroupOf H) hIker n hn hs
    (⟨φ, hφ⟩ : H) (by simpa only [Nat.cast_one] using hp) (⟨t, ht⟩ : H)
  change ∃! i : Fin n, ((⟨φ, hφ⟩ : H) ^ i.val * ⟨t, ht⟩) ∈
    (D.normalizedDegree KR).toMonoidHom.ker ⊔
      (Subgroup.zpowers (⟨σ, hσ⟩ : H) ⊔ I.subgroupOf H).topologicalClosure at hrep
  rw [hker] at hrep
  have hgen := generated_subgroupOf H I hIH σ hσ
  change (Subgroup.zpowers (⟨σ, hσ⟩ : H) ⊔ I.subgroupOf H).topologicalClosure = _ at hgen
  rw [hgen] at hrep
  have he := congrArg (fun Q : Subgroup H => ∃! i : Fin n,
    ((⟨φ, hφ⟩ : H) ^ i.val * ⟨t, ht⟩) ∈ Q)
    (Subgroup.subgroupOf_sup hJH hgenH)
  exact he.mpr hrep

end NT0317ActualFrobeniusRepresentatives


end NT0317Module63

/- Inlined from .workspace/tmp/NT0317UnramifiedPullInjective.lean (NT0317UnramifiedPullInjective). -/
section NT0317Module64
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Injectivity of pullback on an unramified cyclic cover, including
elements with nonzero valuation. The first clause of Hyp18 handles units;
unramifiedness makes valuation itself injective under pullback. -/

namespace NT0317UnramifiedPullInjective

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe NT0317univ64_u

variable {G : Type NT0317univ64_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space G] in
theorem pull_injective_of_unramified_cyclic
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (φ : ↥(deck G f))
    (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k) :
    Function.Injective (A.pull f) := by
  intro a b hab
  have hzero : A.pull f (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hvalpull : Zmod.pull f (v.app Y (a - b)) = 0 := by
    have hn := DFunLike.congr_fun (v.natural_pull f) (a - b)
    simpa only [AddMonoidHom.comp_apply, hzero, map_zero] using hn.symm
  have hval : v.app Y (a - b) = 0 := by
    apply (ιZ Y hY).injective
    have hp := (hZ X Y hX hY f x).1 (v.app Y (a - b))
    have he : ramIdx G d hd f x = 1 := hunram
    rw [he, one_smul] at hp
    rw [← hp, hvalpull]
    simp
  have hdiff := (hyp.1 X Y hX hY f x hunram φ hφ).1 (a - b) hval hzero
  exact sub_eq_zero.mp hdiff


end NT0317UnramifiedPullInjective


end NT0317Module64

/- Inlined from .workspace/tmp/NT0317CyclicPushPull.lean (NT0317CyclicPushPull). -/
section NT0317Module65
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317CyclicPushPull
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open scoped BigOperators
universe NT0317univ65_u
variable {G : Type NT0317univ65_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Mackey and injective restriction force the degree formula for an
unramified cyclic cover; no cohomological axiom is imposed on the modulation. -/
theorem push_pull_unramified_cyclic
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hunram : Unramified G d hd f x)
    (φ : ↥(deck G f)) (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k)
    (b : A.obj Y) :
    A.push f (A.pull f b) = Nat.card ↥(deck G f) • b := by
  classical
  letI : Fintype ↥(deck G f) := Fintype.ofFinite _
  apply NT0317UnramifiedPullInjective.pull_injective_of_unramified_cyclic
    d hd Zmod ιZ hZ A v hyp hf.1 hf.2.1 f x hunram φ hφ
  rw [NT0317FiniteMackeyTrace.pull_push_galois A f hf]
  have hfix (e : ↥(deck G f)) : A.pull (deckMor G f e) (A.pull f b) = A.pull f b := by
    have he : deckMor G f e ≫ f = f := by
      apply Subtype.ext
      funext z
      exact e.2.2 z
    have hc := DFunLike.congr_fun (A.pull_comp (deckMor G f e) f) b
    rw [he] at hc
    exact hc.symm
  simp only [hfix, map_nsmul, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]

end NT0317CyclicPushPull


end NT0317Module65

/- Inlined from .workspace/tmp/NT0317SourceStageGaloisPower.lean (NT0317SourceStageGaloisPower). -/
section NT0317Module66
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317SourceStageGaloisPower

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ66_u

variable {G : Type NT0317univ66_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Normality in the pointed target stabilizer suffices for the orbit map
from a finite quotient to be Galois. -/
theorem quotientPointMor_isGalois_of_relative_normal
    {X : BSet G} (hX : IsConn G X) (x : X.carrier)
    (S W : OpenSubgroup G)
    (hS : S.toSubgroup = MulAction.stabilizer G x)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal] :
    IsGaloisMap G (quotientPointMor G W.toSubgroup W.isOpen x
      (hWS.trans (le_of_eq hS))) := by
  let q := NT0317DeckGen.cosetProj G S W hWS
  let p := quotientPointMor G S.toSubgroup S.isOpen x (le_of_eq hS)
  let r := quotientPointMor G W.toSubgroup W.isOpen x (hWS.trans (le_of_eq hS))
  have hr : q ≫ p = r := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change g • x = g • x
      rfl
  refine ⟨⟨⟨QuotientGroup.mk (1 : G)⟩, ?_⟩, hX, ?_⟩
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        refine ⟨h * g⁻¹, ?_⟩
        change QuotientGroup.mk ((h * g⁻¹) * g) = QuotientGroup.mk h
        simp
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        have hgx : g • x = h • x := by
          simpa [quotientPointMor, quotientPointMap_mk] using hab
        have ht : g⁻¹ * h ∈ S.toSubgroup := by
          rw [hS]
          apply MulAction.mem_stabilizer_iff.mpr
          calc
            (g⁻¹ * h) • x = g⁻¹ • (h • x) := by rw [mul_smul]
            _ = g⁻¹ • (g • x) := congrArg (g⁻¹ • ·) hgx.symm
            _ = x := by simp [smul_smul]
        let t : G := (g⁻¹ * h)⁻¹
        have htS : t ∈ S.toSubgroup := S.toSubgroup.inv_mem ht
        let e := NT0317DeckGen.deckGenerator G S W hWS t htS
        have heq : e.1 (QuotientGroup.mk g) = (QuotientGroup.mk h : G ⧸ W.toSubgroup) := by
          change QuotientGroup.mk (g * t⁻¹) = QuotientGroup.mk h
          congr 1
          dsimp [t]
          group
        refine ⟨e.1, ⟨e.2.1, ?_⟩, heq⟩
        intro z
        have hq := e.2.2 z
        have hfun := congrArg (fun k => p.1 k) hq
        change (q ≫ p).1 (e.1 z) = (q ≫ p).1 z at hfun
        rw [hr] at hfun
        exact hfun

theorem stage_source_map_isGalois
    (I : Subgroup G) (H Sₓ : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {X : BSet G} (hX : IsConn G X) (x : X.carrier)
    (hSₓ : Sₓ.toSubgroup = MulAction.stabilizer G x)
    (hSₓH : Sₓ.toSubgroup ≤ H.toSubgroup)
    (U : Stage G I H hIH)
    (hUSₓ : U.subgroup.toSubgroup ≤ Sₓ.toSubgroup) :
    IsGaloisMap G (quotientPointMor G U.subgroup.toSubgroup U.subgroup.isOpen x
      (hUSₓ.trans (le_of_eq hSₓ))) := by
  letI : (U.subgroup.toSubgroup.subgroupOf Sₓ.toSubgroup).Normal := by
    rw [Subgroup.normal_subgroupOf_iff hUSₓ]
    intro a b ha hb
    exact (U.normalized b (hSₓH hb) a).mp ha
  exact quotientPointMor_isGalois_of_relative_normal hX x Sₓ U.subgroup
    hSₓ hUSₓ

/-- Hyp18(2) supplies degree-multiple norms at each source-compatible
normal stage. -/
theorem stage_source_degree_multiple_mem_norm
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (I : Subgroup G) (H Sₓ : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    {X : BSet G} (hX : IsConn G X) (x : X.carrier)
    (hSₓ : Sₓ.toSubgroup = MulAction.stabilizer G x)
    (hSₓH : Sₓ.toSubgroup ≤ H.toSubgroup)
    (U : Stage G I H hIH)
    (hUSₓ : U.subgroup.toSubgroup ≤ Sₓ.toSubgroup)
    (b : A.obj X) :
    let p := quotientPointMor G U.subgroup.toSubgroup U.subgroup.isOpen x
      (hUSₓ.trans (le_of_eq hSₓ))
    (Nat.card {a : (stageObj (G := G) I H hIH U).carrier // p.1 a = x}) • b ∈
      (A.push p).range := by
  dsimp only
  exact hyp.2 _ _ _
    (stage_source_map_isGalois I H Sₓ hIH hX x hSₓ hSₓH U hUSₓ) x b

theorem common_stage_pointed_triangle
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S W Sₓ : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hSₓ : Sₓ.toSubgroup = MulAction.stabilizer G x)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    (hWSₓ : W.toSubgroup ≤ Sₓ.toSubgroup) :
    NT0317DeckGen.cosetProj G S W hWS ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS =
    quotientPointMor G W.toSubgroup W.isOpen x
      (hWSₓ.trans (le_of_eq hSₓ)) ≫ f := by
  apply Subtype.ext
  funext z
  induction z using QuotientGroup.induction_on with
  | _ g =>
    change g • f.1 x = f.1 (g • x)
    exact (f.2 g x).symm

theorem common_stage_push_mem_original_norm
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S W Sₓ : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hSₓ : Sₓ.toSubgroup = MulAction.stabilizer G x)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    (hWSₓ : W.toSubgroup ≤ Sₓ.toSubgroup)
    (a : A.obj (quotObj G W.toSubgroup W.isOpen)) :
    A.push (NT0317DeckGen.cosetProj G S W hWS ≫
      quotientPointMor G S.toSubgroup S.isOpen (f.1 x) hS) a ∈
      (A.push f).range := by
  let p := quotientPointMor G W.toSubgroup W.isOpen x
    (hWSₓ.trans (le_of_eq hSₓ))
  refine ⟨A.push p a, ?_⟩
  rw [common_stage_pointed_triangle f x S W Sₓ hS hSₓ hWS hWSₓ]
  exact (DFunLike.congr_fun (A.push_comp p f) a).symm

end NT0317SourceStageGaloisPower


end NT0317Module66

/- Inlined from Common/ClassField/OrbitFiberDecomposition.lean (Common.ClassField.OrbitFiberDecomposition). -/
section NT0317Module67
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Orbit decompositions used to construct the Mackey maps on stabilizer
abelianizations. A fiber over a point carries its actual stabilizer action. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe NT0317univ67_u
variable (G : Type NT0317univ67_u) [Group G] [TopologicalSpace G]

abbrev pointFiber {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :=
  {x : X.carrier // f.1 x = y}

instance pointFiberAction {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction (MulAction.stabilizer G y) (pointFiber G f y) where
  smul s x := ⟨s.1 • x.1, by rw [f.2, x.2]; exact s.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul s t x := Subtype.ext (mul_smul s.1 t.1 x.1)

/-- Inclusion of the fiber induces an injection of stabilizer orbits into
the ambient group orbits. -/
def pointFiberOrbitMap {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) →
      orbitIndex G X :=
  Quotient.map Subtype.val (by
    rintro a b ⟨s, hs⟩
    exact ⟨s.1, congrArg Subtype.val hs⟩)

theorem pointFiberOrbitMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) : Function.Injective (pointFiberOrbitMap G f y) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨s, hs⟩ := Quotient.exact hab
      change s • b.1 = a.1 at hs
      have hy : s • y = y := by
        calc
          s • y = s • f.1 b.1 := congrArg (s • ·) b.2.symm
          _ = f.1 (s • b.1) := (f.2 s b.1).symm
          _ = f.1 a.1 := congrArg f.1 hs
          _ = y := a.2
      apply Quotient.sound
      exact ⟨⟨s, hy⟩, Subtype.ext hs⟩

theorem pointFiberOrbitMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    Function.Surjective (pointFiberOrbitMap G f y) := by
  intro o
  induction o using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := hY.2 (f.1 x) y
    refine ⟨Quotient.mk _ ⟨s • x, (f.2 s x).trans hs⟩, ?_⟩
    apply Quotient.sound
    exact ⟨s, rfl⟩

theorem pointFiberOrbitMap_over {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier)
    (o : MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y)) :
    orbitIndexMap G f (pointFiberOrbitMap G f y o) = Quotient.mk _ y := by
  induction o using Quotient.inductionOn with | h x =>
    exact congrArg (Quotient.mk _) x.2

/-- Without connectedness, the same fiber orbits are exactly the ambient
orbits whose image is the orbit of the chosen target point. -/
noncomputable def pointFiberOrbitEquivOver {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      {o : orbitIndex G X // orbitIndexMap G f o = Quotient.mk _ y} :=
  Equiv.ofBijective
    (fun o => ⟨pointFiberOrbitMap G f y o, pointFiberOrbitMap_over G f y o⟩) (by
      constructor
      · intro a b hab
        exact pointFiberOrbitMap_injective G f y (congrArg Subtype.val hab)
      · rintro ⟨o, ho⟩
        induction o using Quotient.inductionOn with | h x =>
          obtain ⟨s, hs⟩ := Quotient.exact ho
          change s • y = f.1 x at hs
          have hx : f.1 (s⁻¹ • x) = y := by
            rw [f.2, ← hs, inv_smul_smul]
          refine ⟨Quotient.mk _ ⟨s⁻¹ • x, hx⟩, ?_⟩
          apply Subtype.ext
          apply Quotient.sound
          exact ⟨s⁻¹, rfl⟩)

/-- Over a connected target, every ambient orbit meets the chosen fiber,
and its intersection is exactly one orbit under the point stabilizer. -/
noncomputable def pointFiberOrbitEquiv {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      orbitIndex G X :=
  Equiv.ofBijective (pointFiberOrbitMap G f y)
    ⟨pointFiberOrbitMap_injective G f y, pointFiberOrbitMap_surjective G f hY y⟩

/-- A cartesian square identifies the fibers of its horizontal maps. -/
noncomputable def cartesianPointFiberEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier) :
    pointFiber G f' y ≃ pointFiber G f (g.1 y) :=
  Equiv.ofBijective (fun w => ⟨g'.1 w.1, by rw [h.1, w.2]⟩) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a.1) y (by rw [h.1, a.2])
      exact (hu a.1 ⟨rfl, a.2⟩).trans
        (hu b.1 ⟨(congrArg Subtype.val hab).symm, b.2⟩).symm
    · intro a
      obtain ⟨w, hw, _⟩ := h.2 a.1 y a.2
      exact ⟨⟨w, hw.2⟩, Subtype.ext hw.1⟩)

@[simp] theorem cartesianPointFiberEquiv_apply {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (w : pointFiber G f' y) :
    (cartesianPointFiberEquiv G g' f' f g h y w).1 = g'.1 w.1 := rfl

/-- The fiber identification respects the stabilizer action through the
inclusion induced by the vertical map. -/
theorem cartesianPointFiberEquiv_smul {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (s : MulAction.stabilizer G y) (w : pointFiber G f' y) :
    cartesianPointFiberEquiv G g' f' f g h y (s • w) =
      (⟨s.1, (g.2 s.1 y).symm.trans (congrArg g.1 s.2)⟩ :
        MulAction.stabilizer G (g.1 y)) •
        cartesianPointFiberEquiv G g' f' f g h y w := by
  apply Subtype.ext
  exact g'.2 s.1 w.1

/-- In a cartesian square the stabilizer is the intersection of the two
projected stabilizers, as required for the double-coset transfer formula. -/
theorem cartesian_stabilizer_eq_inf {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (w : X'.carrier) :
    MulAction.stabilizer G w =
      MulAction.stabilizer G (g'.1 w) ⊓ MulAction.stabilizer G (f'.1 w) := by
  ext s
  change s • w = w ↔ s • g'.1 w = g'.1 w ∧ s • f'.1 w = f'.1 w
  constructor
  · intro hs
    exact ⟨(g'.2 s w).symm.trans (congrArg g'.1 hs),
      (f'.2 s w).symm.trans (congrArg f'.1 hs)⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨v, hv, hu⟩ := h.2 (g'.1 w) (f'.1 w) (h.1 w)
    exact (hu (s • w) ⟨(g'.2 s w).trans ha, (f'.2 s w).trans hb⟩).trans
      (hu w ⟨rfl, rfl⟩).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module67

/- Inlined from Common/ClassField/ConnectedFiberCosets.lean (Common.ClassField.ConnectedFiberCosets). -/
section NT0317Module68
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! The fiber of a map from a connected finite G-set is the actual coset
space of its source stabilizer inside the target point stabilizer. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe NT0317univ68_u
variable (G : Type NT0317univ68_u) [Group G] [TopologicalSpace G]

def connectedFiberCosetMap {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) →
      pointFiber G f (f.1 x) :=
  Quotient.lift (fun s => ⟨s.1 • x, (f.2 s.1 x).trans s.2⟩) (by
    intro a b hab
    apply Subtype.ext
    have hm := QuotientGroup.eq.mp (Quotient.sound hab :
      (QuotientGroup.mk a : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) =
      QuotientGroup.mk b)
    change (a.1⁻¹ * b.1) • x = x at hm
    have hh := congrArg (a.1 • ·) hm
    simpa only [mul_smul, smul_inv_smul] using hh.symm)

theorem connectedFiberCosetMap_injective {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    Function.Injective (connectedFiberCosetMap G f x) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply QuotientGroup.eq.mpr
      change (a.1⁻¹ * b.1) • x = x
      have hh : a.1 • x = b.1 • x := congrArg Subtype.val hab
      rw [mul_smul, ← hh, inv_smul_smul]

theorem connectedFiberCosetMap_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    Function.Surjective (connectedFiberCosetMap G f x) := by
  intro z
  obtain ⟨s, hs⟩ := hX.2 x z.1
  have hy : s • f.1 x = f.1 x :=
    (f.2 s x).symm.trans ((congrArg f.1 hs).trans z.2)
  exact ⟨QuotientGroup.mk ⟨s, hy⟩, Subtype.ext hs⟩

noncomputable def connectedFiberCosetEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) ≃
      pointFiber G f (f.1 x) :=
  Equiv.ofBijective (connectedFiberCosetMap G f x)
    ⟨connectedFiberCosetMap_injective G f x, connectedFiberCosetMap_surjective G f hX x⟩

theorem connectedFiberCosetEquiv_smul {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (s : MulAction.stabilizer G (f.1 x))
    (q : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) :
    connectedFiberCosetEquiv G f hX x (s • q) =
      s • connectedFiberCosetEquiv G f hX x q := by
  induction q using Quotient.inductionOn with | h a =>
    apply Subtype.ext
    exact mul_smul s.1 a.1 x

end LeanNTBench.ClassField.Sec6B.IV_6_ex20


end NT0317Module68

/- Inlined from .workspace/tmp/NT0317QuotientCyclicInterface.lean (NT0317QuotientCyclicInterface). -/
section NT0317Module69
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317QuotientCyclicInterface
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
universe NT0317univ69_u
variable {G : Type NT0317univ69_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem projection_eq_cosetProj (H V : OpenSubgroup G) (hVH : V.toSubgroup ≤ H.toSubgroup) :
    quotientProj V H hVH = NT0317DeckGen.cosetProj G H V hVH := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g => exact quotientProj_mk V H hVH g

theorem projection_isGalois (H V : OpenSubgroup G) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup) :
    IsGaloisMap G (quotientProj V H hVH) := by
  letI : (V.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hVH).mpr hHV
  have he : H.toSubgroup = MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ H.toSubgroup) :=
    (MulAction.stabilizer_quotient H.toSubgroup).symm
  exact NT0317SourceStageGaloisPower.quotientPointMor_isGalois_of_relative_normal
    (quotient_connected G H) (QuotientGroup.mk 1) H V he hVH

/-- Actual right translation supplies the generator for any finite
unramified quotient of a Frobenius-generated stabilizer. -/
theorem exists_deck_generator
    (H V : OpenSubgroup G) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup)
    (I : Subgroup G) (hIV : I ≤ V.toSubgroup)
    (φ : G) (hgen : H.toSubgroup = (Subgroup.zpowers φ ⊔ I).topologicalClosure) :
    ∃ ε : ↥(deck G (quotientProj V H hVH)),
      (∀ ε' : ↥(deck G (quotientProj V H hVH)), ∃ k : ℕ, ε' = ε ^ k) ∧
      deckMor G (quotientProj V H hVH) ε =
        rightTranslation V φ (hHV (by
          rw [hgen]
          exact Subgroup.le_topologicalClosure _
            (Subgroup.mem_sup_left (Subgroup.mem_zpowers φ)))) := by
  letI : (V.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hVH).mpr hHV
  have hφ : φ ∈ H.toSubgroup := by
    rw [hgen]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers φ))
  let ε₀ := NT0317DeckGen.deckGenerator G H V hVH φ hφ
  have hp := projection_eq_cosetProj H V hVH
  let ε : ↥(deck G (quotientProj V H hVH)) :=
    ⟨ε₀.1, ε₀.2.1, by intro q; rw [hp]; exact ε₀.2.2 q⟩
  refine ⟨ε, ?_, ?_⟩
  · intro ε'
    let ε₀' : ↥(deck G (NT0317DeckGen.cosetProj G H V hVH)) :=
      ⟨ε'.1, ε'.2.1, by intro q; rw [← hp]; exact ε'.2.2 q⟩
    obtain ⟨k, hk⟩ := NT0317DeckGen.deckGenerator_generates G H V hVH φ hφ
      (NT0317CyclicCore.auxiliary_quotient_cyclic H.toSubgroup V.toSubgroup I φ
        hgen hIV hVH V.isOpen) ε₀'
    refine ⟨k, ?_⟩
    apply Subtype.ext
    have hk' := congrArg (fun z : ↥(deck G (NT0317DeckGen.cosetProj G H V hVH)) => z.val) hk
    simpa only [Subgroup.coe_pow] using hk'
  · apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g => rfl

theorem projection_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (H V : OpenSubgroup G) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hIV : dKernel G d hd ⊓ H.toSubgroup ≤ V.toSubgroup) :
    Unramified G d hd (quotientProj V H hVH) (QuotientGroup.mk 1) := by
  unfold Unramified ramIdx
  apply Subgroup.relIndex_eq_one.mpr
  intro g hg
  change d g = 0 ∧ g ∈ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ V.toSubgroup)
  have hgH : g ∈ H.toSubgroup := by
    have h := hg.2
    rw [quotientProj_mk] at h
    change g ∈ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ H.toSubgroup) at h
    rw [MulAction.stabilizer_quotient] at h
    exact h
  exact ⟨hg.1, by rw [MulAction.stabilizer_quotient]; exact hIV ⟨hg.1,hgH⟩⟩

theorem deck_card_eq_relIndex
    (H V : OpenSubgroup G) (hVH : V.toSubgroup ≤ H.toSubgroup)
    (hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup) :
    Nat.card ↥(deck G (quotientProj V H hVH)) = V.toSubgroup.relIndex H.toSubgroup := by
  let f := quotientProj V H hVH
  let x : (quotObj G V.toSubgroup V.isOpen).carrier := QuotientGroup.mk 1
  have hf := projection_isGalois H V hVH hHV
  let ev : ↥(deck G f) → pointFiber G f (f.1 x) :=
    fun ε => ⟨ε.val x, ε.2.2 x⟩
  have hbij : Function.Bijective ev := by
    constructor
    · intro e e' he
      exact NT0317FiniteMackeyTrace.deck_eval_injective f hf.1 x (congrArg Subtype.val he)
    · intro z
      obtain ⟨e, he, hex⟩ := hf.2.2 x z.1 z.2.symm
      exact ⟨⟨e,he⟩, Subtype.ext hex⟩
  rw [Nat.card_congr (Equiv.ofBijective ev hbij)]
  rw [← Nat.card_congr (connectedFiberCosetEquiv G f hf.1 x)]
  change (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) = _
  dsimp only [f,x]
  rw [quotientProj_mk]
  change (MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ V.toSubgroup)).relIndex
    (MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ H.toSubgroup)) = _
  rw [MulAction.stabilizer_quotient, MulAction.stabilizer_quotient]

end NT0317QuotientCyclicInterface


end NT0317Module69

/- Inlined from .workspace/tmp/NT0317ActualCyclicSaturation.lean (NT0317ActualCyclicSaturation). -/
section NT0317Module70
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ActualCyclicSaturation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
universe NT0317univ70_u
variable {G : Type NT0317univ70_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Saturating a finite cyclic-inertia stage replaces its inertia subgroup
by the full target inertia, without changing its Frobenius generator. -/
theorem saturation_generated
    (S : OpenSubgroup G) (I J : Subgroup G) (hIJ : I ≤ J) (φ : G)
    (hS : S.toSubgroup = (Subgroup.zpowers φ ⊔ I).topologicalClosure) :
    (saturation S J).toSubgroup = (Subgroup.zpowers φ ⊔ J).topologicalClosure := by
  apply le_antisymm
  · apply sup_le
    · rw [hS]
      exact Subgroup.topologicalClosure_mono (sup_le_sup_left hIJ _)
    · exact le_sup_right.trans (Subgroup.le_topologicalClosure _)
  · apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · intro g hg
        apply Subgroup.mem_sup_left
        rw [hS]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left hg)
      · exact le_sup_right
    · exact (saturation S J).isClosed

/-- A degree-one lift generates the entire target stabilizer modulo inertia. -/
theorem target_generated_by_frobenius
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Y : BSet G) (y : Y.carrier)
    (φ : G) (hφ : φ ∈ MulAction.stabilizer G y)
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d y : ZHatModel)) :
    MulAction.stabilizer G y =
      (Subgroup.zpowers φ ⊔ inertiaSub G d hd y).topologicalClosure := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := NT0317FieldBridge.finiteStabilizerField G y
  let KR := K.toFiniteResidueAbstractField D
  letI : CompactSpace KR.field.toSubgroup :=
    isCompact_iff_compactSpace.mp KR.field.isClosed'.isCompact
  let H := MulAction.stabilizer G y
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen H (Y.cont y)).isCompact
  let J := inertiaSub G d hd y
  have hJH : J ≤ H := inf_le_right
  have hker : (D.normalizedDegree KR).toMonoidHom.ker = J.subgroupOf H := by
    rw [D.normalizedDegree_ker KR]
    ext g
    rw [D.mem_fieldInertiaWithin_iff]
    change D.degree g.1 = 1 ↔ d g.1 = 0 ∧ g.1 ∈ H
    change Multiplicative.ofAdd (NT0315ZHatClassification.modelZHatEquiv (d g.1)) = 1 ↔ _
    constructor
    · intro he
      have he' := congrArg Multiplicative.toAdd he
      refine ⟨?_, g.2⟩
      exact NT0315ZHatClassification.modelZHatEquiv.injective (by simpa using he')
    · rintro ⟨he, _⟩
      simp [he]
  have hp := NT0317FieldBridge.normalizedDegree_of_positive G d hd hd_cont hd_surj
    y φ hφ 1 (by simpa using hdφ)
  have he := NT0317PinnedCosetRepresentatives.degree_one_generates_with_kernel
    (D.normalizedDegree KR) (⟨φ,hφ⟩ : H) (by simpa only [Nat.cast_one] using hp)
  rw [hker] at he
  have hegen := NT0317ActualFrobeniusRepresentatives.generated_subgroupOf H J hJH φ hφ
  change (Subgroup.zpowers (⟨φ,hφ⟩ : H) ⊔ J.subgroupOf H).topologicalClosure = _ at hegen
  have heQ : ((Subgroup.zpowers φ ⊔ J).topologicalClosure).subgroupOf H = ⊤ := by
    exact hegen.symm.trans he
  have hQH : (Subgroup.zpowers φ ⊔ J).topologicalClosure ≤ H := by
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le (Subgroup.zpowers_le.mpr hφ) hJH
    · exact Subgroup.isClosed_of_isOpen H (Y.cont y)
  apply le_antisymm
  · intro g hg
    have ht : (⟨g,hg⟩ : H) ∈ (⊤ : Subgroup H) := trivial
    rw [← heQ] at ht
    exact ht
  · exact hQH

end NT0317ActualCyclicSaturation


end NT0317Module70

/- Inlined from .workspace/tmp/NT0317DegreePowerTowerIndex.lean (NT0317DegreePowerTowerIndex). -/
section NT0317Module71
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317DegreePowerTowerIndex
open ClassFormation
universe NT0317univ71_u
variable {G : Type NT0317univ71_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- The exact relative degree of two positive cyclic-inertia power stages.
The inertia intersection is retained explicitly, avoiding cancellation of
an unrelated refinement degree. -/
theorem power_tower_relIndex
    (δ : G →ₜ* ZHatMul) (I S T : Subgroup G) (φ : G)
    (hI : I ≤ δ.toMonoidHom.ker)
    (hφ : δ φ = Multiplicative.ofAdd (1 : ZHat))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hS : S = (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure)
    (hT : T = (Subgroup.zpowers (φ ^ (n*m)) ⊔ I).topologicalClosure)
    (hTS : T ≤ S)
    (hSI : S ⊓ δ.toMonoidHom.ker = I)
    (hTI : T ⊓ δ.toMonoidHom.ker = I) :
    T.relIndex S = m := by
  have hpow (k : ℕ) : δ (φ ^ k) = Multiplicative.ofAdd (k : ZHat) := by
    rw [map_pow, hφ]
    change Multiplicative.ofAdd (k • (1 : ZHat)) = _
    simp
  have hSm : S.map δ.toMonoidHom =
      AddSubgroup.toSubgroup (zHatMulNat n).toAddMonoidHom.range := by
    rw [hS]
    exact NT0317PinnedCosetRepresentatives.generated_degree_image δ (φ ^ n) I hI n hn (hpow n)
  have hTm : T.map δ.toMonoidHom =
      AddSubgroup.toSubgroup (zHatMulNat (n*m)).toAddMonoidHom.range := by
    rw [hT]
    exact NT0317PinnedCosetRepresentatives.generated_degree_image δ (φ ^ (n*m)) I hI
      (n*m) (Nat.mul_pos hn hm) (hpow (n*m))
  have hidxS : (S.map δ.toMonoidHom).index = n := by
    rw [hSm, AddSubgroup.index_toSubgroup]
    exact zHatMulNat_range_index n hn
  have hidxT : (T.map δ.toMonoidHom).index = n*m := by
    rw [hTm, AddSubgroup.index_toSubgroup]
    exact zHatMulNat_range_index (n*m) (Nat.mul_pos hn hm)
  rw [relIndex_eq_map_relIndex_mul_inf_ker_relIndex δ.toMonoidHom hTS,
    hSI, hTI, Subgroup.relIndex_self, mul_one]
  have he := Subgroup.relIndex_mul_index (Subgroup.map_mono (f := δ.toMonoidHom) hTS)
  rw [hidxS, hidxT] at he
  apply Nat.eq_of_mul_eq_mul_right hn
  simpa only [mul_comm n m] using he

/-- Saturated stages have the same exact relative degree as their degree
images, because they contain the full degree kernel. -/
theorem saturated_power_tower_relIndex
    (δ : G →ₜ* ZHatMul) (I S T : Subgroup G) (φ : G)
    (hI : I ≤ δ.toMonoidHom.ker)
    (hφ : δ φ = Multiplicative.ofAdd (1 : ZHat))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hS : S = (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure)
    (hT : T = (Subgroup.zpowers (φ ^ (n*m)) ⊔ I).topologicalClosure)
    (hTS : T ≤ S) :
    (T ⊔ δ.toMonoidHom.ker).relIndex (S ⊔ δ.toMonoidHom.ker) = m := by
  have hpow (k : ℕ) : δ (φ ^ k) = Multiplicative.ofAdd (k : ZHat) := by
    rw [map_pow, hφ]
    change Multiplicative.ofAdd (k • (1 : ZHat)) = _
    simp
  have himg (Q : Subgroup G) : (Q ⊔ δ.toMonoidHom.ker).map δ.toMonoidHom =
      Q.map δ.toMonoidHom := by
    rw [Subgroup.map_sup]
    have hk : δ.toMonoidHom.ker.map δ.toMonoidHom = ⊥ := by
      apply le_antisymm
      · rintro z ⟨g, hg, rfl⟩
        exact hg
      · exact bot_le
    rw [hk, sup_bot_eq]
  have hSm := NT0317PinnedCosetRepresentatives.generated_degree_image δ (φ ^ n) I hI n hn (hpow n)
  have hTm := NT0317PinnedCosetRepresentatives.generated_degree_image δ (φ ^ (n*m)) I hI
    (n*m) (Nat.mul_pos hn hm) (hpow (n*m))
  rw [← hS] at hSm
  rw [← hT] at hTm
  rw [relIndex_eq_map_relIndex_mul_inf_ker_relIndex δ.toMonoidHom
    (sup_le_sup_right hTS δ.toMonoidHom.ker),
    inf_eq_right.mpr le_sup_right, inf_eq_right.mpr le_sup_right,
    Subgroup.relIndex_self, mul_one, himg, himg]
  rw [hSm, hTm]
  have he := Subgroup.relIndex_mul_index (Subgroup.map_mono (f := δ.toMonoidHom) hTS)
  rw [hSm, hTm, AddSubgroup.index_toSubgroup, AddSubgroup.index_toSubgroup,
    zHatMulNat_range_index n hn, zHatMulNat_range_index (n*m) (Nat.mul_pos hn hm)] at he
  apply Nat.eq_of_mul_eq_mul_right hn
  simpa only [mul_comm n m] using he

end NT0317DegreePowerTowerIndex


end NT0317Module71

/- Inlined from .workspace/tmp/NT0317ActualPowerTowerIndex.lean (NT0317ActualPowerTowerIndex). -/
section NT0317Module72
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ActualPowerTowerIndex
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0317InertiaSaturationMackey
universe NT0317univ72_u
variable {G : Type NT0317univ72_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem saturated_power_tower_index
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Y : BSet G) (y : Y.carrier)
    (φ : G) (hφ : φ ∈ MulAction.stabilizer G y)
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d y : ZHatModel))
    (I S T : Subgroup G) (hIJ : I ≤ inertiaSub G d hd y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hS : S = (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure)
    (hT : T = (Subgroup.zpowers (φ ^ (n*m)) ⊔ I).topologicalClosure)
    (hTS : T ≤ S) :
    (T ⊔ inertiaSub G d hd y).relIndex (S ⊔ inertiaSub G d hd y) = m := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := NT0317FieldBridge.finiteStabilizerField G y
  let KR := K.toFiniteResidueAbstractField D
  letI : CompactSpace KR.field.toSubgroup :=
    isCompact_iff_compactSpace.mp KR.field.isClosed'.isCompact
  let H := MulAction.stabilizer G y
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen H (Y.cont y)).isCompact
  let J := inertiaSub G d hd y
  have hJH : J ≤ H := inf_le_right
  have hker : (D.normalizedDegree KR).toMonoidHom.ker = J.subgroupOf H := by
    rw [D.normalizedDegree_ker KR]
    ext g
    rw [D.mem_fieldInertiaWithin_iff]
    change D.degree g.1 = 1 ↔ d g.1 = 0 ∧ g.1 ∈ H
    change Multiplicative.ofAdd (NT0315ZHatClassification.modelZHatEquiv (d g.1)) = 1 ↔ _
    constructor
    · intro he
      have he' := congrArg Multiplicative.toAdd he
      refine ⟨?_, g.2⟩
      exact NT0315ZHatClassification.modelZHatEquiv.injective (by simpa using he')
    · rintro ⟨he, _⟩
      simp [he]
  have hIH : I ≤ H := hIJ.trans hJH
  have hSH : S ≤ H := by
    rw [hS]
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le (Subgroup.zpowers_le.mpr (H.pow_mem hφ n)) hIH
    · exact Subgroup.isClosed_of_isOpen H (Y.cont y)
  have hTH : T ≤ H := hTS.trans hSH
  have hp := NT0317FieldBridge.normalizedDegree_of_positive G d hd hd_cont hd_surj
    y φ hφ 1 (by simpa using hdφ)
  have hIker : I.subgroupOf H ≤ (D.normalizedDegree KR).toMonoidHom.ker := by
    rw [hker]
    intro g hg
    exact hIJ hg
  have hsgen : S.subgroupOf H =
      (Subgroup.zpowers ((⟨φ,hφ⟩ : H) ^ n) ⊔ I.subgroupOf H).topologicalClosure := by
    have he := NT0317ActualFrobeniusRepresentatives.generated_subgroupOf H I hIH
      (φ ^ n) (H.pow_mem hφ n)
    change (Subgroup.zpowers ((⟨φ,hφ⟩ : H) ^ n) ⊔ I.subgroupOf H).topologicalClosure = _ at he
    exact (congrArg (fun Q : Subgroup G => Q.subgroupOf H) hS).trans he.symm
  have htgen : T.subgroupOf H =
      (Subgroup.zpowers ((⟨φ,hφ⟩ : H) ^ (n*m)) ⊔ I.subgroupOf H).topologicalClosure := by
    have he := NT0317ActualFrobeniusRepresentatives.generated_subgroupOf H I hIH
      (φ ^ (n*m)) (H.pow_mem hφ (n*m))
    change (Subgroup.zpowers ((⟨φ,hφ⟩ : H) ^ (n*m)) ⊔ I.subgroupOf H).topologicalClosure = _ at he
    exact (congrArg (fun Q : Subgroup G => Q.subgroupOf H) hT).trans he.symm
  have he := NT0317DegreePowerTowerIndex.saturated_power_tower_relIndex
    (D.normalizedDegree KR) (I.subgroupOf H) (S.subgroupOf H) (T.subgroupOf H)
    (⟨φ,hφ⟩ : H) hIker (by simpa only [Nat.cast_one] using hp)
    n m hn hm hsgen htgen (by intro g hg; exact hTS hg)
  rw [hker] at he
  have ht := Subgroup.subgroupOf_sup hTH hJH
  have hs := Subgroup.subgroupOf_sup hSH hJH
  have he' : ((T ⊔ J).subgroupOf H).relIndex ((S ⊔ J).subgroupOf H) = m := by
    calc
      _ = (T.subgroupOf H ⊔ J.subgroupOf H).relIndex (S.subgroupOf H ⊔ J.subgroupOf H) :=
        congrArg₂ (fun P Q : Subgroup H => P.relIndex Q) ht hs
      _ = m := he
  rw [Subgroup.relIndex_subgroupOf (sup_le hSH hJH)] at he'
  exact he' 

end NT0317ActualPowerTowerIndex


end NT0317Module72

/- Inlined from .workspace/tmp/NT0317ActualTwoPowerStages.lean (NT0317ActualTwoPowerStages). -/
section NT0317Module73
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ActualTwoPowerStages
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317RelativeUnramifiedColimit NT0317InertiaSaturationMackey
universe NT0317univ73_u
variable {G : Type NT0317univ73_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_two_power_stages
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (φ : G) (hφH : φ ∈ MulAction.stabilizer G (f.1 x))
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d (f.1 x) : ZHatModel))
    (P : OpenSubgroup G) (hIP : inertiaSub G d hd x ≤ P.toSubgroup)
    (m : ℕ) (hm : 0 < m) :
    let I := inertiaSub G d hd x
    let H := NT0317RestrictedSourceStage.targetStabilizerOpen (f.1 x)
    let hIH : I ≤ H.toSubgroup := by intro g hg; exact stabilizer_le_map (G := G) f x hg.2
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∃ U T : Stage G I H hIH,
      U.subgroup.toSubgroup = (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure ∧
      T.subgroup.toSubgroup = (Subgroup.zpowers (φ ^ (n*n)) ⊔ I).topologicalClosure ∧
      T.subgroup.toSubgroup ≤ U.subgroup.toSubgroup ∧
      U.subgroup.toSubgroup ≤ P.toSubgroup ∧
      U.subgroup.toSubgroup ≤ MulAction.stabilizer G x ∧
      dKernel G d hd ⊓ U.subgroup.toSubgroup = I ∧
      (saturation T.subgroup (inertiaSub G d hd (f.1 x))).toSubgroup.relIndex
        (saturation U.subgroup (inertiaSub G d hd (f.1 x))).toSubgroup = n := by
  dsimp only
  let I := inertiaSub G d hd x
  let H := NT0317RestrictedSourceStage.targetStabilizerOpen (f.1 x)
  have hIH : I ≤ H.toSubgroup := by intro g hg; exact stabilizer_le_map (G := G) f x hg.2
  let P' : OpenSubgroup G := ⟨MulAction.stabilizer G x ⊓ P.toSubgroup, (X.cont x).inter P.isOpen⟩
  obtain ⟨n,hn,hmn,hUP⟩ := NT0317PowerPinnedInsidePrescribed.exists_positive_multiple_power_pinned_le
    I P' (le_inf inf_le_right hIP) φ m hm
  have hdeg (k : ℕ) : d (φ ^ k) =
      ((k * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
    have hpow : ∀ k : ℕ, d (φ ^ k) = k • d φ := by
      intro k
      induction k with
      | zero =>
        have h1 : d 1 = 0 := by have h := hd 1 1; simpa using h.symm
        simp [h1]
      | succ k ih => rw [pow_succ, hd, ih, succ_nsmul]
    rw [hpow,hdφ]
    simp [nsmul_eq_mul]
  have hTS : (Subgroup.zpowers (φ ^ (n*n)) ⊔ I).topologicalClosure ≤
      (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure := by
    apply Subgroup.topologicalClosure_mono
    apply sup_le_sup_right
    apply Subgroup.zpowers_le.mpr
    rw [pow_mul]
    exact (Subgroup.zpowers (φ ^ n)).pow_mem (Subgroup.mem_zpowers _) n
  have mkstage (k : ℕ) (hk : 0 < k)
      (hSK : (Subgroup.zpowers (φ ^ k) ⊔ I).topologicalClosure ≤ MulAction.stabilizer G x) :
      ∃ U : Stage G I H hIH,
        U.subgroup.toSubgroup = (Subgroup.zpowers (φ ^ k) ⊔ I).topologicalClosure := by
    have hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj f x (φ ^ k)
      ((MulAction.stabilizer G (f.1 x)).pow_mem hφH k) k hk (hdeg k)
    let S : OpenSubgroup G := ⟨(Subgroup.zpowers (φ ^ k) ⊔ I).topologicalClosure,hopen⟩
    have hSH : S.toSubgroup ≤ H.toSubgroup := hSK.trans (stabilizer_le_map (G := G) f x)
    have hnorm := NT0317PowerStageNormalizer.target_normalizes_source_power_stage
      d hd f hf x φ k (hSK (Subgroup.le_topologicalClosure _
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers (φ ^ k)))))
    exact ⟨⟨S,(fun g hg => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right hg)),hSH,hnorm⟩,rfl⟩
  obtain ⟨U,hU⟩ := mkstage n hn (hUP.trans inf_le_left)
  obtain ⟨T,hT⟩ := mkstage (n*n) (Nat.mul_pos hn hn) (hTS.trans (hUP.trans inf_le_left))
  have hTU : T.subgroup.toSubgroup ≤ U.subgroup.toSubgroup := by rw [hT,hU]; exact hTS
  have hUI : dKernel G d hd ⊓ U.subgroup.toSubgroup = I := by
    apply le_antisymm
    · intro g hg
      exact ⟨hg.1,(hUP.trans inf_le_left) (hU ▸ hg.2)⟩
    · intro g hg
      exact ⟨hg.1,U.inertia_le hg⟩
  refine ⟨n,hn,hmn,U,T,hU,hT,hTU,?_,?_,hUI,?_⟩
  · rw [hU]; exact hUP.trans inf_le_right
  · rw [hU]; exact hUP.trans inf_le_left
  · exact NT0317ActualPowerTowerIndex.saturated_power_tower_index d hd hd_cont hd_surj Y (f.1 x)
      φ hφH hdφ I U.subgroup.toSubgroup T.subgroup.toSubgroup
      (by intro g hg; exact ⟨hg.1,stabilizer_le_map (G := G) f x hg.2⟩)
      n n hn hn hU hT hTU

end NT0317ActualTwoPowerStages


end NT0317Module73

/- Inlined from .workspace/tmp/NT0317FiniteInertiaNormDescent.lean (NT0317FiniteInertiaNormDescent). -/
section NT0317Module74
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317FiniteInertiaNormDescent
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open scoped BigOperators
universe NT0317univ74_u NT0317univ74_v
variable {G : Type NT0317univ74_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A finite inertia norm kills every inertia difference, so the corrected
Frobenius equation descends to an invariant unit at the saturated stage. -/
theorem saturation_norm_fixed_of_hstar
    (A : GModulation G) (W : OpenSubgroup G) (J : Subgroup G)
    (φ : G) (hφW : φ ∈ Subgroup.normalizer W.toSubgroup)
    (hφJ : φ ∈ Subgroup.normalizer J)
    {ι : Type NT0317univ74_v} (s : Finset ι) (τ : ι → G)
    (hτW : ∀ i, τ i ∈ Subgroup.normalizer W.toSubgroup)
    (hτJ : ∀ i, τ i ∈ J)
    (a : A.obj (quotObj G W.toSubgroup W.isOpen))
    (aᵢ : ι → A.obj (quotObj G W.toSubgroup W.isOpen))
    (hstar : A.pull (rightTranslation W φ hφW) a - a =
      ∑ i ∈ s, (A.pull (rightTranslation W (τ i) (hτW i)) (aᵢ i) - aᵢ i)) :
    let V := saturation W J
    let hφV : φ ∈ Subgroup.normalizer V.toSubgroup :=
      (Subgroup.normalizer_inf_normalizer_le_normalizer_sup W.toSubgroup J) ⟨hφW,hφJ⟩
    A.pull (rightTranslation V φ hφV)
      (A.push (quotientProj W V le_sup_left) a) =
      A.push (quotientProj W V le_sup_left) a := by
  dsimp only
  let V := saturation W J
  let N := A.push (quotientProj W V le_sup_left)
  have hc := DFunLike.congr_fun
    (push_saturation_rightTranslation_commutes A W J φ hφW hφJ) a
  have ht (i : ι) : N (A.pull (rightTranslation W (τ i) (hτW i)) (aᵢ i)) = N (aᵢ i) :=
    DFunLike.congr_fun (push_saturation_rightTranslation_fixed A W J (τ i) (hτW i) (hτJ i)) (aᵢ i)
  have he := congrArg N hstar
  rw [map_sub, map_sum] at he
  simp_rw [map_sub, ht, sub_self] at he
  rw [Finset.sum_const_zero] at he
  exact hc.symm.trans (sub_eq_zero.mp he)

/-- Once the saturated quotient is unramified cyclic with this Frobenius,
`Hyp18` descends its invariant norm to a unit at the finite base. -/
theorem exists_base_unit_of_saturation_hstar
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (H W : OpenSubgroup G) (J : Subgroup G)
    (hVH : (saturation W J).toSubgroup ≤ H.toSubgroup)
    (φ : G) (hφW : φ ∈ Subgroup.normalizer W.toSubgroup)
    (hφJ : φ ∈ Subgroup.normalizer J)
    (ε : ↥(deck G (quotientProj (saturation W J) H hVH)))
    (hε : ∀ ε' : ↥(deck G (quotientProj (saturation W J) H hVH)), ∃ k : ℕ, ε' = ε ^ k)
    (heq : deckMor G (quotientProj (saturation W J) H hVH) ε =
      rightTranslation (saturation W J) φ
        ((Subgroup.normalizer_inf_normalizer_le_normalizer_sup W.toSubgroup J) ⟨hφW,hφJ⟩))
    (hu : Unramified G d hd (quotientProj (saturation W J) H hVH) (QuotientGroup.mk 1))
    {ι : Type NT0317univ74_v} (s : Finset ι) (τ : ι → G)
    (hτW : ∀ i, τ i ∈ Subgroup.normalizer W.toSubgroup)
    (hτJ : ∀ i, τ i ∈ J)
    (a : A.obj (quotObj G W.toSubgroup W.isOpen))
    (ha : val.app _ a = 0)
    (aᵢ : ι → A.obj (quotObj G W.toSubgroup W.isOpen))
    (hstar : A.pull (rightTranslation W φ hφW) a - a =
      ∑ i ∈ s, (A.pull (rightTranslation W (τ i) (hτW i)) (aᵢ i) - aᵢ i)) :
    ∃ z : A.obj (quotObj G H.toSubgroup H.isOpen), val.app _ z = 0 ∧
      A.pull (quotientProj (saturation W J) H hVH) z =
        A.push (quotientProj W (saturation W J) le_sup_left) a := by
  let N := A.push (quotientProj W (saturation W J) le_sup_left)
  have hunit : val.app _ (N a) = 0 := by
    have hn := DFunLike.congr_fun
      (val.natural_push (quotientProj W (saturation W J) le_sup_left)) a
    change val.app _ (N a) = _ at hn
    rw [hn]
    change Zmod.push _ (val.app _ a) = 0
    rw [ha, map_zero]
  apply (hyp.1 _ _ (ModulationReciprocity.quotient_connected G (saturation W J))
    (ModulationReciprocity.quotient_connected G H) _ (QuotientGroup.mk 1) hu ε hε).2.1 (N a) hunit |>.mp
  rw [heq]
  exact sub_eq_zero.mpr (saturation_norm_fixed_of_hstar A W J φ hφW hφJ s τ hτW hτJ a aᵢ hstar)

end NT0317FiniteInertiaNormDescent


end NT0317Module74

/- Inlined from .workspace/tmp/NT0317FiniteCorrectedInertiaNorm.lean (NT0317FiniteCorrectedInertiaNorm). -/
section NT0317Module75
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/- The finite unit lifting argument below is copied from the NT0317
fixed-tower helper, with its unit action exposed for calculation. -/
namespace NT0317FiniteTowerUnitHelper

noncomputable section

open scoped BigOperators
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe NT0317univ75_u NT0317univ75_v

variable {G : Type NT0317univ75_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Pullback along an endomorphism preserves the unit subgroup. -/
def unitPull
    {Zmod A : GModulation G} (NT0317univ75_v : GModulationHom G A Zmod)
    {X : BSet G} (e : X ⟶ X) :
    (NT0317univ75_v.app X).ker →+ (NT0317univ75_v.app X).ker where
  toFun a := ⟨A.pull e a.1, by
    change NT0317univ75_v.app X (A.pull e a.1) = 0
    have hn := DFunLike.congr_fun (NT0317univ75_v.natural_pull e) a.1
    change NT0317univ75_v.app X (A.pull e a.1) = Zmod.pull e (NT0317univ75_v.app X a.1) at hn
    rw [hn, a.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

/-- The finite cyclic cohomology calculation underlying universal norm
descent for a modulation.

The equations `hcomm` are the Mackey compatibilities between norm and the
specified actions.  In applications they come from Cartesian squares. -/
theorem fixedTower_solution
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (NT0317univ75_v : GModulationHom G A Zmod)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A NT0317univ75_v)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hunramified : Unramified G d hd f x)
    (φ : ↥(deck G f))
    (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k)
    {ι : Type NT0317univ75_v} (s : Finset ι)
    (e₀Y : Y ⟶ Y) (e₀X : X ⟶ X)
    (eY : ι → (Y ⟶ Y)) (eX : ι → (X ⟶ X))
    (hcomm₀ : (A.push f).comp (A.pull e₀X) =
      (A.pull e₀Y).comp (A.push f))
    (hcomm : ∀ i, (A.push f).comp (A.pull (eX i)) =
      (A.pull (eY i)).comp (A.push f))
    (a : (NT0317univ75_v.app Y).ker) (aᵢ : ι → (NT0317univ75_v.app Y).ker)
    (hstar : unitPull NT0317univ75_v e₀Y a - a =
      ∑ i ∈ s, (unitPull NT0317univ75_v (eY i) (aᵢ i) - aᵢ i)) :
    ∃ (aBar : (NT0317univ75_v.app X).ker) (aBarᵢ : ι → (NT0317univ75_v.app X).ker)
        (y : (NT0317univ75_v.app X).ker),
      A.push f aBar.1 = a.1 ∧
      (∀ i, A.push f (aBarᵢ i).1 = (aᵢ i).1) ∧
      unitPull NT0317univ75_v (deckMor G f φ) y - y =
        unitPull NT0317univ75_v e₀X aBar - aBar -
          ∑ i ∈ s, (unitPull NT0317univ75_v (eX i) (aBarᵢ i) - aBarᵢ i) := by
  have hexact := hyp.1 X Y hX hY f x hunramified φ hφ
  obtain ⟨aBarVal, haBarUnit, haBar⟩ := hexact.2.2.2 a.1 a.2
  let aBar : (NT0317univ75_v.app X).ker := ⟨aBarVal, haBarUnit⟩
  have haBarᵢ_exists (i : ι) :
      ∃ z : A.obj X, NT0317univ75_v.app X z = 0 ∧ A.push f z = (aᵢ i).1 :=
    hexact.2.2.2 (aᵢ i).1 (aᵢ i).2
  choose aBarᵢVal haBarᵢUnit haBarᵢ using haBarᵢ_exists
  let aBarᵢ : ι → (NT0317univ75_v.app X).ker := fun i ↦ ⟨aBarᵢVal i, haBarᵢUnit i⟩
  let δ : (NT0317univ75_v.app X).ker :=
    unitPull NT0317univ75_v e₀X aBar - aBar -
      ∑ i ∈ s, (unitPull NT0317univ75_v (eX i) (aBarᵢ i) - aBarᵢ i)
  have hpushδ : A.push f δ.1 = 0 := by
    have hc₀ := DFunLike.congr_fun hcomm₀ aBar.1
    have hc (i : ι) := DFunLike.congr_fun (hcomm i) (aBarᵢ i).1
    have hδcoe : δ.1 =
        A.pull e₀X aBar.1 - aBar.1 -
          ∑ i ∈ s, (A.pull (eX i) (aBarᵢ i).1 - (aBarᵢ i).1) := by
      simp [δ, unitPull]
    rw [hδcoe]
    rw [map_sub, map_sub, map_sum]
    simp_rw [map_sub]
    simp only [AddMonoidHom.comp_apply] at hc₀ hc
    rw [hc₀, haBar]
    have hterm (i : ι) :
        A.push f (A.pull (eX i) (aBarᵢ i).1) - A.push f (aBarᵢ i).1 =
          A.pull (eY i) (aᵢ i).1 - (aᵢ i).1 := by
      rw [hc i, haBarᵢ i]
    simp_rw [hterm]
    have hstarVal := congrArg Subtype.val hstar
    have hstarVal' : A.pull e₀Y a.1 - a.1 =
        ∑ i ∈ s, (A.pull (eY i) (aᵢ i).1 - (aᵢ i).1) := by
      simpa [unitPull] using hstarVal
    rw [hstarVal', sub_self]
  have hdelta := (hexact.2.2.1 δ.1 δ.2).mp hpushδ
  obtain ⟨yVal, hyUnit, hy⟩ := hdelta
  let y : (NT0317univ75_v.app X).ker := ⟨yVal, hyUnit⟩
  refine ⟨aBar, aBarᵢ, y, haBar, ?_, ?_⟩
  · intro i
    exact haBarᵢ i
  · apply Subtype.ext
    exact hy

end

end NT0317FiniteTowerUnitHelper


namespace NT0317FiniteCorrectedInertiaNorm
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317ModulationPowerSum
open scoped BigOperators
universe NT0317univ75_u NT0317univ75_v
variable {G : Type NT0317univ75_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Finite corrected norm equation with distinct Frobenius `φ` and cyclic
norm-kernel generator `φⁿ`. This is the two-power step in universal descent. -/
theorem exists_corrected_unit_with_fixed_inertia_norm
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (U W : OpenSubgroup G) (hWU : W.toSubgroup ≤ U.toSubgroup)
    (φ : G) (hφU : φ ∈ Subgroup.normalizer U.toSubgroup)
    (hφW : φ ∈ Subgroup.normalizer W.toSubgroup)
    (n : ℕ) (ε : ↥(deck G (quotientProj W U hWU)))
    (hε : ∀ ε' : ↥(deck G (quotientProj W U hWU)), ∃ k : ℕ, ε' = ε ^ k)
    (hεpow : ∀ y : A.obj (quotObj G W.toSubgroup W.isOpen),
      A.pull (deckMor G (quotientProj W U hWU) ε) y =
        (A.pull (rightTranslation W φ hφW) : _ → _)^[n] y)
    (hu : Unramified G d hd (quotientProj W U hWU) (QuotientGroup.mk 1))
    (J : Subgroup G) (hφJ : φ ∈ Subgroup.normalizer J)
    {ι : Type NT0317univ75_v} (s : Finset ι) (τ : ι → G)
    (hτU : ∀ i, τ i ∈ Subgroup.normalizer U.toSubgroup)
    (hτW : ∀ i, τ i ∈ Subgroup.normalizer W.toSubgroup)
    (hτJ : ∀ i, τ i ∈ J)
    (a : (val.app (quotObj G U.toSubgroup U.isOpen)).ker)
    (aᵢ : ι → (val.app (quotObj G U.toSubgroup U.isOpen)).ker)
    (hstar : A.pull (rightTranslation U φ hφU) a.1 - a.1 =
      ∑ i ∈ s, (A.pull (rightTranslation U (τ i) (hτU i)) (aᵢ i).1 - (aᵢ i).1)) :
    ∃ (aBar y w : A.obj (quotObj G W.toSubgroup W.isOpen)),
      val.app _ aBar = 0 ∧ val.app _ y = 0 ∧ val.app _ w = 0 ∧
      A.push (quotientProj W U hWU) aBar = a.1 ∧
      w = aBar - powerSum (A.pull (rightTranslation W φ hφW)) n y ∧
      A.pull (rightTranslation (saturation W J) φ
          ((Subgroup.normalizer_inf_normalizer_le_normalizer_sup W.toSubgroup J) ⟨hφW,hφJ⟩))
        (A.push (quotientProj W (saturation W J) le_sup_left) w) =
        A.push (quotientProj W (saturation W J) le_sup_left) w := by
  let q := quotientProj W U hWU
  have hcφ := push_rightTranslation_commutes A U W hWU φ hφW hφU
  have hcτ := fun i => push_rightTranslation_commutes A U W hWU (τ i) (hτW i) (hτU i)
  obtain ⟨aBar, aBarᵢ, y, haBar, haBarᵢ, hy⟩ :=
    NT0317FiniteTowerUnitHelper.fixedTower_solution d hd Zmod A val hyp
      (ModulationReciprocity.quotient_connected G W)
      (ModulationReciprocity.quotient_connected G U) q (QuotientGroup.mk 1) hu ε hε s
      (rightTranslation U φ hφU) (rightTranslation W φ hφW)
      (fun i => rightTranslation U (τ i) (hτU i))
      (fun i => rightTranslation W (τ i) (hτW i)) hcφ hcτ a aᵢ
      (by
        apply Subtype.ext
        simpa [NT0317FiniteTowerUnitHelper.unitPull] using hstar)
  have hy' := congrArg Subtype.val hy
  have hyval : A.pull (deckMor G q ε) y.1 - y.1 =
    A.pull (rightTranslation W φ hφW) aBar.1 - aBar.1 -
      ∑ i ∈ s, (A.pull (rightTranslation W (τ i) (hτW i)) (aBarᵢ i).1 - (aBarᵢ i).1) := by
    simpa [NT0317FiniteTowerUnitHelper.unitPull] using hy'
  rw [hεpow] at hyval
  let F := A.pull (rightTranslation W φ hφW)
  let w := aBar.1 - powerSum F n y.1
  have hwunit : val.app _ w = 0 := by
    have hpres (z : A.obj (quotObj G W.toSubgroup W.isOpen)) (hz : val.app _ z = 0) :
        val.app _ (F z) = 0 := by
      have h := DFunLike.congr_fun (val.natural_pull (rightTranslation W φ hφW)) z
      change val.app _ (F z) = Zmod.pull _ (val.app _ z) at h
      rw [h, hz, map_zero]
    have hit (k : ℕ) : val.app _ ((F : _ → _)^[k] y.1) = 0 := by
      induction k with
      | zero => exact y.2
      | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
    change val.app _ (aBar.1 - ∑ i ∈ Finset.range n, (F : _ → _)^[i] y.1) = 0
    simp only [map_sub, map_sum, hit, Finset.sum_const_zero, sub_zero]
    exact aBar.2
  have hw : F w - w =
      ∑ i ∈ s, (A.pull (rightTranslation W (τ i) (hτW i)) (aBarᵢ i).1 - (aBarᵢ i).1) := by
    have htel := map_powerSum_sub F n y.1
    change (F : _ → _)^[n] y.1 - y.1 = F aBar.1 - aBar.1 - _ at hyval
    dsimp only [w]
    rw [map_sub]
    calc
      _ = (F aBar.1 - aBar.1) -
        (F (powerSum F n y.1) - powerSum F n y.1) := by abel
      _ = _ := by rw [htel, hyval]; abel
  refine ⟨aBar.1, y.1, w, aBar.2, y.2, hwunit, haBar, rfl, ?_⟩
  exact NT0317FiniteInertiaNormDescent.saturation_norm_fixed_of_hstar
    A W J φ hφW hφJ s τ hτW hτJ w (fun i => (aBarᵢ i).1) hw

end NT0317FiniteCorrectedInertiaNorm


end NT0317Module75

/- Inlined from .workspace/tmp/NT0317FiniteUniversalDescentEquation.lean (NT0317FiniteUniversalDescentEquation). -/
section NT0317Module76
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317FiniteUniversalDescentEquation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317ModulationPowerSum
open scoped BigOperators
universe NT0317univ76_u
variable {G : Type NT0317univ76_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The finite universal descent equation, before the norm-bound axiom is
applied. All equations are undivided; injectivity is used only at the
unramified saturated stage. -/
theorem base_equation_of_corrected_inertia_norm
    (A : GModulation G)
    (H U T : OpenSubgroup G) (hTU : T.toSubgroup ≤ U.toSubgroup)
    (hUH : U.toSubgroup ≤ H.toSubgroup) (J : Subgroup G)
    (hJH : J ≤ H.toSubgroup)
    (φ : G) (hφT : φ ∈ Subgroup.normalizer T.toSubgroup)
    (hφU : φ ∈ Subgroup.normalizer U.toSubgroup)
    (n : ℕ)
    (a y : A.obj (quotObj G U.toSubgroup U.isOpen))
    (aBar yBar : A.obj (quotObj G T.toSubgroup T.isOpen))
    (aK z : A.obj (quotObj G H.toSubgroup H.isOpen))
    (ha : A.push (quotientProj T U hTU) aBar = a)
    (hy : A.push (quotientProj T U hTU) yBar = y)
    (haK : A.pull (quotientProj (saturation U J) H (sup_le hUH hJH)) aK =
      A.push (quotientProj U (saturation U J) le_sup_left) a)
    (hz : A.push (quotientProj T (saturation T J) le_sup_left)
        (aBar - powerSum (A.pull (rightTranslation T φ hφT)) n yBar) =
      A.pull (quotientProj (saturation T J) H (sup_le (hTU.trans hUH) hJH)) z)
    (htrace : ∀ b : A.obj (quotObj G H.toSubgroup H.isOpen),
      A.push (quotientProj (saturation T J) (saturation U J)
        (saturation_mono U T J hTU))
        (A.pull (quotientProj (saturation T J) H (sup_le (hTU.trans hUH) hJH)) b) =
      n • A.pull (quotientProj (saturation U J) H (sup_le hUH hJH)) b)
    (hpin : A.pull (quotientProj (saturation U J) H (sup_le hUH hJH))
        (A.push (quotientProj U H hUH) y) =
      A.push (quotientProj U (saturation U J) le_sup_left)
        (powerSum (A.pull (rightTranslation U φ hφU)) n y))
    (hinj : Function.Injective
      (A.pull (quotientProj (saturation U J) H (sup_le hUH hJH)))) :
    aK = A.push (quotientProj U H hUH) y + n • z := by
  have hcomp (V W Z : OpenSubgroup G)
      (hVW : V.toSubgroup ≤ W.toSubgroup) (hWZ : W.toSubgroup ≤ Z.toSubgroup) :
      quotientProj V W hVW ≫ quotientProj W Z hWZ =
        quotientProj V Z (hVW.trans hWZ) := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change (quotientProj W Z hWZ).1 ((quotientProj V W hVW).1 (QuotientGroup.mk g)) =
        (quotientProj V Z (hVW.trans hWZ)).1 (QuotientGroup.mk g)
      simp only [quotientProj_mk]
  have hpushTower (V W Z : OpenSubgroup G)
      (hVW : V.toSubgroup ≤ W.toSubgroup) (hWZ : W.toSubgroup ≤ Z.toSubgroup)
      (b : A.obj (quotObj G V.toSubgroup V.isOpen)) :
      A.push (quotientProj W Z hWZ) (A.push (quotientProj V W hVW) b) =
        A.push (quotientProj V Z (hVW.trans hWZ)) b := by
    have h := DFunLike.congr_fun (A.push_comp (quotientProj V W hVW)
      (quotientProj W Z hWZ)) b
    rw [hcomp] at h
    exact h.symm
  have hpow : A.push (quotientProj T U hTU)
      (powerSum (A.pull (rightTranslation T φ hφT)) n yBar) =
        powerSum (A.pull (rightTranslation U φ hφU)) n y := by
    let p := A.push (quotientProj T U hTU)
    let FT := A.pull (rightTranslation T φ hφT)
    let FU := A.pull (rightTranslation U φ hφU)
    have hc := push_rightTranslation_commutes A U T hTU φ hφT hφU
    have hi (k : ℕ) : p ((FT : _ → _)^[k] yBar) = (FU : _ → _)^[k] y := by
      induction k with
      | zero => exact hy
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        exact DFunLike.congr_fun hc _
    simp only [powerSum, map_sum]
    exact Finset.sum_congr rfl (fun k _ => hi k)
  have he := congrArg (A.push (quotientProj (saturation T J) (saturation U J)
    (saturation_mono U T J hTU))) hz
  rw [htrace] at he
  rw [hpushTower] at he
  have hleft : A.push (quotientProj T (saturation U J)
      (le_sup_of_le_left hTU))
      (aBar - powerSum (A.pull (rightTranslation T φ hφT)) n yBar) =
        A.push (quotientProj U (saturation U J) le_sup_left) a -
        A.push (quotientProj U (saturation U J) le_sup_left)
          (powerSum (A.pull (rightTranslation U φ hφU)) n y) := by
    rw [← hpushTower T U (saturation U J) hTU le_sup_left]
    rw [map_sub, ha, hpow, map_sub]
  rw [hleft, ← haK, ← hpin] at he
  apply hinj
  rw [map_add, map_nsmul]
  have heq := sub_eq_iff_eq_add.mp he
  simpa only [add_comm] using heq

end NT0317FiniteUniversalDescentEquation


end NT0317Module76

/- Inlined from .workspace/tmp/NT0317PinnedSaturationCartesian.lean (NT0317PinnedSaturationCartesian). -/
section NT0317Module77
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317PinnedSaturationCartesian

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey

universe NT0317univ77_u

variable {G : Type NT0317univ77_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A source-pinned subgroup meets target inertia in exactly source inertia. -/
theorem pinned_inter_target_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S : OpenSubgroup G)
    (hIxS : inertiaSub G d hd x ≤ S.toSubgroup)
    (hkerS : dKernel G d hd ⊓ S.toSubgroup ≤ MulAction.stabilizer G x)
    (hSy : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)) :
    S.toSubgroup ⊓ inertiaSub G d hd (f.1 x) = inertiaSub G d hd x := by
  apply le_antisymm
  · intro g hg
    exact ⟨hg.2.1, hkerS ⟨hg.2.1, hg.1⟩⟩
  · intro g hg
    refine ⟨hIxS hg, hg.1, ?_⟩
    exact hSy (hIxS hg)

/-- Mackey base change from an actual pinned prime to a normal source
refinement has no refinement-degree scalar after target-inertia saturation. -/
theorem pinned_saturation_push_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S W : OpenSubgroup G)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    (hIxW : inertiaSub G d hd x ≤ W.toSubgroup)
    (hkerS : dKernel G d hd ⊓ S.toSubgroup ≤ MulAction.stabilizer G x)
    (hSy : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (a : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    let J := inertiaSub G d hd (f.1 x)
    A.push (quotientProj W (saturation W J) le_sup_left)
      (A.pull (quotientProj W S hWS) a) =
      A.pull (quotientProj (saturation W J) (saturation S J)
        (saturation_mono S W J hWS))
        (A.push (quotientProj S (saturation S J) le_sup_left) a) := by
  dsimp only
  let J := inertiaSub G d hd (f.1 x)
  have hSJ : S.toSubgroup ⊓ J = inertiaSub G d hd x :=
    pinned_inter_target_inertia d hd f x S (hIxW.trans hWS) hkerS hSy
  have hSJW : S.toSubgroup ⊓ J ≤ W.toSubgroup := by
    rw [hSJ]
    exact hIxW
  have hnorm : S.toSubgroup ≤ Subgroup.normalizer J :=
    source_stage_normalizes_target_inertia d hd f x S.toSubgroup hSy
  exact saturation_push_pull_apply A S W J hWS hnorm hSJW a

/-- The exact colimit comparison for an actual pinned prime. -/
theorem pinned_prime_target_colimit_eq_refined
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S W : OpenSubgroup G)
    (hWS : W.toSubgroup ≤ S.toSubgroup)
    (hIxW : inertiaSub G d hd x ≤ W.toSubgroup)
    (hkerS : dKernel G d hd ⊓ S.toSubgroup ≤ MulAction.stabilizer G x)
    (hSy : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (a : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    let J := inertiaSub G d hd (f.1 x)
    let US : NT0317UnramifiedColimit.Stage G J :=
      ⟨saturation S J, le_sup_right⟩
    let UW : NT0317UnramifiedColimit.Stage G J :=
      ⟨saturation W J, le_sup_right⟩
    NT0317UnramifiedColimit.incl A J US
      (A.push (quotientProj S (saturation S J) le_sup_left) a) =
      NT0317UnramifiedColimit.incl A J UW
        (A.push (quotientProj W (saturation W J) le_sup_left)
          (A.pull (quotientProj W S hWS) a)) := by
  dsimp only
  let J := inertiaSub G d hd (f.1 x)
  let US : NT0317UnramifiedColimit.Stage G J :=
    ⟨saturation S J, le_sup_right⟩
  let UW : NT0317UnramifiedColimit.Stage G J :=
    ⟨saturation W J, le_sup_right⟩
  let hUSW : US ≤ UW := saturation_mono S W J hWS
  have hm := pinned_saturation_push_pull d hd A f x S W hWS hIxW hkerS hSy a
  have hc := NT0317UnramifiedColimit.incl_transition A J hUSW
    (A.push (quotientProj S (saturation S J) le_sup_left) a)
  exact hc.symm.trans (congrArg (NT0317UnramifiedColimit.incl A J UW) hm.symm)

/-- Three actual pinned primes share one source-inertia refinement. Their
alternating target-inertia class is represented there exactly. -/
theorem three_pinned_primes_target_colimit_eq_refined
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (S₁ S₂ S₃ W : OpenSubgroup G)
    (hW₁ : W.toSubgroup ≤ S₁.toSubgroup)
    (hW₂ : W.toSubgroup ≤ S₂.toSubgroup)
    (hW₃ : W.toSubgroup ≤ S₃.toSubgroup)
    (hIxW : inertiaSub G d hd x ≤ W.toSubgroup)
    (hker₁ : dKernel G d hd ⊓ S₁.toSubgroup ≤ MulAction.stabilizer G x)
    (hker₂ : dKernel G d hd ⊓ S₂.toSubgroup ≤ MulAction.stabilizer G x)
    (hker₃ : dKernel G d hd ⊓ S₃.toSubgroup ≤ MulAction.stabilizer G x)
    (hS₁y : S₁.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hS₂y : S₂.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hS₃y : S₃.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (π₁ : A.obj (quotObj G S₁.toSubgroup S₁.isOpen))
    (π₂ : A.obj (quotObj G S₂.toSubgroup S₂.isOpen))
    (π₃ : A.obj (quotObj G S₃.toSubgroup S₃.isOpen)) :
    let J := inertiaSub G d hd (f.1 x)
    let i (S : OpenSubgroup G) (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :=
      NT0317UnramifiedColimit.incl A J
        (⟨saturation S J, le_sup_right⟩ : NT0317UnramifiedColimit.Stage G J)
        (A.push (quotientProj S (saturation S J) le_sup_left) π)
    let p (S : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
        (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :=
      A.pull (quotientProj W S hWS) π
    let q := NT0317UnramifiedColimit.incl A J
        (⟨saturation W J, le_sup_right⟩ : NT0317UnramifiedColimit.Stage G J)
    let N := A.push (quotientProj W (saturation W J) le_sup_left)
    i S₃ π₃ - i S₁ π₁ - i S₂ π₂ =
      q (N (p S₃ hW₃ π₃ - p S₁ hW₁ π₁ - p S₂ hW₂ π₂)) := by
  dsimp only
  let J := inertiaSub G d hd (f.1 x)
  let UW : NT0317UnramifiedColimit.Stage G J :=
    ⟨saturation W J, le_sup_right⟩
  let q := NT0317UnramifiedColimit.incl A J UW
  let N := A.push (quotientProj W (saturation W J) le_sup_left)
  have h₁ := pinned_prime_target_colimit_eq_refined d hd A f x S₁ W
    hW₁ hIxW hker₁ hS₁y π₁
  have h₂ := pinned_prime_target_colimit_eq_refined d hd A f x S₂ W
    hW₂ hIxW hker₂ hS₂y π₂
  have h₃ := pinned_prime_target_colimit_eq_refined d hd A f x S₃ W
    hW₃ hIxW hker₃ hS₃y π₃
  rw [h₁, h₂, h₃]
  simp only [map_sub]


end NT0317PinnedSaturationCartesian


end NT0317Module77

/- Inlined from .workspace/tmp/NT0317ActualPinnedFrobeniusMackey.lean (NT0317ActualPinnedFrobeniusMackey). -/
section NT0317Module78
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ActualPinnedFrobeniusMackey
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317FrobeniusMackey
open scoped BigOperators
universe NT0317univ78_u
variable {G : Type NT0317univ78_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem rightTranslation_pull_pow (A : GModulation G) (W : OpenSubgroup G)
    (φ : G) (hφ : φ ∈ Subgroup.normalizer W.toSubgroup)
    (n : ℕ) (a : A.obj (quotObj G W.toSubgroup W.isOpen)) :
    A.pull (rightTranslation W (φ ^ n) (by exact (Subgroup.normalizer (W.toSubgroup : Set G)).pow_mem (x := φ) hφ n)) a =
      (A.pull (rightTranslation W φ hφ) : _ → _)^[n] a := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [rightTranslation_eq_id_of_mem W 1 W.one_mem, A.pull_id]
    rfl
  | succ n ih =>
    have he : rightTranslation W φ hφ ≫
        rightTranslation W (φ ^ n) (by exact (Subgroup.normalizer (W.toSubgroup : Set G)).pow_mem (x := φ) hφ n) =
        rightTranslation W (φ ^ (n + 1))
          ((Subgroup.normalizer (W.toSubgroup : Set G)).pow_mem (x := φ) hφ (n + 1)) := by
      apply Subtype.ext
      funext q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change QuotientGroup.mk ((g * φ⁻¹) * (φ ^ n)⁻¹) =
          QuotientGroup.mk (g * (φ ^ (n+1))⁻¹)
        congr 1
        group
    rw [← he, A.pull_comp]
    change A.pull (rightTranslation W φ hφ) _ = _
    rw [ih, Function.iterate_succ_apply']

/-- The actual finite pinned-prime formula: pulling its norm to an
inertia-saturated normal stage is the saturation norm of a Frobenius sum.
There is no refinement-degree multiple in this identity. -/
theorem actual_pinned_norm_formula
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (S : OpenSubgroup G)
    (hS : S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hkerS : dKernel G d hd ⊓ S.toSubgroup ≤ MulAction.stabilizer G x)
    (W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup)
    (hIxW : inertiaSub G d hd x ≤ W.toSubgroup)
    (hHW : MulAction.stabilizer G (f.1 x) ≤ Subgroup.normalizer W.toSubgroup)
    (φ : G) (hφ : φ ∈ MulAction.stabilizer G (f.1 x))
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d (f.1 x) : ZHatModel))
    (a : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    let H : OpenSubgroup G := ⟨MulAction.stabilizer G (f.1 x), Y.cont (f.1 x)⟩
    let J := inertiaSub G d hd (f.1 x)
    let V := saturation W J
    ∃ (hSH : S.toSubgroup ≤ H.toSubgroup) (hVH : V.toSubgroup ≤ H.toSubgroup),
      A.pull (quotientProj V H hVH) (A.push (quotientProj S H hSH) a) =
        A.push (quotientProj W V le_sup_left)
          (NT0317ModulationPowerSum.Modulation.powerSum A
            (rightTranslation W φ (hHW hφ)) n
            (A.pull (quotientProj W S hWS) a)) := by
  dsimp only
  let H : OpenSubgroup G := ⟨MulAction.stabilizer G (f.1 x), Y.cont (f.1 x)⟩
  let I := inertiaSub G d hd x
  let J := inertiaSub G d hd (f.1 x)
  let V := saturation W J
  have hSH : S.toSubgroup ≤ H.toSubgroup := by
    rw [hS]
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le (Subgroup.zpowers_le.mpr hσ)
      intro g hg
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg.2)]
    · exact Subgroup.isClosed_of_isOpen _ H.isOpen
  have hJH : J ≤ H.toSubgroup := inf_le_right
  have hVH : V.toSubgroup ≤ H.toSubgroup := sup_le (hWS.trans hSH) hJH
  have hHJ : H.toSubgroup ≤ Subgroup.normalizer J :=
    source_stage_normalizes_target_inertia d hd f x H.toSubgroup le_rfl
  have hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup :=
    (le_inf hHW hHJ).trans
      (Subgroup.normalizer_inf_normalizer_le_normalizer_sup W.toSubgroup J)
  have hinter : V.toSubgroup ⊓ S.toSubgroup = W.toSubgroup := by
    rw [inf_comm]
    apply saturation_inf_source S W J hWS (hSH.trans hHJ)
    rw [NT0317PinnedSaturationCartesian.pinned_inter_target_inertia
      d hd f x S (hIxW.trans hWS) hkerS hSH]
    exact hIxW
  have hsup : V.toSubgroup ⊔ S.toSubgroup = J ⊔ S.toSubgroup := by
    change (W.toSubgroup ⊔ J) ⊔ S.toSubgroup = _
    rw [sup_assoc, sup_comm J, ← sup_assoc, sup_eq_right.mpr hWS]
  let r : ULift.{NT0317univ78_u} (Fin n) → G := fun i => φ ^ i.down.val
  have hr : ∀ i, r i ∈ H.toSubgroup := fun i => H.pow_mem hφ _
  have hrep : ∀ t ∈ H.toSubgroup, ∃! i, r i * t ∈ V.toSubgroup ⊔ S.toSubgroup := by
    intro t ht
    obtain ⟨i, hi, hui⟩ := NT0317ActualFrobeniusRepresentatives.actual_representatives
      d hd hd_cont hd_surj f x σ hσ n hn hdσ φ hφ hdφ t ht
    refine ⟨ULift.up i, ?_, ?_⟩
    · change φ ^ i.val * t ∈ V.toSubgroup ⊔ S.toSubgroup
      rw [hsup, hS]
      exact hi
    · intro j hj
      apply ULift.ext
      apply hui
      change φ ^ j.down.val * t ∈ V.toSubgroup ⊔ S.toSubgroup at hj
      rw [hsup, hS] at hj
      exact hj
  refine ⟨hSH, hVH, ?_⟩
  rw [pull_pinned_push_eq_sum A H S V W hSH hVH hWS le_sup_left
    hinter hHV hHW r hr hrep]
  apply congrArg (A.push (quotientProj W V le_sup_left))
  calc
    _ = ∑ i : Fin n, (A.pull (rightTranslation W φ (hHW hφ)) : _ → _)^[i.val]
        (A.pull (quotientProj W S hWS) a) := by
      apply Fintype.sum_equiv (Equiv.ulift : ULift.{NT0317univ78_u} (Fin n) ≃ Fin n)
      intro i
      exact rightTranslation_pull_pow A W φ (hHW hφ) i.down.val _
    _ = _ := by
      exact Fin.sum_univ_eq_sum_range (fun k =>
        (A.pull (rightTranslation W φ (hHW hφ)) : _ → _)^[k]
          (A.pull (quotientProj W S hWS) a)) n

end NT0317ActualPinnedFrobeniusMackey


end NT0317Module78

/- Inlined from .workspace/tmp/NT0317FiniteDescentAssembly.lean (NT0317FiniteDescentAssembly). -/
section NT0317Module79
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317FiniteDescentAssembly
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317ModulationPowerSum NT0317QuotientCyclicInterface
open scoped BigOperators
universe NT0317univ79_u NT0317univ79_v
variable {G : Type NT0317univ79_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Finite universal descent with both cyclic generators and the trace
constructed from the actual quotient projections. -/
theorem finite_descent
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    (H U T : OpenSubgroup G) (hTU : T.toSubgroup ≤ U.toSubgroup)
    (hUH : U.toSubgroup ≤ H.toSubgroup)
    (I J : Subgroup G) (hIT : I ≤ T.toSubgroup) (hIJ : I ≤ J)
    (hJH : J ≤ H.toSubgroup)
    (hJ : dKernel G d hd ⊓ H.toSubgroup = J)
    (hUI : dKernel G d hd ⊓ U.toSubgroup = I)
    (hHU : H.toSubgroup ≤ Subgroup.normalizer U.toSubgroup)
    (hHT : H.toSubgroup ≤ Subgroup.normalizer T.toSubgroup)
    (hHJ : H.toSubgroup ≤ Subgroup.normalizer J)
    (φ : G) (hφH : φ ∈ H.toSubgroup)
    (n : ℕ) (hHgen : H.toSubgroup = (Subgroup.zpowers φ ⊔ J).topologicalClosure)
    (hUgen : U.toSubgroup = (Subgroup.zpowers (φ ^ n) ⊔ I).topologicalClosure)
    (hidx : (saturation T J).toSubgroup.relIndex (saturation U J).toSubgroup = n)
    {ι : Type NT0317univ79_v} (s : Finset ι) (τ : ι → G) (hτJ : ∀ i, τ i ∈ J)
    (a : (val.app (quotObj G U.toSubgroup U.isOpen)).ker)
    (aᵢ : ι → (val.app (quotObj G U.toSubgroup U.isOpen)).ker)
    (aK : A.obj (quotObj G H.toSubgroup H.isOpen))
    (hstar : A.pull (rightTranslation U φ (hHU hφH)) a.1 - a.1 =
      ∑ i ∈ s, (A.pull (rightTranslation U (τ i) (hHU (hJH (hτJ i)))) (aᵢ i).1 - (aᵢ i).1))
    (haK : A.pull (quotientProj (saturation U J) H (sup_le hUH hJH)) aK =
      A.push (quotientProj U (saturation U J) le_sup_left) a.1)
    (hpin : ∀ y : A.obj (quotObj G U.toSubgroup U.isOpen),
      A.pull (quotientProj (saturation U J) H (sup_le hUH hJH))
        (A.push (quotientProj U H hUH) y) =
      A.push (quotientProj U (saturation U J) le_sup_left)
        (powerSum (A.pull (rightTranslation U φ (hHU hφH))) n y)) :
    ∃ (y : A.obj (quotObj G U.toSubgroup U.isOpen))
      (z : A.obj (quotObj G H.toSubgroup H.isOpen)),
      val.app _ y = 0 ∧ val.app _ z = 0 ∧
      aK = A.push (quotientProj U H hUH) y + n • z := by
  let V := saturation U J
  let W := saturation T J
  have hVH : V.toSubgroup ≤ H.toSubgroup := sup_le hUH hJH
  have hWH : W.toSubgroup ≤ H.toSubgroup := sup_le (hTU.trans hUH) hJH
  have hWV : W.toSubgroup ≤ V.toSubgroup := saturation_mono U T J hTU
  have hHV : H.toSubgroup ≤ Subgroup.normalizer V.toSubgroup :=
    (le_inf hHU hHJ).trans (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)
  have hHW : H.toSubgroup ≤ Subgroup.normalizer W.toSubgroup :=
    (le_inf hHT hHJ).trans (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)
  have hUT : U.toSubgroup ≤ Subgroup.normalizer T.toSubgroup := hUH.trans hHT
  obtain ⟨ε, hε, he⟩ := exists_deck_generator U T hTU hUT I hIT (φ ^ n) hUgen
  have hpow : ∀ y : A.obj (quotObj G T.toSubgroup T.isOpen),
      A.pull (deckMor G (quotientProj T U hTU) ε) y =
        (A.pull (rightTranslation T φ (hHT hφH)) : _ → _)^[n] y := by
    intro y
    rw [he]
    exact NT0317ActualPinnedFrobeniusMackey.rightTranslation_pull_pow A T φ (hHT hφH) n y
  have hu : Unramified G d hd (quotientProj T U hTU) (QuotientGroup.mk 1) :=
    projection_unramified d hd U T hTU (by rw [hUI]; exact hIT)
  obtain ⟨aBar,yBar,w,haBar0,hyBar0,hw0,haBar,hw,hfixed⟩ :=
    NT0317FiniteCorrectedInertiaNorm.exists_corrected_unit_with_fixed_inertia_norm
      d hd Zmod A val hyp U T hTU φ (hHU hφH) (hHT hφH) n ε hε hpow hu J (hHJ hφH)
      s τ (fun i => hHU (hJH (hτJ i))) (fun i => hHT (hJH (hτJ i))) hτJ a aᵢ hstar
  obtain ⟨εW,hεW,heW⟩ := exists_deck_generator H W hWH hHW J le_sup_right φ hHgen
  have huW : Unramified G d hd (quotientProj W H hWH) (QuotientGroup.mk 1) :=
    projection_unramified d hd H W hWH (by rw [hJ]; exact le_sup_right)
  have hNunit : val.app _ (A.push (quotientProj T W le_sup_left) w) = 0 := by
    have h := DFunLike.congr_fun (val.natural_push (quotientProj T W le_sup_left)) w
    change val.app _ (A.push (quotientProj T W le_sup_left) w) = _ at h
    rw [h]
    change Zmod.push _ (val.app _ w) = 0
    rw [hw0,map_zero]
  obtain ⟨z,hz0,hz⟩ := (hyp.1 _ _ (ModulationReciprocity.quotient_connected G W)
    (ModulationReciprocity.quotient_connected G H) _ (QuotientGroup.mk 1) huW εW hεW).2.1
      _ hNunit |>.mp (by rw [heW]; exact sub_eq_zero.mpr hfixed)
  obtain ⟨εV,hεV,heV⟩ := exists_deck_generator H V hVH hHV J le_sup_right φ hHgen
  have huV : Unramified G d hd (quotientProj V H hVH) (QuotientGroup.mk 1) :=
    projection_unramified d hd H V hVH (by rw [hJ]; exact le_sup_right)
  have hVgen : V.toSubgroup = (Subgroup.zpowers (φ ^ n) ⊔ J).topologicalClosure :=
    NT0317ActualCyclicSaturation.saturation_generated U I J hIJ (φ ^ n) hUgen
  obtain ⟨εWV,hεWV,heWV⟩ := exists_deck_generator V W hWV (hVH.trans hHW)
    J le_sup_right (φ ^ n) hVgen
  have huWV : Unramified G d hd (quotientProj W V hWV) (QuotientGroup.mk 1) :=
    projection_unramified d hd V W hWV (by
      intro g hg
      exact Subgroup.mem_sup_right (hJ ▸ ⟨hg.1,hVH hg.2⟩))
  have htrace (b : A.obj (quotObj G H.toSubgroup H.isOpen)) :
      A.push (quotientProj W V hWV) (A.pull (quotientProj W H hWH) b) =
        n • A.pull (quotientProj V H hVH) b := by
    have hc : quotientProj W V hWV ≫ quotientProj V H hVH = quotientProj W H hWH := by
      apply Subtype.ext
      funext q
      induction q using QuotientGroup.induction_on with
      | _ g => change (quotientProj V H hVH).1 ((quotientProj W V hWV).1 (QuotientGroup.mk g)) = _
               simp only [quotientProj_mk]
    have hp := DFunLike.congr_fun (A.pull_comp (quotientProj W V hWV) (quotientProj V H hVH)) b
    rw [hc] at hp
    rw [hp]
    simp only [AddMonoidHom.comp_apply]
    rw [NT0317CyclicPushPull.push_pull_unramified_cyclic d hd Zmod ιZ hZ A val hyp
      (quotientProj W V hWV) (projection_isGalois V W hWV (hVH.trans hHW))
      (QuotientGroup.mk 1) huWV εWV hεWV,
      deck_card_eq_relIndex V W hWV (hVH.trans hHW), hidx]
  let y := A.push (quotientProj T U hTU) yBar
  have hy0 : val.app _ y = 0 := by
    have h := DFunLike.congr_fun (val.natural_push (quotientProj T U hTU)) yBar
    change val.app _ y = _ at h
    rw [h]
    change Zmod.push _ (val.app _ yBar) = 0
    rw [hyBar0,map_zero]
  refine ⟨y,z,hy0,hz0,?_⟩
  apply NT0317FiniteUniversalDescentEquation.base_equation_of_corrected_inertia_norm
    A H U T hTU hUH J hJH φ (hHT hφH) (hHU hφH) n a.1 y aBar yBar aK z
    haBar rfl haK
  · rw [← hw]
    exact hz.symm
  · exact htrace
  · exact hpin y
  · exact NT0317UnramifiedPullInjective.pull_injective_of_unramified_cyclic
      d hd Zmod ιZ hZ A val hyp (ModulationReciprocity.quotient_connected G V)
      (ModulationReciprocity.quotient_connected G H) _ (QuotientGroup.mk 1) huV εV hεV

end NT0317FiniteDescentAssembly


end NT0317Module79

/- Inlined from Common/ClassField/OrbitDoubleFunctor.lean (Common.ClassField.OrbitDoubleFunctor). -/
section NT0317Module80
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! Concrete orbit-category data for Neukirch IV.6 Exercise 11, pp. 307–308.
Maps are the actual equivariant maps of finite coset spaces. Functoriality
and inverse compatibility are data; extension to arbitrary finite G-sets
is not part of this module. -/
namespace LeanNTBench.ClassField
namespace OrbitFunctor
open CategoryTheory
open Sec6B.IV_6_common
open scoped BigOperators
universe NT0317univ80_u
variable (G : Type NT0317univ80_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

abbrev orbit (U : OpenSubgroup G) : BSet G := quotObj G U.toSubgroup U.isOpen

/-- The literal projection of coset spaces. -/
def projection (U V : OpenSubgroup G) (h : U ≤ V) : orbit G U ⟶ orbit G V :=
  ⟨fun q => Quotient.liftOn' q (fun g => (QuotientGroup.mk g : G ⧸ V.toSubgroup))
    (fun _ _ hq => QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hq))),
    fun _ q => by induction q using QuotientGroup.induction_on; rfl⟩

/-- Conjugation preserves open subgroups. -/
def conjugate (s : G) (U : OpenSubgroup G) : OpenSubgroup G where
  carrier := {g | s⁻¹ * g * s ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change s⁻¹ * (a * b) * s ∈ U
    have he : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    rw [he]
    exact U.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change s⁻¹ * a⁻¹ * s ∈ U
    have he : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
    rw [he]
    exact U.inv_mem ha
  isOpen' := U.isOpen.preimage (by fun_prop)

/-- The canonical G-map gU ↦ g s⁻¹ (s U s⁻¹). -/
def conjugation (s : G) (U : OpenSubgroup G) : orbit G U ⟶ orbit G (conjugate G s U) :=
  ⟨fun q => Quotient.liftOn' q
    (fun g => (QuotientGroup.mk (g * s⁻¹) : G ⧸ (conjugate G s U).toSubgroup))
    (fun a b hq => by
      apply QuotientGroup.eq.mpr
      change s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s ∈ U
      have he : s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s = a⁻¹ * b := by group
      rw [he]
      exact QuotientGroup.leftRel_apply.mp hq),
    fun g q => by
      induction q using QuotientGroup.induction_on with | _ x =>
        change QuotientGroup.mk (g * x * s⁻¹) = QuotientGroup.mk (g * (x * s⁻¹))
        rw [mul_assoc]⟩

omit [CompactSpace G] in
theorem conjugate_inf_le (s : G) (U V : OpenSubgroup G) :
    conjugate G s (V ⊓ conjugate G s⁻¹ U) ≤ U := by
  intro x hx
  have h : s * (s⁻¹ * x * s) * s⁻¹ ∈ U := by
    simpa [conjugate] using hx.2
  simpa [mul_assoc] using h

/-- A pair of functors on the actual orbit category, with their common
objects and inverse compatibility on isomorphisms. The latter is the
c-star/c-Res inverse compatibility already required by the previous interface.
Functor laws apply to every equivariant coset map, so equal descriptions
of a projection/conjugation composite cannot receive unrelated operators. -/
structure DoubleFunctor where
  obj : OpenSubgroup G → AddCommGrpCat.{NT0317univ80_u}
  push : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj U →+ obj V)
  pull : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj V →+ obj U)
  push_id : ∀ U, push (𝟙 (orbit G U)) = AddMonoidHom.id _
  pull_id : ∀ U, pull (𝟙 (orbit G U)) = AddMonoidHom.id _
  push_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), push (f ≫ g) = (push g).comp (push f)
  pull_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), pull (f ≫ g) = (pull f).comp (pull g)
  inverse : ∀ {U V : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G U), f ≫ g = 𝟙 _ → g ≫ f = 𝟙 _ → pull f = push g

/-- A finite system of representatives for U\W/V. -/
def IsDoubleCosetRepresentatives (U W V : OpenSubgroup G) (R : Finset G) : Prop :=
  (∀ s ∈ R, s ∈ W) ∧
    ∀ w ∈ W, ∃! s : G, s ∈ R ∧ ∃ a ∈ U, ∃ b ∈ V, w = a * s * b

/-- The book's induction formula, using actual projection and conjugation
maps of coset spaces. This is a hypothesis of the extension exercise. -/
def HasInductionFormula (A : DoubleFunctor G) : Prop :=
  ∀ (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (R : Finset G),
    IsDoubleCosetRepresentatives G U W V R →
    (A.pull (projection G U W hUW)).comp (A.push (projection G V W hVW)) =
      ∑ s ∈ R,
        (A.push (projection G (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
          (conjugate_inf_le G s U V))).comp
          ((A.push (conjugation G s (V ⊓ conjugate G s⁻¹ U))).comp
            (A.pull (projection G (V ⊓ conjugate G s⁻¹ U) V inf_le_left)))

/-- Restriction of a modulation is identified with the supplied double
functor, on all orbit morphisms, not just selected presentations of maps. -/
def Extends (A : DoubleFunctor G) (B : GModulation G)
    (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U) : Prop :=
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G U)), e V (B.push f x) = A.push f (e U x)) ∧
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G V)), e U (B.pull f x) = A.pull f (e V x))

end OrbitFunctor
end LeanNTBench.ClassField


end NT0317Module80

/- Inlined from .workspace/tmp/NT0317ConjugatePrimeNorm.lean (NT0317ConjugatePrimeNorm). -/
section NT0317Module81
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317ConjugatePrimeNorm

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory

universe NT0317univ81_u

variable {G : Type NT0317univ81_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem conjugate_le_stabilizer
    {Y : BSet G} (y : Y.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G y)
    (s : G) (hs : s ∈ MulAction.stabilizer G y) :
    (OrbitFunctor.conjugate G s S).toSubgroup ≤ MulAction.stabilizer G y := by
  intro g hg
  have hgS : s⁻¹ * g * s ∈ S.toSubgroup := hg
  have hf := MulAction.mem_stabilizer_iff.mp (hS hgS)
  have hsfix := MulAction.mem_stabilizer_iff.mp hs
  have hsinv : s⁻¹ • y = y := by
    calc
      s⁻¹ • y = s⁻¹ • (s • y) := congrArg (s⁻¹ • ·) hsfix.symm
      _ = y := by simp [smul_smul]
  apply MulAction.mem_stabilizer_iff.mpr
  have he : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
  rw [he, mul_smul, mul_smul, hsinv, hf, hsfix]

theorem conjugate_pointed_triangle
    {Y : BSet G} (y : Y.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G y)
    (s : G) (hs : s ∈ MulAction.stabilizer G y) :
    OrbitFunctor.conjugation G s S ≫
      quotientPointMor G (OrbitFunctor.conjugate G s S).toSubgroup
        (OrbitFunctor.conjugate G s S).isOpen y
        (conjugate_le_stabilizer y S hS s hs) =
      quotientPointMor G S.toSubgroup S.isOpen y hS := by
  apply Subtype.ext
  funext z
  induction z using QuotientGroup.induction_on with
  | _ g =>
    change (g * s⁻¹) • y = g • y
    rw [mul_smul]
    have hsfix := MulAction.mem_stabilizer_iff.mp hs
    have hsinv : s⁻¹ • y = y := by
      calc
        s⁻¹ • y = s⁻¹ • (s • y) := congrArg (s⁻¹ • ·) hsfix.symm
        _ = y := by simp [smul_smul]
    rw [hsinv]

/-- Conjugate finite-orbit primes have exactly the same norm in the base
modulation object. -/
theorem conjugate_prime_push_eq
    (A : GModulation G)
    {Y : BSet G} (y : Y.carrier) (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G y)
    (s : G) (hs : s ∈ MulAction.stabilizer G y)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    A.push (quotientPointMor G S.toSubgroup S.isOpen y hS) π =
      A.push (quotientPointMor G (OrbitFunctor.conjugate G s S).toSubgroup
        (OrbitFunctor.conjugate G s S).isOpen y
        (conjugate_le_stabilizer y S hS s hs))
        (A.push (OrbitFunctor.conjugation G s S) π) := by
  calc
    A.push (quotientPointMor G S.toSubgroup S.isOpen y hS) π =
        A.push (OrbitFunctor.conjugation G s S ≫
          quotientPointMor G (OrbitFunctor.conjugate G s S).toSubgroup
            (OrbitFunctor.conjugate G s S).isOpen y
            (conjugate_le_stabilizer y S hS s hs)) π := by
          rw [conjugate_pointed_triangle y S hS s hs]
    _ = _ := by
      rw [A.push_comp]
      rfl

theorem conjugation_injective
    (S : OpenSubgroup G) (s : G) :
    Function.Injective (OrbitFunctor.conjugation G s S).1 := by
  intro a b hab
  induction a using QuotientGroup.induction_on with
  | _ g =>
    induction b using QuotientGroup.induction_on with
    | _ h =>
      change (QuotientGroup.mk (g * s⁻¹) :
        G ⧸ (OrbitFunctor.conjugate G s S).toSubgroup) =
          QuotientGroup.mk (h * s⁻¹) at hab
      have hh := QuotientGroup.eq.mp hab
      change s⁻¹ * ((g * s⁻¹)⁻¹ * (h * s⁻¹)) * s ∈ S.toSubgroup at hh
      have he : s⁻¹ * ((g * s⁻¹)⁻¹ * (h * s⁻¹)) * s = g⁻¹ * h := by group
      rw [he] at hh
      exact QuotientGroup.eq.mpr hh

theorem conjugation_surjective
    (S : OpenSubgroup G) (s : G) :
    Function.Surjective (OrbitFunctor.conjugation G s S).1 := by
  intro z
  induction z using QuotientGroup.induction_on with
  | _ g =>
    refine ⟨(QuotientGroup.mk (g * s) : G ⧸ S.toSubgroup), ?_⟩
    change (QuotientGroup.mk ((g * s) * s⁻¹) :
      G ⧸ (OrbitFunctor.conjugate G s S).toSubgroup) = QuotientGroup.mk g
    congr 1
    group

noncomputable def conjugationInverse
    (S : OpenSubgroup G) (s : G) :
    quotObj G (OrbitFunctor.conjugate G s S).toSubgroup
        (OrbitFunctor.conjugate G s S).isOpen ⟶
      quotObj G S.toSubgroup S.isOpen := by
  let c := OrbitFunctor.conjugation G s S
  let e := Equiv.ofBijective c.1
    ⟨conjugation_injective S s, conjugation_surjective S s⟩
  refine ⟨e.symm, ?_⟩
  intro g z
  apply conjugation_injective S s
  change e (e.symm (g • z)) = e (g • e.symm z)
  rw [e.apply_symm_apply]
  change g • z = c.1 (g • e.symm z)
  rw [c.2, show c.1 (e.symm z) = z from e.apply_symm_apply z]

theorem conjugation_inverse_left
    (S : OpenSubgroup G) (s : G) :
    OrbitFunctor.conjugation G s S ≫ conjugationInverse S s =
      𝟙 (quotObj G S.toSubgroup S.isOpen) := by
  apply Subtype.ext
  funext z
  let e := Equiv.ofBijective (OrbitFunctor.conjugation G s S).1
    ⟨conjugation_injective S s, conjugation_surjective S s⟩
  change e.symm (e z) = z
  exact e.left_inv z

theorem conjugation_inverse_right
    (S : OpenSubgroup G) (s : G) :
    conjugationInverse S s ≫ OrbitFunctor.conjugation G s S =
      𝟙 (quotObj G (OrbitFunctor.conjugate G s S).toSubgroup
        (OrbitFunctor.conjugate G s S).isOpen) := by
  apply Subtype.ext
  funext z
  let e := Equiv.ofBijective (OrbitFunctor.conjugation G s S).1
    ⟨conjugation_injective S s, conjugation_surjective S s⟩
  change e (e.symm z) = z
  exact e.right_inv z

theorem pull_conjugation_eq_push_inverse
    (A : GModulation G) (S : OpenSubgroup G) (s : G) :
    A.pull (OrbitFunctor.conjugation G s S) =
      A.push (conjugationInverse S s) := by
  let X := quotObj G S.toSubgroup S.isOpen
  let Y := quotObj G (OrbitFunctor.conjugate G s S).toSubgroup
    (OrbitFunctor.conjugate G s S).isOpen
  let c : X ⟶ Y := OrbitFunctor.conjugation G s S
  let cInv : Y ⟶ X := conjugationInverse S s
  have hcart : IsCartesianSq G X Y X X (𝟙 X) (𝟙 X) c c := by
    constructor
    · intro w
      rfl
    · intro a b hab
      have heq : a = b := conjugation_injective S s hab
      refine ⟨a, ⟨rfl, heq⟩, ?_⟩
      intro w hw
      exact hw.1
  have hleft : (A.pull c).comp (A.push c) = AddMonoidHom.id _ := by
    have hm := A.mackey (𝟙 X) (𝟙 X) c c hcart
    simpa only [A.pull_id, A.push_id, AddMonoidHom.id_comp,
      AddMonoidHom.comp_id] using hm.symm
  ext b
  have hright : A.push c (A.push cInv b) = b := by
    have hc := DFunLike.congr_fun (A.push_comp cInv c) b
    simp only [AddMonoidHom.comp_apply] at hc
    rw [conjugation_inverse_right S s, A.push_id] at hc
    exact hc.symm
  calc
    A.pull c b = A.pull c (A.push c (A.push cInv b)) := by rw [hright]
    _ = A.push cInv b := by
      have hh := DFunLike.congr_fun hleft (A.push cInv b)
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using hh

theorem conjugation_stabilizer_eq
    (S : OpenSubgroup G) (s : G)
    (a : (quotObj G S.toSubgroup S.isOpen).carrier) :
    MulAction.stabilizer G ((OrbitFunctor.conjugation G s S).1 a) =
      MulAction.stabilizer G a := by
  ext g
  constructor
  · intro hg
    apply MulAction.mem_stabilizer_iff.mpr
    apply conjugation_injective S s
    rw [(OrbitFunctor.conjugation G s S).2 g a]
    exact MulAction.mem_stabilizer_iff.mp hg
  · intro hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← (OrbitFunctor.conjugation G s S).2 g a]
    rw [MulAction.mem_stabilizer_iff.mp hg]

theorem conjugation_inertiaDeg_one
    (d : G → ZHatModel) (S : OpenSubgroup G) (s : G)
    (a : (quotObj G S.toSubgroup S.isOpen).carrier) :
    inertiaDeg G d (OrbitFunctor.conjugation G s S) a = 1 := by
  unfold inertiaDeg dImg
  rw [conjugation_stabilizer_eq S s a]
  exact AddSubgroup.relIndex_self _

theorem conjugate_prime_val_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (S : OpenSubgroup G) (s : G)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen))
    (hπ : ιZ _ (quotient_connected G S) (v.app _ π) = 1) :
    ιZ _ (quotient_connected G (OrbitFunctor.conjugate G s S))
      (v.app _ (A.push (OrbitFunctor.conjugation G s S) π)) = 1 := by
  let c := OrbitFunctor.conjugation G s S
  have hnat := DFunLike.congr_fun (v.natural_push c) π
  simp only [AddMonoidHom.comp_apply] at hnat
  rw [hnat, (hZ _ _ (quotient_connected G S)
    (quotient_connected G (OrbitFunctor.conjugate G s S)) c
    (QuotientGroup.mk 1)).2]
  rw [conjugation_inertiaDeg_one]
  simpa using hπ

end NT0317ConjugatePrimeNorm


end NT0317Module81

/- Inlined from .workspace/tmp/NT0317FiniteCorrectionIdentity.lean (NT0317FiniteCorrectionIdentity). -/
section NT0317Module82
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

/-! Finite-object version of the three-term Frobenius correction identity.
The group-ring calculation itself only uses additive endomorphisms. -/

namespace NT0317FiniteCorrectionIdentity

universe NT0317univ82_u

theorem correction_sum
    {M : Type NT0317univ82_u} [AddCommGroup M]
    (T₁ T₄ : M →+ M) (p₁ p₃ p₄ : M) :
    (T₄ p₄ - p₄) + (T₁ p₁ - p₁) +
        (p₃ - T₄ (T₁ p₃)) =
      (T₄ (p₄ - p₃) - (p₄ - p₃)) +
      (T₁ (p₁ - p₃) - (p₁ - p₃)) +
      (T₄ (p₃ - T₁ p₃) - (p₃ - T₁ p₃)) := by
  simp only [map_sub]
  abel

theorem correction_sum_in_unit_kernel
    {M N : Type NT0317univ82_u} [AddCommGroup M] [AddCommGroup N]
    (T₁ T₄ : M →+ M) (v : M →+ N)
    (p₁ p₃ p₄ : M)
    (h₄₃ : v (p₄ - p₃) = 0)
    (h₁₃ : v (p₁ - p₃) = 0)
    (h₃ : v (p₃ - T₁ p₃) = 0) :
    (p₄ - p₃ : M) ∈ v.ker ∧
      (p₁ - p₃ : M) ∈ v.ker ∧
      (p₃ - T₁ p₃ : M) ∈ v.ker := by
  exact ⟨h₄₃, h₁₃, h₃⟩

end NT0317FiniteCorrectionIdentity


end NT0317Module82

/- Inlined from .workspace/tmp/NT0317FinitePowerSumUnit.lean (NT0317FinitePowerSumUnit). -/
section NT0317Module83
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317FinitePowerSumUnit

open NT0317ModulationPowerSum

universe NT0317univ83_u NT0317univ83_v

theorem powerSum_add
    {M : Type NT0317univ83_u} [AddCommGroup M] (F : M →+ M)
    (m n : ℕ) (x : M) :
    powerSum F (m + n) x =
      powerSum F m x + powerSum F n ((F : M → M)^[m] x) := by
  induction n with
  | zero => simp [powerSum_zero]
  | succ n ih =>
      rw [Nat.add_succ, powerSum_succ, ih, powerSum_succ]
      have hiter : ((F : M → M)^[n]) (((F : M → M)^[m]) x) =
          ((F : M → M)^[m + n]) x := by
        rw [← Function.iterate_add_apply]
        rw [Nat.add_comm]
      rw [hiter]
      abel

theorem powerSum_add_input
    {M : Type NT0317univ83_u} [AddCommGroup M] (F : M →+ M)
    (n : ℕ) (x y : M) :
    powerSum F n (x + y) = powerSum F n x + powerSum F n y := by
  induction n with
  | zero => simp [powerSum_zero]
  | succ n ih =>
      rw [powerSum_succ, powerSum_succ, powerSum_succ, ih]
      have hiteradd (k : ℕ) (a b : M) :
          ((F : M → M)^[k]) (a + b) =
            ((F : M → M)^[k]) a + ((F : M → M)^[k]) b := by
        induction k with
        | zero => rfl
        | succ k hk =>
            rw [Function.iterate_succ_apply', hk, map_add]
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hiteradd]
      abel

theorem powerSum_sub_input
    {M : Type NT0317univ83_u} [AddCommGroup M] (F : M →+ M)
    (n : ℕ) (x y : M) :
    powerSum F n (x - y) = powerSum F n x - powerSum F n y := by
  have hneg : powerSum F n (-y) = -powerSum F n y := by
    induction n with
    | zero => simp [powerSum_zero]
    | succ n ih =>
        rw [powerSum_succ, powerSum_succ, ih]
        have hiterneg (k : ℕ) (a : M) :
            ((F : M → M)^[k]) (-a) =
              -((F : M → M)^[k]) a := by
          induction k with
          | zero => rfl
          | succ k hk =>
              rw [Function.iterate_succ_apply', hk, map_neg]
              rw [Function.iterate_succ_apply']
        rw [hiterneg]
        abel
  simpa only [sub_eq_add_neg, hneg] using
    powerSum_add_input F n x (-y)

theorem alternating_powerSum_eq_unit_sums
    {M : Type NT0317univ83_u} [AddCommGroup M] (F : M →+ M)
    (n₄ n₁ n₃ : ℕ) (hn : n₃ = n₄ + n₁)
    (p₄ p₁ p₃ : M) :
    powerSum F n₄ p₄ + powerSum F n₁ p₁ - powerSum F n₃ p₃ =
      powerSum F n₄ (p₄ - p₃) +
        powerSum F n₁ (p₁ - ((F : M → M)^[n₄] p₃)) := by
  rw [hn, powerSum_add F n₄ n₁ p₃]
  rw [powerSum_sub_input, powerSum_sub_input]
  abel

theorem powerSum_mem_kernel
    {M : Type NT0317univ83_u} {N : Type NT0317univ83_v} [AddCommGroup M] [AddCommGroup N]
    (F : M →+ M) (val : M →+ N)
    (hval : ∀ a : M, val (F a) = val a)
    (n : ℕ) (x : M) (hx : val x = 0) :
    val (powerSum F n x) = 0 := by
  induction n with
  | zero => simp [powerSum_zero]
  | succ n ih =>
      rw [powerSum_succ, map_add, ih]
      have hiter (k : ℕ) : val ((F : M → M)^[k] x) = 0 := by
        induction k with
        | zero => exact hx
        | succ k hk =>
            rw [Function.iterate_succ_apply', hval, hk]
      rw [hiter]
      simp

theorem alternating_powerSum_is_unit
    {M : Type NT0317univ83_u} {N : Type NT0317univ83_v} [AddCommGroup M] [AddCommGroup N]
    (F : M →+ M) (val : M →+ N)
    (hval : ∀ a : M, val (F a) = val a)
    (n₄ n₁ n₃ : ℕ) (hn : n₃ = n₄ + n₁)
    (p₄ p₁ p₃ : M)
    (hp₄ : val p₄ = val p₃)
    (hp₁ : val p₁ = val p₃) :
    val (powerSum F n₄ p₄ + powerSum F n₁ p₁ -
      powerSum F n₃ p₃) = 0 := by
  rw [alternating_powerSum_eq_unit_sums F n₄ n₁ n₃ hn p₄ p₁ p₃]
  rw [map_add]
  have h₄₃ : val (p₄ - p₃) = 0 := by rw [map_sub, hp₄, sub_self]
  have hshift : val ((F : M → M)^[n₄] p₃) = val p₃ := by
    have hshift_all (k : ℕ) : val ((F : M → M)^[k] p₃) = val p₃ := by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', hval, ih]
    exact hshift_all n₄
  have h₁₃ : val (p₁ - ((F : M → M)^[n₄] p₃)) = 0 := by
    rw [map_sub, hp₁, hshift, sub_self]
  rw [powerSum_mem_kernel F val hval n₄ _ h₄₃,
    powerSum_mem_kernel F val hval n₁ _ h₁₃]
  simp

end NT0317FinitePowerSumUnit


end NT0317Module83

/- Inlined from .workspace/tmp/NT0317PinnedCyclicFromAmbient.lean (NT0317PinnedCyclicFromAmbient). -/
section NT0317Module84
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317PinnedCyclicFromAmbient

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ84_u

variable {G : Type NT0317univ84_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Any ambient H-normal refinement below a pinned subgroup is a stage in
the pinned subgroup's own cyclic tower. -/
def asPinnedStage
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup) :
    Stage G I S hIS where
  subgroup := W.subgroup
  inertia_le := W.inertia_le
  subgroup_le := hWS
  normalized g hg t := W.normalized g (hSH hg) t

theorem asPinnedStage_cyclic
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (σ : G)
    (hgen : S.toSubgroup = (Subgroup.zpowers σ ⊔ I).topologicalClosure) :
    StageCyclic (G := G) I S hIS
      (show NT0317RelativeStagesOverSourceInertiaConstruct.pinnedStage I S hIS ≤
        asPinnedStage I H S hIH hIS hSH W hWS from hWS)
      σ (by
        change σ ∈ S.toSubgroup
        rw [hgen]
        exact Subgroup.le_topologicalClosure _
          (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))) := by
  exact NT0317GlobalPowerStageAssembly.stageCyclic_of_generated I S hIS
    hWS σ hgen

theorem asPinnedStage_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (W : Stage G I H hIH)
    (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup) :
    Unramified G d hd
      (stageMor (G := G) I S hIS
        (show NT0317RelativeStagesOverSourceInertiaConstruct.pinnedStage I S hIS ≤
          asPinnedStage I H S hIH hIS hSH W hWS from hWS))
      (QuotientGroup.mk 1) := by
  exact NT0317ActualRamificationPrimeNormalization.stageMor_unramified_of_pinned_inertia
    d hd I S hIS hSI (asPinnedStage I H S hIH hIS hSH W hWS) hWS

theorem pinned_unit_norm_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hIS : I ≤ S.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (hSI : dKernel G d hd ⊓ S.toSubgroup = I)
    (W : Stage G I H hIH)
    (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (σ : G)
    (hgen : S.toSubgroup = (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    (b : A.obj (quotObj G S.toSubgroup S.isOpen))
    (hb : v.app _ b = 0) :
    ∃ a : A.obj (quotObj G W.subgroup.toSubgroup W.subgroup.isOpen),
      v.app _ a = 0 ∧
      A.push (stageMor (G := G) I S hIS
        (show NT0317RelativeStagesOverSourceInertiaConstruct.pinnedStage I S hIS ≤
          asPinnedStage I H S hIH hIS hSH W hWS from hWS)) a = b := by
  let V := asPinnedStage I H S hIH hIS hSH W hWS
  let hPV : NT0317RelativeStagesOverSourceInertiaConstruct.pinnedStage I S hIS ≤ V := hWS
  let t := stageMor (G := G) I S hIS hPV
  have hσS : σ ∈ S.toSubgroup := by
    rw [hgen]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
  let φ := stageDeckGenerator
    I S hIS hPV σ hσS
  have hφ : ∀ ε : ↥(deck G t), ∃ k : ℕ, ε = φ ^ k :=
    stageDeckGenerator_generates
      I S hIS hPV σ hσS
      (asPinnedStage_cyclic I H S hIH hIS hSH W hWS σ hgen)
  have hu : Unramified G d hd t (QuotientGroup.mk 1) :=
    asPinnedStage_unramified d hd I H S hIH hIS hSH hSI W hWS
  obtain ⟨a, ha, hpush⟩ :=
    (hyp.1 _ _ (quotient_connected G W.subgroup)
      (quotient_connected G S) t (QuotientGroup.mk 1) hu φ hφ).2.2.2 b hb
  exact ⟨a, ha, hpush⟩

end NT0317PinnedCyclicFromAmbient


end NT0317Module84

/- Inlined from .workspace/tmp/NT0314DegreeKernelAdditive.lean (NT0314DegreeKernelAdditive). -/
section NT0317Module85
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0314DegreeKernelAdditive
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe NT0317univ85_u
variable (G : Type NT0317univ85_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem ramIdx_of_injective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    ramIdx G d hd f x = 1 := by
  have hs : MulAction.stabilizer G x = MulAction.stabilizer G (f.1 x) := by
    apply le_antisymm (stabilizer_le_map G f x)
    intro σ hσ
    apply hf
    rw [f.2 σ x]
    exact hσ
  unfold ramIdx inertiaSub
  rw [← hs]
  exact Subgroup.relIndex_self _


end NT0314DegreeKernelAdditive


end NT0317Module85

/- Inlined from .workspace/tmp/NT0317FrobeniusValuationAndCorrection.lean (NT0317FrobeniusValuationAndCorrection). -/
section NT0317Module86
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317FrobeniusValuationAndCorrection

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ86_u

variable {G : Type NT0317univ86_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem frobeniusMor_injective
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (W : Stage G I H hIH) :
    Function.Injective (frobeniusMor (G := G) I H hIH σ hσH W).1 := by
  let e := frobeniusMor (G := G) I H hIH σ hσH W
  let eInv := frobeniusMor (G := G) I H hIH σ⁻¹
    (H.toSubgroup.inv_mem hσH) W
  have hleft (q : (stageObj (G := G) I H hIH W).carrier) :
      eInv.1 (e.1 q) = q := by
    induction q using QuotientGroup.induction_on with
    | _ g =>
        change QuotientGroup.mk ((g * σ⁻¹) * (σ⁻¹)⁻¹) = QuotientGroup.mk g
        congr 1
        group
  intro a b hab
  rw [← hleft a, ← hleft b, hab]

theorem frobenius_pull_val_preserving
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (W : Stage G I H hIH)
    (a : A.obj (stageObj (G := G) I H hIH W)) :
    ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (frobeniusMor (G := G) I H hIH σ hσH W) a)) =
    ιZ _ (quotient_connected G W.subgroup) (v.app _ a) := by
  let e := frobeniusMor (G := G) I H hIH σ hσH W
  have hnat := DFunLike.congr_fun (v.natural_pull e) a
  simp only [AddMonoidHom.comp_apply] at hnat
  rw [hnat, (hZ _ _ (quotient_connected G W.subgroup)
    (quotient_connected G W.subgroup) e (QuotientGroup.mk 1)).1]
  rw [NT0314DegreeKernelAdditive.ramIdx_of_injective G d hd e
    (frobeniusMor_injective I H hIH σ hσH W)]
  simp

theorem common_stage_alternating_powerSum_is_unit
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (W : Stage G I H hIH)
    (n₄ n₁ n₃ : ℕ) (hn : n₃ = n₄ + n₁)
    (p₄ p₁ p₃ : A.obj (stageObj (G := G) I H hIH W))
    (hp₄ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₄) = 1)
    (hp₁ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₁) = 1)
    (hp₃ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₃) = 1) :
    v.app _
      (NT0317ModulationPowerSum.Modulation.powerSum A
          (frobeniusMor (G := G) I H hIH σ hσH W) n₄ p₄ +
        NT0317ModulationPowerSum.Modulation.powerSum A
          (frobeniusMor (G := G) I H hIH σ hσH W) n₁ p₁ -
        NT0317ModulationPowerSum.Modulation.powerSum A
          (frobeniusMor (G := G) I H hIH σ hσH W) n₃ p₃) = 0 := by
  apply (ιZ _ (quotient_connected G W.subgroup)).injective
  simp only [map_zero]
  change
    ((ιZ _ (quotient_connected G W.subgroup)).toAddMonoidHom.comp
      (v.app _))
      (NT0317ModulationPowerSum.powerSum
          (A.pull (frobeniusMor (G := G) I H hIH σ hσH W)) n₄ p₄ +
        NT0317ModulationPowerSum.powerSum
          (A.pull (frobeniusMor (G := G) I H hIH σ hσH W)) n₁ p₁ -
        NT0317ModulationPowerSum.powerSum
          (A.pull (frobeniusMor (G := G) I H hIH σ hσH W)) n₃ p₃) = 0
  exact NT0317FinitePowerSumUnit.alternating_powerSum_is_unit
    (A.pull (frobeniusMor (G := G) I H hIH σ hσH W))
    ((ιZ _ (quotient_connected G W.subgroup)).toAddMonoidHom.comp (v.app _))
    (frobenius_pull_val_preserving d hd Zmod ιZ hZ A v I H hIH σ hσH W)
    n₄ n₁ n₃ hn p₄ p₁ p₃ (hp₄.trans hp₃.symm) (hp₁.trans hp₃.symm)

theorem common_stage_correction_terms_are_units
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (τ₁ : G) (hτ₁H : τ₁ ∈ H.toSubgroup) (W : Stage G I H hIH)
    (p₄ p₁ p₃ : A.obj (stageObj (G := G) I H hIH W))
    (hp₄ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₄) = 1)
    (hp₁ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₁) = 1)
    (hp₃ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₃) = 1) :
    v.app _ (p₄ - p₃) = 0 ∧
      v.app _ (p₁ - p₃) = 0 ∧
      v.app _ (p₃ - A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W) p₃) = 0 := by
  have hval₃ := frobenius_pull_val_preserving
    d hd Zmod ιZ hZ A v I H hIH τ₁ hτ₁H W p₃
  constructor
  · apply (ιZ _ (quotient_connected G W.subgroup)).injective
    simp only [map_sub, map_zero]
    rw [hp₄, hp₃, sub_self]
  constructor
  · apply (ιZ _ (quotient_connected G W.subgroup)).injective
    simp only [map_sub, map_zero]
    rw [hp₁, hp₃, sub_self]
  · apply (ιZ _ (quotient_connected G W.subgroup)).injective
    simp only [map_sub, map_zero]
    rw [hval₃, sub_self]

end NT0317FrobeniusValuationAndCorrection


end NT0317Module86

/- Inlined from .workspace/tmp/NT0317ConjugatePinnedMackey.lean (NT0317ConjugatePinnedMackey). -/
section NT0317Module87
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317ConjugatePinnedMackey

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ87_u

variable {G : Type NT0317univ87_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem common_stage_le_conjugate_pinned
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup) :
    W.subgroup.toSubgroup ≤ (OrbitFunctor.conjugate G τ S).toSubgroup := by
  intro g hg
  change τ⁻¹ * g * τ ∈ S.toSubgroup
  simpa only [inv_inv] using
    hWS ((W.normalized τ⁻¹ (H.toSubgroup.inv_mem hτH) g).mp hg)

theorem conjugate_pinned_square
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup) :
    frobeniusMor (G := G) I H hIH τ hτH W ≫
      NT0317DeckGen.cosetProj G (OrbitFunctor.conjugate G τ S) W.subgroup
        (common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH) =
    NT0317DeckGen.cosetProj G S W.subgroup hWS ≫
      OrbitFunctor.conjugation G τ S := by
  apply Subtype.ext
  funext z
  induction z using QuotientGroup.induction_on with
  | _ g => rfl

theorem conjugate_pinned_square_cartesian
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup) :
    IsCartesianSq G
      (stageObj (G := G) I H hIH W)
      (quotObj G (OrbitFunctor.conjugate G τ S).toSubgroup
        (OrbitFunctor.conjugate G τ S).isOpen)
      (stageObj (G := G) I H hIH W)
      (quotObj G S.toSubgroup S.isOpen)
      (frobeniusMor (G := G) I H hIH τ hτH W)
      (NT0317DeckGen.cosetProj G S W.subgroup hWS)
      (NT0317DeckGen.cosetProj G (OrbitFunctor.conjugate G τ S) W.subgroup
        (common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH))
      (OrbitFunctor.conjugation G τ S) := by
  let F := frobeniusMor (G := G) I H hIH τ hτH W
  let Finv := frobeniusMor (G := G) I H hIH τ⁻¹
    (H.toSubgroup.inv_mem hτH) W
  let q := NT0317DeckGen.cosetProj G S W.subgroup hWS
  let q' := NT0317DeckGen.cosetProj G (OrbitFunctor.conjugate G τ S) W.subgroup
    (common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH)
  let c := OrbitFunctor.conjugation G τ S
  have hright (a : (stageObj (G := G) I H hIH W).carrier) :
      F.1 (Finv.1 a) = a := by
    induction a using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk ((g * (τ⁻¹)⁻¹) * τ⁻¹) = QuotientGroup.mk g
      congr 1
      group
  constructor
  · intro w
    exact congrArg (fun h => h.1 w)
      (conjugate_pinned_square I H S hIH W hWS τ hτH)
  · intro a b hab
    refine ⟨Finv.1 a, ?_, ?_⟩
    · constructor
      · exact hright a
      · apply NT0317ConjugatePrimeNorm.conjugation_injective S τ
        have hsquare := congrArg (fun h => h.1 (Finv.1 a))
          (conjugate_pinned_square I H S hIH W hWS τ hτH)
        change q'.1 (F.1 (Finv.1 a)) = c.1 (q.1 (Finv.1 a)) at hsquare
        rw [hright] at hsquare
        exact hsquare.symm.trans hab
    · intro w hw
      apply NT0317FrobeniusValuationAndCorrection.frobeniusMor_injective
        I H hIH τ hτH W
      rw [hw.1, hright]

theorem conjugate_pinned_mackey
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup) :
    (A.push (NT0317DeckGen.cosetProj G S W.subgroup hWS)).comp
      (A.pull (frobeniusMor (G := G) I H hIH τ hτH W)) =
    (A.pull (OrbitFunctor.conjugation G τ S)).comp
      (A.push (NT0317DeckGen.cosetProj G
        (OrbitFunctor.conjugate G τ S) W.subgroup
        (common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH))) := by
  exact A.mackey _ _ _ _
    (conjugate_pinned_square_cartesian I H S hIH W hWS τ hτH)

theorem conjugate_pinned_norm_transport
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup)
    (a : A.obj (stageObj (G := G) I H hIH W)) :
    A.push (NT0317DeckGen.cosetProj G S W.subgroup hWS)
      (A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a) =
    A.push (NT0317ConjugatePrimeNorm.conjugationInverse S τ)
      (A.push (NT0317DeckGen.cosetProj G
        (OrbitFunctor.conjugate G τ S) W.subgroup
        (common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH)) a) := by
  have hm := DFunLike.congr_fun
    (conjugate_pinned_mackey A I H S hIH W hWS τ hτH) a
  simp only [AddMonoidHom.comp_apply] at hm
  rw [NT0317ConjugatePrimeNorm.pull_conjugation_eq_push_inverse] at hm
  exact hm

theorem conjugate_coboundary_push_to_base_zero
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (τ : G) (hτH : τ ∈ H.toSubgroup)
    {Y : BSet G} (y : Y.carrier)
    (hH : H.toSubgroup ≤ MulAction.stabilizer G y)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (a : A.obj (stageObj (G := G) I H hIH W)) :
    let q := NT0317DeckGen.cosetProj G S W.subgroup hWS
    let r := quotientPointMor G S.toSubgroup S.isOpen y
      (hSH.trans hH)
    A.push (q ≫ r)
      (A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a - a) = 0 := by
  dsimp only
  let S' := OrbitFunctor.conjugate G τ S
  let hWS' := common_stage_le_conjugate_pinned I H S hIH W hWS τ hτH
  let q := NT0317DeckGen.cosetProj G S W.subgroup hWS
  let q' := NT0317DeckGen.cosetProj G S' W.subgroup hWS'
  let hyτ : τ ∈ MulAction.stabilizer G y := hH hτH
  let hS'Y := NT0317ConjugatePrimeNorm.conjugate_le_stabilizer y S
    (hSH.trans hH) τ hyτ
  let r := quotientPointMor G S.toSubgroup S.isOpen y
    (hSH.trans hH)
  let r' := quotientPointMor G S'.toSubgroup S'.isOpen y hS'Y
  let c := OrbitFunctor.conjugation G τ S
  let cInv := NT0317ConjugatePrimeNorm.conjugationInverse S τ
  have hInv : cInv ≫ r = r' := by
    have hc := NT0317ConjugatePrimeNorm.conjugate_pointed_triangle
      y S (hSH.trans hH) τ hyτ
    calc
      cInv ≫ r = cInv ≫ (c ≫ r') := by rw [hc]
      _ = (cInv ≫ c) ≫ r' := by rw [Category.assoc]
      _ = r' := by
        rw [NT0317ConjugatePrimeNorm.conjugation_inverse_right]
        simp
  have hBase : q ≫ r = q' ≫ r' := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change g • y = g • y
      rfl
  have htrans := conjugate_pinned_norm_transport
    A I H S hIH W hWS τ hτH a
  have heq : A.push (q ≫ r)
      (A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a) =
      A.push (q ≫ r) a := by
    calc
      A.push (q ≫ r)
          (A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a) =
          A.push r (A.push q
            (A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a)) := by
              rw [A.push_comp]
              rfl
      _ = A.push r (A.push cInv (A.push q' a)) := by rw [htrans]
      _ = A.push (cInv ≫ r) (A.push q' a) := by rw [A.push_comp]; rfl
      _ = A.push r' (A.push q' a) := by rw [hInv]
      _ = A.push (q' ≫ r') a := by rw [A.push_comp]; rfl
      _ = A.push (q ≫ r) a := by rw [hBase]
  rw [map_sub, heq, sub_self]

end NT0317ConjugatePinnedMackey


end NT0317Module87

/- Inlined from .workspace/tmp/NT0317ActualThreeCorrectionTerms.lean (NT0317ActualThreeCorrectionTerms). -/
section NT0317Module88
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317ActualThreeCorrectionTerms

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ88_u

variable {G : Type NT0317univ88_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The three correction terms in the finite common-stage identity are
actual units and each Frobenius coboundary has zero push to the base. -/
theorem actual_three_correction_terms
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H S : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup) (hSH : S.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    {Y : BSet G} (y : Y.carrier)
    (hH : H.toSubgroup ≤ MulAction.stabilizer G y)
    (τ₁ τ₄ : G) (hτ₁H : τ₁ ∈ H.toSubgroup)
    (hτ₄H : τ₄ ∈ H.toSubgroup)
    (p₁ p₃ p₄ : A.obj (stageObj (G := G) I H hIH W))
    (hp₁ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₁) = 1)
    (hp₃ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₃) = 1)
    (hp₄ : ιZ _ (quotient_connected G W.subgroup) (v.app _ p₄) = 1) :
    let F₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let F₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let c₄ := p₄ - p₃
    let c₁ := p₁ - p₃
    let c₃ := p₃ - F₁ p₃
    (F₄ p₄ - p₄) + (F₁ p₁ - p₁) +
        (p₃ - F₄ (F₁ p₃)) =
      (F₄ c₄ - c₄) + (F₁ c₁ - c₁) + (F₄ c₃ - c₃) ∧
    v.app _ c₄ = 0 ∧ v.app _ c₁ = 0 ∧ v.app _ c₃ = 0 ∧
    A.push (NT0317DeckGen.cosetProj G S W.subgroup hWS ≫
      quotientPointMor G S.toSubgroup S.isOpen y (hSH.trans hH))
      ((F₄ c₄ - c₄) + (F₁ c₁ - c₁) + (F₄ c₃ - c₃)) = 0 := by
  dsimp only
  let F₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
  let F₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
  let c₄ := p₄ - p₃
  let c₁ := p₁ - p₃
  let c₃ := p₃ - F₁ p₃
  have hc := NT0317FrobeniusValuationAndCorrection.common_stage_correction_terms_are_units
    d hd Zmod ιZ hZ A v I H hIH τ₁ hτ₁H W p₄ p₁ p₃ hp₄ hp₁ hp₃
  change v.app _ c₄ = 0 ∧ v.app _ c₁ = 0 ∧ v.app _ c₃ = 0 at hc
  have hz₄ := NT0317ConjugatePinnedMackey.conjugate_coboundary_push_to_base_zero
    A I H S hIH W hWS τ₄ hτ₄H y hH hSH c₄
  have hz₁ := NT0317ConjugatePinnedMackey.conjugate_coboundary_push_to_base_zero
    A I H S hIH W hWS τ₁ hτ₁H y hH hSH c₁
  have hz₃ := NT0317ConjugatePinnedMackey.conjugate_coboundary_push_to_base_zero
    A I H S hIH W hWS τ₄ hτ₄H y hH hSH c₃
  change A.push _ (F₄ c₄ - c₄) = 0 at hz₄
  change A.push _ (F₁ c₁ - c₁) = 0 at hz₁
  change A.push _ (F₄ c₃ - c₃) = 0 at hz₃
  refine ⟨NT0317FiniteCorrectionIdentity.correction_sum F₁ F₄ p₁ p₃ p₄,
    hc.1, hc.2.1, hc.2.2, ?_⟩
  rw [map_add, map_add, hz₄, hz₁, hz₃]
  simp

/-- The actual finite-stage equation used by the cyclic unit descent. The
three power congruences are the remaining group arithmetic inputs. -/
theorem actual_power_sum_correction_equation
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (W : Stage G I H hIH)
    (n₄ n₁ n₃ : ℕ)
    (p₄ p₁ p₃ : A.obj (stageObj (G := G) I H hIH W))
    (h₄ : A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W) p₄ =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n₄] p₄)
    (h₁ : A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W) p₁ =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n₁] p₁)
    (h₃ : A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
        (A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W) p₃) =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n₃] p₃) :
    let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
    let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let w := NT0317ModulationPowerSum.powerSum F n₄ p₄ +
      NT0317ModulationPowerSum.powerSum F n₁ p₁ -
      NT0317ModulationPowerSum.powerSum F n₃ p₃
    F w - w =
      (T₄ (p₄ - p₃) - (p₄ - p₃)) +
      (T₁ (p₁ - p₃) - (p₁ - p₃)) +
      (T₄ (p₃ - T₁ p₃) - (p₃ - T₁ p₃)) := by
  dsimp only
  let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
  let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
  let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
  have hsum := NT0317ModulationPowerSum.three_powerSums_action_sub
    F T₄ T₁ (T₄.comp T₁) n₄ n₁ n₃ p₄ p₁ p₃ h₄ h₁ h₃
  dsimp only at hsum
  rw [hsum]
  exact NT0317FiniteCorrectionIdentity.correction_sum T₁ T₄ p₁ p₃ p₄

end NT0317ActualThreeCorrectionTerms


end NT0317Module88

/- Inlined from .workspace/tmp/NT0317FiniteFrobeniusCongruence.lean (NT0317FiniteFrobeniusCongruence). -/
section NT0317Module89
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317FiniteFrobeniusCongruence

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ89_u

variable {G : Type NT0317univ89_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Lifts congruent modulo the finite source-inertia stage act by the same
right translation on its coset object. -/
theorem frobeniusMor_eq_of_difference_mem
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (σ τ : G) (hσH : σ ∈ H.toSubgroup) (hτH : τ ∈ H.toSubgroup)
    (hστ : σ * τ⁻¹ ∈ W.subgroup.toSubgroup) :
    frobeniusMor (G := G) I H hIH σ hσH W =
      frobeniusMor (G := G) I H hIH τ hτH W := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [frobeniusMor_mk, frobeniusMor_mk]
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      using hστ

/-- Right translation by a power is the corresponding iterate of pullback. -/
theorem frobenius_pull_pow_apply
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (σ : G) (hσH : σ ∈ H.toSubgroup)
    (n : ℕ) (a : A.obj (stageObj (G := G) I H hIH W)) :
    A.pull (frobeniusMor (G := G) I H hIH (σ ^ n)
      (H.toSubgroup.pow_mem hσH n) W) a =
      (A.pull (frobeniusMor (G := G) I H hIH σ hσH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n] a := by
  induction n with
  | zero =>
      have hid : frobeniusMor (G := G) I H hIH (σ ^ 0)
          (H.toSubgroup.pow_mem hσH 0) W = 𝟙 _ := by
        apply Subtype.ext
        funext q
        induction q using QuotientGroup.induction_on with
        | _ g =>
          change QuotientGroup.mk (g * (σ ^ 0)⁻¹) = QuotientGroup.mk g
          simp
      rw [hid, A.pull_id]
      rfl
  | succ n ih =>
      let e := frobeniusMor (G := G) I H hIH σ hσH W
      let en := frobeniusMor (G := G) I H hIH (σ ^ n)
        (H.toSubgroup.pow_mem hσH n) W
      let en1 := frobeniusMor (G := G) I H hIH (σ ^ (n + 1))
        (H.toSubgroup.pow_mem hσH (n + 1)) W
      have hcomp : e ≫ en = en1 := by
        apply Subtype.ext
        funext q
        induction q using QuotientGroup.induction_on with
        | _ g =>
          change QuotientGroup.mk ((g * σ⁻¹) * (σ ^ n)⁻¹) =
            QuotientGroup.mk (g * (σ ^ (n + 1))⁻¹)
          congr 1
          group
      change (A.pull en1) a = _
      rw [← hcomp, A.pull_comp]
      change (A.pull e) ((A.pull en) a) = _
      rw [ih]
      rw [Function.iterate_succ_apply']

/-- A lift congruent to a Frobenius power acts by the power iterate on the
finite common-stage modulation object. -/
theorem frobenius_pull_eq_iterate_of_difference_mem
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (σ τ : G) (hσH : σ ∈ H.toSubgroup) (hτH : τ ∈ H.toSubgroup)
    (n : ℕ) (hτ : τ * (σ ^ n)⁻¹ ∈ W.subgroup.toSubgroup)
    (a : A.obj (stageObj (G := G) I H hIH W)) :
    A.pull (frobeniusMor (G := G) I H hIH τ hτH W) a =
      (A.pull (frobeniusMor (G := G) I H hIH σ hσH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n] a := by
  rw [frobeniusMor_eq_of_difference_mem I H hIH W τ (σ ^ n) hτH
    (H.toSubgroup.pow_mem hσH n) hτ]
  exact frobenius_pull_pow_apply A I H hIH W σ hσH n a

/-- The composed correction action is controlled by the product of the two
source lifts modulo the finite stage. -/
theorem frobenius_composed_pull_eq_iterate_of_difference_mem
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n : ℕ) (hprod : (τ₁ * τ₄) * (φ ^ n)⁻¹ ∈ W.subgroup.toSubgroup)
    (a : A.obj (stageObj (G := G) I H hIH W)) :
    A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
      (A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W) a) =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n] a := by
  let e₄ := frobeniusMor (G := G) I H hIH τ₄ hτ₄H W
  let e₁ := frobeniusMor (G := G) I H hIH τ₁ hτ₁H W
  let eprod := frobeniusMor (G := G) I H hIH (τ₁ * τ₄)
    (H.toSubgroup.mul_mem hτ₁H hτ₄H) W
  have hcomp : e₄ ≫ e₁ = eprod := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk ((g * τ₄⁻¹) * τ₁⁻¹) =
        QuotientGroup.mk (g * (τ₁ * τ₄)⁻¹)
      congr 1
      group
  have hp := frobenius_pull_eq_iterate_of_difference_mem
    A I H hIH W φ (τ₁ * τ₄) hφH
    (H.toSubgroup.mul_mem hτ₁H hτ₄H) n hprod a
  change (A.pull eprod) a = _ at hp
  rw [← hcomp, A.pull_comp] at hp
  exact hp

/-- The finite source-inertia group congruences imply the complete
Frobenius power-sum correction equation on the actual common cover. -/
theorem actual_power_sum_correction_of_group_congruences
    (A : GModulation G)
    (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n₄ n₁ n₃ : ℕ)
    (h₄ : τ₄ * (φ ^ n₄)⁻¹ ∈ W.subgroup.toSubgroup)
    (h₁ : τ₁ * (φ ^ n₁)⁻¹ ∈ W.subgroup.toSubgroup)
    (h₃ : (τ₁ * τ₄) * (φ ^ n₃)⁻¹ ∈ W.subgroup.toSubgroup)
    (p₄ p₁ p₃ : A.obj (stageObj (G := G) I H hIH W)) :
    let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
    let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let w := NT0317ModulationPowerSum.powerSum F n₄ p₄ +
      NT0317ModulationPowerSum.powerSum F n₁ p₁ -
      NT0317ModulationPowerSum.powerSum F n₃ p₃
    F w - w =
      (T₄ (p₄ - p₃) - (p₄ - p₃)) +
      (T₁ (p₁ - p₃) - (p₁ - p₃)) +
      (T₄ (p₃ - T₁ p₃) - (p₃ - T₁ p₃)) := by
  exact NT0317ActualThreeCorrectionTerms.actual_power_sum_correction_equation
    A I H hIH φ τ₁ τ₄ hφH hτ₁H hτ₄H W
    n₄ n₁ n₃ p₄ p₁ p₃
    (frobenius_pull_eq_iterate_of_difference_mem A I H hIH W
      φ τ₄ hφH hτ₄H n₄ h₄ p₄)
    (frobenius_pull_eq_iterate_of_difference_mem A I H hIH W
      φ τ₁ hφH hτ₁H n₁ h₁ p₁)
    (frobenius_composed_pull_eq_iterate_of_difference_mem A I H hIH W
      φ τ₁ τ₄ hφH hτ₁H hτ₄H n₃ h₃ p₃)

end NT0317FiniteFrobeniusCongruence


end NT0317Module89

/- Inlined from .workspace/tmp/NT0317PinnedPrimeFrobeniusInvariance.lean (NT0317PinnedPrimeFrobeniusInvariance). -/
section NT0317Module90
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317PinnedPrimeFrobeniusInvariance

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ90_u

variable {G : Type NT0317univ90_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A source lift lying in a pinned subgroup fixes every element pulled from
that pinned quotient to an H-normal common refinement. -/
theorem pulled_pinned_fixed_by_source_lift
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (σ : G) (hσH : σ ∈ H.toSubgroup) (hσS : σ ∈ S.toSubgroup)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    A.pull (frobeniusMor (G := G) I H hIH σ hσH W)
      (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π) =
      A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π := by
  let q := NT0317DeckGen.cosetProj G S W.subgroup hWS
  let e := frobeniusMor (G := G) I H hIH σ hσH W
  have heq : e ≫ q = q := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk (g * σ⁻¹) = QuotientGroup.mk g
      apply QuotientGroup.eq.mpr
      simpa using S.toSubgroup.inv_mem hσS
  change A.pull e (A.pull q π) = A.pull q π
  rw [← AddMonoidHom.comp_apply, ← A.pull_comp, heq]

/-- The Frobenius power congruence for a pulled pinned prime only needs the
quotient relation in the pinned subgroup. -/
theorem pulled_pinned_power_congruence
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (φ τ : G) (hφH : φ ∈ H.toSubgroup) (hτH : τ ∈ H.toSubgroup)
    (n : ℕ) (hτφS : τ * (φ ^ n)⁻¹ ∈ S.toSubgroup)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    A.pull (frobeniusMor (G := G) I H hIH τ hτH W)
      (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π) =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n]
        (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π) := by
  let δ := τ * (φ ^ n)⁻¹
  have hδH : δ ∈ H.toSubgroup := hSH hτφS
  have hφnH : φ ^ n ∈ H.toSubgroup := H.toSubgroup.pow_mem hφH n
  have hτeq : τ = δ * φ ^ n := by
    dsimp [δ]
    group
  let eτ := frobeniusMor (G := G) I H hIH τ hτH W
  let eδ := frobeniusMor (G := G) I H hIH δ hδH W
  let eφn := frobeniusMor (G := G) I H hIH (φ ^ n) hφnH W
  have hcomp : eφn ≫ eδ = eτ := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk ((g * (φ ^ n)⁻¹) * δ⁻¹) =
        QuotientGroup.mk (g * τ⁻¹)
      congr 1
      rw [hτeq]
      group
  have hfix := pulled_pinned_fixed_by_source_lift
    A I H S hIH W hWS δ hδH hτφS π
  change A.pull eδ (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π) =
    A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π at hfix
  change (A.pull eτ) _ = _
  rw [← hcomp, A.pull_comp]
  change A.pull eφn (A.pull eδ _) = _
  rw [hfix]
  exact NT0317FiniteFrobeniusCongruence.frobenius_pull_pow_apply
    A I H hIH W φ hφH n _

/-- The two correction lifts act on a pulled pinned prime by the matching
Frobenius power whenever their product is congruent in the pinned subgroup. -/
theorem pulled_pinned_composed_power_congruence
    (A : GModulation G)
    (I : Subgroup G) (H S : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (hSH : S.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH) (hWS : W.subgroup.toSubgroup ≤ S.toSubgroup)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n : ℕ) (hprodS : (τ₁ * τ₄) * (φ ^ n)⁻¹ ∈ S.toSubgroup)
    (π : A.obj (quotObj G S.toSubgroup S.isOpen)) :
    A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
      (A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
        (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π)) =
      (A.pull (frobeniusMor (G := G) I H hIH φ hφH W) :
        A.obj (stageObj (G := G) I H hIH W) → _)^[n]
        (A.pull (NT0317DeckGen.cosetProj G S W.subgroup hWS) π) := by
  let e₄ := frobeniusMor (G := G) I H hIH τ₄ hτ₄H W
  let e₁ := frobeniusMor (G := G) I H hIH τ₁ hτ₁H W
  let eprod := frobeniusMor (G := G) I H hIH (τ₁ * τ₄)
    (H.toSubgroup.mul_mem hτ₁H hτ₄H) W
  have hcomp : e₄ ≫ e₁ = eprod := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk ((g * τ₄⁻¹) * τ₁⁻¹) =
        QuotientGroup.mk (g * (τ₁ * τ₄)⁻¹)
      congr 1
      group
  have hp := pulled_pinned_power_congruence
    A I H S hIH hSH W hWS φ (τ₁ * τ₄) hφH
    (H.toSubgroup.mul_mem hτ₁H hτ₄H) n hprodS π
  change (A.pull eprod) _ = _ at hp
  rw [← hcomp, A.pull_comp] at hp
  exact hp

/-- The actual three pinned primes satisfy the finite correction equation
after pullback to any common H-normal source-inertia refinement. -/
theorem three_pulled_pinned_primes_power_sum_correction
    (A : GModulation G)
    (I : Subgroup G) (H S₄ S₁ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hS₄H : S₄.toSubgroup ≤ H.toSubgroup)
    (hS₁H : S₁.toSubgroup ≤ H.toSubgroup)
    (hS₃H : S₃.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (hW₄ : W.subgroup.toSubgroup ≤ S₄.toSubgroup)
    (hW₁ : W.subgroup.toSubgroup ≤ S₁.toSubgroup)
    (hW₃ : W.subgroup.toSubgroup ≤ S₃.toSubgroup)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n₄ n₁ n₃ : ℕ)
    (h₄ : τ₄ * (φ ^ n₄)⁻¹ ∈ S₄.toSubgroup)
    (h₁ : τ₁ * (φ ^ n₁)⁻¹ ∈ S₁.toSubgroup)
    (h₃ : (τ₁ * τ₄) * (φ ^ n₃)⁻¹ ∈ S₃.toSubgroup)
    (π₄ : A.obj (quotObj G S₄.toSubgroup S₄.isOpen))
    (π₁ : A.obj (quotObj G S₁.toSubgroup S₁.isOpen))
    (π₃ : A.obj (quotObj G S₃.toSubgroup S₃.isOpen)) :
    let p₄ := A.pull (NT0317DeckGen.cosetProj G S₄ W.subgroup hW₄) π₄
    let p₁ := A.pull (NT0317DeckGen.cosetProj G S₁ W.subgroup hW₁) π₁
    let p₃ := A.pull (NT0317DeckGen.cosetProj G S₃ W.subgroup hW₃) π₃
    let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
    let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let w := NT0317ModulationPowerSum.powerSum F n₄ p₄ +
      NT0317ModulationPowerSum.powerSum F n₁ p₁ -
      NT0317ModulationPowerSum.powerSum F n₃ p₃
    F w - w =
      (T₄ (p₄ - p₃) - (p₄ - p₃)) +
      (T₁ (p₁ - p₃) - (p₁ - p₃)) +
      (T₄ (p₃ - T₁ p₃) - (p₃ - T₁ p₃)) := by
  dsimp only
  exact NT0317ActualThreeCorrectionTerms.actual_power_sum_correction_equation
    A I H hIH φ τ₁ τ₄ hφH hτ₁H hτ₄H W
    n₄ n₁ n₃ _ _ _
    (pulled_pinned_power_congruence A I H S₄ hIH hS₄H W hW₄
      φ τ₄ hφH hτ₄H n₄ h₄ π₄)
    (pulled_pinned_power_congruence A I H S₁ hIH hS₁H W hW₁
      φ τ₁ hφH hτ₁H n₁ h₁ π₁)
    (pulled_pinned_composed_power_congruence A I H S₃ hIH hS₃H W hW₃
      φ τ₁ τ₄ hφH hτ₁H hτ₄H n₃ h₃ π₃)

end NT0317PinnedPrimeFrobeniusInvariance


end NT0317Module90

/- Inlined from .workspace/tmp/NT0317ActualPinnedUnitCorrection.lean (NT0317ActualPinnedUnitCorrection). -/
section NT0317Module91
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317ActualPinnedUnitCorrection

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317RelativeUnramifiedColimit

universe NT0317univ91_u

variable {G : Type NT0317univ91_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem cosetProj_eq_pointMor
    (S W : OpenSubgroup G) (hWS : W.toSubgroup ≤ S.toSubgroup) :
    NT0317DeckGen.cosetProj G S W hWS =
      quotientPointMor G W.toSubgroup W.isOpen
        (QuotientGroup.mk 1 : G ⧸ S.toSubgroup) (by
          intro g hg
          apply MulAction.mem_stabilizer_iff.mpr
          apply QuotientGroup.eq.mpr
          simpa using hWS hg) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change (QuotientGroup.mk g : G ⧸ S.toSubgroup) =
      g • (QuotientGroup.mk 1 : G ⧸ S.toSubgroup)
    simp

/-- The actual pulled pinned primes supply both the unit and its three
unit-valued Frobenius correction coefficients on a finite stage. -/
theorem pinned_powerSum_unit_correction
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H S₄ S₁ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hS₄H : S₄.toSubgroup ≤ H.toSubgroup)
    (hS₁H : S₁.toSubgroup ≤ H.toSubgroup)
    (hS₃H : S₃.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (hW₄ : W.subgroup.toSubgroup ≤ S₄.toSubgroup)
    (hW₁ : W.subgroup.toSubgroup ≤ S₁.toSubgroup)
    (hW₃ : W.subgroup.toSubgroup ≤ S₃.toSubgroup)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n₄ n₁ n₃ : ℕ) (hn : n₃ = n₄ + n₁)
    (h₄ : τ₄ * (φ ^ n₄)⁻¹ ∈ S₄.toSubgroup)
    (h₁ : τ₁ * (φ ^ n₁)⁻¹ ∈ S₁.toSubgroup)
    (h₃ : (τ₁ * τ₄) * (φ ^ n₃)⁻¹ ∈ S₃.toSubgroup)
    (π₄ : A.obj (quotObj G S₄.toSubgroup S₄.isOpen))
    (π₁ : A.obj (quotObj G S₁.toSubgroup S₁.isOpen))
    (π₃ : A.obj (quotObj G S₃.toSubgroup S₃.isOpen))
    (hp₄ : ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (NT0317DeckGen.cosetProj G S₄ W.subgroup hW₄) π₄)) = 1)
    (hp₁ : ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (NT0317DeckGen.cosetProj G S₁ W.subgroup hW₁) π₁)) = 1)
    (hp₃ : ιZ _ (quotient_connected G W.subgroup)
      (v.app _ (A.pull (NT0317DeckGen.cosetProj G S₃ W.subgroup hW₃) π₃)) = 1) :
    let p₄ := A.pull (NT0317DeckGen.cosetProj G S₄ W.subgroup hW₄) π₄
    let p₁ := A.pull (NT0317DeckGen.cosetProj G S₁ W.subgroup hW₁) π₁
    let p₃ := A.pull (NT0317DeckGen.cosetProj G S₃ W.subgroup hW₃) π₃
    let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
    let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let w := NT0317ModulationPowerSum.powerSum F n₄ p₄ +
      NT0317ModulationPowerSum.powerSum F n₁ p₁ -
      NT0317ModulationPowerSum.powerSum F n₃ p₃
    let c₄ := p₄ - p₃
    let c₁ := p₁ - p₃
    let c₃ := p₃ - T₁ p₃
    v.app _ w = 0 ∧ v.app _ c₄ = 0 ∧ v.app _ c₁ = 0 ∧
      v.app _ c₃ = 0 ∧
      F w - w = (T₄ c₄ - c₄) + (T₁ c₁ - c₁) + (T₄ c₃ - c₃) := by
  dsimp only
  let p₄ := A.pull (NT0317DeckGen.cosetProj G S₄ W.subgroup hW₄) π₄
  let p₁ := A.pull (NT0317DeckGen.cosetProj G S₁ W.subgroup hW₁) π₁
  let p₃ := A.pull (NT0317DeckGen.cosetProj G S₃ W.subgroup hW₃) π₃
  have hw := NT0317FrobeniusValuationAndCorrection.common_stage_alternating_powerSum_is_unit
    d hd Zmod ιZ hZ A v I H hIH φ hφH W n₄ n₁ n₃ hn
      p₄ p₁ p₃ hp₄ hp₁ hp₃
  have hc := NT0317FrobeniusValuationAndCorrection.common_stage_correction_terms_are_units
    d hd Zmod ιZ hZ A v I H hIH τ₁ hτ₁H W p₄ p₁ p₃ hp₄ hp₁ hp₃
  have he := NT0317PinnedPrimeFrobeniusInvariance.three_pulled_pinned_primes_power_sum_correction
    A I H S₄ S₁ S₃ hIH hS₄H hS₁H hS₃H W hW₄ hW₁ hW₃
      φ τ₁ τ₄ hφH hτ₁H hτ₄H n₄ n₁ n₃ h₄ h₁ h₃ π₄ π₁ π₃
  exact ⟨hw, hc.1, hc.2.1, hc.2.2, he⟩

/-- The same correction equation starts from the three actual valuation-one
primes, with the refinement valuations supplied by unramified pullback. -/
theorem pinned_powerSum_unit_correction_of_prime_vals
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (I : Subgroup G) (H S₄ S₁ S₃ : OpenSubgroup G)
    (hIH : I ≤ H.toSubgroup)
    (hI₄ : I ≤ S₄.toSubgroup) (hI₁ : I ≤ S₁.toSubgroup)
    (hI₃ : I ≤ S₃.toSubgroup)
    (hSI₄ : dKernel G d hd ⊓ S₄.toSubgroup = I)
    (hSI₁ : dKernel G d hd ⊓ S₁.toSubgroup = I)
    (hSI₃ : dKernel G d hd ⊓ S₃.toSubgroup = I)
    (hS₄H : S₄.toSubgroup ≤ H.toSubgroup)
    (hS₁H : S₁.toSubgroup ≤ H.toSubgroup)
    (hS₃H : S₃.toSubgroup ≤ H.toSubgroup)
    (W : Stage G I H hIH)
    (hW₄ : W.subgroup.toSubgroup ≤ S₄.toSubgroup)
    (hW₁ : W.subgroup.toSubgroup ≤ S₁.toSubgroup)
    (hW₃ : W.subgroup.toSubgroup ≤ S₃.toSubgroup)
    (φ τ₁ τ₄ : G) (hφH : φ ∈ H.toSubgroup)
    (hτ₁H : τ₁ ∈ H.toSubgroup) (hτ₄H : τ₄ ∈ H.toSubgroup)
    (n₄ n₁ n₃ : ℕ) (hn : n₃ = n₄ + n₁)
    (h₄ : τ₄ * (φ ^ n₄)⁻¹ ∈ S₄.toSubgroup)
    (h₁ : τ₁ * (φ ^ n₁)⁻¹ ∈ S₁.toSubgroup)
    (h₃ : (τ₁ * τ₄) * (φ ^ n₃)⁻¹ ∈ S₃.toSubgroup)
    (π₄ : A.obj (quotObj G S₄.toSubgroup S₄.isOpen))
    (π₁ : A.obj (quotObj G S₁.toSubgroup S₁.isOpen))
    (π₃ : A.obj (quotObj G S₃.toSubgroup S₃.isOpen))
    (hp₄ : ιZ _ (quotient_connected G S₄) (v.app _ π₄) = 1)
    (hp₁ : ιZ _ (quotient_connected G S₁) (v.app _ π₁) = 1)
    (hp₃ : ιZ _ (quotient_connected G S₃) (v.app _ π₃) = 1) :
    let p₄ := A.pull (NT0317DeckGen.cosetProj G S₄ W.subgroup hW₄) π₄
    let p₁ := A.pull (NT0317DeckGen.cosetProj G S₁ W.subgroup hW₁) π₁
    let p₃ := A.pull (NT0317DeckGen.cosetProj G S₃ W.subgroup hW₃) π₃
    let F := A.pull (frobeniusMor (G := G) I H hIH φ hφH W)
    let T₁ := A.pull (frobeniusMor (G := G) I H hIH τ₁ hτ₁H W)
    let T₄ := A.pull (frobeniusMor (G := G) I H hIH τ₄ hτ₄H W)
    let w := NT0317ModulationPowerSum.powerSum F n₄ p₄ +
      NT0317ModulationPowerSum.powerSum F n₁ p₁ -
      NT0317ModulationPowerSum.powerSum F n₃ p₃
    let c₄ := p₄ - p₃
    let c₁ := p₁ - p₃
    let c₃ := p₃ - T₁ p₃
    v.app _ w = 0 ∧ v.app _ c₄ = 0 ∧ v.app _ c₁ = 0 ∧
      v.app _ c₃ = 0 ∧
      F w - w = (T₄ c₄ - c₄) + (T₁ c₁ - c₁) + (T₄ c₃ - c₃) := by
  have hv₄ := NT0317AmbientSourceInertiaStages.pinned_prime_val_at_refinement
    d hd Zmod ιZ hZ A v I S₄ hI₄ hSI₄ W.subgroup W.inertia_le hW₄ π₄ hp₄
  have hv₁ := NT0317AmbientSourceInertiaStages.pinned_prime_val_at_refinement
    d hd Zmod ιZ hZ A v I S₁ hI₁ hSI₁ W.subgroup W.inertia_le hW₁ π₁ hp₁
  have hv₃ := NT0317AmbientSourceInertiaStages.pinned_prime_val_at_refinement
    d hd Zmod ιZ hZ A v I S₃ hI₃ hSI₃ W.subgroup W.inertia_le hW₃ π₃ hp₃
  rw [← cosetProj_eq_pointMor S₄ W.subgroup hW₄] at hv₄
  rw [← cosetProj_eq_pointMor S₁ W.subgroup hW₁] at hv₁
  rw [← cosetProj_eq_pointMor S₃ W.subgroup hW₃] at hv₃
  exact pinned_powerSum_unit_correction d hd Zmod ιZ hZ A v
    I H S₄ S₁ S₃ hIH hS₄H hS₁H hS₃H W hW₄ hW₁ hW₃
    φ τ₁ τ₄ hφH hτ₁H hτ₄H n₄ n₁ n₃ hn h₄ h₁ h₃
    π₄ π₁ π₃ hv₄ hv₁ hv₃


end NT0317ActualPinnedUnitCorrection


end NT0317Module91

/- Inlined from .workspace/tmp/NT0317ThreePinnedNormRelation.lean (NT0317ThreePinnedNormRelation). -/
section NT0317Module92
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ThreePinnedNormRelation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317InertiaSaturationMackey NT0317InertiaSaturationAction
open NT0317RelativeUnramifiedColimit NT0317ModulationPowerSum
open scoped BigOperators
universe NT0317univ92_u
variable {G : Type NT0317univ92_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem proj_self (S : OpenSubgroup G) : quotientProj S S le_rfl = 𝟙 _ := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g => exact quotientProj_mk S S le_rfl g

private theorem frob_eq_right (I : Subgroup G) (H : OpenSubgroup G) (hIH : I ≤ H.toSubgroup)
    (W : Stage G I H hIH) (φ : G) (hφ : φ ∈ H.toSubgroup) :
    frobeniusMor I H hIH φ hφ W = rightTranslation W.subgroup φ (W.normalized φ hφ) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g => rfl

/-- The undivided three-prime relation for the actual finite modulation.
The hypotheses are precisely the positive pinned prime and right-action
remainder data. -/
theorem three_pinned_norm_relation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (φ : G) (hφH : φ ∈ MulAction.stabilizer G (f.1 x))
    (hdφ : d φ = (DegreeModulation.absoluteDegree G d (f.1 x) : ZHatModel))
    (S : Fin 3 → OpenSubgroup G) (σ : Fin 3 → G) (n : Fin 3 → ℕ)
    (hn : ∀ i, 0 < n i) (hσH : ∀ i, σ i ∈ MulAction.stabilizer G (f.1 x))
    (hdσ : ∀ i, d (σ i) = ((n i * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (hS : ∀ i, (S i).toSubgroup = (Subgroup.zpowers (σ i) ⊔ inertiaSub G d hd x).topologicalClosure)
    (hkerS : ∀ i, dKernel G d hd ⊓ (S i).toSubgroup ≤ MulAction.stabilizer G x)
    (hSH : ∀ i, (S i).toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (τ₁ τ₄ : G) (hτ₁J : τ₁ ∈ inertiaSub G d hd (f.1 x))
    (hτ₄J : τ₄ ∈ inertiaSub G d hd (f.1 x))
    (hsum : n 2 = n 0 + n 1)
    (h₄ : τ₄ * (φ ^ n 0)⁻¹ ∈ (S 0).toSubgroup)
    (h₁ : τ₁ * (φ ^ n 1)⁻¹ ∈ (S 1).toSubgroup)
    (h₃ : (τ₁ * τ₄) * (φ ^ n 2)⁻¹ ∈ (S 2).toSubgroup)
    (π : ∀ i, A.obj (quotObj G (S i).toSubgroup (S i).isOpen))
    (hπ : ∀ i, ιZ _ (quotient_connected G (S i)) (val.app _ (π i)) = 1) :
    A.push (quotientPointMor G (S 0).toSubgroup (S 0).isOpen (f.1 x) (hSH 0)) (π 0) +
      A.push (quotientPointMor G (S 1).toSubgroup (S 1).isOpen (f.1 x) (hSH 1)) (π 1) -
      A.push (quotientPointMor G (S 2).toSubgroup (S 2).isOpen (f.1 x) (hSH 2)) (π 2) ∈
      (A.push f).range := by
  classical
  let I := inertiaSub G d hd x
  let J := inertiaSub G d hd (f.1 x)
  let H := NT0317RestrictedSourceStage.targetStabilizerOpen (f.1 x)
  have hIH : I ≤ H.toSubgroup := by intro g hg; exact stabilizer_le_map (G := G) f x hg.2
  have hIS (i : Fin 3) : I ≤ (S i).toSubgroup := by
    rw [hS i]
    exact le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have hSI (i : Fin 3) : dKernel G d hd ⊓ (S i).toSubgroup = I := by
    apply le_antisymm
    · intro g hg; exact ⟨hg.1,hkerS i hg⟩
    · intro g hg; exact ⟨hg.1,hIS i hg⟩
  let P : OpenSubgroup G := (S 0 ⊓ S 1) ⊓ S 2
  have hIP : I ≤ P.toSubgroup := le_inf (le_inf (hIS 0) (hIS 1)) (hIS 2)
  let m := Nat.card {z : X.carrier // f.1 z = f.1 x}
  have hm : 0 < m := by
    letI : Nonempty {z : X.carrier // f.1 z = f.1 x} := ⟨⟨x,rfl⟩⟩
    exact Nat.card_pos
  obtain ⟨k,hk,hmk,U,T,hU,hT,hTU,hUP,hUK,hUI,hidx⟩ :=
    NT0317ActualTwoPowerStages.exists_two_power_stages d hd hd_cont hd_surj f hf x φ hφH hdφ P hIP m hm
  have hUS (i : Fin 3) : U.subgroup.toSubgroup ≤ (S i).toSubgroup := by
    fin_cases i
    · exact hUP.trans (inf_le_left.trans inf_le_left)
    · exact hUP.trans (inf_le_left.trans inf_le_right)
    · exact hUP.trans inf_le_right
  let p (i : Fin 3) := A.pull (quotientProj U.subgroup (S i) (hUS i)) (π i)
  let F := A.pull (rightTranslation U.subgroup φ (U.normalized φ hφH))
  let c₄ := p 0 - p 2
  let c₁ := p 1 - p 2
  let c₃ := p 2 - A.pull (rightTranslation U.subgroup τ₁ (U.normalized τ₁ hτ₁J.2)) (p 2)
  let a := powerSum F (n 0) (p 0) + powerSum F (n 1) (p 1) - powerSum F (n 2) (p 2)
  have hcorr := NT0317ActualPinnedUnitCorrection.pinned_powerSum_unit_correction_of_prime_vals
    d hd Zmod ιZ hZ A val I H (S 0) (S 1) (S 2) hIH (hIS 0) (hIS 1) (hIS 2)
    (hSI 0) (hSI 1) (hSI 2) (hSH 0) (hSH 1) (hSH 2) U (hUS 0) (hUS 1) (hUS 2)
    φ τ₁ τ₄ hφH hτ₁J.2 hτ₄J.2 (n 0) (n 1) (n 2) hsum h₄ h₁ h₃ (π 0) (π 1) (π 2)
    (hπ 0) (hπ 1) (hπ 2)
  have heproj (i : Fin 3) : NT0317DeckGen.cosetProj G (S i) U.subgroup (hUS i) =
      quotientProj U.subgroup (S i) (hUS i) :=
    (NT0317QuotientCyclicInterface.projection_eq_cosetProj (S i) U.subgroup (hUS i)).symm
  dsimp only at hcorr
  simp_rw [heproj, frob_eq_right] at hcorr
  change val.app _ a = 0 ∧ val.app _ c₄ = 0 ∧ val.app _ c₁ = 0 ∧
    val.app _ c₃ = 0 ∧ F a - a = _ at hcorr
  let τ : Fin 3 → G := ![τ₄,τ₁,τ₄]
  have hτJ (i : Fin 3) : τ i ∈ J := by fin_cases i <;> first | exact hτ₄J | exact hτ₁J
  let ai : Fin 3 → (val.app (quotObj G U.subgroup.toSubgroup U.subgroup.isOpen)).ker :=
    ![⟨c₄,hcorr.2.1⟩,⟨c₁,hcorr.2.2.1⟩,⟨c₃,hcorr.2.2.2.1⟩]
  let aK := A.push (quotientProj (S 0) H (hSH 0)) (π 0) +
    A.push (quotientProj (S 1) H (hSH 1)) (π 1) - A.push (quotientProj (S 2) H (hSH 2)) (π 2)
  have hformula (i : Fin 3) := NT0317ActualPinnedFrobeniusMackey.actual_pinned_norm_formula
    d hd hd_cont hd_surj A f x (σ i) (hσH i) (n i) (hn i) (hdσ i) (S i) (hS i)
    (hkerS i) U.subgroup (hUS i) U.inertia_le U.normalized φ hφH hdφ (π i)
  have hbase : A.pull (quotientProj (saturation U.subgroup J) H (sup_le U.subgroup_le inf_le_right)) aK =
      A.push (quotientProj U.subgroup (saturation U.subgroup J) le_sup_left) a := by
    obtain ⟨h0,hv0,he0⟩ := hformula 0
    obtain ⟨h1,hv1,he1⟩ := hformula 1
    obtain ⟨h2,hv2,he2⟩ := hformula 2
    have he (i : Fin 3) :
        A.pull (quotientProj (saturation U.subgroup J) H (sup_le U.subgroup_le inf_le_right))
          (A.push (quotientProj (S i) H (hSH i)) (π i)) =
        A.push (quotientProj U.subgroup (saturation U.subgroup J) le_sup_left)
          (powerSum F (n i) (p i)) := by
      obtain ⟨hs,hv,he⟩ := hformula i
      exact he
    dsimp only [aK,a]
    rw [map_sub,map_add,he 0,he 1,he 2,map_sub,map_add]
  have hpin (y : A.obj (quotObj G U.subgroup.toSubgroup U.subgroup.isOpen)) :
      A.pull (quotientProj (saturation U.subgroup J) H (sup_le U.subgroup_le inf_le_right))
        (A.push (quotientProj U.subgroup H U.subgroup_le) y) =
      A.push (quotientProj U.subgroup (saturation U.subgroup J) le_sup_left) (powerSum F k y) := by
    obtain ⟨hs,hv,he⟩ := NT0317ActualPinnedFrobeniusMackey.actual_pinned_norm_formula
      d hd hd_cont hd_surj A f x (φ ^ k) ((MulAction.stabilizer G (f.1 x)).pow_mem hφH k)
      k hk (by
        have hp : ∀ j : ℕ, d (φ ^ j) = j • d φ := by
          intro j
          induction j with
          | zero => have h := hd 1 1; simpa using h.symm
          | succ j ih => rw [pow_succ,hd,ih,succ_nsmul]
        rw [hp,hdφ]; simp [nsmul_eq_mul]) U.subgroup hU
      (by rw [hUI]; exact inf_le_right) U.subgroup le_rfl U.inertia_le U.normalized φ hφH hdφ y
    simpa only [proj_self,A.pull_id,AddMonoidHom.id_apply] using he
  have hHgen := NT0317ActualCyclicSaturation.target_generated_by_frobenius d hd hd_cont hd_surj
    Y (f.1 x) φ hφH hdφ
  have hHJ : H.toSubgroup ≤ Subgroup.normalizer J := source_stage_normalizes_target_inertia d hd f x _ le_rfl
  obtain ⟨y,z,hy0,hz0,heq⟩ := NT0317FiniteDescentAssembly.finite_descent
    d hd Zmod ιZ hZ A val hyp H U.subgroup T.subgroup hTU U.subgroup_le I J T.inertia_le
    (by intro g hg; exact ⟨hg.1,stabilizer_le_map (G := G) f x hg.2⟩) inf_le_right rfl hUI
    U.normalized T.normalized hHJ φ hφH k hHgen hU hidx Finset.univ τ hτJ
    ⟨a,hcorr.1⟩ ai aK (by
      simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,ai,τ, F, c₄, c₁, c₃,p,add_assoc] using hcorr.2.2.2.2) hbase hpin
  let q := quotientPointMor G H.toSubgroup H.isOpen (f.1 x) le_rfl
  have htriangle (i : Fin 3) : quotientProj (S i) H (hSH i) ≫ q =
      quotientPointMor G (S i).toSubgroup (S i).isOpen (f.1 x) (hSH i) := by
    apply Subtype.ext
    funext t
    induction t using QuotientGroup.induction_on with
    | _ g => change q.1 ((quotientProj (S i) H (hSH i)).1 (QuotientGroup.mk g)) = _
             rw [quotientProj_mk]; rfl
  have hpush := congrArg (A.push q) heq
  rw [map_add,map_nsmul] at hpush
  have hpushK : A.push q aK =
      A.push (quotientPointMor G (S 0).toSubgroup (S 0).isOpen (f.1 x) (hSH 0)) (π 0) +
      A.push (quotientPointMor G (S 1).toSubgroup (S 1).isOpen (f.1 x) (hSH 1)) (π 1) -
      A.push (quotientPointMor G (S 2).toSubgroup (S 2).isOpen (f.1 x) (hSH 2)) (π 2) := by
    dsimp only [aK]
    rw [map_sub,map_add]
    have ht (i : Fin 3) := DFunLike.congr_fun (A.push_comp (quotientProj (S i) H (hSH i)) q) (π i)
    simp only [AddMonoidHom.comp_apply,htriangle] at ht
    rw [← ht 0,← ht 1,← ht 2]
  rw [hpushK] at hpush
  rw [hpush]
  apply AddSubgroup.add_mem
  · let pX := quotientPointMor G U.subgroup.toSubgroup U.subgroup.isOpen x hUK
    have ht : quotientProj U.subgroup H U.subgroup_le ≫ q = pX ≫ f := by
      apply Subtype.ext
      funext t
      induction t using QuotientGroup.induction_on with
      | _ g => change q.1 ((quotientProj U.subgroup H U.subgroup_le).1 (QuotientGroup.mk g)) = f.1 (g • x)
               rw [quotientProj_mk]; exact (f.2 g x).symm
    refine ⟨A.push pX y,?_⟩
    have h1 := DFunLike.congr_fun (A.push_comp (quotientProj U.subgroup H U.subgroup_le) q) y
    have h2 := DFunLike.congr_fun (A.push_comp pX f) y
    rw [ht] at h1
    exact h2.symm.trans h1
  · obtain ⟨r,hr⟩ := hmk
    rw [hr,mul_nsmul]
    simpa only [smul_smul, Nat.mul_comm] using hyp.2 X Y f hf (f.1 x) (r • A.push q z)

end NT0317ThreePinnedNormRelation


end NT0317Module92

/- Inlined from .workspace/tmp/NT0317ConjugatedPinnedClosure.lean (NT0317ConjugatedPinnedClosure). -/
section NT0317Module93
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ConjugatedPinnedClosure
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe NT0317univ93_u
variable {G : Type NT0317univ93_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Conjugating a pinned subgroup conjugates its cyclic generator whenever
its inertia subgroup is normalized by the conjugating element. -/
theorem conjugate_pinned
    (S : OpenSubgroup G) (σ s : G) (I : Subgroup G)
    (hS : S.toSubgroup = (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    (hs : s ∈ Subgroup.normalizer I) :
    (OrbitFunctor.conjugate G s S).toSubgroup =
      (Subgroup.zpowers (s * σ * s⁻¹) ⊔ I).topologicalClosure := by
  let C : Subgroup G → Subgroup G := fun Q => Q.comap (MulAut.conj s⁻¹).toMonoidHom
  have hclosed (Q : Subgroup G) (hQ : IsClosed (Q : Set G)) :
      IsClosed (C Q : Set G) := by
    change IsClosed ((fun g : G => s⁻¹ * g * (s⁻¹)⁻¹) ⁻¹' (Q : Set G))
    exact hQ.preimage (IsTopologicalGroup.continuous_conj s⁻¹)
  have hI : C I = I := by
    ext g
    change s⁻¹ * g * (s⁻¹)⁻¹ ∈ I ↔ g ∈ I
    exact ((Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (I : Set G)).inv_mem hs)) g).symm
  have hc : C S.toSubgroup = (OrbitFunctor.conjugate G s S).toSubgroup := by
    ext g
    change s⁻¹ * g * (s⁻¹)⁻¹ ∈ S.toSubgroup ↔ s⁻¹ * g * s ∈ S.toSubgroup
    simp
  have hle : (Subgroup.zpowers (s * σ * s⁻¹) ⊔ I).topologicalClosure ≤ C S.toSubgroup := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        change s⁻¹ * (s * σ * s⁻¹) * (s⁻¹)⁻¹ ∈ S.toSubgroup
        have he : s⁻¹ * (s * σ * s⁻¹) * (s⁻¹)⁻¹ = σ := by group
        rw [he,hS]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
      · rw [← hI]
        exact Subgroup.comap_mono (hS ▸ (le_sup_right.trans (Subgroup.le_topologicalClosure _)))
    · exact hclosed _ S.isClosed
  let Q := (Subgroup.zpowers (s * σ * s⁻¹) ⊔ I).topologicalClosure
  have hSQ : S.toSubgroup ≤ Q.comap (MulAut.conj s).toMonoidHom := by
    rw [hS]
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
      · intro g hg
        change s * g * s⁻¹ ∈ Q
        exact Subgroup.le_topologicalClosure _
          (Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp hs g).mp hg))
    · change IsClosed ((fun g : G => s * g * s⁻¹) ⁻¹' (Q : Set G))
      exact (Subgroup.isClosed_topologicalClosure _).preimage (IsTopologicalGroup.continuous_conj s)
  rw [← hc]
  apply le_antisymm
  · intro g hg
    have h := hSQ hg
    change s * (s⁻¹ * g * (s⁻¹)⁻¹) * s⁻¹ ∈ Q at h
    convert h using 1 <;> group
  · exact hle

theorem conjugate_pinned_general
    (S : OpenSubgroup G) (σ s : G) (I J : Subgroup G)
    (hS : S.toSubgroup = (Subgroup.zpowers σ ⊔ I).topologicalClosure)
    (hIJ : I.comap (MulAut.conj s⁻¹).toMonoidHom = J) :
    (OrbitFunctor.conjugate G s S).toSubgroup =
      (Subgroup.zpowers (s * σ * s⁻¹) ⊔ J).topologicalClosure := by
  let C : Subgroup G → Subgroup G := fun Q => Q.comap (MulAut.conj s⁻¹).toMonoidHom
  have hclosed (Q : Subgroup G) (hQ : IsClosed (Q : Set G)) :
      IsClosed (C Q : Set G) := by
    change IsClosed ((fun g : G => s⁻¹ * g * (s⁻¹)⁻¹) ⁻¹' (Q : Set G))
    exact hQ.preimage (IsTopologicalGroup.continuous_conj s⁻¹)
  have hI : C I = J := hIJ
  have hc : C S.toSubgroup = (OrbitFunctor.conjugate G s S).toSubgroup := by
    ext g
    change s⁻¹ * g * (s⁻¹)⁻¹ ∈ S.toSubgroup ↔ s⁻¹ * g * s ∈ S.toSubgroup
    simp
  have hle : (Subgroup.zpowers (s * σ * s⁻¹) ⊔ J).topologicalClosure ≤ C S.toSubgroup := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        change s⁻¹ * (s * σ * s⁻¹) * (s⁻¹)⁻¹ ∈ S.toSubgroup
        have he : s⁻¹ * (s * σ * s⁻¹) * (s⁻¹)⁻¹ = σ := by group
        rw [he,hS]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
      · rw [← hI]
        exact Subgroup.comap_mono (hS ▸ (le_sup_right.trans (Subgroup.le_topologicalClosure _)))
    · exact hclosed _ S.isClosed
  let Q := (Subgroup.zpowers (s * σ * s⁻¹) ⊔ J).topologicalClosure
  have hSQ : S.toSubgroup ≤ Q.comap (MulAut.conj s).toMonoidHom := by
    rw [hS]
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
      · intro g hg
        change s * g * s⁻¹ ∈ Q
        apply Subgroup.le_topologicalClosure _
        apply Subgroup.mem_sup_right
        rw [← hI]
        change s⁻¹ * (s * g * s⁻¹) * (s⁻¹)⁻¹ ∈ I
        convert hg using 1 <;> group
    · change IsClosed ((fun g : G => s * g * s⁻¹) ⁻¹' (Q : Set G))
      exact (Subgroup.isClosed_topologicalClosure _).preimage (IsTopologicalGroup.continuous_conj s)
  rw [← hc]
  apply le_antisymm
  · intro g hg
    have h := hSQ hg
    change s * (s⁻¹ * g * (s⁻¹)⁻¹) * s⁻¹ ∈ Q at h
    convert h using 1 <;> group
  · exact hle

end NT0317ConjugatedPinnedClosure


end NT0317Module93

/- Inlined from .workspace/tmp/NT0317RightActionRemainders.lean (NT0317RightActionRemainders). -/
section NT0317Module94
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option autoImplicit false

namespace NT0317RightActionRemainders

open LeanNTBench.ClassField
open LeanNTBench.ClassField.Sec6B
open LeanNTBench.ClassField.Sec6B.IV_6_common

universe NT0317univ94_u

variable {G : Type NT0317univ94_u} [Group G]

/-- For the modulation's contravariant pull action, the correction remainder
is `σ⁻¹φⁿ`. The conjugate of the second lift uses the opposite orientation
from the reference left representation action. -/
theorem right_remainder_product
    (φ σ₁ σ₂ : G) (n₁ n₂ : ℕ) :
    let σ₄ := (φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁
    (σ₁⁻¹ * φ ^ n₁) * (σ₄⁻¹ * φ ^ n₂) =
      (σ₂ * σ₁)⁻¹ * φ ^ (n₁ + n₂) := by
  dsimp only
  rw [pow_add]
  group

/-- The three remainder congruences required by the pulled-prime power-sum
identity follow from the fact that each defining lift lies in its pinned
subgroup. -/
theorem right_remainders_pinned_congruences
    [TopologicalSpace G]
    (S₁ S₃ S₄ : OpenSubgroup G)
    (φ σ₁ σ₂ : G) (n₁ n₂ : ℕ)
    (h₁ : σ₁ ∈ S₁.toSubgroup)
    (h₃ : σ₂ * σ₁ ∈ S₃.toSubgroup)
    (h₄ : (φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁ ∈ S₄.toSubgroup) :
    let σ₄ := (φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁
    let τ₁ := σ₁⁻¹ * φ ^ n₁
    let τ₄ := σ₄⁻¹ * φ ^ n₂
    τ₁ * (φ ^ n₁)⁻¹ ∈ S₁.toSubgroup ∧
      τ₄ * (φ ^ n₂)⁻¹ ∈ S₄.toSubgroup ∧
      (τ₁ * τ₄) * (φ ^ (n₁ + n₂))⁻¹ ∈ S₃.toSubgroup := by
  dsimp only
  constructor
  · convert S₁.toSubgroup.inv_mem h₁ using 1; group
  constructor
  · convert S₄.toSubgroup.inv_mem h₄ using 1; group
  · rw [right_remainder_product φ σ₁ σ₂ n₁ n₂]
    convert S₃.toSubgroup.inv_mem h₃ using 1; group

/-- The right-action remainder lies in the degree kernel when the chosen
Frobenius lift has degree `n` times the base degree. -/
theorem right_remainder_degree_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (φ σ : G) (n : ℕ) (hdegree : d σ = n • d φ) :
    d (σ⁻¹ * φ ^ n) = 0 := by
  have hOne : d 1 = 0 := by
    have h := hd 1 1
    simpa using h.symm
  have hInv : d σ⁻¹ = -d σ := by
    have h := hd σ σ⁻¹
    rw [mul_inv_cancel, hOne] at h
    exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using h.symm)
  have hPow (m : ℕ) : d (φ ^ m) = m • d φ := by
    induction m with
    | zero => simp [hOne]
    | succ m ih =>
        rw [pow_succ, hd, ih, succ_nsmul]
  rw [hd, hInv, hPow n, hdegree]
  exact neg_add_cancel _

/-- All three correction actions have degree zero for the conjugated
second lift and the reversed product lift. -/
theorem three_right_remainders_degree_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (φ σ₁ σ₂ : G) (n₁ n₂ : ℕ)
    (hdegree₁ : d σ₁ = n₁ • d φ)
    (hdegree₂ : d σ₂ = n₂ • d φ) :
    let σ₄ := (φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁
    let τ₁ := σ₁⁻¹ * φ ^ n₁
    let τ₄ := σ₄⁻¹ * φ ^ n₂
    d τ₁ = 0 ∧ d τ₄ = 0 ∧ d (τ₁ * τ₄) = 0 := by
  dsimp only
  have hOne : d 1 = 0 := by
    have h := hd 1 1
    simpa using h.symm
  have hInv (g : G) : d g⁻¹ = -d g := by
    have h := hd g g⁻¹
    rw [mul_inv_cancel, hOne] at h
    exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using h.symm)
  have hdeg₄ : d ((φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁) = d σ₂ := by
    rw [hd, hd, hInv]
    have hPow (m : ℕ) : d (φ ^ m) = m • d φ := by
      induction m with
      | zero => simp [hOne]
      | succ m ih => rw [pow_succ, hd, ih, succ_nsmul]
    rw [hPow]
    abel
  have hτ₁ := right_remainder_degree_zero d hd φ σ₁ n₁ hdegree₁
  have hτ₄ := right_remainder_degree_zero d hd φ
    ((φ ^ n₁)⁻¹ * σ₂ * φ ^ n₁) n₂ (hdeg₄.trans hdegree₂)
  exact ⟨hτ₁, hτ₄, by rw [hd, hτ₁, hτ₄, zero_add]⟩

end NT0317RightActionRemainders


end NT0317Module94

/- Inlined from .workspace/tmp/NT0317DegreeOneLift.lean (NT0317DegreeOneLift). -/
section NT0317Module95
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317DegreeOneLift
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory ClassFormation
universe NT0317univ95_u
variable {G : Type NT0317univ95_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_degree_one_lift
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Y : BSet G) (y : Y.carrier) :
    ∃ φ : G, φ ∈ MulAction.stabilizer G y ∧
      d φ = (DegreeModulation.absoluteDegree G d y : ZHatModel) := by
  let D := NT0317DegreeBridge.degreeData G d hd hd_cont hd_surj
  let K := NT0317FieldBridge.finiteStabilizerField G y
  let KR := K.toFiniteResidueAbstractField D
  obtain ⟨φ,hφ⟩ := D.normalizedDegree_surjective KR (Multiplicative.ofAdd (1 : ZHat))
  refine ⟨φ.1,φ.2,?_⟩
  have h := D.residueDegree_nsmul_normalizedDegree KR φ
  rw [hφ] at h
  change (KR.residueDegree : ℕ) • (1 : ZHat) = NT0315ZHatClassification.modelZHatEquiv (d φ.1) at h
  rw [NT0317FieldBridge.stabilizer_residueDegree G d hd hd_cont hd_surj y] at h
  apply NT0315ZHatClassification.modelZHatEquiv.injective
  rw [NT0315ZHatClassification.modelZHatEquiv_natCast]
  simpa using h.symm

end NT0317DegreeOneLift


end NT0317Module95

/- Inlined from .workspace/tmp/NT0317PositivePrimeProduct.lean (NT0317PositivePrimeProduct). -/
section NT0317Module96
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317PositivePrimeProduct
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317InertiaSaturationMackey
universe NT0317univ96_u
variable {G : Type NT0317univ96_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem target_normalizes_source_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) ≤ Subgroup.normalizer (inertiaSub G d hd x) := by
  have hKH := stabilizer_le_map (G := G) f x
  letI : ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))).Normal :=
    NT0317Prereqs.stabilizer_normal_of_galois G f hf x
  have hK := Subgroup.le_normalizer_of_normal_subgroupOf hKH
  have hJ := source_stage_normalizes_target_inertia d hd f x _ le_rfl
  rw [NT0317FiniteInertiaQuotient.source_inertia_eq_target_inf_source_stabilizer d hd f x]
  exact (le_inf hJ hK).trans Subgroup.inf_normalizer_le_normalizer_inf

theorem degree_conj (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (s σ : G) : d (s * σ * s⁻¹) = d σ := by
  have h1 : d 1 = 0 := by have h := hd 1 1; simpa using h.symm
  have hi : d s⁻¹ = -d s := by
    have h := hd s s⁻¹
    rw [mul_inv_cancel,h1] at h
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)
  rw [hd,hd,hi]
  abel

/-- Multiplication of positive pinned primes is compatible with the actual
norm quotient, independently of their prime elements. -/
theorem positive_prime_product
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (val : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A val)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (σ₁ σ₂ : G) (hσ₁ : σ₁ ∈ MulAction.stabilizer G (f.1 x))
    (hσ₂ : σ₂ ∈ MulAction.stabilizer G (f.1 x))
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hdσ₁ : d σ₁ = ((n₁ * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (hdσ₂ : d σ₂ = ((n₂ * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (S₁ S₂ S₃ : OpenSubgroup G)
    (hS₁ : S₁.toSubgroup = (Subgroup.zpowers σ₁ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hS₂ : S₂.toSubgroup = (Subgroup.zpowers σ₂ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hS₃ : S₃.toSubgroup = (Subgroup.zpowers (σ₂ * σ₁) ⊔ inertiaSub G d hd x).topologicalClosure)
    (hS₁H : S₁.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hS₂H : S₂.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hS₃H : S₃.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (π₁ : A.obj (quotObj G S₁.toSubgroup S₁.isOpen))
    (π₂ : A.obj (quotObj G S₂.toSubgroup S₂.isOpen))
    (π₃ : A.obj (quotObj G S₃.toSubgroup S₃.isOpen))
    (hπ₁ : ιZ _ (quotient_connected G S₁) (val.app _ π₁) = 1)
    (hπ₂ : ιZ _ (quotient_connected G S₂) (val.app _ π₂) = 1)
    (hπ₃ : ιZ _ (quotient_connected G S₃) (val.app _ π₃) = 1) :
    A.push (quotientPointMor G S₁.toSubgroup S₁.isOpen (f.1 x) hS₁H) π₁ +
      A.push (quotientPointMor G S₂.toSubgroup S₂.isOpen (f.1 x) hS₂H) π₂ -
      A.push (quotientPointMor G S₃.toSubgroup S₃.isOpen (f.1 x) hS₃H) π₃ ∈ (A.push f).range := by
  classical
  obtain ⟨φ,hφH,hdφ⟩ := NT0317DegreeOneLift.exists_degree_one_lift d hd hd_cont hd_surj Y (f.1 x)
  let s := (φ ^ n₁)⁻¹
  have hsH : s ∈ MulAction.stabilizer G (f.1 x) :=
    (MulAction.stabilizer G (f.1 x)).inv_mem ((MulAction.stabilizer G (f.1 x)).pow_mem hφH n₁)
  let σ₄ := s * σ₂ * s⁻¹
  let S₄ := OrbitFunctor.conjugate G s S₂
  have hσ₄H : σ₄ ∈ MulAction.stabilizer G (f.1 x) :=
    mul_mem (mul_mem hsH hσ₂) (inv_mem hsH)
  have hS₄ : S₄.toSubgroup = (Subgroup.zpowers σ₄ ⊔ inertiaSub G d hd x).topologicalClosure :=
    NT0317ConjugatedPinnedClosure.conjugate_pinned S₂ σ₂ s _ hS₂
      (target_normalizes_source_inertia d hd f hf x hsH)
  have hS₄H := NT0317ConjugatePrimeNorm.conjugate_le_stabilizer (f.1 x) S₂ hS₂H s hsH
  let π₄ := A.push (OrbitFunctor.conjugation G s S₂) π₂
  have hπ₄ := NT0317ConjugatePrimeNorm.conjugate_prime_val_one d hd Zmod ιZ hZ A val S₂ s π₂ hπ₂
  have hdσ₄ : d σ₄ = ((n₂ * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
    exact (degree_conj d hd s σ₂).trans hdσ₂
  have hdσ₃ : d (σ₂ * σ₁) = (((n₂+n₁) * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
    rw [hd,hdσ₂,hdσ₁,Nat.add_mul,Nat.cast_add]
  let τ₁ := σ₁⁻¹ * φ ^ n₁
  let τ₄ := σ₄⁻¹ * φ ^ n₂
  have hτ₁H : τ₁ ∈ MulAction.stabilizer G (f.1 x) := mul_mem (inv_mem hσ₁) (pow_mem hφH n₁)
  have hτ₄H : τ₄ ∈ MulAction.stabilizer G (f.1 x) := mul_mem (inv_mem hσ₄H) (pow_mem hφH n₂)
  have hdeg₁ : d σ₁ = n₁ • d φ := by rw [hdφ,hdσ₁]; simp [nsmul_eq_mul]
  have hdeg₄ : d σ₄ = n₂ • d φ := by rw [hdφ,hdσ₄]; simp [nsmul_eq_mul]
  have hτ₁J : τ₁ ∈ inertiaSub G d hd (f.1 x) :=
    ⟨NT0317RightActionRemainders.right_remainder_degree_zero d hd φ σ₁ n₁ hdeg₁,hτ₁H⟩
  have hτ₄J : τ₄ ∈ inertiaSub G d hd (f.1 x) :=
    ⟨NT0317RightActionRemainders.right_remainder_degree_zero d hd φ σ₄ n₂ hdeg₄,hτ₄H⟩
  have hmem (S : OpenSubgroup G) (σ : G)
      (he : S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure) : σ ∈ S.toSubgroup := by
    rw [he]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
  have hc := NT0317RightActionRemainders.right_remainders_pinned_congruences S₁ S₃ S₄
    φ σ₁ σ₂ n₁ n₂ (hmem S₁ σ₁ hS₁) (hmem S₃ (σ₂*σ₁) hS₃) (by
      simpa only [s,σ₄,inv_inv] using hmem S₄ σ₄ hS₄)
  let SS : Fin 3 → OpenSubgroup G := ![S₄,S₁,S₃]
  let sig : Fin 3 → G := ![σ₄,σ₁,σ₂*σ₁]
  let nn : Fin 3 → ℕ := ![n₂,n₁,n₂+n₁]
  have hsigH (i : Fin 3) : sig i ∈ MulAction.stabilizer G (f.1 x) := by
    fin_cases i
    · exact hσ₄H
    · exact hσ₁
    · exact mul_mem hσ₂ hσ₁
  have hnn (i : Fin 3) : 0 < nn i := by fin_cases i <;> dsimp [nn] <;> omega
  have hsigdeg (i : Fin 3) : d (sig i) = ((nn i * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
    fin_cases i
    · exact hdσ₄
    · exact hdσ₁
    · exact hdσ₃
  have hSS (i : Fin 3) : (SS i).toSubgroup =
      (Subgroup.zpowers (sig i) ⊔ inertiaSub G d hd x).topologicalClosure := by
    fin_cases i
    · exact hS₄
    · exact hS₁
    · exact hS₃
  have hSSH (i : Fin 3) : (SS i).toSubgroup ≤ MulAction.stabilizer G (f.1 x) := by
    fin_cases i
    · exact hS₄H
    · exact hS₁H
    · exact hS₃H
  let pp : ∀ i : Fin 3, A.obj (quotObj G (SS i).toSubgroup (SS i).isOpen) :=
    Fin.cons π₄ (Fin.cons π₁ (Fin.cons π₃ (fun i => Fin.elim0 i)))
  have hpp (i : Fin 3) : ιZ _ (quotient_connected G (SS i)) (val.app _ (pp i)) = 1 := by
    fin_cases i
    · exact hπ₄
    · exact hπ₁
    · exact hπ₃
  have he := NT0317ThreePinnedNormRelation.three_pinned_norm_relation
    d hd hd_cont hd_surj Zmod ιZ hZ A val hyp f hf x φ hφH hdφ SS sig nn hnn hsigH hsigdeg
    hSS (fun i => by
      rw [hSS i]
      exact NT0317Kernel.kernel_inter_auxiliary_le_stabilizer G d hd hd_cont hd_surj f hf x
        (sig i) (hsigH i) (nn i) (hnn i) (hsigdeg i)) hSSH τ₁ τ₄ hτ₁J hτ₄J rfl
    (by simpa only [τ₄,σ₄,s,inv_inv] using hc.2.1)
    (by exact hc.1)
    (by simpa only [nn,Matrix.cons_val_succ,Matrix.cons_val_zero,Nat.add_comm,τ₁,τ₄,σ₄,s,inv_inv] using hc.2.2)
    pp hpp
  change A.push (quotientPointMor G S₄.toSubgroup S₄.isOpen (f.1 x) hS₄H) π₄ +
      A.push (quotientPointMor G S₁.toSubgroup S₁.isOpen (f.1 x) hS₁H) π₁ -
      A.push (quotientPointMor G S₃.toSubgroup S₃.isOpen (f.1 x) hS₃H) π₃ ∈ (A.push f).range at he
  rw [← NT0317ConjugatePrimeNorm.conjugate_prime_push_eq A (f.1 x) S₂ hS₂H s hsH π₂] at he
  simpa only [add_comm] using he

end NT0317PositivePrimeProduct


end NT0317Module96

/- Inlined from .workspace/tmp/NT0317Candidate.lean (NT0317Candidate). -/
section NT0317Module97
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

set_option maxHeartbeats 800000
namespace NT0317Candidate
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ97_u
variable (G : Type NT0317univ97_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

structure PositiveLift
    (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (ε : ↥(deck G f)) where
  sigma : G
  mem_base : sigma ∈ MulAction.stabilizer G (f.1 x)
  action : ε.val x = sigma • x
  exponent : ℕ
  exponent_pos : 0 < exponent
  degree : d sigma =
    ((exponent * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)

noncomputable def choosePositiveLift
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) : PositiveLift G d f x ε := by
  let hex := NT0317Open.positive_deck_lift G d hd hd_surj f hf x ε
  let σ := Classical.choose hex
  have hs := Classical.choose_spec hex
  let n := Classical.choose hs.2.2
  have hn := Classical.choose_spec hs.2.2
  exact {
    sigma := σ
    mem_base := hs.1
    action := hs.2.1
    exponent := n
    exponent_pos := hn.1
    degree := hn.2 }

noncomputable def chosenAux
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    let l := choosePositiveLift G d hd hd_surj f hf x ε
    NT0317AuxData.PositiveAuxData G d hd Zmod A v ιZ f x l.sigma := by
  let l := choosePositiveLift G d hd hd_surj f hf x ε
  exact NT0317AuxData.makePositiveAuxData G d hd hd_cont hd_surj Zmod ιZ hZ A v hv
    f hf x l.sigma l.mem_base l.exponent l.exponent_pos l.degree

noncomputable def candidateValue
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    Multiplicative (A.obj Y ⧸ (A.push f).range) :=
  let l := choosePositiveLift G d hd hd_surj f hf x ε
  let a := chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε
  Multiplicative.ofAdd (QuotientAddGroup.mk (A.push a.q a.prime))

end NT0317Candidate

namespace NT0317Candidate
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ97_u
variable (G : Type NT0317univ97_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem candidateValue_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    candidateValue G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x 1 = 1 := by
  let l := choosePositiveLift G d hd hd_surj f hf x 1
  let a := chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x 1
  have hσx : l.sigma ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    have ha := l.action
    change x = l.sigma • x at ha
    exact ha.symm
  have hSx : a.S.toSubgroup ≤ MulAction.stabilizer G x := by
    rw [a.hS]
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr hσx
      · exact inf_le_right
    · exact Subgroup.isClosed_of_isOpen _ (X.cont x)
  let p := quotientPointMor G a.S.toSubgroup a.S.isOpen x hSx
  have hq : a.q = p ≫ f := by
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change g • f.1 x = f.1 (g • x)
      exact (f.2 g x).symm
  change Multiplicative.ofAdd
    (QuotientAddGroup.mk (A.push a.q a.prime)) = 1
  apply Multiplicative.toAdd.injective
  change QuotientAddGroup.mk (A.push a.q a.prime) = 0
  rw [hq]
  have hp := congrArg (fun m => m a.prime) (A.push_comp p f)
  simp only [AddMonoidHom.comp_apply] at hp
  rw [hp]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨A.push p a.prime, rfl⟩

end NT0317Candidate

namespace NT0317Candidate
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ97_u
variable (G : Type NT0317univ97_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem candidateValue_chosenLift_formula
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → (Zmod.obj T ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f))
    (π : A.obj (quotObj G
      (chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).S.toSubgroup
      (chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).S.isOpen))
    (hπ : ιZ _ (quotient_connected G
      (chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).S)
      (v.app _ π) = 1) :
    candidateValue G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε =
      Multiplicative.ofAdd (QuotientAddGroup.mk
        (A.push (chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).q π)) := by
  let l := choosePositiveLift G d hd hd_surj f hf x ε
  let a := chosenAux G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε
  apply Multiplicative.toAdd.injective
  change QuotientAddGroup.mk (A.push a.q a.prime) =
    QuotientAddGroup.mk (A.push a.q π)
  exact NT0317PrimeFixed.auxiliary_prime_independent
    G d hd Zmod ιZ A v hyp f x a.S a.W a.le_base a.hW a.t rfl a.sourceMap a.q
      a.comm a.unramified a.phi a.phi_generates a.prime π a.prime_val hπ

end NT0317Candidate


end NT0317Module97

/- Inlined from .workspace/tmp/NT0317PositivePrimeDatum.lean (NT0317PositivePrimeDatum). -/
section NT0317Module98
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317PositivePrimeDatum
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe NT0317univ98_u
variable {G : Type NT0317univ98_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

structure Datum (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) where
  σ : G
  mem_base : σ ∈ MulAction.stabilizer G (f.1 x)
  n : ℕ
  n_pos : 0 < n
  degree : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)
  S : OpenSubgroup G
  pinned : S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
  le_base : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)
  π : A.obj (quotObj G S.toSubgroup S.isOpen)
  prime : ιZ _ (quotient_connected G S) (v.app _ π) = 1

namespace Datum
variable {d : G → ZHatModel} {hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ}
  {Zmod : GModulation G} {ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel}
  {A : GModulation G} {v : GModulationHom G A Zmod}
  {X Y : BSet G} {f : X ⟶ Y} {x : X.carrier}

noncomputable def value (a : Datum d hd Zmod ιZ A v f x) : A.obj Y ⧸ (A.push f).range :=
  QuotientAddGroup.mk (A.push (quotientPointMor G a.S.toSubgroup a.S.isOpen (f.1 x) a.le_base) a.π)

noncomputable def make
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hf : IsGaloisMap G f) (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    Datum d hd Zmod ιZ A v f x := by
  let a := NT0317AuxData.makePositiveAuxData G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x σ hσ n hn hdσ
  exact ⟨σ,hσ,n,hn,hdσ,a.S,a.hS,a.le_base,a.prime,a.prime_val⟩

@[simp] theorem make_sigma (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hf : IsGaloisMap G f) (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hdσ : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    (make hd_cont hd_surj hZ hv hf σ hσ n hn hdσ).σ = σ := rfl

theorem value_zero_of_stabilizer (a : Datum d hd Zmod ιZ A v f x)
    (ha : a.σ ∈ MulAction.stabilizer G x) : a.value = 0 := by
  have hSx : a.S.toSubgroup ≤ MulAction.stabilizer G x := by
    rw [a.pinned]
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le (Subgroup.zpowers_le.mpr ha) inf_le_right
    · exact Subgroup.isClosed_of_isOpen _ (X.cont x)
  let p := quotientPointMor G a.S.toSubgroup a.S.isOpen x hSx
  have hq : quotientPointMor G a.S.toSubgroup a.S.isOpen (f.1 x) a.le_base = p ≫ f := by
    apply Subtype.ext
    funext t
    induction t using QuotientGroup.induction_on with
    | _ g => exact (f.2 g x).symm
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨A.push p a.π,?_⟩
  rw [hq,A.push_comp]
  rfl

theorem value_product
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v) (hf : IsGaloisMap G f)
    (a b c : Datum d hd Zmod ιZ A v f x) (hc : c.σ = b.σ * a.σ) :
    c.value = a.value + b.value := by
  have h := NT0317PositivePrimeProduct.positive_prime_product d hd hd_cont hd_surj Zmod ιZ hZ A v hyp f hf x
    a.σ b.σ a.mem_base b.mem_base a.n b.n a.n_pos b.n_pos a.degree b.degree
    a.S b.S c.S a.pinned b.pinned (by rw [c.pinned,hc])
    a.le_base b.le_base c.le_base a.π b.π c.π a.prime b.prime c.prime
  have he : (a.value + b.value - c.value) = 0 := by
    change (QuotientAddGroup.mk _ + QuotientAddGroup.mk _ - QuotientAddGroup.mk _) = 0
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  exact (sub_eq_zero.mp he).symm

noncomputable def product
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hf : IsGaloisMap G f) (a b : Datum d hd Zmod ιZ A v f x) :
    Datum d hd Zmod ιZ A v f x :=
  make hd_cont hd_surj hZ hv hf (b.σ * a.σ) (mul_mem b.mem_base a.mem_base)
    (b.n+a.n) (Nat.add_pos_left b.n_pos a.n) (by
      rw [hd,b.degree,a.degree,Nat.add_mul,Nat.cast_add])

theorem value_independent
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v) (hf : IsGaloisMap G f)
    (a b : Datum d hd Zmod ιZ A v f x)
    (ε : ↥(deck G f)) (ha : ε.val x = a.σ • x) (hb : ε.val x = b.σ • x) :
    a.value = b.value := by
  obtain ⟨σ,hσ,hε,n,hn,hdσ⟩ := NT0317Open.positive_deck_lift G d hd hd_surj f hf x ε⁻¹
  let c := make hd_cont hd_surj hZ hv hf σ hσ n hn hdσ
  let ac := product hd_cont hd_surj hZ hv hf a c
  let bc := product hd_cont hd_surj hZ hv hf b c
  have hac : ac.σ ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (σ * a.σ) • x = x
    rw [mul_smul,← ha,← ε.2.1 σ x,← hε]
    change (ε * ε⁻¹).val x = x
    simp
  have hbc : bc.σ ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (σ * b.σ) • x = x
    rw [mul_smul,← hb,← ε.2.1 σ x,← hε]
    change (ε * ε⁻¹).val x = x
    simp
  have h1 := value_product hd_cont hd_surj hZ hyp hf a c ac rfl
  have h2 := value_product hd_cont hd_surj hZ hyp hf b c bc rfl
  rw [value_zero_of_stabilizer ac hac] at h1
  rw [value_zero_of_stabilizer bc hbc] at h2
  exact add_right_cancel (h1.symm.trans h2)


end Datum
end NT0317PositivePrimeDatum


end NT0317Module98

/- Inlined from .workspace/tmp/NT0317BasepointTransport.lean (NT0317BasepointTransport). -/
section NT0317Module99
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317BasepointTransport
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317PositivePrimeDatum
universe NT0317univ99_u
variable {G : Type NT0317univ99_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem stabilizer_conj {X : BSet G} (x : X.carrier) (s g : G) :
    s⁻¹ * g * s ∈ MulAction.stabilizer G x ↔ g ∈ MulAction.stabilizer G (s • x) := by
  rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have he := congrArg (s • ·) h
    simpa [mul_smul] using he
  · intro h
    have he := congrArg (s⁻¹ • ·) h
    simpa [mul_smul] using he

theorem inertia_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    {X : BSet G} (x : X.carrier) (s : G) :
    (inertiaSub G d hd x).comap (MulAut.conj s⁻¹).toMonoidHom = inertiaSub G d hd (s • x) := by
  ext g
  change (d (s⁻¹*g*(s⁻¹)⁻¹) = 0 ∧ s⁻¹*g*(s⁻¹)⁻¹ ∈ MulAction.stabilizer G x) ↔ _
  rw [NT0317PositivePrimeProduct.degree_conj d hd]
  simp only [inv_inv]
  exact and_congr_right (fun _ => stabilizer_conj x s g)

theorem absoluteDegree_smul
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    {X : BSet G} (x : X.carrier) (s : G) :
    DegreeModulation.absoluteDegree G d (s • x) = DegreeModulation.absoluteDegree G d x := by
  unfold DegreeModulation.absoluteDegree dImg
  congr 2
  ext z
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨s⁻¹*g*s,(stabilizer_conj x s g).mpr hg,?_⟩
    simpa using NT0317PositivePrimeProduct.degree_conj d hd s⁻¹ g
  · rintro ⟨g,hg,rfl⟩
    refine ⟨s*g*s⁻¹,?_,NT0317PositivePrimeProduct.degree_conj d hd s g⟩
    apply (stabilizer_conj x s (s*g*s⁻¹)).mp
    convert hg using 1 <;> group

noncomputable def transport
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Datum d hd Zmod ιZ A v f x) (s : G) :
    Datum d hd Zmod ιZ A v f (s • x) where
  σ := s*a.σ*s⁻¹
  mem_base := by
    rw [f.2]
    apply (stabilizer_conj (f.1 x) s _).mp
    convert a.mem_base using 1 <;> group
  n := a.n
  n_pos := a.n_pos
  degree := by rw [NT0317PositivePrimeProduct.degree_conj d hd, f.2,absoluteDegree_smul d hd]; exact a.degree
  S := OrbitFunctor.conjugate G s a.S
  pinned := NT0317ConjugatedPinnedClosure.conjugate_pinned_general a.S a.σ s _ _ a.pinned (inertia_conj d hd x s)
  le_base := by
    intro g hg
    rw [f.2]
    exact (stabilizer_conj (f.1 x) s g).mp (a.le_base hg)
  π := A.push (OrbitFunctor.conjugation G s a.S) a.π
  prime := NT0317ConjugatePrimeNorm.conjugate_prime_val_one d hd Zmod ιZ hZ A v a.S s a.π a.prime

theorem transport_action
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Datum d hd Zmod ιZ A v f x) (s : G) (ε : ↥(deck G f))
    (ha : ε.val x = a.σ • x) :
    ε.val (s • x) = (transport d hd Zmod ιZ hZ A v f x a s).σ • (s • x) := by
  change ε.val (s • x) = (s*a.σ*s⁻¹) • (s • x)
  rw [ε.2.1,ha]
  simp [mul_smul]

theorem transport_value
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Datum d hd Zmod ιZ A v f x) (s : G) :
    (transport d hd Zmod ιZ hZ A v f x a s).value = a.value := by
  unfold Datum.value
  have ht : OrbitFunctor.conjugation G s a.S ≫
      quotientPointMor G (OrbitFunctor.conjugate G s a.S).toSubgroup (OrbitFunctor.conjugate G s a.S).isOpen
        (f.1 (s • x)) (transport d hd Zmod ιZ hZ A v f x a s).le_base =
      quotientPointMor G a.S.toSubgroup a.S.isOpen (f.1 x) a.le_base := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g => change (g*s⁻¹) • f.1 (s • x) = g • f.1 x
             rw [f.2]; simp [mul_smul]
  have h := DFunLike.congr_fun (A.push_comp (OrbitFunctor.conjugation G s a.S)
    (quotientPointMor G (OrbitFunctor.conjugate G s a.S).toSubgroup (OrbitFunctor.conjugate G s a.S).isOpen
      (f.1 (s • x)) (transport d hd Zmod ιZ hZ A v f x a s).le_base)) a.π
  rw [ht] at h
  exact congrArg QuotientAddGroup.mk h.symm

end NT0317BasepointTransport


end NT0317Module99

/- Inlined from .workspace/tmp/NT0317Unique.lean (NT0317Unique). -/
section NT0317Module100
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317Unique
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory
universe NT0317univ100_u
variable (G : Type NT0317univ100_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem prime_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (S : OpenSubgroup G) :
    ∃ π : A.obj (quotObj G S S.isOpen),
      ιZ (quotObj G S S.isOpen) (quotient_connected G S)
        (v.app (quotObj G S S.isOpen) π) = 1 := by
  obtain ⟨Z, hZint, _, _, hZimage⟩ := hv
  have hone : (1 : ZHatModel) ∈ Z := by simpa using hZint 1
  rw [← hZimage (quotObj G S S.isOpen) (quotient_connected G S)] at hone
  obtain ⟨z, hz, hzval⟩ := hone
  obtain ⟨π, hπ⟩ := hz
  exact ⟨π, by simpa only [← hπ] using hzval⟩

theorem reciprocity_unique
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (r s : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : IsReciprocity G d hd Zmod ιZ A v f r)
    (hs : IsReciprocity G d hd Zmod ιZ A v f s) : r = s := by
  ext ε
  let x := Classical.choice hf.1.1
  obtain ⟨σ, hσ, hε, n, hn, hdσ⟩ :=
    NT0317Open.positive_deck_lift G d hd hd_surj f hf x ε
  have hopen := NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj f x σ hσ n hn hdσ
  let S : OpenSubgroup G :=
    ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hopen⟩
  have hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x) := by
    let K := MulAction.stabilizer G (f.1 x)
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr hσ
      · intro g hg
        apply MulAction.mem_stabilizer_iff.mpr
        rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg.2)]
    · exact Subgroup.isClosed_of_isOpen K (Y.cont (f.1 x))
  obtain ⟨π, hπ⟩ := prime_exists G d hd Zmod ιZ hZ A v hv S
  rw [hr x ε σ hσ hε ⟨n, hn, hdσ⟩ S hS rfl π hπ,
    hs x ε σ hσ hε ⟨n, hn, hdσ⟩ S hS rfl π hπ]

end NT0317Unique


end NT0317Module100

/- Inlined from .workspace/tmp/NT0317ExactTargetAssembly.lean (NT0317ExactTargetAssembly). -/
section NT0317Module101
set_option autoImplicit true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace NT0317ExactTargetAssembly
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open NT0317PositivePrimeDatum
universe NT0317univ101_u
variable {G : Type NT0317univ101_u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

noncomputable def chosen
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) (ε : ↥(deck G f)) :
    Datum d hd Zmod ιZ A v f x :=
  let l := NT0317Candidate.choosePositiveLift G d hd hd_surj f hf x ε
  Datum.make hd_cont hd_surj hZ hv hf l.sigma l.mem_base l.exponent l.exponent_pos l.degree

theorem chosen_action
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) (ε : ↥(deck G f)) :
    ε.val x = (chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).σ • x :=
  (NT0317Candidate.choosePositiveLift G d hd hd_surj f hf x ε).action

noncomputable def reciprocity
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range) where
  toFun ε := Multiplicative.ofAdd (chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε).value
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Datum.value_zero_of_stabilizer
    apply MulAction.mem_stabilizer_iff.mpr
    exact (chosen_action d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x 1).symm
  map_mul' ε δ := by
    let a := chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε
    let b := chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x δ
    let c := Datum.product hd_cont hd_surj hZ hv hf a b
    have hc : (ε*δ).val x = c.σ • x := by
      change ε.val (δ.val x) = (b.σ*a.σ) • x
      rw [chosen_action d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x δ,ε.2.1,
        chosen_action d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x ε,mul_smul]
    apply Multiplicative.toAdd.injective
    exact (Datum.value_independent hd_cont hd_surj hZ hv hyp hf
      (chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x (ε*δ)) c (ε*δ)
      (chosen_action d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x (ε*δ)) hc).trans
        (Datum.value_product hd_cont hd_surj hZ hyp hf a b c rfl)

theorem reciprocity_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ*τ)=d σ+d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ X, IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x₀ : X.carrier) :
    IsReciprocity G d hd Zmod ιZ A v f (reciprocity d hd hd_cont hd_surj Zmod ιZ hZ A v hv hyp f hf x₀) := by
  intro x ε σ hσ hε hpos S hSH hS π hπ
  obtain ⟨n,hn,hdσ⟩ := hpos
  let a := chosen d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x₀ ε
  obtain ⟨s,hs⟩ := hf.1.2 x₀ x
  let transported := NT0317BasepointTransport.transport d hd Zmod ιZ hZ A v f x₀ a s
  have hat := NT0317BasepointTransport.transport_action d hd Zmod ιZ hZ A v f x₀ a s ε
    (chosen_action d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf x₀ ε)
  have hvv := NT0317BasepointTransport.transport_value d hd Zmod ιZ hZ A v f x₀ a s
  let b : Datum d hd Zmod ιZ A v f x := ⟨σ,hσ,n,hn,hdσ,S,hS,hSH,π,hπ⟩
  have hb : a.value = b.value := by
    subst x
    exact hvv.symm.trans (Datum.value_independent hd_cont hd_surj hZ hv hyp hf transported b ε hat hε)
  apply Multiplicative.toAdd.injective
  exact hb

end NT0317ExactTargetAssembly

namespace Neukirch_ANT_IV_6_Ex18
namespace Sec6B.IV_6_ex18
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory
universe NT0317univ101_u
variable (G : Type NT0317univ101_u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : LeanNTBench.ClassField.Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f) :
    ∃! r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range),
      IsReciprocity G d hd Zmod ιZ A v f r := by
  let x := Classical.choice hf.1.1
  let r := NT0317ExactTargetAssembly.reciprocity d hd hd_cont hd_surj Zmod ιZ hZ A v hv hyp f hf x
  have hr := NT0317ExactTargetAssembly.reciprocity_spec d hd hd_cont hd_surj Zmod ιZ hZ A v hv hyp f hf x
  exact ⟨r,hr,fun s hs => NT0317Unique.reciprocity_unique G d hd hd_cont hd_surj Zmod ιZ hZ A v hv f hf s r hs hr⟩

end Sec6B.IV_6_ex18
end Neukirch_ANT_IV_6_Ex18


end NT0317Module101

#print axioms Neukirch_ANT_IV_6_Ex18.Sec6B.IV_6_ex18.statement
