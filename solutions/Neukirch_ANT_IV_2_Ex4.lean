/- @problem
id:          NT-0280
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex4.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/290
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_2_Ex4




namespace Sec2

open Filter Topology

namespace IV_2_ex4

/-- `K` is a `p`-Sylow subgroup of the (finite) group `Q`: a `p`-subgroup that is maximal
among `p`-subgroups. (For finite `Q` this is the classical notion; it matches the fields of
Mathlib's `Sylow p Q`. It is applied below only to the finite quotients `G/N`.) -/
def IsSylowOf (p : ℕ) {Q : Type*} [Group Q] (K : Subgroup Q) : Prop :=
  IsPGroup p K ∧ ∀ L : Subgroup Q, IsPGroup p L → K ≤ L → K = L

variable (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 4** (definition). "A closed subgroup `H` of a profinite
group `G` is called a *`p`-Sylow subgroup* of `G` if, for every open normal subgroup `N`
of `G`, the group `HN/N` is a `p`-Sylow subgroup of `G/N`."

`HN/N` is realized as the image `H.map (QuotientGroup.mk' N)` of `H` in `G/N`. -/
def IsPSylowSubgroup (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ (N : Subgroup G) [N.Normal],
      IsOpen (N : Set G) → IsSylowOf p (H.map (QuotientGroup.mk' N))

/-- A pro-`p`-subgroup of `G`: a closed subgroup that, as a profinite group with the
subspace topology, is a pro-`p`-group in the sense of Exercise 3 (all its quotients modulo
open normal subgroups are finite `p`-groups). -/
def IsProPSubgroup (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ (M : Subgroup H) [M.Normal],
      IsOpen (M : Set H) → Finite (H ⧸ M) ∧ IsPGroup p (H ⧸ M)

private abbrev OpenN := OpenNormalSubgroup G

private instance quotientFinite (N : OpenN G) : Finite (G ⧸ (N : Subgroup G)) :=
  Subgroup.quotient_finite_of_isOpen _ N.isOpen

private def quotientMap {N M : OpenN G} (h : N ≤ M) :
    (G ⧸ (N : Subgroup G)) →* (G ⧸ (M : Subgroup G)) :=
  QuotientGroup.map _ _ (MonoidHom.id G) h

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem quotientMap_surjective {N M : OpenN G} (h : N ≤ M) :
    Function.Surjective (quotientMap G h) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk g, rfl⟩

private def sylowMap (hp : p.Prime) {N M : OpenN G} (h : N ≤ M) :
    Sylow p (G ⧸ (N : Subgroup G)) → Sylow p (G ⧸ (M : Subgroup G)) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact Sylow.mapSurjective (quotientMap_surjective G h)

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem sylowMap_surjective (hp : p.Prime) {N M : OpenN G} (h : N ≤ M) :
    Function.Surjective (sylowMap p G hp h) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact Sylow.mapSurjective_surjective (quotientMap_surjective G h) p

private abbrev SylowAt (p : ℕ) (N : OpenN G) := Sylow p (G ⧸ (N : Subgroup G))

private instance sylowAtFinite (p : ℕ) (N : OpenN G) : Finite (SylowAt G p N) :=
  inferInstance

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem sylowMap_id (hp : p.Prime) (N : OpenN G) (P : SylowAt G p N) :
    sylowMap p G hp (le_refl N) P = P := by
  apply Sylow.ext
  ext x
  change x ∈ Subgroup.map (quotientMap G (le_refl N)) P.toSubgroup ↔ x ∈ P
  have hid : quotientMap G (le_refl N) = MonoidHom.id _ := by
    ext y
    rfl
  rw [hid, Subgroup.map_id]
  rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem sylowMap_comp (hp : p.Prime) {N M K : OpenN G}
    (hNM : N ≤ M) (hMK : M ≤ K) (P : SylowAt G p N) :
    sylowMap p G hp hMK (sylowMap p G hp hNM P) =
      sylowMap p G hp (hNM.trans hMK) P := by
  apply Sylow.ext
  change Subgroup.map (quotientMap G hMK)
    (Subgroup.map (quotientMap G hNM) P.toSubgroup) =
    Subgroup.map (quotientMap G (hNM.trans hMK)) P.toSubgroup
  rw [Subgroup.map_map]
  congr 1
  ext x
  rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem sylowFamily_exists (hp : p.Prime) :
    ∃ P : ∀ N : OpenN G, SylowAt G p N,
      ∀ (N M : OpenN G) (h : N ≤ M), sylowMap p G hp h (P N) = P M := by
  classical
  letI : ∀ N : OpenN G, TopologicalSpace (SylowAt G p N) := fun _ => ⊥
  letI : ∀ N : OpenN G, DiscreteTopology (SylowAt G p N) := fun _ => ⟨rfl⟩
  let C (K : OpenN G) : Set (∀ N : OpenN G, SylowAt G p N) :=
    {P | ∀ (N : OpenN G) (h : K ≤ N), sylowMap p G hp h (P K) = P N}
  have hclosed (K : OpenN G) : IsClosed (C K) := by
    change IsClosed {P : ∀ N : OpenN G, SylowAt G p N |
      ∀ (N : OpenN G) (h : K ≤ N), sylowMap p G hp h (P K) = P N}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun N => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply K))
        (continuous_apply N)
  have hnonempty (K : OpenN G) : (C K).Nonempty := by
    letI : Fact p.Prime := ⟨hp⟩
    let Q : SylowAt G p K := default
    let P (N : OpenN G) : SylowAt G p N :=
      if h : K ≤ N then sylowMap p G hp h Q else default
    refine ⟨P, ?_⟩
    intro N h
    dsimp [P]
    rw [dif_pos le_rfl, sylowMap_id, dif_pos h]
  have hmono {K L : OpenN G} (hLK : L ≤ K) : C L ⊆ C K := by
    intro P hP N hKN
    have hLK' := hP K hLK
    have hLN := hP N (hLK.trans hKN)
    rw [← hLK', sylowMap_comp]
    exact hLN
  have hdirected : Directed (· ⊇ ·) C := by
    intro K L
    exact ⟨K ⊓ L, hmono inf_le_left, hmono inf_le_right⟩
  have hnonemptyIndex : Nonempty (OpenN G) := by
    exact ⟨⟨⊤, Subgroup.normal_top⟩⟩
  letI : Nonempty (OpenN G) := hnonemptyIndex
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdirected hnonempty (fun K => (hclosed K).isCompact) hclosed
  exact ⟨P, fun N M hNM => (Set.mem_iInter.mp hP N) M hNM⟩

private def subgroupOfFamily (P : ∀ N : OpenN G, SylowAt G p N) : Subgroup G where
  carrier := {g | ∀ N : OpenN G, QuotientGroup.mk g ∈ P N}
  one_mem' := fun N => (P N).one_mem
  mul_mem' := fun hx hy N => (P N).mul_mem (hx N) (hy N)
  inv_mem' := fun hx N => (P N).inv_mem (hx N)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem familyFiber_closed (P : ∀ N : OpenN G, SylowAt G p N)
    (N : OpenN G) :
    IsClosed {g : G | QuotientGroup.mk g ∈ P N} := by
  letI : DiscreteTopology (G ⧸ (N : Subgroup G)) :=
    QuotientGroup.discreteTopology N.isOpen
  exact (isClosed_discrete (↑(P N) : Set (G ⧸ (N : Subgroup G)))).preimage
    QuotientGroup.continuous_mk

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem subgroupOfFamily_closed (P : ∀ N : OpenN G, SylowAt G p N) :
    IsClosed (subgroupOfFamily p G P : Set G) := by
  change IsClosed {g : G | ∀ N : OpenN G, QuotientGroup.mk g ∈ P N}
  simp only [Set.setOf_forall]
  exact isClosed_iInter (familyFiber_closed p G P)

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem familyFiber_mono (hp : p.Prime)
    (P : ∀ N : OpenN G, SylowAt G p N)
    (hP : ∀ (N M : OpenN G) (h : N ≤ M), sylowMap p G hp h (P N) = P M)
    {N M : OpenN G} (hNM : N ≤ M) :
    {g : G | QuotientGroup.mk g ∈ P N} ⊆
      {g : G | QuotientGroup.mk g ∈ P M} := by
  intro g hg
  have hmap : quotientMap G hNM (QuotientGroup.mk g) ∈
      Subgroup.map (quotientMap G hNM) (P N).toSubgroup :=
    Subgroup.mem_map_of_mem (quotientMap G hNM) hg
  rw [← hP N M hNM]
  exact hmap

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem subgroupOfFamily_image (hp : p.Prime)
    (P : ∀ N : OpenN G, SylowAt G p N)
    (hP : ∀ (N M : OpenN G) (h : N ≤ M), sylowMap p G hp h (P N) = P M)
    (N : OpenN G) :
    (subgroupOfFamily p G P).map (QuotientGroup.mk' (N : Subgroup G)) = P N := by
  apply le_antisymm
  · rintro x ⟨g, hg, rfl⟩
    exact hg N
  · intro x hx
    let D (K : OpenN G) : Set G :=
      {g | QuotientGroup.mk g ∈ P K} ∩ {g | QuotientGroup.mk g = x}
    have hclosed (K : OpenN G) : IsClosed (D K) := by
      apply (familyFiber_closed p G P K).inter
      letI : DiscreteTopology (G ⧸ (N : Subgroup G)) :=
        QuotientGroup.discreteTopology N.isOpen
      exact (isClosed_discrete ({x} : Set (G ⧸ (N : Subgroup G)))).preimage
        QuotientGroup.continuous_mk
    have hnonempty (K : OpenN G) : (D K).Nonempty := by
      let J := K ⊓ N
      have hJN : J ≤ N := inf_le_right
      have hJK : J ≤ K := inf_le_left
      have hx' : x ∈ Subgroup.map (quotientMap G hJN) (P J).toSubgroup := by
        rw [← hP J N hJN] at hx
        exact hx
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hx'
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨g, ?_, ?_⟩
      · exact familyFiber_mono p G hp P hP hJK hy
      · simpa [quotientMap] using hxy
    have hmono {K L : OpenN G} (hLK : L ≤ K) : D L ⊆ D K := by
      intro g hg
      exact ⟨familyFiber_mono p G hp P hP hLK hg.1, hg.2⟩
    have hdirected : Directed (· ⊇ ·) D := by
      intro K L
      exact ⟨K ⊓ L, hmono inf_le_left, hmono inf_le_right⟩
    letI : Nonempty (OpenN G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      D hdirected hnonempty (fun K => (hclosed K).isCompact) hclosed
    refine ⟨g, ?_, ?_⟩
    · intro K
      exact (Set.mem_iInter.mp hg K).1
    · exact (Set.mem_iInter.mp hg N).2

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem proP_image_isPGroup (H : Subgroup G)
    (hH : IsProPSubgroup p G H) (N : OpenN G) :
    IsPGroup p (H.map (QuotientGroup.mk' (N : Subgroup G))) := by
  let f : H →* (G ⧸ (N : Subgroup G)) :=
    (QuotientGroup.mk' (N : Subgroup G)).comp H.subtype
  have hopen : IsOpen (f.ker : Set H) := by
    change IsOpen {x : H | QuotientGroup.mk (x : G) = 1}
    have h : IsOpen ({1} : Set (G ⧸ (N : Subgroup G))) := by
      letI : DiscreteTopology (G ⧸ (N : Subgroup G)) :=
        QuotientGroup.discreteTopology N.isOpen
      exact isOpen_discrete _
    exact h.preimage (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hP : IsPGroup p (H ⧸ f.ker) := (hH.2 f.ker hopen).2
  have hrange : IsPGroup p f.range :=
    hP.of_equiv (QuotientGroup.quotientKerEquivRange f)
  have heq : f.range = H.map (QuotientGroup.mk' (N : Subgroup G)) := by
    ext x
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [← heq]
  exact hrange

private theorem eq_of_quotient_eq {x y : G}
    (h : ∀ N : OpenN G, (QuotientGroup.mk x : G ⧸ (N : Subgroup G)) =
      QuotientGroup.mk y) : x = y := by
  by_contra hxy
  have hne : x / y ≠ (1 : G) := by
    intro he
    exact hxy (div_eq_one.mp he)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton : IsOpen ({x / y}ᶜ : Set G))
    (Set.mem_compl_singleton_iff.mpr hne.symm)
  have hq := h N
  have hmem : x / y ∈ N := (QuotientGroup.eq_iff_div_mem).mp hq
  exact hN hmem rfl

private theorem closed_subgroup_mem_of_images (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {x : G}
    (hx : ∀ N : OpenN G, (QuotientGroup.mk x : G ⧸ (N : Subgroup G)) ∈
      H.map (QuotientGroup.mk' (N : Subgroup G))) : x ∈ H := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let D (N : OpenN G) : Set H :=
    {y | (QuotientGroup.mk (y : G) : G ⧸ (N : Subgroup G)) = QuotientGroup.mk x}
  have hclosed (N : OpenN G) : IsClosed (D N) := by
    letI : DiscreteTopology (G ⧸ (N : Subgroup G)) :=
      QuotientGroup.discreteTopology N.isOpen
    exact isClosed_eq (QuotientGroup.continuous_mk.comp continuous_subtype_val)
      continuous_const
  have hnonempty (N : OpenN G) : (D N).Nonempty := by
    obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp (hx N)
    exact ⟨⟨y, hy⟩, heq⟩
  have hmono {N M : OpenN G} (hNM : N ≤ M) : D N ⊆ D M := by
    intro y hy
    exact congrArg (quotientMap G hNM) hy
  have hdirected : Directed (· ⊇ ·) D := by
    intro N M
    exact ⟨N ⊓ M, hmono inf_le_left, hmono inf_le_right⟩
  letI : Nonempty (OpenN G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D hdirected hnonempty (fun N => (hclosed N).isCompact) hclosed
  have hxy : x = (y : G) := eq_of_quotient_eq G (fun N =>
    (Set.mem_iInter.mp hy N).symm)
  exact hxy ▸ y.property

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem quotientMap_conj (N : OpenN G) (g : G) (H : Subgroup G) :
    (Subgroup.map (MulAut.conj g).toMonoidHom H).map
      (QuotientGroup.mk' (N : Subgroup G)) =
    (H.map (QuotientGroup.mk' (N : Subgroup G))).map
      (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk z, ⟨z, hz, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(MulAut.conj g) z, ⟨z, hz, rfl⟩, by simp⟩

private theorem map_conj_hom {A B : Type*} [Group A] [Group B]
    (f : A →* B) (g : A) (H : Subgroup A) :
    (H.map (MulAut.conj g).toMonoidHom).map f =
      (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, ⟨z, hz, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(MulAut.conj g) z, ⟨z, hz, rfl⟩, by simp⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem quotientMap_image {N M : OpenN G} (h : N ≤ M) (H : Subgroup G) :
    (H.map (QuotientGroup.mk' (N : Subgroup G))).map (quotientMap G h) =
      H.map (QuotientGroup.mk' (M : Subgroup G)) := by
  rw [Subgroup.map_map]
  congr 1

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem quotient_conj_le_mono {N M : OpenN G} (h : N ≤ M)
    (H S : Subgroup G) (g : G)
    (hle : H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
      (S.map (QuotientGroup.mk' (N : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom) :
    H.map (QuotientGroup.mk' (M : Subgroup G)) ≤
      (S.map (QuotientGroup.mk' (M : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
  calc
    H.map (QuotientGroup.mk' (M : Subgroup G)) =
        (H.map (QuotientGroup.mk' (N : Subgroup G))).map (quotientMap G h) :=
      (quotientMap_image G h H).symm
    _ ≤ ((S.map (QuotientGroup.mk' (N : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom).map (quotientMap G h) :=
      Subgroup.map_mono hle
    _ = (S.map (QuotientGroup.mk' (M : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
      rw [map_conj_hom, quotientMap_image]
      rfl

private def isSylowOf_toSylow {Q : Type*} [Group Q] {K : Subgroup Q}
    (hK : IsSylowOf p K) : Sylow p Q :=
  ⟨K, hK.1, fun hL hKL => (hK.2 _ hL hKL).symm⟩

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem finite_conjugator_nonempty (hp : p.Prime)
    (S H : Subgroup G) (hS : IsPSylowSubgroup p G S)
    (hHp : ∀ N : OpenN G,
      IsPGroup p (H.map (QuotientGroup.mk' (N : Subgroup G))))
    (N : OpenN G) :
    ∃ g : G, H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
      (S.map (QuotientGroup.mk' (N : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
  letI : Fact p.Prime := ⟨hp⟩
  let PS : Sylow p (G ⧸ (N : Subgroup G)) :=
    isSylowOf_toSylow p (hS.2 _ N.isOpen)
  obtain ⟨Q, hHQ⟩ := (hHp N).exists_le_sylow
  obtain ⟨q, hq⟩ := MulAction.exists_smul_eq (G ⧸ (N : Subgroup G)) PS Q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, ?_⟩
  change H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
    (((QuotientGroup.mk g : G ⧸ (N : Subgroup G)) • PS) :
      Sylow p (G ⧸ (N : Subgroup G))).toSubgroup
  rw [hq]
  exact hHQ

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem conjugator_exists_all_quotients (hp : p.Prime)
    (S H : Subgroup G) (hS : IsPSylowSubgroup p G S)
    (hHp : ∀ N : OpenN G,
      IsPGroup p (H.map (QuotientGroup.mk' (N : Subgroup G)))) :
    ∃ g : G, ∀ N : OpenN G,
      H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
        (S.map (QuotientGroup.mk' (N : Subgroup G))).map
          (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
  let C (N : OpenN G) : Set G :=
    {g | H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
      (S.map (QuotientGroup.mk' (N : Subgroup G))).map
        (MulAut.conj (QuotientGroup.mk g)).toMonoidHom}
  have hclosed (N : OpenN G) : IsClosed (C N) := by
    letI : DiscreteTopology (G ⧸ (N : Subgroup G)) :=
      QuotientGroup.discreteTopology N.isOpen
    exact (isClosed_discrete {q : G ⧸ (N : Subgroup G) |
      H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
        (S.map (QuotientGroup.mk' (N : Subgroup G))).map
          (MulAut.conj q).toMonoidHom}).preimage QuotientGroup.continuous_mk
  have hnonempty (N : OpenN G) : (C N).Nonempty :=
    finite_conjugator_nonempty p G hp S H hS hHp N
  have hmono {N M : OpenN G} (hNM : N ≤ M) : C N ⊆ C M := by
    intro g hg
    exact quotient_conj_le_mono G hNM H S g hg
  have hdirected : Directed (· ⊇ ·) C := by
    intro N M
    exact ⟨N ⊓ M, hmono inf_le_left, hmono inf_le_right⟩
  letI : Nonempty (OpenN G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdirected hnonempty (fun N => (hclosed N).isCompact) hclosed
  exact ⟨g, Set.mem_iInter.mp hg⟩

private theorem subgroup_le_conj_of_quotients (S H : Subgroup G)
    (hS : IsClosed (S : Set G)) (g : G)
    (hN : ∀ N : OpenN G,
      H.map (QuotientGroup.mk' (N : Subgroup G)) ≤
        (S.map (QuotientGroup.mk' (N : Subgroup G))).map
          (MulAut.conj (QuotientGroup.mk g)).toMonoidHom) :
    H ≤ S.map (MulAut.conj g).toMonoidHom := by
  intro x hx
  rw [Subgroup.mem_map_equiv]
  apply closed_subgroup_mem_of_images G S hS
  intro N
  have hqx : (QuotientGroup.mk x : G ⧸ (N : Subgroup G)) ∈
      H.map (QuotientGroup.mk' (N : Subgroup G)) :=
    Subgroup.mem_map_of_mem (QuotientGroup.mk' _) hx
  have hconj := hN N hqx
  rw [Subgroup.mem_map_equiv] at hconj
  simpa only [map_mul, map_inv, MulAut.conj_symm_apply, MulAut.conj_apply] using hconj

omit [TotallyDisconnectedSpace G] in
private theorem sylow_conj (S : Subgroup G)
    (hS : IsPSylowSubgroup p G S) (g : G) :
    IsPSylowSubgroup p G (S.map (MulAut.conj g).toMonoidHom) := by
  constructor
  · rw [Subgroup.coe_map]
    have hc : Continuous ((MulAut.conj g).toMonoidHom : G → G) := by
      convert IsTopologicalGroup.continuous_conj g using 1
    exact ((hS.1.isCompact).image hc).isClosed
  · intro N _ hN
    let U : OpenN G := ⟨⟨N, hN⟩, inferInstance⟩
    let P : Sylow p (G ⧸ (U : Subgroup G)) :=
      isSylowOf_toSylow p (hS.2 _ hN)
    have heq : (Subgroup.map (MulAut.conj g).toMonoidHom S).map
        (QuotientGroup.mk' (U : Subgroup G)) =
        (((QuotientGroup.mk g : G ⧸ (U : Subgroup G)) • P) :
          Sylow p (G ⧸ (U : Subgroup G))).toSubgroup := by
      rw [quotientMap_conj]
      rfl
    change IsSylowOf p ((Subgroup.map (MulAut.conj g).toMonoidHom S).map
      (QuotientGroup.mk' (U : Subgroup G)))
    rw [heq]
    exact ⟨((QuotientGroup.mk g : G ⧸ (U : Subgroup G)) • P).isPGroup',
      fun L hL hPL => (((QuotientGroup.mk g : G ⧸ (U : Subgroup G)) • P).is_maximal'
        hL hPL).symm⟩

/-- **Neukirch IV.§2, Exercise 4 (a).** "For every prime number `p`, there exists a
`p`-Sylow subgroup of `G`." -/
theorem statement_a (hp : p.Prime) :
    ∃ H : Subgroup G, IsPSylowSubgroup p G H := by
  obtain ⟨P, hP⟩ := sylowFamily_exists p G hp
  refine ⟨subgroupOfFamily p G P, subgroupOfFamily_closed p G P, ?_⟩
  intro N _ hN
  let U : OpenN G := ⟨⟨N, hN⟩, inferInstance⟩
  change IsSylowOf p ((subgroupOfFamily p G P).map
    (QuotientGroup.mk' (U : Subgroup G)))
  rw [subgroupOfFamily_image p G hp P hP U]
  exact ⟨(P U).isPGroup', fun L hL hPL => ((P U).is_maximal' hL hPL).symm⟩

/-- **Neukirch IV.§2, Exercise 4 (b).** "Every pro-`p`-subgroup of `G` is contained in a
`p`-Sylow subgroup." -/
theorem statement_b (hp : p.Prime) (H : Subgroup G) (hH : IsProPSubgroup p G H) :
    ∃ S : Subgroup G, IsPSylowSubgroup p G S ∧ H ≤ S := by
  obtain ⟨S, hS⟩ := statement_a p G hp
  obtain ⟨g, hg⟩ := conjugator_exists_all_quotients p G hp S H hS
    (fun N => proP_image_isPGroup p G H hH N)
  exact ⟨S.map (MulAut.conj g).toMonoidHom,
    sylow_conj p G S hS g, subgroup_le_conj_of_quotients G S H hS.1 g hg⟩

/-- **Neukirch IV.§2, Exercise 4 (c).** "Every two `p`-Sylow subgroups of `G` are
conjugate." -/
theorem statement_c (hp : p.Prime) (H₁ H₂ : Subgroup G)
    (h₁ : IsPSylowSubgroup p G H₁) (h₂ : IsPSylowSubgroup p G H₂) :
    ∃ g : G, H₂ = Subgroup.map (MulAut.conj g).toMonoidHom H₁ := by
  obtain ⟨g, hg⟩ := conjugator_exists_all_quotients p G hp H₁ H₂ h₁
    (fun N => (h₂.2 _ N.isOpen).1)
  let T := H₁.map (MulAut.conj g).toMonoidHom
  have hT : IsPSylowSubgroup p G T := sylow_conj p G H₁ h₁ g
  have hle : H₂ ≤ T := subgroup_le_conj_of_quotients G H₁ H₂ h₁.1 g hg
  refine ⟨g, ?_⟩
  change H₂ = T
  apply le_antisymm hle
  intro x hx
  apply closed_subgroup_mem_of_images G H₂ h₂.1
  intro N
  have hxq : (QuotientGroup.mk x : G ⧸ (N : Subgroup G)) ∈
      T.map (QuotientGroup.mk' (N : Subgroup G)) :=
    Subgroup.mem_map_of_mem (QuotientGroup.mk' _) hx
  have hleN : H₂.map (QuotientGroup.mk' (N : Subgroup G)) ≤
      T.map (QuotientGroup.mk' (N : Subgroup G)) := Subgroup.map_mono hle
  have heqN := (h₂.2 (N : Subgroup G) N.isOpen).2
    (T.map (QuotientGroup.mk' (N : Subgroup G)))
    (hT.2 (N : Subgroup G) N.isOpen).1 hleN
  rwa [← heqN] at hxq

/-- **Neukirch IV.§2, Exercise 4** (all parts). "A closed subgroup `H` of a profinite group
`G` is called a `p`-Sylow subgroup of `G` if, for every open normal subgroup `N` of `G`,
the group `HN/N` is a `p`-Sylow subgroup of `G/N`. Show: (a) For every prime number `p`,
there exists a `p`-Sylow subgroup of `G`. (b) Every pro-`p`-subgroup of `G` is contained in
a `p`-Sylow subgroup. (c) Every two `p`-Sylow subgroups of `G` are conjugate." -/
theorem statement (hp : p.Prime) :
    (∃ H : Subgroup G, IsPSylowSubgroup p G H) ∧
    (∀ H : Subgroup G, IsProPSubgroup p G H →
      ∃ S : Subgroup G, IsPSylowSubgroup p G S ∧ H ≤ S) ∧
    (∀ H₁ H₂ : Subgroup G, IsPSylowSubgroup p G H₁ → IsPSylowSubgroup p G H₂ →
      ∃ g : G, H₂ = Subgroup.map (MulAut.conj g).toMonoidHom H₁) := by
  exact ⟨statement_a p G hp, fun H hH => statement_b p G hp H hH,
    fun H₁ H₂ h₁ h₂ => statement_c p G hp H₁ H₂ h₁ h₂⟩

end IV_2_ex4

end Sec2

end Neukirch_ANT_IV_2_Ex4
