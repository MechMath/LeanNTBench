/- @problem
id:          NT-0282
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/292
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace Neukirch_ANT_IV_2_Ex6




namespace Sec2

open Filter Topology

namespace IV_2_ex6

variable (I : Type*) [Preorder I] [IsDirected I (· ≤ ·)]
variable (G : I → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]
variable (φ : ∀ i j, i ≤ j → G j →ₜ* G i)

/-- The projective limit `G = lim_i G_i`, realized concretely as the subgroup of
`Π i, G i` of families compatible under the transition maps `φ`. -/
def limitSubgroup : Subgroup (Π i, G i) where
  carrier := {x | ∀ (i j : I) (h : i ≤ j), φ i j h (x j) = x i}
  one_mem' := by intro i j h; simp
  mul_mem' := fun {a b} ha hb => by
    intro i j h
    simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h]
  inv_mem' := fun {a} ha => by
    intro i j h
    simp only [Pi.inv_apply, map_inv, ha i j h]

/-- The transition map `φ i j h : G j → G i` descends to the topological abelianizations
`G_j^ab = G_j / closure [G_j, G_j] → G_i^ab` (§1 Exercise 5: `(-)^ab` is the maximal
abelian Hausdorff quotient), since a continuous homomorphism maps the closure of the
commutator subgroup into the closure of the commutator subgroup. -/
def abTransition (i j : I) (h : i ≤ j) :
    TopologicalAbelianization (G j) →* TopologicalAbelianization (G i) :=
  QuotientGroup.map _ _ (φ i j h).toMonoidHom (by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [← Subgroup.map_le_iff_le_comap]
      refine le_trans ?_ (Subgroup.le_topologicalClosure _)
      calc Subgroup.map (φ i j h).toMonoidHom (commutator (G j))
          = ⁅Subgroup.map (φ i j h).toMonoidHom ⊤, Subgroup.map (φ i j h).toMonoidHom ⊤⁆ :=
            Subgroup.map_commutator ⊤ ⊤ _
        _ ≤ ⁅(⊤ : Subgroup (G i)), (⊤ : Subgroup (G i))⁆ :=
            Subgroup.commutator_mono le_top le_top
        _ = commutator (G i) := rfl
    · exact (Subgroup.isClosed_topologicalClosure _).preimage (map_continuous (φ i j h)))

/-- The projective limit `lim_i G_i^ab` of the topological abelianizations, realized
concretely as the subgroup of `Π i, G_i^ab` of families compatible under the descended
transition maps. -/
def limitAbSubgroup : Subgroup (Π i, TopologicalAbelianization (G i)) where
  carrier := {y | ∀ (i j : I) (h : i ≤ j), abTransition I G φ i j h (y j) = y i}
  one_mem' := by intro i j h; simp
  mul_mem' := fun {a b} ha hb => by
    intro i j h
    simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h]
  inv_mem' := fun {a} ha => by
    intro i j h
    simp only [Pi.inv_apply, map_inv, ha i j h]

omit [IsDirected I (· ≤ ·)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem limitSubgroup_isClosed :
    IsClosed (limitSubgroup I G φ : Set (Π i, G i)) := by
  change IsClosed {x : Π i, G i | ∀ (i j : I) (h : i ≤ j), φ i j h (x j) = x i}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((map_continuous (φ i j h)).comp (continuous_apply j)) (continuous_apply i)

omit [IsDirected I (· ≤ ·)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem limitSubgroup_compactSpace : CompactSpace (limitSubgroup I G φ) := by
  exact isCompact_iff_compactSpace.mp (limitSubgroup_isClosed I G φ).isCompact

private def rawMap : limitSubgroup I G φ →* limitAbSubgroup I G φ where
  toFun x := ⟨fun i => QuotientGroup.mk (x.1 i), by
    intro i j h
    change abTransition I G φ i j h (QuotientGroup.mk (x.1 j)) = QuotientGroup.mk (x.1 i)
    rw [abTransition, QuotientGroup.map_mk]
    exact congrArg QuotientGroup.mk (x.2 i j h)⟩
  map_one' := by
    apply Subtype.ext
    funext i
    rfl
  map_mul' x y := by
    apply Subtype.ext
    funext i
    exact map_mul (QuotientGroup.mk' _) (x.1 i) (y.1 i)

omit [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem rawMap_surjective [Nonempty I]
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x) :
    Function.Surjective (rawMap I G φ) := by
  classical
  intro y
  let C (j : I) : Set (∀ i, G i) :=
    {x | (∀ i (h : i ≤ j), φ i j h (x j) = x i) ∧
      QuotientGroup.mk (x j) = (y.1 j : TopologicalAbelianization (G j))}
  have hCclosed (j : I) : IsClosed (C j) := by
    change IsClosed ({x : ∀ i, G i | ∀ i (h : i ≤ j), φ i j h (x j) = x i} ∩
      {x : ∀ i, G i | QuotientGroup.mk (x j) = (y.1 j : TopologicalAbelianization (G j))})
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun h =>
        isClosed_eq ((map_continuous (φ i j h)).comp (continuous_apply j)) (continuous_apply i)
    · letI : IsClosed ((commutator (G j)).topologicalClosure : Set (G j)) :=
        Subgroup.isClosed_topologicalClosure _
      exact isClosed_eq (QuotientGroup.continuous_mk.comp (continuous_apply j)) continuous_const
  have hCnonempty (j : I) : (C j).Nonempty := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (y.1 j)
    let x (i : I) : G i := if hij : i ≤ j then φ i j hij z else 1
    refine ⟨x, ?_, ?_⟩
    · intro i hij
      dsimp [x]
      rw [dif_pos le_rfl, hφ_id, dif_pos hij]
    · simpa [x, hφ_id] using hz
  have hCmono {j k : I} (hjk : j ≤ k) : C k ⊆ C j := by
    intro x hx
    refine ⟨?_, ?_⟩
    · intro i hij
      calc
        φ i j hij (x j) = φ i j hij (φ j k hjk (x k)) := by rw [hx.1 j hjk]
        _ = φ i k (hij.trans hjk) (x k) := hφ_comp i j k hij hjk (x k)
        _ = x i := hx.1 i (hij.trans hjk)
    · have hq : QuotientGroup.mk (x j) =
          abTransition I G φ j k hjk (QuotientGroup.mk (x k)) := by
        rw [abTransition, QuotientGroup.map_mk]
        exact congrArg QuotientGroup.mk (hx.1 j hjk).symm
      calc
        QuotientGroup.mk (x j) =
            abTransition I G φ j k hjk (QuotientGroup.mk (x k)) := hq
        _ = abTransition I G φ j k hjk (y.1 k) := by rw [hx.2]
        _ = y.1 j := y.2 j k hjk
  have hCdirected : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, hCmono hik, hCmono hjk⟩
  have hCcompact (j : I) : IsCompact (C j) := (hCclosed j).isCompact
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hCdirected hCnonempty hCcompact hCclosed
  have hxC (j : I) : x ∈ C j := Set.mem_iInter.mp hx j
  let x' : limitSubgroup I G φ := ⟨x, by
    intro i j hij
    exact (hxC j).1 i hij⟩
  refine ⟨x', ?_⟩
  apply Subtype.ext
  funext i
  exact (hxC i).2

omit [IsDirected I (· ≤ ·)] [∀ i, CompactSpace (G i)]
  [∀ i, T2Space (G i)] [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem rawMap_continuous : Continuous (rawMap I G φ) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  exact (QuotientGroup.continuous_mk.comp (continuous_apply i)).comp continuous_subtype_val

omit [IsDirected I (· ≤ ·)] [∀ i, CompactSpace (G i)]
  [∀ i, T2Space (G i)] [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem commutatorClosure_le_rawMap_ker :
    (commutator (limitSubgroup I G φ)).topologicalClosure ≤ (rawMap I G φ).ker := by
  letI (i : I) : IsClosed ((commutator (G i)).topologicalClosure : Set (G i)) :=
    Subgroup.isClosed_topologicalClosure _
  letI (i : I) : T2Space (TopologicalAbelianization (G i)) := inferInstance
  haveI : T2Space (limitAbSubgroup I G φ) := inferInstance
  have hker : IsClosed ((rawMap I G φ).ker : Set (limitSubgroup I G φ)) := by
    change IsClosed {x | rawMap I G φ x = 1}
    exact isClosed_singleton.preimage (rawMap_continuous I G φ)
  refine Subgroup.topologicalClosure_minimal _ ?_ hker
  intro x hx
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  funext i
  let p : limitSubgroup I G φ →* G i :=
    (Pi.evalMonoidHom _ i).comp (limitSubgroup I G φ).subtype
  letI : CommGroup (TopologicalAbelianization (G i)) := inferInstance
  have hi := Abelianization.commutator_subset_ker
    ((QuotientGroup.mk' ((commutator (G i)).topologicalClosure)).comp p) hx
  exact hi

private theorem finite_antitone_stabilizes {F : Type*} [Finite F] [Nonempty I]
    (s : I → Set F) (hs : Antitone s) : ∃ j, s j = ⋂ i, s i := by
  classical
  have ha (a : F) : ∀ᶠ j in atTop, (a ∈ s j ↔ a ∈ ⋂ i, s i) := by
    by_cases h : a ∈ ⋂ i, s i
    · filter_upwards with j
      exact iff_of_true (Set.mem_iInter.mp h j) h
    · obtain ⟨j, hj⟩ : ∃ j, a ∉ s j := by
        simpa only [Set.mem_iInter, not_forall] using h
      filter_upwards [eventually_ge_atTop j] with k hjk
      exact iff_of_false (fun hk => hj (hs hjk hk)) h
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr ha)
  exact ⟨j, Set.ext fun a => hj j le_rfl a⟩

omit [∀ i, IsTopologicalGroup (G i)] [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem finiteQuotient_stage_image
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x)
    (i : I) {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (q : G i →ₜ* Q) :
    ∃ j : I, ∃ hij : i ≤ j,
      Set.range (fun z : G j => q (φ i j hij z)) =
        Set.range (fun x : limitSubgroup I G φ => q (x.1 i)) := by
  classical
  let J := {j : I // i ≤ j}
  letI : Nonempty J := ⟨⟨i, le_rfl⟩⟩
  letI : IsDirected J (· ≤ ·) := ⟨fun a b => by
    obtain ⟨k, hak, hbk⟩ := directed_of (· ≤ ·) a.1 b.1
    exact ⟨⟨k, a.2.trans hak⟩, hak, hbk⟩⟩
  let s (j : J) : Set Q := Set.range fun z : G j.1 => q (φ i j.1 j.2 z)
  have hs : Antitone s := by
    intro j k hjk a ha
    obtain ⟨z, rfl⟩ := ha
    exact ⟨φ j.1 k.1 hjk z, by
      exact congrArg q (hφ_comp i j.1 k.1 j.2 hjk z)⟩
  obtain ⟨j, hj⟩ := finite_antitone_stabilizes J s hs
  refine ⟨j.1, j.2, Set.ext fun a => ?_⟩
  constructor
  · intro ha
    have haAll : ∀ k : J, a ∈ s k := by
      have : a ∈ ⋂ k, s k := hj ▸ ha
      exact Set.mem_iInter.mp this
    let C (k : J) : Set (∀ l, G l) :=
      {x | (∀ l (hlk : l ≤ k.1), φ l k.1 hlk (x k.1) = x l) ∧
        q (φ i k.1 k.2 (x k.1)) = a}
    have hCclosed (k : J) : IsClosed (C k) := by
      change IsClosed ({x : ∀ l, G l |
        ∀ l (hlk : l ≤ k.1), φ l k.1 hlk (x k.1) = x l} ∩
        {x : ∀ l, G l | q (φ i k.1 k.2 (x k.1)) = a})
      apply IsClosed.inter
      · simp only [Set.setOf_forall]
        exact isClosed_iInter fun l => isClosed_iInter fun hlk =>
          isClosed_eq ((map_continuous (φ l k.1 hlk)).comp (continuous_apply k.1))
            (continuous_apply l)
      · exact isClosed_eq ((map_continuous q).comp
          ((map_continuous (φ i k.1 k.2)).comp (continuous_apply k.1))) continuous_const
    have hCnonempty (k : J) : (C k).Nonempty := by
      obtain ⟨z, hz⟩ := haAll k
      let x (l : I) : G l := if hlk : l ≤ k.1 then φ l k.1 hlk z else 1
      refine ⟨x, ?_, ?_⟩
      · intro l hlk
        dsimp [x]
        rw [dif_pos le_rfl, hφ_id, dif_pos hlk]
      · simpa [x, hφ_id] using hz
    have hCmono {k l : J} (hkl : k ≤ l) : C l ⊆ C k := by
      intro x hx
      refine ⟨?_, ?_⟩
      · intro m hmk
        calc
          φ m k.1 hmk (x k.1) = φ m k.1 hmk (φ k.1 l.1 hkl (x l.1)) := by
            rw [hx.1 k.1 hkl]
          _ = φ m l.1 (hmk.trans hkl) (x l.1) := hφ_comp m k.1 l.1 hmk hkl (x l.1)
          _ = x m := hx.1 m (hmk.trans hkl)
      · calc
          q (φ i k.1 k.2 (x k.1)) =
              q (φ i k.1 k.2 (φ k.1 l.1 hkl (x l.1))) := by rw [hx.1 k.1 hkl]
          _ = q (φ i l.1 l.2 (x l.1)) := congrArg q (hφ_comp i k.1 l.1 k.2 hkl (x l.1))
          _ = a := hx.2
    have hCdirected : Directed (· ⊇ ·) C := by
      intro k l
      obtain ⟨m, hkm, hlm⟩ := directed_of (· ≤ ·) k l
      exact ⟨m, hCmono hkm, hCmono hlm⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hCdirected hCnonempty (fun k => (hCclosed k).isCompact) hCclosed
    have hxC (k : J) : x ∈ C k := Set.mem_iInter.mp hx k
    let x' : limitSubgroup I G φ := ⟨x, by
      intro l k hlk
      obtain ⟨m, hkm, him⟩ := directed_of (· ≤ ·) k i
      calc
        φ l k hlk (x k) = φ l k hlk (φ k m hkm (x m)) := by
          rw [(hxC ⟨m, him⟩).1 k hkm]
        _ = φ l m (hlk.trans hkm) (x m) := hφ_comp l k m hlk hkm (x m)
        _ = x l := (hxC ⟨m, him⟩).1 l (hlk.trans hkm)⟩
    refine ⟨x', ?_⟩
    have hi := (hxC ⟨i, le_rfl⟩).2
    simpa [hφ_id] using hi
  · rintro ⟨x, rfl⟩
    exact ⟨x.1 j.1, by
      exact congrArg q (x.2 i j.1 j.2)⟩

omit [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem finiteQuotient_commutator_image
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x)
    (x : limitSubgroup I G φ)
    (hx : ∀ j, x.1 j ∈ (commutator (G j)).topologicalClosure)
    (i : I) {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (q : G i →ₜ* Q) :
    ∃ c : limitSubgroup I G φ, c ∈ commutator (limitSubgroup I G φ) ∧
      q (c.1 i) = q (x.1 i) := by
  obtain ⟨j, hij, hstage⟩ := finiteQuotient_stage_image I G φ hφ_id hφ_comp i q
  let ψ : G j →ₜ* Q := q.comp (φ i j hij)
  let p : limitSubgroup I G φ →* G i :=
    (Pi.evalMonoidHom _ i).comp (limitSubgroup I G φ).subtype
  let f : limitSubgroup I G φ →* Q := q.toMonoidHom.comp p
  have hψf : ψ.toMonoidHom.range = f.range := by
    apply SetLike.coe_injective
    simpa only [MonoidHom.coe_range, ψ, f, p, MonoidHom.coe_comp, Function.comp_apply]
      using hstage
  have hclosed : IsClosed (((⁅ψ.toMonoidHom.range, ψ.toMonoidHom.range⁆).comap
      ψ.toMonoidHom) : Set (G j)) := by
    change IsClosed (ψ ⁻¹' (⁅ψ.toMonoidHom.range, ψ.toMonoidHom.range⁆ : Subgroup Q))
    exact (isClosed_discrete _).preimage (map_continuous ψ)
  have hle : (commutator (G j)).topologicalClosure ≤
      (⁅ψ.toMonoidHom.range, ψ.toMonoidHom.range⁆).comap ψ.toMonoidHom := by
    apply Subgroup.topologicalClosure_minimal _ _ hclosed
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_of_eq (map_commutator_eq (G := G j) ψ.toMonoidHom)
  have hψ : ψ (x.1 j) ∈ ⁅ψ.toMonoidHom.range, ψ.toMonoidHom.range⁆ :=
    hle (hx j)
  rw [hψf, ← map_commutator_eq (G := limitSubgroup I G φ) f] at hψ
  obtain ⟨c, hc, hcf⟩ := hψ
  refine ⟨c, hc, ?_⟩
  calc
    q (c.1 i) = f c := rfl
    _ = ψ (x.1 j) := hcf
    _ = q (x.1 i) := congrArg q (x.2 i j hij)

omit [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
  [∀ i, T2Space (G i)] [∀ i, TotallyDisconnectedSpace (G i)] in
private theorem limit_nhds_single_coordinate [Nonempty I] (x : limitSubgroup I G φ)
    (U : Set (limitSubgroup I G φ)) (hU : U ∈ 𝓝 x) :
    ∃ j : I, ∃ V : Set (G j), V ∈ 𝓝 (x.1 j) ∧
      {z : limitSubgroup I G φ | z.1 j ∈ V} ⊆ U := by
  classical
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ x U).mp hU
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨S, t, ht, htW⟩ := hW
  have hbound : ∃ j : I, ∀ i ∈ S, i ≤ j := by
    clear htW ht hWU W t U hU x
    induction S using Finset.induction with
    | empty => exact ⟨Classical.arbitrary I, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      refine ⟨k, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hls
      · exact hik
      · exact (hj l hls).trans hjk
  obtain ⟨j, hj⟩ := hbound
  let V : Set (G j) := ⋂ i : S, (φ i.1 j (hj i.1 i.2)) ⁻¹' t i.1
  have hV : V ∈ 𝓝 (x.1 j) := by
    dsimp [V]
    apply Filter.iInter_mem.mpr
    intro i
    have hxi : φ i.1 j (hj i.1 i.2) (x.1 j) = x.1 i.1 := x.2 i.1 j (hj i.1 i.2)
    exact (map_continuous (φ i.1 j (hj i.1 i.2))).continuousAt
      (hxi.symm ▸ ht i.1)
  refine ⟨j, V, hV, ?_⟩
  intro z hz
  apply hWU
  apply htW
  intro i hi
  have hzi := z.2 i j (hj i hi)
  exact hzi ▸ (Set.mem_iInter.mp hz ⟨i, hi⟩)

private theorem rawMap_ker_le_commutatorClosure [Nonempty I]
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x) :
    (rawMap I G φ).ker ≤ (commutator (limitSubgroup I G φ)).topologicalClosure := by
  intro x hx
  change x ∈ closure (commutator (limitSubgroup I G φ) : Set (limitSubgroup I G φ))
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨j, V, hV, hVU⟩ := limit_nhds_single_coordinate I G φ x U hU
  let V' : Set (G j) := {g | g * x.1 j ∈ V}
  have hV' : V' ∈ 𝓝 (1 : G j) := by
    have hc : Continuous (fun g : G j => g * x.1 j) := continuous_id.mul continuous_const
    exact hc.continuousAt (by simpa [V'] using hV)
  obtain ⟨W, hWV, hWopen, hWone⟩ := mem_nhds_iff.mp hV'
  obtain ⟨N, hNW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hWopen hWone
  letI : (N.toSubgroup).Normal := N.isNormal'
  letI : Finite (G j ⧸ N.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen
  letI : DiscreteTopology (G j ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen
  let q : G j →ₜ* (G j ⧸ N.toSubgroup) :=
    ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩
  have hxcoord (i : I) : x.1 i ∈ (commutator (G i)).topologicalClosure := by
    have hi := congrArg (fun z : limitAbSubgroup I G φ => z.1 i)
      (MonoidHom.mem_ker.mp hx)
    change QuotientGroup.mk (x.1 i) = 1 at hi
    exact (QuotientGroup.eq_one_iff (x.1 i)).mp hi
  obtain ⟨c, hc, hq⟩ := finiteQuotient_commutator_image I G φ hφ_id hφ_comp
    x hxcoord j q
  have hdiff : c.1 j / x.1 j ∈ N.toSubgroup :=
    QuotientGroup.eq_iff_div_mem.mp hq
  have hcV : c.1 j ∈ V := by
    have hcW : c.1 j / x.1 j ∈ W := hNW hdiff
    have hcV' : c.1 j / x.1 j ∈ V' := hWV hcW
    simpa [V', div_eq_mul_inv, mul_assoc] using hcV'
  exact ⟨c, hVU hcV, hc⟩

/-- **Neukirch IV.§2, Exercise 6.** "If `{G_i}` is a projective system of profinite groups
and `G = lim_i G_i`, then `G^ab = lim_i G_i^ab` (see §1, exercise 5)."

Here `(-)^ab` is the maximal abelian Hausdorff quotient (quotient by the closure of the
commutator subgroup, Mathlib's `TopologicalAbelianization`), the projective system runs
over a directed preorder with transition maps `φ` satisfying the system identities, and
the identification is the isomorphism of topological groups induced by the projections:
`e` sends the class of `x = (x_i)_i ∈ G ⊆ Π_i G_i` to the family of the classes of the
`x_i`. -/
theorem statement
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x) :
    ∃ e : TopologicalAbelianization (limitSubgroup I G φ) ≃ₜ* limitAbSubgroup I G φ,
      ∀ (x : limitSubgroup I G φ) (i : I),
        (e (QuotientGroup.mk x) : Π i, TopologicalAbelianization (G i)) i =
          QuotientGroup.mk ((x : Π i, G i) i) := by
  let L := limitSubgroup I G φ
  let f := rawMap I G φ
  have hsurj : Function.Surjective f := by
    by_cases hI : Nonempty I
    · letI := hI
      exact rawMap_surjective I G φ hφ_id hφ_comp
    · letI : IsEmpty I := not_nonempty_iff.mp hI
      intro y
      exact ⟨1, Subsingleton.elim _ _⟩
  have hker : (commutator L).topologicalClosure = f.ker := by
    apply le_antisymm
    · exact commutatorClosure_le_rawMap_ker I G φ
    · by_cases hI : Nonempty I
      · letI := hI
        exact rawMap_ker_le_commutatorClosure I G φ hφ_id hφ_comp
      · letI : IsEmpty I := not_nonempty_iff.mp hI
        intro x hx
        have hx1 : x = 1 := Subsingleton.elim _ _
        rw [hx1]
        exact Subgroup.one_mem _
  let e : TopologicalAbelianization L ≃* limitAbSubgroup I G φ :=
    QuotientGroup.liftEquiv (commutator L).topologicalClosure hsurj hker
  have hcont : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk (commutator L).topologicalClosure).continuous_iff.mpr
    exact rawMap_continuous I G φ
  letI : CompactSpace L := limitSubgroup_compactSpace I G φ
  letI (i : I) : IsClosed ((commutator (G i)).topologicalClosure : Set (G i)) :=
    Subgroup.isClosed_topologicalClosure _
  haveI : T2Space (limitAbSubgroup I G φ) := inferInstance
  have he : IsHomeomorph e :=
    (isHomeomorph_iff_continuous_bijective).mpr ⟨hcont, e.bijective⟩
  refine ⟨e.toContinuousMulEquiv (fun s => (he.homeomorph e).isOpen_preimage), ?_⟩
  intro x i
  rfl

end IV_2_ex6

end Sec2

end Neukirch_ANT_IV_2_Ex6
