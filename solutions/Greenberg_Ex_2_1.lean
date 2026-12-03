/- @problem
id:          NT-0209
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_1.lean
status:      in-review
targets:     ex_2_1_a, ex_2_1_b, ex_2_1_c, ex_2_1_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/219
upstream:
reviewed_by:
defects:
-/
import Common.Iwasawa.PPrimaryDual

set_option autoImplicit false

namespace Greenberg_Ex_2_1
namespace Greenberg.IwasawaBenchmark
open scoped Topology

abbrev QpZp (p : ℕ) [Fact p.Prime] := LeanNTBench.Iwasawa.QpZp p
open LeanNTBench.Iwasawa (PPrimaryDual IsProPAddGroup)

private theorem dual_discrete_of_compact {p : ℕ} [Fact p.Prime]
    (X : Type) [AddCommGroup X] [TopologicalSpace X] [CompactSpace X] :
    DiscreteTopology (PPrimaryDual p X) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have ho : IsOpen ({0} : Set (QpZp p)) := isOpen_discrete _
  have h : IsOpen {f : PPrimaryDual p X | Set.MapsTo f Set.univ {0}} := by
    exact isOpen_induced (ContinuousMap.isOpen_setOf_mapsTo isCompact_univ ho)
  convert h using 1
  ext f
  simp only [Set.mem_setOf_eq, Set.mapsTo_univ_iff]
  constructor
  · intro hf
    have hf' : f = 0 := by simpa using hf
    subst f
    intro x
    simp
  · intro hf
    apply ContinuousAddMonoidHom.ext
    intro x
    exact Set.mem_singleton_iff.mp (hf x)

private theorem dual_p_primary_of_pro_p {p : ℕ} [Fact p.Prime]
    (X : Type) [AddCommGroup X] [TopologicalSpace X]
    (hX : IsProPAddGroup p X) (f : PPrimaryDual p X) :
    ∃ n : ℕ, (p ^ n : ℤ) • f = 0 := by
  letI : IsTopologicalAddGroup X := hX.topologicalGroup
  let U : OpenAddSubgroup X :=
    { f.toAddMonoidHom.ker with
      isOpen' := by
        change IsOpen (f ⁻¹' ({0} : Set (QpZp p)))
        exact (isOpen_discrete _).preimage f.continuous }
  haveI : Finite (X ⧸ U.toAddSubgroup) := (hX.finite_quotients U).1
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp (hX.finite_quotients U).2
  change Nat.card (X ⧸ U.toAddSubgroup) = p ^ n at hcard
  refine ⟨n, ?_⟩
  apply ContinuousAddMonoidHom.ext
  intro x
  have hq : (p ^ n : ℕ) • ((QuotientAddGroup.mk' U.toAddSubgroup) x) = 0 := by
    simpa only [hcard] using
      (card_nsmul_eq_zero' (x := (QuotientAddGroup.mk' U.toAddSubgroup) x))
  have hx : (p ^ n : ℕ) • x ∈ U.toAddSubgroup := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    simpa only [map_nsmul] using hq
  have hx' : f ((p ^ n : ℕ) • x) = 0 := hx
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ContinuousAddMonoidHom.nsmul_apply]
  simpa only [map_nsmul] using hx'

/-- **Exercise 2.1(b).** The actual compact-open dual of a pro-p abelian
 group is discrete and p-primary. Its topology is not an arbitrary input. -/
theorem ex_2_1_b {p : ℕ} [Fact p.Prime] (X : Type) [AddCommGroup X]
    [TopologicalSpace X] (hX : IsProPAddGroup p X) :
    DiscreteTopology (PPrimaryDual p X) ∧
      (∀ x : PPrimaryDual p X, ∃ n : ℕ, (p ^ n : ℤ) • x = 0) := by
  letI : CompactSpace X := hX.compact
  exact ⟨dual_discrete_of_compact X, dual_p_primary_of_pro_p X hX⟩

private theorem dual_totally_disconnected {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] :
    TotallyDisconnectedSpace (PPrimaryDual p A) := by
  haveI : TotallyDisconnectedSpace (QpZp p) := inferInstance
  haveI : TotallyDisconnectedSpace (A → QpZp p) := inferInstance
  exact (ContinuousAddMonoidHom.isClosedEmbedding_coe
    (A := A) (B := QpZp p)).isEmbedding
    |>.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)

-- Finite torsion-layer calculations used in the proof of Greenberg's Theorem 2.6.
namespace FiniteLayer

open scoped Classical
variable (p : ℕ) [Fact p.Prime]

private theorem range_eq_subring :
    (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup =
      (PadicInt.subring p).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

noncomputable def j (n : ℕ) : ℤ_[p] →+ QpZp p where
  toFun z := QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' a b := by
    simp only [PadicInt.coe_add, mul_add]
    rfl

theorem j_torsion (n : ℕ) (z : ℤ_[p]) : (p ^ n) • j p n z = 0 := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (p ^ n) • (QuotientAddGroup.mk _ : QpZp p) = 0
  rw [← QuotientAddGroup.mk_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [range_eq_subring p]
  change ((p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))) ∈
    (PadicInt.subring p).toAddSubgroup
  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  have heq : (p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) = z := by
    rw [nsmul_eq_mul]
    field_simp [hp]
  rw [heq]
  exact z.property

private theorem j_eq_zero_iff (n : ℕ) (z : ℤ_[p]) :
    j p n z = 0 ↔ PadicInt.toZModPow n z = 0 := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (QuotientAddGroup.mk _ : QpZp p) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rw [range_eq_subring p]
  change ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ ≤ 1 ↔ _
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hnorm : ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ =
      ‖z‖ / ((p : ℝ) ^ (-(n : ℤ))) := by
    rw [norm_mul, norm_inv, Nat.cast_pow, Padic.norm_p_pow]
    simp only [PadicInt.norm_def, div_eq_mul_inv]
    ring
  rw [hnorm, div_le_iff₀ hp, one_mul, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

noncomputable def T (n : ℕ) : AddSubgroup (QpZp p) :=
  (nsmulAddMonoidHom (p ^ n)).ker

theorem j_surj_T (n : ℕ) (q : QpZp p) (hq : q ∈ T p n) :
    ∃ z : ℤ_[p], j p n z = q := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    have hq' : (p ^ n) • (QuotientAddGroup.mk x : QpZp p) = 0 := hq
    rw [← QuotientAddGroup.mk_nsmul] at hq'
    have hz : (p ^ n) • x ∈ (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hq'
    have hz' : (p ^ n) • x ∈ (PadicInt.subring p).toAddSubgroup := by
      rw [← range_eq_subring p]
      exact hz
    let z : ℤ_[p] := ⟨(p ^ n) • x, hz'⟩
    refine ⟨z, ?_⟩
    change (QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((p ^ n) • x)) : QpZp p) =
      QuotientAddGroup.mk x
    have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
    congr 1
    rw [nsmul_eq_mul]
    field_simp [hp]

private noncomputable def jT (n : ℕ) : ℤ_[p] →+ ↥(T p n) :=
  (j p n).codRestrict _ (fun z => j_torsion p n z)

private theorem jT_ker (n : ℕ) :
    (jT p n).ker = (PadicInt.toZModPow n).toAddMonoidHom.ker := by
  ext z
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro h
    exact (j_eq_zero_iff p n z).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (j_eq_zero_iff p n z).mpr h

private theorem zmod_surj (n : ℕ) :
    Function.Surjective (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [map_natCast, ZMod.natCast_zmod_val]

theorem T_card (n : ℕ) : Nat.card (T p n) = p ^ n := by
  let f : ℤ_[p] →+ ZMod (p ^ n) := (PadicInt.toZModPow n).toAddMonoidHom
  have hj : Function.Surjective (jT p n) := by
    intro q
    obtain ⟨z, hz⟩ := j_surj_T p n q.val q.property
    exact ⟨z, Subtype.ext hz⟩
  have hf : Function.Surjective f := zmod_surj p n
  calc
    Nat.card (T p n) = Nat.card (ℤ_[p] ⧸ (jT p n).ker) :=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (jT p n) hj)).symm
    _ = Nat.card (ℤ_[p] ⧸ f.ker) := by rw [jT_ker p n]
    _ = Nat.card (ZMod (p ^ n)) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
    _ = p ^ n := by simp

theorem q_primary (a : QpZp p) : ∃ n : ℕ, p ^ n • a = 0 := by
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, range_eq_subring]
    change ‖(p ^ n : ℕ) • x‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
    have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
      rw [inv_eq_one_div] at hn
      exact (lt_div_iff₀ (by positivity)).mp hn
    nlinarith [norm_nonneg x, zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]

end FiniteLayer

private theorem finite_torsion_layer {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Set.Finite {q : QpZp p | p ^ n • q = 0} := by
  haveI : Finite (FiniteLayer.T p n) :=
    Nat.finite_of_card_ne_zero (by
      rw [FiniteLayer.T_card]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  change Set.Finite (FiniteLayer.T p n : Set (QpZp p))
  exact Set.finite_coe_iff.mp inferInstance

private theorem dual_compact_of_p_primary {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0) :
    CompactSpace (PPrimaryDual p A) := by
  let n : A → ℕ := fun a => Classical.choose (hp a)
  have hn (a : A) : p ^ n a • a = 0 := by
    change p ^ Classical.choose (hp a) • a = 0
    have ha := Classical.choose_spec (hp a)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at ha
    exact ha
  let S : Set (A → QpZp p) :=
    {f | ∀ a, p ^ n a • f a = 0}
  have hS : IsCompact S := by
    have h (a : A) : IsCompact {q : QpZp p | p ^ n a • q = 0} :=
      (finite_torsion_layer (n a)).isCompact
    exact isCompact_pi_infinite h
  have he : Topology.IsClosedEmbedding ((⇑) : PPrimaryDual p A → A → QpZp p) :=
    ContinuousAddMonoidHom.isClosedEmbedding_coe
  have hpre : IsCompact (((⇑) : PPrimaryDual p A → A → QpZp p) ⁻¹' S) :=
    he.isCompact_preimage hS
  have huniv : (((⇑) : PPrimaryDual p A → A → QpZp p) ⁻¹' S) = Set.univ := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, S, Set.mem_setOf_eq]
    intro a
    have ha := congrArg f (hn a)
    simpa only [map_nsmul, map_zero] using ha
  rw [huniv] at hpre
  exact isCompact_univ_iff.mp hpre

private theorem dual_finite_quotients {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (U : OpenAddSubgroup (PPrimaryDual p A)) :
    Finite (PPrimaryDual p A ⧸ U.toAddSubgroup) ∧
      IsPGroup p (Multiplicative (PPrimaryDual p A ⧸ U.toAddSubgroup)) := by
  letI : CompactSpace (PPrimaryDual p A) := dual_compact_of_p_primary A hp
  letI : IsTopologicalAddGroup (PPrimaryDual p A) := inferInstance
  have hf : Finite (PPrimaryDual p A ⧸ U.toAddSubgroup) := inferInstance
  have he : Topology.IsClosedEmbedding ((⇑) : PPrimaryDual p A → A → QpZp p) :=
    ContinuousAddMonoidHom.isClosedEmbedding_coe
  obtain ⟨V, hV, hVU⟩ := he.isInducing.isOpen_iff.mp U.isOpen
  have hzero : (0 : A → QpZp p) ∈ V := by
    have hUzero : (0 : PPrimaryDual p A) ∈
        (((⇑) : PPrimaryDual p A → A → QpZp p) ⁻¹' V) := by
      rw [hVU]
      exact U.zero_mem
    exact hUzero
  have hVnhds : V ∈ 𝓝 (0 : A → QpZp p) := hV.mem_nhds hzero
  rw [nhds_pi] at hVnhds
  obtain ⟨F, hF, t, ht, htV⟩ := Filter.mem_pi.mp hVnhds
  let E : Finset A := hF.toFinset
  let n : A → ℕ := fun a => Classical.choose (hp a)
  let N := E.sup n
  have hN (a : A) (ha : a ∈ F) : p ^ N • a = 0 := by
    have ha' : a ∈ E := by simpa [E] using ha
    have hle : n a ≤ N := Finset.le_sup ha'
    have hpow : p ^ n a ∣ p ^ N := pow_dvd_pow p hle
    obtain ⟨k, hk⟩ := hpow
    have hna := Classical.choose_spec (hp a)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hna
    rw [hk, mul_comm, mul_smul, hna, smul_zero]
  have hkill (f : PPrimaryDual p A) : (p ^ N : ℕ) • f ∈ U := by
    have hv : ((⇑) : PPrimaryDual p A → A → QpZp p) ((p ^ N : ℕ) • f) ∈ V := by
      apply htV
      intro a ha
      have hta : (0 : QpZp p) ∈ t a := mem_of_mem_nhds (ht a)
      have hfa : ((p ^ N : ℕ) • f) a = 0 := by
        rw [ContinuousAddMonoidHom.nsmul_apply, ← map_nsmul, hN a ha, map_zero]
      rw [hfa]
      exact hta
    have hv' : (p ^ N : ℕ) • f ∈
        (((⇑) : PPrimaryDual p A → A → QpZp p) ⁻¹' V) := hv
    rw [hVU] at hv'
    exact hv'
  refine ⟨hf, ?_⟩
  intro q
  refine ⟨N, ?_⟩
  induction q using QuotientAddGroup.induction_on with
  | _ f =>
    change Multiplicative.ofAdd ((QuotientAddGroup.mk' U.toAddSubgroup) f) ^ p ^ N = 1
    rw [← ofAdd_nsmul]
    change (QuotientAddGroup.mk' U.toAddSubgroup) ((p ^ N : ℕ) • f) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hkill f)

namespace ScalarAction

open Filter Topology
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private lemma continuous_reduction (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  refine ⟨Metric.ball z ((p : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_⟩
  intro w hw
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)

private noncomputable def action (A : Type*) [AddCommGroup A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) (z : ℤ_[p]) (a : A) : A :=
  ZMod.lift (p ^ (hA a).choose)
    ⟨zmultiplesHom A a, by simpa only [zmultiplesHom_apply, natCast_zsmul] using
      (hA a).choose_spec⟩
    (PadicInt.toZModPow (hA a).choose z)

private lemma action_int (A : Type*) [AddCommGroup A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) (z : ℤ) (a : A) :
    action p A hA (z : ℤ_[p]) a = z • a := by
  unfold action
  rw [map_intCast, ZMod.lift_coe]
  rfl

private lemma continuous_action (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    Continuous (fun q : ℤ_[p] × A => action p A hA q.1 q.2) := by
  rw [continuous_prod_of_discrete_right]
  intro a
  unfold action
  exact (continuous_of_discreteTopology (f :=
    ZMod.lift (p ^ (hA a).choose)
      ⟨zmultiplesHom A a, by simpa only [zmultiplesHom_apply, natCast_zsmul] using
        (hA a).choose_spec⟩)).comp
    (continuous_reduction p (hA a).choose)

@[implicit_reducible] private noncomputable def moduleOfAction (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (act : ℤ_[p] → A → A)
    (hc : Continuous (fun q : ℤ_[p] × A => act q.1 q.2))
    (hi : ∀ (z : ℤ) (a : A), act (z : ℤ_[p]) a = z • a) : Module ℤ_[p] A := by
  have ha (a : A) : Continuous (fun z : ℤ_[p] => act z a) :=
    continuous_prod_of_discrete_right.mp hc a
  have hd : DenseRange (fun z : ℤ => (z : ℤ_[p])) := PadicInt.denseRange_intCast
  have hz (z : ℤ_[p]) : act z 0 = 0 :=
    hd.induction_on z (isClosed_eq (ha 0) continuous_const) (by intro m; rw [hi]; simp)
  have hsa (z : ℤ_[p]) (a b : A) : act z (a + b) = act z a + act z b :=
    hd.induction_on z (isClosed_eq (ha (a + b)) ((ha a).add (ha b)))
      (by intro m; simp only [hi, smul_add])
  have hd2 := hd.prodMap hd
  have has (z w : ℤ_[p]) (a : A) : act (z + w) a = act z a + act w a := by
    exact hd2.induction_on (p := fun q : ℤ_[p] × ℤ_[p] =>
      act (q.1 + q.2) a = act q.1 a + act q.2 a) (z,w)
      (isClosed_eq ((ha a).comp (continuous_fst.add continuous_snd))
        (((ha a).comp continuous_fst).add ((ha a).comp continuous_snd)))
      (by rintro ⟨m,l⟩; change act ((m : ℤ_[p]) + l) a = act m a + act l a
          rw [← Int.cast_add]; simp only [hi, add_smul])
  have hm (z w : ℤ_[p]) (a : A) : act (z * w) a = act z (act w a) := by
    exact hd2.induction_on (p := fun q : ℤ_[p] × ℤ_[p] =>
      act (q.1 * q.2) a = act q.1 (act q.2 a)) (z,w)
      (isClosed_eq ((ha a).comp (continuous_fst.mul continuous_snd))
        (hc.comp (continuous_fst.prodMk ((ha a).comp continuous_snd))))
      (by rintro ⟨m,l⟩; change act ((m : ℤ_[p]) * l) a = act m (act l a)
          rw [← Int.cast_mul]; simp only [hi, mul_smul])
  exact
    { smul := act
      one_smul := fun a => by simpa using hi 1 a
      zero_smul := fun a => by simpa using hi 0 a
      smul_zero := hz
      smul_add := hsa
      add_smul := has
      mul_smul := hm }

end ScalarAction

@[implicit_reducible] private noncomputable def moduleQ (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p] (QpZp p) :=
  ScalarAction.moduleOfAction p (QpZp p) (ScalarAction.action p (QpZp p)
    (FiniteLayer.q_primary p))
    (ScalarAction.continuous_action p (QpZp p) (FiniteLayer.q_primary p))
    (ScalarAction.action_int p (QpZp p) (FiniteLayer.q_primary p))

private noncomputable def scalarCharacter (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+ PPrimaryDual p (QpZp p) := by
  letI : Module ℤ_[p] (QpZp p) := moduleQ p
  let φ : ℤ_[p] → PPrimaryDual p (QpZp p) := fun z =>
    { toFun := fun q => z • q
      map_zero' := smul_zero z
      map_add' := fun q r => smul_add z q r
      continuous_toFun := continuous_of_discreteTopology }
  exact
    { toFun := φ
      map_zero' := by
        apply ContinuousAddMonoidHom.ext
        intro q
        exact zero_smul ℤ_[p] q
      map_add' := by
        intro z w
        apply ContinuousAddMonoidHom.ext
        intro q
        exact add_smul z w q }

private theorem scalarCharacter_apply (p : ℕ) [Fact p.Prime]
    (z : ℤ_[p]) (q : QpZp p) : scalarCharacter p z q =
      @SMul.smul ℤ_[p] (QpZp p) (moduleQ p).toSMul z q := rfl

private theorem scalarCharacter_continuous (p : ℕ) [Fact p.Prime] :
    Continuous (scalarCharacter p) := by
  letI : Module ℤ_[p] (QpZp p) := moduleQ p
  apply ContinuousAddMonoidHom.continuous_of_continuous_uncurry
  change Continuous (fun q : ℤ_[p] × QpZp p => q.1 • q.2)
  exact ScalarAction.continuous_action p (QpZp p) (FiniteLayer.q_primary p)

private theorem j_continuous (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (FiniteLayer.j p n) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  let U : Set ℤ_[p] :=
    (PadicInt.toZModPow n) ⁻¹' {PadicInt.toZModPow n z}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact (isOpen_discrete _).preimage (ScalarAction.continuous_reduction p n)
  · exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
  · intro w hw
    have hmod : PadicInt.toZModPow n w = PadicInt.toZModPow n z := hw
    have hsub : PadicInt.toZModPow n (w - z) = 0 := by
      rw [map_sub, hmod, sub_self]
    have hj := (FiniteLayer.j_eq_zero_iff p n (w - z)).mpr hsub
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hj

private theorem scalarCharacter_j (p : ℕ) [Fact p.Prime] (n : ℕ) (z : ℤ_[p]) :
    scalarCharacter p z (FiniteLayer.j p n 1) = FiniteLayer.j p n z := by
  letI : Module ℤ_[p] (QpZp p) := moduleQ p
  apply PadicInt.denseRange_intCast.induction_on
    (p := fun z : ℤ_[p] =>
      scalarCharacter p z (FiniteLayer.j p n 1) = FiniteLayer.j p n z) z
  · exact isClosed_eq
      ((continuous_eval_const _).comp (scalarCharacter_continuous p))
      (j_continuous p n)
  · intro m
    have hm : (m : ℤ_[p]) = m • (1 : ℤ_[p]) := by simp
    have hj : FiniteLayer.j p n (m : ℤ_[p]) = m • FiniteLayer.j p n 1 := by
      conv_lhs => rw [hm]
      rw [map_zsmul]
    rw [hj]
    change ScalarAction.action p (QpZp p) (FiniteLayer.q_primary p)
      (m : ℤ_[p]) (FiniteLayer.j p n 1) = m • FiniteLayer.j p n 1
    exact ScalarAction.action_int p (QpZp p) (FiniteLayer.q_primary p) m _

private theorem scalarCharacter_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (scalarCharacter p) := by
  intro z w h
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hj : FiniteLayer.j p n z = FiniteLayer.j p n w := by
    simpa only [scalarCharacter_j] using
      congrArg (fun f : PPrimaryDual p (QpZp p) => f (FiniteLayer.j p n 1)) h
  have hsub : FiniteLayer.j p n (z - w) = 0 := by
    rw [map_sub, hj, sub_self]
  have hz := (FiniteLayer.j_eq_zero_iff p n (z - w)).mp hsub
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

private theorem j_eq_iff_digits (p n : ℕ) [Fact p.Prime] (z w : ℤ_[p]) :
    FiniteLayer.j p n z = FiniteLayer.j p n w ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [← sub_eq_zero, ← map_sub, FiniteLayer.j_eq_zero_iff,
    map_sub, sub_eq_zero]

private theorem j_succ_mul_p (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p • FiniteLayer.j p (n + 1) z = FiniteLayer.j p n z := by
  change p • (QuotientAddGroup.mk
      (((p ^ (n + 1) : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) : QpZp p) =
    QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  have hp : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  push_cast
  rw [pow_succ]
  field_simp

private theorem j_shift (p m k : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p ^ k • FiniteLayer.j p (m + k) z = FiniteLayer.j p m z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_nsmul]
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        j_succ_mul_p p (m + k) z]
      exact ih

private theorem exists_padic_of_compatible_digits (p : ℕ) [Fact p.Prime]
    (a : ∀ n : ℕ, ZMod (p ^ n))
    (ha : ∀ m n (_h : m ≤ n), ZMod.cast (a n) = a m) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = a n := by
  let f : ∀ n : ℕ, Polynomial ℤ →+* ZMod (p ^ n) :=
    fun n => Polynomial.eval₂RingHom (Int.castRingHom _) (a n)
  have hf : ∀ m n (h : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (f n) = f m := by
    intro m n h
    apply Polynomial.ringHom_ext
    · intro z
      simp [f]
    · simpa [f] using ha m n h
  refine ⟨PadicInt.lift hf Polynomial.X, ?_⟩
  intro n
  have hh := congrArg (fun F : Polynomial ℤ →+* ZMod (p ^ n) => F Polynomial.X)
    (PadicInt.lift_spec hf n)
  simpa [f] using hh

private theorem scalarCharacter_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (scalarCharacter p) := by
  letI : Module ℤ_[p] (QpZp p) := moduleQ p
  intro f
  have hT (n : ℕ) : f (FiniteLayer.j p n 1) ∈ FiniteLayer.T p n := by
    change p ^ n • f (FiniteLayer.j p n 1) = 0
    rw [← map_nsmul, FiniteLayer.j_torsion, map_zero]
  let w (n : ℕ) : ℤ_[p] := Classical.choose
    (FiniteLayer.j_surj_T p n (f (FiniteLayer.j p n 1)) (hT n))
  have hw (n : ℕ) : FiniteLayer.j p n (w n) = f (FiniteLayer.j p n 1) :=
    Classical.choose_spec (FiniteLayer.j_surj_T p n (f (FiniteLayer.j p n 1)) (hT n))
  let a (n : ℕ) : ZMod (p ^ n) := PadicInt.toZModPow n (w n)
  have ha (m n : ℕ) (h : m ≤ n) : ZMod.cast (a n) = a m := by
    have hh : FiniteLayer.j p m (w n) = FiniteLayer.j p m (w m) := by
      have hs := j_shift p m (n - m) (w n)
      rw [Nat.add_sub_of_le h] at hs
      calc
        FiniteLayer.j p m (w n) = p ^ (n - m) • FiniteLayer.j p n (w n) := hs.symm
        _ = p ^ (n - m) • f (FiniteLayer.j p n 1) := by rw [hw]
        _ = f (p ^ (n - m) • FiniteLayer.j p n 1) := (f.map_nsmul _ _).symm
        _ = f (FiniteLayer.j p m 1) := by
          have hs1 := j_shift p m (n - m) (1 : ℤ_[p])
          rw [Nat.add_sub_of_le h] at hs1
          rw [hs1]
        _ = FiniteLayer.j p m (w m) := (hw m).symm
    exact (PadicInt.cast_toZModPow m n h (w n)).trans
      ((j_eq_iff_digits p m (w n) (w m)).mp hh)
  obtain ⟨z, hz⟩ := exists_padic_of_compatible_digits p a ha
  have hgen (n : ℕ) : f (FiniteLayer.j p n 1) = FiniteLayer.j p n z := by
    rw [← hw]
    exact (j_eq_iff_digits p n (w n) z).mpr ((hz n).symm)
  refine ⟨z, ?_⟩
  apply ContinuousAddMonoidHom.ext
  intro q
  obtain ⟨n, hn⟩ := FiniteLayer.q_primary p q
  obtain ⟨x, hx⟩ := FiniteLayer.j_surj_T p n q hn
  let k : ℕ := (PadicInt.toZModPow n x).val
  have hk : FiniteLayer.j p n (k : ℤ_[p]) = FiniteLayer.j p n x :=
    (j_eq_iff_digits p n (k : ℤ_[p]) x).mpr (by simp [k])
  have hk' : FiniteLayer.j p n (k : ℤ_[p]) = k • FiniteLayer.j p n 1 := by
    have hcast : (k : ℤ_[p]) = k • (1 : ℤ_[p]) := by simp
    rw [hcast, map_nsmul]
  have hq : q = k • FiniteLayer.j p n 1 := by
    rw [← hx, ← hk, hk']
  rw [hq]
  simp only [map_nsmul, hgen, scalarCharacter_j]

/-- **Exercise 2.1(a).** The compact-open p-primary dual of a discrete
p-primary abelian group is pro-p, and in particular compact. -/
theorem ex_2_1_a {p : ℕ} [Fact p.Prime] (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)  -- `A` is `p`-primary
    : IsProPAddGroup p (PPrimaryDual p A) ∧
      CompactSpace (PPrimaryDual p A) := by
  letI : CompactSpace (PPrimaryDual p A) := dual_compact_of_p_primary A hp
  exact ⟨⟨inferInstance, inferInstance, inferInstance,
    dual_totally_disconnected A, dual_finite_quotients A hp⟩, inferInstance⟩

/-- **Exercise 2.1(c).** The dual of Z_p is topologically isomorphic to Q_p/Z_p. -/
theorem ex_2_1_c {p : ℕ} [Fact p.Prime] :
    Nonempty (PPrimaryDual p ℤ_[p] ≃ₜ+ QpZp p) := by
  let hQ : ∀ a : QpZp p, ∃ n : ℕ, p ^ n • a = 0 := FiniteLayer.q_primary p
  letI : Module ℤ_[p] (QpZp p) :=
    ScalarAction.moduleOfAction p (QpZp p) (ScalarAction.action p (QpZp p) hQ)
      (ScalarAction.continuous_action p (QpZp p) hQ)
      (ScalarAction.action_int p (QpZp p) hQ)
  let evalOne : PPrimaryDual p ℤ_[p] →+ QpZp p := {
    toFun f := f 1
    map_zero' := by simp
    map_add' f g := by simp }
  have heval_inj : Function.Injective evalOne := by
    intro f g hfg
    apply ContinuousAddMonoidHom.ext
    intro x
    apply PadicInt.denseRange_intCast.induction_on
      (p := fun z : ℤ_[p] => f z = g z) x
    · exact isClosed_eq f.continuous g.continuous
    · intro z
      have hz : (z : ℤ_[p]) = z • (1 : ℤ_[p]) := by simp
      rw [hz, map_zsmul, map_zsmul]
      exact congrArg (z • ·) hfg
  have heval_surj : Function.Surjective evalOne := by
    intro y
    let fy : PPrimaryDual p ℤ_[p] :=
      { toFun := fun z => z • y
        map_zero' := by exact zero_smul ℤ_[p] y
        map_add' := by intro z w; exact add_smul z w y
        continuous_toFun := by
          exact continuous_prod_of_discrete_right.mp
            (ScalarAction.continuous_action p (QpZp p) hQ) y }
    refine ⟨fy, ?_⟩
    change (1 : ℤ_[p]) • y = y
    exact one_smul _ _
  let e : PPrimaryDual p ℤ_[p] ≃+ QpZp p :=
    AddEquiv.ofBijective evalOne ⟨heval_inj, heval_surj⟩
  haveI : DiscreteTopology (PPrimaryDual p ℤ_[p]) :=
    dual_discrete_of_compact ℤ_[p]
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

/-- **Exercise 2.1(d).** The dual of Q_p/Z_p is topologically isomorphic to Z_p. -/
theorem ex_2_1_d {p : ℕ} [Fact p.Prime] :
    Nonempty (PPrimaryDual p (QpZp p) ≃ₜ+ ℤ_[p]) := by
  let e : ℤ_[p] ≃+ PPrimaryDual p (QpZp p) :=
    AddEquiv.ofBijective (scalarCharacter p)
      ⟨scalarCharacter_injective p, scalarCharacter_surjective p⟩
  have hc : Continuous e := scalarCharacter_continuous p
  let E : ℤ_[p] ≃ₜ+ PPrimaryDual p (QpZp p) :=
    ⟨e, hc, hc.continuous_symm_of_equiv_compact_to_t2⟩
  exact ⟨E.symm⟩

end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_1
