/- @problem
id:          NT-0298
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 4.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_4_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/308
upstream:
reviewed_by:
defects:
-/
/- Proof-only auxiliary results adapted from NT-0297 (Neukirch IV.4 Ex2), preserving its original construction. -/
import Mathlib

namespace Neukirch_ANT_IV_4_Ex3



namespace Sec4

noncomputable section

/-- Every `p : Nat.Primes` is prime, as a `Fact` (same local instance as in
`Mathlib.NumberTheory.Padics.HeightOneSpectrum`). -/
instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The profinite completion `Ẑ = lim←_n ℤ/nℤ` of `ℤ` (Neukirch IV.§2, example 4),
modelled concretely by the canonically isomorphic compact topological ring `∏_p ℤ_p`
(product over all primes of the `p`-adic integers). -/
abbrev ZHat : Type := ∀ p : Nat.Primes, ℤ_[p.1]

namespace IV_4_ex3

private noncomputable def intToZHat : ℤ →+* ZHat :=
  Pi.ringHom (fun p => Int.castRingHom ℤ_[p.1])

open scoped Topology
open Filter

private theorem diagonal_dense : DenseRange intToZHat := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x, hx⟩
  obtain ⟨J, O, hO, hsub⟩ := isOpen_pi_iff.mp hU x hx
  have happrox (p : J) : ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k (x p.1) → y ∈ O p.1 := by
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp (hO p.1 p.2).1 (x p.1)
      (hO p.1 p.2).2
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
    refine ⟨k, fun y hy => he ?_⟩
    have hz : PadicInt.toZModPow k (y - x p.1) = 0 := by
      rw [map_sub, hy, sub_self]
    have hn : ‖y - x p.1‖ ≤ (p.1.1 : ℝ) ^ (-k : ℤ) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker]
      exact hz
    exact (show dist y (x p.1) < ε from
      lt_of_le_of_lt (by simpa [dist_eq_norm] using hn) hk)
  choose k hk using happrox
  let a (p : J) : ℕ := PadicInt.appr (x p.1) (k p)
  let m (p : J) : ℕ := p.1.1 ^ k p
  have hcop : Pairwise (fun p q : J => (m p).Coprime (m q)) := by
    intro p q hpq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes p.1.2 q.1.2).mpr
    intro h
    apply hpq
    exact Subtype.ext (Subtype.ext h)
  letI : NeZero (∏ p : J, m p) := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ p.1.2.ne_zero)⟩
  let E := ZMod.prodEquivPi m hcop
  let z := E.symm (fun p => (a p : ZMod (m p)))
  have hz (p : J) : (z.val : ZMod (m p)) = (a p : ZMod (m p)) := by
    have hz := congrFun (E.apply_symm_apply (fun p => (a p : ZMod (m p)))) p
    have he : E (z.val : ZMod (∏ p : J, m p)) p =
        (z.val : ZMod (m p)) := by
      rw [map_natCast]
      rfl
    rw [ZMod.natCast_zmod_val] at he
    exact he.symm.trans hz
  refine ⟨intToZHat (z.val : ℤ), ?_, ⟨(z.val : ℤ), rfl⟩⟩
  apply hsub
  intro p hp
  apply hk ⟨p, hp⟩
  change PadicInt.toZModPow (k ⟨p, hp⟩) (z.val : ℤ_[p.1]) = _
  rw [map_natCast]
  exact hz ⟨p, hp⟩

private noncomputable def reduction (n : ℕ) (hn : n ≠ 0) : ZHat →+* ZMod n :=
  (ZMod.equivPi n hn).symm.toRingHom.comp (Pi.ringHom (fun p : n.primeFactors =>
    let pp : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
    letI : Fact (Nat.Prime p.val) := ⟨pp.property⟩
    (PadicInt.toZModPow (n.factorization p)).comp
      (Pi.evalRingHom (fun q : Nat.Primes => ℤ_[q.1]) pp)))

private theorem toZModPow_continuous (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ k)), tendsto_pure]
  apply Metric.mem_nhds_iff.mpr
  refine ⟨(p : ℝ) ^ (-k : ℤ), zpow_pos (by exact_mod_cast
    (Fact.out : p.Prime).pos) _, ?_⟩
  intro z hz
  have hnorm : ‖z - a‖ ≤ (p : ℝ) ^ (-k : ℤ) :=
    le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  have hker : PadicInt.toZModPow k (z - a) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hnorm
  rwa [map_sub, sub_eq_zero] at hker

private theorem reduction_continuous (n : ℕ) (hn : n ≠ 0) :
    Continuous (reduction n hn) := by
  letI : NeZero n := ⟨hn⟩
  unfold reduction
  change Continuous (fun x : ZHat => (ZMod.equivPi n hn).symm
    (fun p : n.primeFactors =>
      letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      PadicInt.toZModPow (n.factorization p)
        (x ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩)))
  apply Continuous.comp (continuous_of_discreteTopology) ?_
  apply continuous_pi
  intro p
  letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact (toZModPow_continuous _ _).comp (continuous_apply _)

private theorem reduction_int (n : ℕ) (hn : n ≠ 0) (z : ℤ) :
    reduction n hn (intToZHat z) = (z : ZMod n) := by
  change reduction n hn (z : ZHat) = (z : ZMod n)
  exact map_intCast (reduction n hn) z

open Filter CategoryTheory CategoryTheory.Limits

universe u

private noncomputable def quotientPower (P : ProfiniteGrp)
    (N : OpenNormalSubgroup P) : ZHat × P → P ⧸ N.toSubgroup :=
  fun zα =>
    let n := Nat.card (P ⧸ N.toSubgroup)
    (QuotientGroup.mk zα.2) ^ (reduction n (Nat.card_pos.ne') zα.1).val

private theorem quotientPower_continuous (P : ProfiniteGrp)
    (N : OpenNormalSubgroup P) : Continuous (quotientPower P N) := by
  let n := Nat.card (P ⧸ N.toSubgroup)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let e : ZHat × P → ℕ := fun zα => (reduction n hn zα.1).val
  let g : ZHat × P → P ⧸ N.toSubgroup := fun zα => QuotientGroup.mk zα.2
  have he : Continuous e :=
    (continuous_of_discreteTopology : Continuous (fun t : ZMod n => t.val)).comp
      ((reduction_continuous n hn).comp continuous_fst)
  have hg : Continuous g := QuotientGroup.continuous_mk.comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro zα
  have hev : ∀ᶠ b in 𝓝 zα, e b = e zα := by
    simpa only [nhds_discrete, tendsto_pure] using he.tendsto zα
  apply (hg.pow (e zα)).continuousAt.congr_of_eventuallyEq
  filter_upwards [hev] with b hb
  simp only [quotientPower, e, g] at hb ⊢
  rw [hb]

private theorem quotientPower_int (P : ProfiniteGrp)
    (N : OpenNormalSubgroup P) (z : ℤ) (α : P) :
    quotientPower P N (intToZHat z, α) = QuotientGroup.mk (α ^ z) := by
  let n := Nat.card (P ⧸ N.toSubgroup)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  letI : NeZero n := ⟨hn⟩
  change (QuotientGroup.mk α : P ⧸ N.toSubgroup) ^
    (reduction n hn (intToZHat z)).val = QuotientGroup.mk (α ^ z)
  rw [reduction_int]
  rw [← zpow_natCast, ZMod.val_intCast, zpow_mod_natCard]
  exact (map_zpow (QuotientGroup.mk' N.toSubgroup) α z).symm

private theorem quotientPower_compatible (P : ProfiniteGrp)
    {N M : OpenNormalSubgroup P} (f : N ⟶ M) (zα : ZHat × P) :
    (P.toFiniteQuotientFunctor.map f) (quotientPower P N zα) =
      quotientPower P M zα := by
  letI : DiscreteTopology (P ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen'
  letI : DiscreteTopology (P ⧸ M.toSubgroup) :=
    QuotientGroup.discreteTopology M.isOpen'
  let qmap : (P ⧸ N.toSubgroup) → (P ⧸ M.toSubgroup) :=
    QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id P) (leOfHom f)
  have hdense : DenseRange (fun zα : ℤ × P => (intToZHat zα.1, zα.2)) := by
    simpa only [Prod.map_def, id_eq] using
      (diagonal_dense.prodMap (denseRange_id : DenseRange (id : P → P)))
  have hleft : Continuous (fun zα : ZHat × P => qmap (quotientPower P N zα)) :=
    (continuous_of_discreteTopology : Continuous qmap).comp (quotientPower_continuous P N)
  have hright : Continuous (quotientPower P M) := quotientPower_continuous P M
  have heq := hdense.equalizer hleft hright (funext fun ⟨z, α⟩ => by
    simp only [Function.comp_apply, quotientPower_int]
    exact QuotientGroup.map_mk' N.toSubgroup M.toSubgroup (MonoidHom.id P)
      (leOfHom f) (α ^ z))
  change qmap (quotientPower P N zα) = quotientPower P M zα
  exact congrFun heq zα

private noncomputable def limitPower (P : ProfiniteGrp.{u}) (zα : ZHat × P) :
    ProfiniteGrp.limit P.diagram :=
  ⟨fun N => quotientPower P N zα, fun _ _ f => quotientPower_compatible P f zα⟩

private theorem limitPower_continuous (P : ProfiniteGrp.{u}) :
    Continuous (limitPower.{u} P : ZHat × P → ProfiniteGrp.limit P.diagram) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro N
  have hsource : DiscreteTopology (P ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen'
  haveI : Finite (P.diagram.obj N) := by
    change Finite (P ⧸ N.toSubgroup)
    exact Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen'
  have htarget : DiscreteTopology (P.diagram.obj N) := Finite.instDiscreteTopology
  have heq : (P.diagram.obj N).toProfinite.toTop.str =
      (QuotientGroup.instTopologicalSpace N.toSubgroup) := by
    exact htarget.eq_bot.trans hsource.eq_bot.symm
  exact heq ▸ quotientPower_continuous P N

private theorem limitPower_int (P : ProfiniteGrp.{u}) (z : ℤ) (α : P) :
    limitPower.{u} P (intToZHat z, α) = P.toLimit (α ^ z) := by
  apply Subtype.ext
  funext N
  exact quotientPower_int P N z α

private theorem exists_continuous_zHat_power
    (A : Type*) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] :
    ∃ pow : ZHat → A → A,
      (Continuous fun zα : ZHat × A => pow zα.1 zα.2) ∧
      (∀ z : ℤ, ∀ a : A, pow (intToZHat z) a = a ^ z) := by
  let P : ProfiniteGrp := ProfiniteGrp.of A
  let e := P.continuousMulEquivLimittoFiniteQuotientFunctor
  refine ⟨fun z a => e.symm (limitPower P (z, a)), ?_, ?_⟩
  · exact e.symm.continuous.comp (limitPower_continuous P)
  · intro z a
    have h := limitPower_int P z a
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- `f_K = (Ẑ : d(G_K))` (book p. 285): the index of the image `d(G_K)` in `Ẑ`.
Mathlib's `Subgroup.index` returns `0` when the index is infinite. -/
def fdeg (d : G →* Multiplicative ZHat) (H : Subgroup G) : ℕ :=
  (H.map d).index

/-- `σ ∈ Frob(k̄|K)` (book p. 287, for the extension `k̄|K`): `σ ∈ G_K = G(k̄|K)`,
`f_K` is finite, and `d_K(σ) ∈ ℕ` with `0 ∉ ℕ`, i.e. `d_K(σ) = n ≥ 1`.  Since
`d = f_K · d_K` on `G_K`, this is encoded division-free as `d σ = n·f_K` for some
natural `n ≥ 1`. -/
def IsFrobeniusOver (d : G →* Multiplicative ZHat) (H : Subgroup G) (σ : G) : Prop :=
  σ ∈ H ∧ fdeg d H ≠ 0 ∧
    ∃ n : ℕ, 0 < n ∧ d σ = Multiplicative.ofAdd ((n * fdeg d H : ℕ) : ZHat)

/-- `σ` is a Frobenius element over `K` that is *not a proper power* `σ'^n`, `n > 1`,
of some *other* Frobenius element `σ' ∈ Frob(k̄|K)` (book, Ex. 1). -/
def IsPrimitiveFrobenius (d : G →* Multiplicative ZHat) (H : Subgroup G) (σ : G) : Prop :=
  IsFrobeniusOver d H σ ∧
    ¬ ∃ σ' : G, IsFrobeniusOver d H σ' ∧ σ' ≠ σ ∧ ∃ n : ℕ, 1 < n ∧ σ = σ' ^ n

/-- The conjugacy class `⟨σ⟩ = {τστ⁻¹ | τ ∈ G_K} ⊆ G_K` of `σ` under `G_K`. -/
def conjClassIn (H : Subgroup G) (σ : G) : Set G :=
  (fun τ => τ * σ * τ⁻¹) '' (H : Set G)

/-- A **microprime** `𝔭` of `K`: a conjugacy class `⟨σ⟩ ⊆ G_K` of some Frobenius
element `σ ∈ Frob(k̄|K)` which is not a proper power `σ'^n`, `n > 1`, of some other
Frobenius element `σ' ∈ Frob(k̄|K)` (book, Ex. 1). -/
def IsMicroprime (d : G →* Multiplicative ZHat) (H : Subgroup G) (P : Set G) : Prop :=
  ∃ σ : G, IsPrimitiveFrobenius d H σ ∧ P = conjClassIn H σ

/-- `spec(K)`: the set of all microprimes of `K`. -/
def spec (d : G →* Multiplicative ZHat) (H : Subgroup G) : Set (Set G) :=
  {P | IsMicroprime d H P}

/-- The canonical "lies over" relation `𝔓 | 𝔭`: some element of the class `𝔓` is an
`n`-th power (`n ≥ 1`) of some element of the class `𝔭`.  (Conjugacy is absorbed:
both classes are closed under conjugation by their defining subgroups.)  Exercise 1
asserts that this relation is the graph of the canonical map `π : spec(L) → spec(K)`. -/
def LiesOver (P Q : Set G) : Prop :=
  ∃ σ ∈ P, ∃ τ ∈ Q, ∃ n : ℕ, 0 < n ∧ σ = τ ^ n

/-- `H` is **procyclic**: `H` is topologically generated by a single element,
i.e. `H` is the closure of the subgroup generated by some `g ∈ H`. -/
def IsProcyclic (H : Subgroup G) : Prop :=
  ∃ g ∈ H, closure ((Subgroup.zpowers g : Subgroup G) : Set G) = (H : Set G)

private theorem power_surjective_of_generator
    (C : Subgroup G) (g : C)
    (hgen : closure ((Subgroup.zpowers (g : G) : Subgroup G) : Set G) =
      (C : Set G))
    (pow : ZHat → C → C)
    (hcont : Continuous fun za : ZHat × C => pow za.1 za.2)
    (hint : ∀ z : ℤ, ∀ a : C, pow (intToZHat z) a = a ^ z) :
    Function.Surjective (fun z : ZHat => pow z g) := by
  let F : ZHat → G := fun z => (pow z g : G)
  have hFcont : Continuous F :=
    continuous_subtype_val.comp
      (hcont.comp (continuous_id.prodMk continuous_const))
  have hFclosed : IsClosed (Set.range F) :=
    (isCompact_range hFcont).isClosed
  have hsub : ((Subgroup.zpowers (g : G) : Subgroup G) : Set G) ⊆
      Set.range F := by
    intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨intToZHat z, ?_⟩
    change (pow (intToZHat z) g : G) = (g : G) ^ z
    rw [hint]
    exact map_zpow C.subtype g z
  have hclosure := closure_minimal hsub hFclosed
  intro c
  have hc : (c : G) ∈ closure
      ((Subgroup.zpowers (g : G) : Subgroup G) : Set G) := by
    rw [hgen]
    exact c.2
  obtain ⟨z, hz⟩ := hclosure hc
  exact ⟨z, Subtype.ext hz⟩

private theorem degree_power_formula
    (C : Subgroup G) (f : C →* Multiplicative ZHat)
    (hfcont : Continuous f) (g : C)
    (pow : ZHat → C → C)
    (hcont : Continuous fun za : ZHat × C => pow za.1 za.2)
    (hint : ∀ z : ℤ, ∀ a : C, pow (intToZHat z) a = a ^ z)
    (z : ZHat) :
    f (pow z g) = Multiplicative.ofAdd (z * (f g).toAdd) := by
  have hleft : Continuous (fun z : ZHat => f (pow z g)) :=
    hfcont.comp (hcont.comp (continuous_id.prodMk continuous_const))
  have hright : Continuous
      (fun z : ZHat => Multiplicative.ofAdd (z * (f g).toAdd)) := by
    simpa using (continuous_id.mul continuous_const :
      Continuous fun z : ZHat => z * (f g).toAdd)
  have heq := diagonal_dense.equalizer hleft hright (funext fun k => by
    simp only [Function.comp_apply, hint, map_zpow]
    apply Multiplicative.ext
    funext p
    change k • (f g).toAdd p = (k : ℤ_[p.1]) * (f g).toAdd p
    simp [zsmul_eq_mul])
  exact congrFun heq z

private theorem degree_injective_on_procyclic
    (C : Subgroup G) (hcomm : ∀ a b : C, a * b = b * a)
    (hC : IsClosed (C : Set G))
    (g : C)
    (hgen : closure ((Subgroup.zpowers (g : G) : Subgroup G) : Set G) =
      (C : Set G))
    (f : C →* Multiplicative ZHat) (hfcont : Continuous f)
    (c : C) {N : ℕ} (hN : 0 < N)
    (hfc : f c = Multiplicative.ofAdd ((N : ℕ) : ZHat)) :
    Function.Injective f := by
  letI : CommGroup C := { C.toGroup with mul_comm := hcomm }
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  obtain ⟨pow, hcont, hint⟩ :=
    exists_continuous_zHat_power C
  have hsurj := power_surjective_of_generator C g hgen pow hcont hint
  obtain ⟨zc, hzc⟩ := hsurj c
  change pow zc g = c at hzc
  have hfg : ∀ p : Nat.Primes, (f g).toAdd p ≠ 0 := by
    intro p hp
    have hc' : Multiplicative.ofAdd (zc * (f g).toAdd) =
        Multiplicative.ofAdd ((N : ℕ) : ZHat) := by
      have hfc' : f (pow zc g) = Multiplicative.ofAdd ((N : ℕ) : ZHat) := by
        rw [hzc]
        exact hfc
      exact (degree_power_formula C f hfcont g pow hcont hint zc).symm.trans hfc'
    have hcoord := congrFun (congrArg Multiplicative.toAdd hc') p
    change zc p * (f g).toAdd p = (N : ℤ_[p.1]) at hcoord
    rw [hp, mul_zero] at hcoord
    have hNnonzero : (N : ℤ_[p.1]) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hN
    exact hNnonzero hcoord.symm
  intro a b hab
  obtain ⟨za, rfl⟩ := hsurj a
  obtain ⟨zb, rfl⟩ := hsurj b
  rw [degree_power_formula C f hfcont g pow hcont hint za,
    degree_power_formula C f hfcont g pow hcont hint zb] at hab
  have hw := congrArg Multiplicative.toAdd hab
  have hz : za = zb := by
    funext p
    exact mul_right_cancel₀ (hfg p) (congrFun hw p)
  exact congrArg (fun z => pow z g) hz

private theorem degree_kernel_trivial_of_commutes
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsProcyclic H)
    (H : Subgroup G) {σ x : G}
    (hσ : IsFrobeniusOver d H σ)
    (hcomm : x * σ = σ * x) (hdx : d x = 1) : x = 1 := by
  let S : Set G := {σ, x}
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    intro a ha b hb
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hcomm.symm
    · exact hcomm
    · rfl
  let C₀ : Subgroup G := Subgroup.closure S
  letI : CommGroup C₀ := Subgroup.closureCommGroupOfComm hS
  let C : Subgroup G := C₀.topologicalClosure
  letI : CommGroup C := C₀.commGroupTopologicalClosure
    (fun a b => mul_comm a b)
  have hclosed : IsClosed (C : Set G) := C₀.isClosed_topologicalClosure
  have hσC : σ ∈ C :=
    Subgroup.le_topologicalClosure C₀
      (Subgroup.subset_closure (by simp [S]))
  have hxC : x ∈ C :=
    Subgroup.le_topologicalClosure C₀
      (Subgroup.subset_closure (by simp [S]))
  have hCcomm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := by
    intro a ha b hb
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : C) (⟨b, hb⟩ : C))
  obtain ⟨g, hg, hgen⟩ := hproc C hclosed hCcomm
  let gc : C := ⟨g, hg⟩
  let sc : C := ⟨σ, hσC⟩
  let xc : C := ⟨x, hxC⟩
  let f : C →* Multiplicative ZHat := d.comp C.subtype
  have hfcont : Continuous f := hd_cont.comp continuous_subtype_val
  obtain ⟨_, hf, n, hn, hdσ⟩ := hσ
  have hN : 0 < n * fdeg d H :=
    Nat.mul_pos hn (Nat.pos_of_ne_zero hf)
  have hsc : f sc = Multiplicative.ofAdd (((n * fdeg d H : ℕ)) : ZHat) := hdσ
  have hinj : Function.Injective f :=
    degree_injective_on_procyclic C (fun a b => mul_comm a b)
      hclosed gc hgen f hfcont sc hN hsc
  have hxeq : f xc = f 1 := by
    change d x = d 1
    simpa using hdx
  have heq := hinj hxeq
  exact congrArg Subtype.val heq

private theorem degree_injective_on_centralizer
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsProcyclic H)
    (H : Subgroup G) {σ x y : G}
    (hσ : IsFrobeniusOver d H σ)
    (hx : x * σ = σ * x) (hy : y * σ = σ * y)
    (hxy : d x = d y) : x = y := by
  have hxinv : x⁻¹ * σ = σ * x⁻¹ := (Commute.inv_left hx).eq
  have hzcomm : (x⁻¹ * y) * σ = σ * (x⁻¹ * y) := by
    calc
      (x⁻¹ * y) * σ = x⁻¹ * (y * σ) := by group
      _ = x⁻¹ * (σ * y) := by rw [hy]
      _ = (x⁻¹ * σ) * y := by group
      _ = (σ * x⁻¹) * y := by rw [hxinv]
      _ = σ * (x⁻¹ * y) := by group
  have hzdeg : d (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  have hz := degree_kernel_trivial_of_commutes d hd_cont hproc H hσ hzcomm hzdeg
  exact inv_mul_eq_one.mp hz

private theorem fdeg_ne_zero_of_isOpen
    (d : G →* Multiplicative ZHat) (hd_surj : Function.Surjective d)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : fdeg d H ≠ 0 := by
  letI : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
  exact ne_zero_of_dvd_ne_zero H.index_ne_zero_of_finite
    (H.index_map_dvd hd_surj)

private theorem image_isOpen_of_isOpen
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    IsOpen ((H.map d : Subgroup (Multiplicative ZHat)) : Set (Multiplicative ZHat)) := by
  have hf : (H.map d).FiniteIndex :=
    ⟨fdeg_ne_zero_of_isOpen d hd_surj H hH⟩
  letI : (H.map d).FiniteIndex := hf
  have hc : IsClosed (H : Set G) := H.isClosed_of_isOpen hH
  have hc' : IsCompact (H : Set G) := hc.isCompact
  have himage : IsClosed (d '' (H : Set G)) :=
    (hc'.image hd_cont).isClosed
  exact (H.map d).isOpen_of_isClosed_of_finiteIndex (by
    simpa only [Subgroup.coe_map] using himage)

private theorem integer_mem_open_subgroup_iff_dvd
    (J : Subgroup (Multiplicative ZHat))
    (hJ : IsOpen (J : Set (Multiplicative ZHat))) (n : ℕ) :
    Multiplicative.ofAdd ((n : ℕ) : ZHat) ∈ J ↔ J.index ∣ n := by
  letI : DiscreteTopology (Multiplicative ZHat ⧸ J) :=
    QuotientGroup.discreteTopology hJ
  let q : Multiplicative ZHat →* Multiplicative ZHat ⧸ J :=
    QuotientGroup.mk' J
  have hqcont : Continuous q := QuotientGroup.continuous_mk
  have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective J
  have hdiag : DenseRange (fun k : ℤ => q (Multiplicative.ofAdd (intToZHat k))) := by
    have hbase : DenseRange (fun z : ZHat => q (Multiplicative.ofAdd z)) := by
      apply Function.Surjective.denseRange
      intro y
      obtain ⟨x, rfl⟩ := hqsurj y
      exact ⟨x.toAdd, rfl⟩
    exact hbase.comp diagonal_dense (by simpa using hqcont)
  have hsurj : Function.Surjective
      (fun k : ℤ => q (Multiplicative.ofAdd (intToZHat k))) :=
    denseRange_discrete.mp hdiag
  have hint (k : ℤ) :
      q (Multiplicative.ofAdd (intToZHat k)) =
        q (Multiplicative.ofAdd (1 : ZHat)) ^ k := by
    rw [← map_zpow]
    congr 1
    apply Multiplicative.ext
    funext p
    change (k : ℤ_[p.1]) = k • (1 : ℤ_[p.1])
    simp
  have hgen : Subgroup.zpowers (q (Multiplicative.ofAdd (1 : ZHat))) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨k, hk⟩ := hsurj x
    rw [← hk]
    change q (Multiplicative.ofAdd (intToZHat k)) ∈
      Subgroup.zpowers (q (Multiplicative.ofAdd (1 : ZHat)))
    rw [hint]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  have horder : orderOf (q (Multiplicative.ofAdd (1 : ZHat))) = J.index := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen]
    rfl
  rw [show Multiplicative.ofAdd ((n : ℕ) : ZHat) ∈ J ↔
      q (Multiplicative.ofAdd ((n : ℕ) : ZHat)) = 1 from
      (QuotientGroup.eq_one_iff (N := J) _).symm]
  rw [show
      q (Multiplicative.ofAdd ((n : ℕ) : ZHat)) =
        q (Multiplicative.ofAdd (1 : ZHat)) ^ n by
      rw [← map_pow]
      congr 1
      apply Multiplicative.ext
      funext p
      change (n : ℤ_[p.1]) = n • (1 : ℤ_[p.1])
      simp]
  rw [← horder, orderOf_dvd_iff_pow_eq_one]

private theorem closed_zhat_subgroup_open_of_nat_mem
    (J : Subgroup (Multiplicative ZHat))
    (hJ : IsClosed (J : Set (Multiplicative ZHat)))
    {N : ℕ} (hN : 0 < N)
    (hmem : Multiplicative.ofAdd ((N : ℕ) : ZHat) ∈ J) :
    IsOpen (J : Set (Multiplicative ZHat)) := by
  let q : Multiplicative ZHat →* Multiplicative ZHat ⧸ J := QuotientGroup.mk' J
  have hqcont : Continuous q := QuotientGroup.continuous_mk
  have hdense : DenseRange (fun k : ℤ => q (Multiplicative.ofAdd (intToZHat k))) := by
    have hbase : DenseRange (fun z : ZHat => q (Multiplicative.ofAdd z)) := by
      apply Function.Surjective.denseRange
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J y
      exact ⟨x.toAdd, rfl⟩
    exact hbase.comp diagonal_dense (by simpa using hqcont)
  let a : Multiplicative ZHat ⧸ J := q (Multiplicative.ofAdd (1 : ZHat))
  have hint (k : ℤ) : q (Multiplicative.ofAdd (intToZHat k)) = a ^ k := by
    rw [← map_zpow]
    congr 1
    apply Multiplicative.ext
    funext p
    change (k : ℤ_[p.1]) = k • (1 : ℤ_[p.1])
    simp
  have haN : a ^ N = 1 := by
    rw [← map_pow]
    have hpow : (Multiplicative.ofAdd (1 : ZHat)) ^ N =
        Multiplicative.ofAdd ((N : ℕ) : ZHat) := by
      apply Multiplicative.ext
      funext p
      change N • (1 : ℤ_[p.1]) = (N : ℤ_[p.1])
      simp
    rw [hpow]
    exact (QuotientGroup.eq_one_iff (N := J) _).mpr hmem
  have hfinpow : IsOfFinOrder a :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, haN⟩
  have hrange : Set.range (fun k : ℤ => q (Multiplicative.ofAdd (intToZHat k))) =
      (Subgroup.zpowers a : Set (Multiplicative ZHat ⧸ J)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      change q (Multiplicative.ofAdd (intToZHat k)) ∈
        (Subgroup.zpowers a : Set (Multiplicative ZHat ⧸ J))
      rw [hint]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨k, hint k⟩
  have hfinite : (Set.range (fun k : ℤ =>
      q (Multiplicative.ofAdd (intToZHat k)))).Finite := by
    rw [hrange]
    exact hfinpow.finite_zpowers
  letI : IsClosed (J : Set (Multiplicative ZHat)) := hJ
  letI : T2Space (Multiplicative ZHat ⧸ J) := inferInstance
  have hclosed := hfinite.isClosed
  have huniv : Set.range (fun k : ℤ =>
      q (Multiplicative.ofAdd (intToZHat k))) = Set.univ := by
    calc
      _ = closure (Set.range (fun k : ℤ =>
          q (Multiplicative.ofAdd (intToZHat k)))) := hclosed.closure_eq.symm
      _ = Set.univ := hdense.closure_range
  haveI : Finite (Multiplicative ZHat ⧸ J) :=
    Finite.of_finite_univ (huniv ▸ hfinite)
  letI : J.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
  exact J.isOpen_of_isClosed_of_finiteIndex hJ

private theorem frobenius_pow
    (d : G →* Multiplicative ZHat) (H : Subgroup G) {σ : G}
    (hσ : IsFrobeniusOver d H σ) {m : ℕ} (hm : 0 < m) :
    IsFrobeniusOver d H (σ ^ m) := by
  obtain ⟨hσH, hf, n, hn, hdσ⟩ := hσ
  refine ⟨H.pow_mem hσH m, hf, n * m, Nat.mul_pos hn hm, ?_⟩
  rw [map_pow, hdσ]
  apply Multiplicative.ext
  funext p
  change m • ((n * fdeg d H : ℕ) : ℤ_[p.1]) =
    (((n * m) * fdeg d H : ℕ) : ℤ_[p.1])
  simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm]

private theorem frobenius_of_pos_integer_degree
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) {σ : G}
    (hσH : σ ∈ H) {N : ℕ} (hN : 0 < N)
    (hdσ : d σ = Multiplicative.ofAdd ((N : ℕ) : ZHat)) :
    IsFrobeniusOver d H σ := by
  have hf : fdeg d H ≠ 0 := fdeg_ne_zero_of_isOpen d hd_surj H hH
  have hmem : Multiplicative.ofAdd ((N : ℕ) : ZHat) ∈ H.map d := by
    rw [← hdσ]
    exact ⟨σ, hσH, rfl⟩
  have hdiv : fdeg d H ∣ N :=
    (integer_mem_open_subgroup_iff_dvd (H.map d)
      (image_isOpen_of_isOpen d hd_cont hd_surj H hH) N).mp hmem
  obtain ⟨n, hn⟩ := hdiv
  have hnpos : 0 < n := by
    by_contra hc
    have : n = 0 := Nat.eq_zero_of_not_pos hc
    simp [this] at hn
    omega
  refine ⟨hσH, hf, n, hnpos, ?_⟩
  rw [hdσ]
  congr 1
  rw [hn]
  simp [fdeg, Nat.mul_comm]

private theorem natCast_zHat_injective :
    Function.Injective (fun n : ℕ => (n : ZHat)) := by
  intro a b hab
  have h2 := congrFun hab (⟨2, Nat.prime_two⟩ : Nat.Primes)
  change (a : ℤ_[2]) = (b : ℤ_[2]) at h2
  exact_mod_cast h2

private theorem frobenius_ne_self_pow
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {σ : G} (hσ : IsFrobeniusOver d H σ)
    {n : ℕ} (hn : 1 < n) : σ ≠ σ ^ n := by
  intro heq
  obtain ⟨_, hf, k, hk, hd⟩ := hσ
  have hd' := congrArg d heq
  rw [map_pow, hd] at hd'
  have hcast : ((k * fdeg d H : ℕ) : ZHat) =
      (((k * n) * fdeg d H : ℕ) : ZHat) := by
    have hcast' := congrArg Multiplicative.toAdd hd'
    simpa [nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_comm] using hcast'
  have hnat := natCast_zHat_injective hcast
  have hfp : 0 < fdeg d H := Nat.pos_of_ne_zero hf
  have hcancel : fdeg d H = n * fdeg d H :=
    Nat.eq_of_mul_eq_mul_left hk (by simpa [mul_assoc] using hnat)
  nlinarith

private theorem frobenius_pow_injective
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {σ : G} (hσ : IsFrobeniusOver d H σ) :
    Function.Injective (fun n : ℕ => σ ^ n) := by
  intro m n heq
  obtain ⟨_, hf, k, hk, hd⟩ := hσ
  have hdm := congrArg d heq
  rw [map_pow, map_pow, hd] at hdm
  have hcast : ((m * (k * fdeg d H) : ℕ) : ZHat) =
      ((n * (k * fdeg d H) : ℕ) : ZHat) := by
    have h := congrArg Multiplicative.toAdd hdm
    simpa [nsmul_eq_mul, Nat.cast_mul, mul_assoc] using h
  have hnat := natCast_zHat_injective hcast
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hk (Nat.pos_of_ne_zero hf)) hnat

private theorem primitive_power_exponent_eq_one
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {σ τ : G} (hσ : IsPrimitiveFrobenius d H σ)
    (hτ : IsFrobeniusOver d H τ) {n : ℕ} (hn : 0 < n)
    (heq : σ = τ ^ n) : n = 1 := by
  by_contra hne
  have hn' : 1 < n := by omega
  apply hσ.2
  refine ⟨τ, hτ, ?_, n, hn', heq⟩
  intro hτeq
  exact frobenius_ne_self_pow d H hτ hn' (hτeq.trans heq)

private theorem frobenius_root_exponent_le_degree
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {σ τ : G} (hσ : IsFrobeniusOver d H σ)
    (hτ : IsFrobeniusOver d H τ)
    {m : ℕ} (hm : 0 < m) (heq : σ = τ ^ m) :
    m ≤ (Classical.choose hσ.2.2) * fdeg d H := by
  classical
  let n := Classical.choose hσ.2.2
  have hn : 0 < n := (Classical.choose_spec hσ.2.2).1
  have hdσ : d σ = Multiplicative.ofAdd ((n * fdeg d H : ℕ) : ZHat) :=
    (Classical.choose_spec hσ.2.2).2
  obtain ⟨_, hf, k, hk, hdτ⟩ := hτ
  have hdm := congrArg d heq
  rw [map_pow, hdτ, hdσ] at hdm
  have hcast : ((n * fdeg d H : ℕ) : ZHat) =
      ((m * (k * fdeg d H) : ℕ) : ZHat) := by
    have h := congrArg Multiplicative.toAdd hdm
    simpa [nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_comm] using h
  have hnat := natCast_zHat_injective hcast
  have hdiv : m ∣ n * fdeg d H := ⟨k * fdeg d H, hnat⟩
  exact Nat.le_of_dvd (Nat.mul_pos hn (Nat.pos_of_ne_zero hf)) hdiv

private theorem exists_primitive_frobenius_root
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {σ : G} (hσ : IsFrobeniusOver d H σ) :
    ∃ τ : G, ∃ m : ℕ, IsPrimitiveFrobenius d H τ ∧
      0 < m ∧ σ = τ ^ m := by
  classical
  let N := (Classical.choose hσ.2.2) * fdeg d H
  have hN : 0 < N := Nat.mul_pos
    (Classical.choose_spec hσ.2.2).1 (Nat.pos_of_ne_zero hσ.2.1)
  let S : Finset ℕ := (Finset.Icc 1 N).filter
    (fun m => ∃ τ : G, IsFrobeniusOver d H τ ∧ σ = τ ^ m)
  have hS : S.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, hN⟩,
      σ, hσ, by simp⟩⟩
  let m := S.max' hS
  have hmS : m ∈ S := Finset.max'_mem S hS
  obtain ⟨hmIcc, τ, hτ, heq⟩ := Finset.mem_filter.mp hmS
  have hmpos : 0 < m := (Finset.mem_Icc.mp hmIcc).1
  have hprimitive : IsPrimitiveFrobenius d H τ := by
    refine ⟨hτ, ?_⟩
    rintro ⟨ρ, hρ, hne, q, hq, hτeq⟩
    have hqpos : 0 < q := by omega
    have hnew : σ = ρ ^ (q * m) := by
      calc
        σ = τ ^ m := heq
        _ = (ρ ^ q) ^ m := by rw [hτeq]
        _ = ρ ^ (q * m) := (pow_mul ρ q m).symm
    have hnewle : q * m ≤ N :=
      frobenius_root_exponent_le_degree d H hσ hρ
        (Nat.mul_pos hqpos hmpos) hnew
    have hnewS : q * m ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hqpos hmpos, hnewle⟩, ρ, hρ, hnew⟩
    have hmax : q * m ≤ m := Finset.le_max' S (q * m) hnewS
    nlinarith
  exact ⟨τ, m, hprimitive, hmpos, heq⟩

private theorem degree_zpow_mul
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {τ ρ : G} {a b : ℕ}
    (hτ : d τ = Multiplicative.ofAdd ((a * fdeg d H : ℕ) : ZHat))
    (hρ : d ρ = Multiplicative.ofAdd ((b * fdeg d H : ℕ) : ZHat))
    (u v : ℤ) :
    d (τ ^ u * ρ ^ v) =
      Multiplicative.ofAdd (((u * a + v * b) * (fdeg d H : ℤ) : ℤ) : ZHat) := by
  rw [map_mul, map_zpow, map_zpow, hτ, hρ]
  apply Multiplicative.ext
  funext p
  change u • ((a * fdeg d H : ℕ) : ℤ_[p.1]) +
      v • ((b * fdeg d H : ℕ) : ℤ_[p.1]) =
      (((u * a + v * b) * (fdeg d H : ℤ) : ℤ) : ℤ_[p.1])
  simp [zsmul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_add,
    add_mul, mul_assoc, mul_comm, mul_left_comm]

private theorem primitive_frobenius_eq_of_commutes
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (K H : Subgroup G) {σ τ ρ : G}
    (hσ : IsFrobeniusOver d K σ)
    (hτ : IsPrimitiveFrobenius d H τ)
    (hρ : IsPrimitiveFrobenius d H ρ)
    (hτcomm : τ * σ = σ * τ)
    (hρcomm : ρ * σ = σ * ρ) : τ = ρ := by
  obtain ⟨hτH, hf, a, ha, hdτ⟩ := hτ.1
  obtain ⟨hρH, _, b, hb, hdρ⟩ := hρ.1
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let c : G := τ ^ (Nat.gcdA a b) * ρ ^ (Nat.gcdB a b)
  have hcH : c ∈ H :=
    H.mul_mem (H.zpow_mem hτH _) (H.zpow_mem hρH _)
  have hbez : (g : ℤ) = Nat.gcdA a b * a + Nat.gcdB a b * b := by
    simpa [g, mul_comm] using Nat.gcd_eq_gcd_ab a b
  have hdc : d c = Multiplicative.ofAdd ((g * fdeg d H : ℕ) : ZHat) := by
    have h := degree_zpow_mul d H hdτ hdρ (Nat.gcdA a b) (Nat.gcdB a b)
    rw [← hbez] at h
    simpa [c, Nat.cast_mul] using h
  have hcFrob : IsFrobeniusOver d H c :=
    ⟨hcH, hf, g, hg, hdc⟩
  have hccomm : c * σ = σ * c :=
    ((Commute.zpow_left hτcomm _).mul_left
      (Commute.zpow_left hρcomm _)).eq
  have hroot (t : G) (ht : t * σ = σ * t)
      (htdeg : d t = Multiplicative.ofAdd ((a * fdeg d H : ℕ) : ZHat))
      (hdiv : g ∣ a) : t = c ^ (a / g) := by
    have hmul : a / g * g = a := Nat.div_mul_cancel hdiv
    have hpowdeg : d (c ^ (a / g)) = d t := by
      rw [map_pow, hdc, htdeg]
      apply Multiplicative.ext
      funext p
      change (a / g) • ((g * fdeg d H : ℕ) : ℤ_[p.1]) =
        ((a * fdeg d H : ℕ) : ℤ_[p.1])
      calc
        (a / g) • ((g * fdeg d H : ℕ) : ℤ_[p.1]) =
            ((((a / g) * g) * fdeg d H : ℕ) : ℤ_[p.1]) := by
              simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
        _ = ((a * fdeg d H : ℕ) : ℤ_[p.1]) := by rw [hmul]
    exact degree_injective_on_centralizer d hd_cont hproc K hσ
      ht ((Commute.pow_left hccomm _).eq) hpowdeg.symm
  have haDiv : g ∣ a := Nat.gcd_dvd_left a b
  have hbDiv : g ∣ b := Nat.gcd_dvd_right a b
  have haMul : a / g * g = a := Nat.div_mul_cancel haDiv
  have hbMul : b / g * g = b := Nat.div_mul_cancel hbDiv
  have haPos : 0 < a / g := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    simp [hz] at haMul
    omega
  have hbPos : 0 < b / g := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    simp [hz] at hbMul
    omega
  have hτpow : τ = c ^ (a / g) := hroot τ hτcomm hdτ haDiv
  have hτone := primitive_power_exponent_eq_one d H hτ hcFrob haPos hτpow
  have hτdegree : a = g := by simpa [hτone] using haMul.symm
  have hρpow : ρ = c ^ (b / g) := by
    have hpowdeg : d (c ^ (b / g)) = d ρ := by
      rw [map_pow, hdc, hdρ]
      apply Multiplicative.ext
      funext p
      change (b / g) • ((g * fdeg d H : ℕ) : ℤ_[p.1]) =
        ((b * fdeg d H : ℕ) : ℤ_[p.1])
      calc
        (b / g) • ((g * fdeg d H : ℕ) : ℤ_[p.1]) =
            ((((b / g) * g) * fdeg d H : ℕ) : ℤ_[p.1]) := by
              simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
        _ = ((b * fdeg d H : ℕ) : ℤ_[p.1]) := by rw [hbMul]
    exact degree_injective_on_centralizer d hd_cont hproc K hσ
      hρcomm ((Commute.pow_left hccomm _).eq) hpowdeg.symm
  have hρone := primitive_power_exponent_eq_one d H hρ hcFrob hbPos hρpow
  have hρdegree : b = g := by simpa [hρone] using hbMul.symm
  have hdegEq : d τ = d ρ := by
    rw [hdτ, hdρ, hτdegree, hρdegree]
  exact degree_injective_on_centralizer d hd_cont hproc K hσ
    hτcomm hρcomm hdegEq

private theorem frobenius_eq_pow_of_commutes_primitive
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (K : Subgroup G) {τ ρ : G}
    (hτ : IsPrimitiveFrobenius d K τ)
    (hρ : IsFrobeniusOver d K ρ)
    (hcomm : τ * ρ = ρ * τ) :
    ∃ m : ℕ, 0 < m ∧ ρ = τ ^ m := by
  obtain ⟨r, m, hr, hm, hρpow⟩ := exists_primitive_frobenius_root d K hρ
  have hrcomm : r * ρ = ρ * r := by
    rw [hρpow]
    exact ((Commute.refl r).pow_right m).eq
  have hτr := primitive_frobenius_eq_of_commutes d hd_cont hproc K K hρ
    hτ hr hcomm hrcomm
  exact ⟨m, hm, by simpa [hτr] using hρpow⟩

private theorem commute_of_commutes_frobenius
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (K : Subgroup G) {σ x y : G}
    (hσ : IsFrobeniusOver d K σ)
    (hx : x * σ = σ * x) (hy : y * σ = σ * y) :
    x * y = y * x := by
  have hxy : (x * y) * σ = σ * (x * y) :=
    ((show Commute x σ from hx).mul_left (show Commute y σ from hy)).eq
  have hyx : (y * x) * σ = σ * (y * x) :=
    ((show Commute y σ from hy).mul_left (show Commute x σ from hx)).eq
  apply degree_injective_on_centralizer d hd_cont hproc K hσ hxy hyx
  simp [map_mul, mul_comm]

private theorem frobenius_conj
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {τ g : G} (hτ : IsFrobeniusOver d H τ) (hg : g ∈ H) :
    IsFrobeniusOver d H (g * τ * g⁻¹) := by
  obtain ⟨hτH, hf, n, hn, hdτ⟩ := hτ
  refine ⟨H.mul_mem (H.mul_mem hg hτH) (H.inv_mem hg), hf,
    n, hn, ?_⟩
  rw [map_mul, map_mul, map_inv, hdτ]
  exact mul_inv_cancel_comm _ _

private theorem primitive_frobenius_conj
    (d : G →* Multiplicative ZHat) (H : Subgroup G)
    {τ h : G} (hτ : IsPrimitiveFrobenius d H τ) (hh : h ∈ H) :
    IsPrimitiveFrobenius d H (h * τ * h⁻¹) := by
  refine ⟨frobenius_conj d H hτ.1 hh, ?_⟩
  rintro ⟨ρ, hρ, hne, n, hn, heq⟩
  let ρ' : G := h⁻¹ * ρ * h
  have hρ' : IsFrobeniusOver d H ρ' := by
    simpa [ρ'] using frobenius_conj d H hρ (H.inv_mem hh)
  have hne' : ρ' ≠ τ := by
    intro he
    apply hne
    calc
      ρ = h * ρ' * h⁻¹ := by dsimp [ρ']; group
      _ = h * τ * h⁻¹ := by rw [he]
  have heq' : τ = ρ' ^ n := by
    calc
      τ = h⁻¹ * (h * τ * h⁻¹) * h := by group
      _ = h⁻¹ * ρ ^ n * h := by rw [heq]
      _ = ρ' ^ n := by
        dsimp [ρ']
        simpa only [inv_inv] using
          (conj_pow (a := h⁻¹) (b := ρ) (i := n)).symm
  exact hτ.2 ⟨ρ', hρ', hne', n, hn, heq'⟩

private theorem primitive_conj_pow_of_minimal
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (K L : Subgroup G) (hK : IsOpen (K : Set G))
    (hL : IsOpen (L : Set G)) (hLK : L ≤ K)
    {τ g : G} (hτ : IsPrimitiveFrobenius d K τ) (hg : g ∈ K)
    {e : ℕ} (he : 0 < e)
    (hmem : g⁻¹ * τ ^ e * g ∈ L)
    (hmin : ∀ k : ℕ, 0 < k → g⁻¹ * τ ^ k * g ∈ L → e ≤ k) :
    IsPrimitiveFrobenius d L (g⁻¹ * τ ^ e * g) := by
  obtain ⟨_, _, a, ha, hdτ⟩ := hτ.1
  have hdeg : d (g⁻¹ * τ ^ e * g) =
      Multiplicative.ofAdd (((e * (a * fdeg d K) : ℕ) : ZHat)) := by
    rw [map_mul, map_mul, map_inv, map_pow, hdτ]
    apply Multiplicative.ext
    funext p
    change -(d g).toAdd p + e • ((a * fdeg d K : ℕ) : ℤ_[p.1]) +
      (d g).toAdd p = ((e * (a * fdeg d K) : ℕ) : ℤ_[p.1])
    simp [nsmul_eq_mul, Nat.cast_mul, add_comm, add_left_comm, add_assoc]
  have hσF : IsFrobeniusOver d L (g⁻¹ * τ ^ e * g) :=
    frobenius_of_pos_integer_degree d hd_cont hd_surj L hL hmem
      (Nat.mul_pos he (Nat.mul_pos ha (Nat.pos_of_ne_zero hτ.1.2.1))) hdeg
  obtain ⟨ρ, m, hρ, hm, hσpow⟩ :=
    exists_primitive_frobenius_root d L hσF
  let ρ' : G := g * ρ * g⁻¹
  have hρ'K : ρ' ∈ K :=
    K.mul_mem (K.mul_mem hg (hLK hρ.1.1)) (K.inv_mem hg)
  obtain ⟨_, _, b, hb, hdρ⟩ := hρ.1
  have hdρ' : d ρ' = Multiplicative.ofAdd (((b * fdeg d L : ℕ) : ZHat)) := by
    dsimp [ρ']
    rw [map_mul, map_mul, map_inv, hdρ]
    exact mul_inv_cancel_comm _ _
  have hρ'F : IsFrobeniusOver d K ρ' :=
    frobenius_of_pos_integer_degree d hd_cont hd_surj K hK hρ'K
      (Nat.mul_pos hb (Nat.pos_of_ne_zero hρ.1.2.1)) hdρ'
  have hτe : IsFrobeniusOver d K (τ ^ e) := frobenius_pow d K hτ.1 he
  have hpow : τ ^ e = ρ' ^ m := by
    calc
      τ ^ e = g * (g⁻¹ * τ ^ e * g) * g⁻¹ := by group
      _ = g * ρ ^ m * g⁻¹ := by rw [hσpow]
      _ = ρ' ^ m := conj_pow.symm
  have hτcomm : τ * τ ^ e = τ ^ e * τ := ((Commute.refl τ).pow_right e).eq
  have hρcomm : ρ' * τ ^ e = τ ^ e * ρ' := by
    rw [hpow]
    exact ((Commute.refl ρ').pow_right m).eq
  have hτρ' : τ * ρ' = ρ' * τ :=
    commute_of_commutes_frobenius d hd_cont hproc K hτe hτcomm hρcomm
  obtain ⟨k, hk, hρ'pow⟩ :=
    frobenius_eq_pow_of_commutes_primitive d hd_cont hproc K hτ hρ'F hτρ'
  have hρback : ρ = g⁻¹ * ρ' * g := by dsimp [ρ']; group
  have hkmem : g⁻¹ * τ ^ k * g ∈ L := by
    rw [← hρ'pow, ← hρback]
    exact hρ.1.1
  have heneq : e = k * m := by
    apply frobenius_pow_injective d K hτ.1
    calc
      τ ^ e = ρ' ^ m := hpow
      _ = (τ ^ k) ^ m := by rw [hρ'pow]
      _ = τ ^ (k * m) := (pow_mul τ k m).symm
  have hkle : e ≤ k := hmin k hk hkmem
  have hmone : m = 1 := by nlinarith
  rw [hmone, pow_one] at hσpow
  rw [hσpow]
  exact hρ

private theorem frobenius_power_over_open_subgroup
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (K H : Subgroup G) (hH : IsOpen (H : Set G))
    {τ : G} (hτ : IsFrobeniusOver d K τ)
    {n : ℕ} (hn : 0 < n) (hmem : τ ^ n ∈ H) :
    IsFrobeniusOver d H (τ ^ n) := by
  obtain ⟨_, hf, k, hk, hdτ⟩ := hτ
  have hN : 0 < n * (k * fdeg d K) :=
    Nat.mul_pos hn (Nat.mul_pos hk (Nat.pos_of_ne_zero hf))
  apply frobenius_of_pos_integer_degree d hd_cont hd_surj H hH hmem hN
  rw [map_pow, hdτ]
  apply Multiplicative.ext
  funext p
  change n • ((k * fdeg d K : ℕ) : ℤ_[p.1]) =
    ((n * (k * fdeg d K) : ℕ) : ℤ_[p.1])
  simp [nsmul_eq_mul, Nat.cast_mul]

private theorem exists_bounded_power_mem_of_isOpen
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (σ : G) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H.index ∧ σ ^ n ∈ H := by
  letI : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  exact H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite σ

private theorem exists_least_power_mem_of_isOpen
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (τ : G) :
    ∃ e : ℕ, 0 < e ∧ e ≤ H.index ∧ τ ^ e ∈ H ∧
      ∀ n : ℕ, τ ^ n ∈ H → e ∣ n := by
  classical
  obtain ⟨m, hmpos, hmle, hmem⟩ :=
    exists_bounded_power_mem_of_isOpen H hH τ
  let hex : ∃ e : ℕ, 0 < e ∧ τ ^ e ∈ H := ⟨m, hmpos, hmem⟩
  let e := Nat.find hex
  have he : 0 < e ∧ τ ^ e ∈ H := Nat.find_spec hex
  have hele : e ≤ H.index :=
    (Nat.find_min' hex ⟨hmpos, hmem⟩).trans hmle
  refine ⟨e, he.1, hele, he.2, fun n hn => ?_⟩
  have hrem : τ ^ (n % e) ∈ H := by
    have hdecomp : τ ^ n = τ ^ (n % e) * (τ ^ e) ^ (n / e) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      exact (Nat.mod_add_div n e).symm
    rw [hdecomp] at hn
    exact (H.mul_mem_cancel_right (H.pow_mem he.2 _)).mp hn
  have hrzero : n % e = 0 := by
    by_contra hne
    have hrpos : 0 < n % e := Nat.pos_of_ne_zero hne
    have hrlt : n % e < e := Nat.mod_lt _ he.1
    exact (Nat.find_min hex hrlt) ⟨hrpos, hrem⟩
  exact Nat.dvd_of_mod_eq_zero hrzero

private theorem primitive_power_exponent_le_index
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (K H : Subgroup G) (hH : IsOpen (H : Set G))
    {τ σ : G} (hτ : IsFrobeniusOver d K τ)
    (hσ : IsPrimitiveFrobenius d H σ)
    {n : ℕ} (hn : 0 < n) (heq : σ = τ ^ n) :
    n ≤ H.index := by
  obtain ⟨e, hepos, hele, hemem, hediv⟩ :=
    exists_least_power_mem_of_isOpen H hH τ
  have hσmem : τ ^ n ∈ H := heq ▸ hσ.1.1
  obtain ⟨q, hq⟩ := hediv n hσmem
  have hqpos : 0 < q := by
    by_contra hc
    have : q = 0 := Nat.eq_zero_of_not_pos hc
    simp [this] at hq
    omega
  have hτe : IsFrobeniusOver d H (τ ^ e) :=
    frobenius_power_over_open_subgroup d hd_cont hd_surj K H hH hτ hepos hemem
  have heq' : σ = (τ ^ e) ^ q := by
    calc
      σ = τ ^ n := heq
      _ = τ ^ (e * q) := by rw [hq]
      _ = (τ ^ e) ^ q := pow_mul τ e q
  have hqone := primitive_power_exponent_eq_one d H hσ hτe hqpos heq'
  rw [hqone, mul_one] at hq
  simpa [hq] using hele

private theorem conjClassIn_conj_left
    (H : Subgroup G) {a h : G} (hh : h ∈ H) :
    conjClassIn H (h * a * h⁻¹) = conjClassIn H a := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * h, H.mul_mem ht hh, ?_⟩
    group
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * h⁻¹, H.mul_mem ht (H.inv_mem hh), ?_⟩
    group

private theorem finite_conjClassIn_of_isOpen
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (a : G) :
    (Set.range fun g : G => conjClassIn H (g * a * g⁻¹)).Finite := by
  classical
  letI : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  let F : G ⧸ H → Set G := fun q =>
    conjClassIn H ((Quotient.out q)⁻¹ * a * Quotient.out q)
  apply (Set.finite_range F).subset
  rintro P ⟨g, rfl⟩
  let q : G ⧸ H := Quotient.mk'' g⁻¹
  let t : G := Quotient.out q
  have hq : (Quotient.mk'' t : G ⧸ H) = Quotient.mk'' g⁻¹ :=
    Quotient.out_eq q
  have hrel : t⁻¹ * g⁻¹ ∈ H := by
    have he := Quotient.eq''.mp hq
    simpa only [QuotientGroup.leftRel_apply] using he
  have hh : g * t ∈ H := by
    have hi := H.inv_mem hrel
    simpa [mul_inv_rev] using hi
  refine ⟨q, ?_⟩
  change conjClassIn H (t⁻¹ * a * t) = conjClassIn H (g * a * g⁻¹)
  symm
  calc
    conjClassIn H (g * a * g⁻¹) =
        conjClassIn H ((g * t) * (t⁻¹ * a * t) * (g * t)⁻¹) := by
          congr 1
          group
    _ = conjClassIn H (t⁻¹ * a * t) := conjClassIn_conj_left H hh

/-- Open subgroups between the infinite extension and its base. -/
def FiniteSubext (GLinf G_K : Subgroup G) : Type _ :=
  {H : Subgroup G // GLinf ≤ H ∧ H ≤ G_K ∧ IsOpen (H : Set G)}

/-- Compatible microprimes over the finite subextensions. -/
def specInfinite (d : G →* Multiplicative ZHat) (GLinf G_K : Subgroup G) : Type _ :=
  {fam : (α : FiniteSubext GLinf G_K) → {P : Set G // P ∈ spec d α.1} //
    ∀ α β : FiniteSubext GLinf G_K, β.1 ≤ α.1 → LiesOver (fam β).1 (fam α).1}

/-- The ordinary finite-level definition yields no microprime over the algebraic closure. -/
theorem statement_a
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H) :
    ∀ P : Set G, P ∉ spec d (⊥ : Subgroup G) := by
  intro P ⟨σ, hσ, _⟩
  have hinf : Infinite (Multiplicative ZHat) := by
    exact Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd (n : ZHat))
      (fun a b h => natCast_zHat_injective (congrArg Multiplicative.toAdd h))
  have hzero : fdeg d (⊥ : Subgroup G) = 0 := by
    unfold fdeg
    simp [Subgroup.index_bot, Nat.card_eq_zero_of_infinite]
  exact hσ.1.2.1 hzero

/-- Every finite-level microprime is the projection of a compatible family. -/
theorem statement_b
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (G_K : Subgroup G) (hGK : IsOpen (G_K : Set G)) :
    ∀ α : FiniteSubext (⊥ : Subgroup G) G_K,
      Function.Surjective (fun x : specInfinite d ⊥ G_K => x.1 α) := by
  classical
  intro α P
  obtain ⟨σ, hσ, hP⟩ := P.2
  have hσK : IsFrobeniusOver d G_K σ := by
    obtain ⟨hσα, hf, n, hn, hdσ⟩ := hσ.1
    exact frobenius_of_pos_integer_degree d hd_cont hd_surj G_K hGK
      (α.2.2.1 hσα) (Nat.mul_pos hn (Nat.pos_of_ne_zero hf)) hdσ
  obtain ⟨τ, m, hτ, hm, hσpow⟩ := exists_primitive_frobenius_root d G_K hσK
  let period (β : FiniteSubext (⊥ : Subgroup G) G_K) : ℕ :=
    Classical.choose (exists_least_power_mem_of_isOpen β.1 β.2.2.2 τ)
  have period_spec (β : FiniteSubext (⊥ : Subgroup G) G_K) :
      0 < period β ∧ period β ≤ β.1.index ∧ τ ^ period β ∈ β.1 ∧
        ∀ n : ℕ, τ ^ n ∈ β.1 → period β ∣ n :=
    Classical.choose_spec (exists_least_power_mem_of_isOpen β.1 β.2.2.2 τ)
  have primitive (β : FiniteSubext (⊥ : Subgroup G) G_K) :
      IsPrimitiveFrobenius d β.1 (τ ^ period β) := by
    have hmin : ∀ k : ℕ, 0 < k → τ ^ k ∈ β.1 → period β ≤ k := by
      intro k hk hmem
      exact Nat.le_of_dvd hk ((period_spec β).2.2.2 k hmem)
    simpa using primitive_conj_pow_of_minimal d hd_cont hd_surj hproc
      G_K β.1 hGK β.2.2.2 β.2.2.1 hτ G_K.one_mem
      (period_spec β).1 (by simpa using (period_spec β).2.2.1)
      (by simpa using hmin) (g := (1 : G))
  let fam (β : FiniteSubext (⊥ : Subgroup G) G_K) :
      {Q : Set G // Q ∈ spec d β.1} :=
    ⟨conjClassIn β.1 (τ ^ period β), ⟨τ ^ period β, primitive β, rfl⟩⟩
  have compatible : ∀ β γ : FiniteSubext (⊥ : Subgroup G) G_K,
      γ.1 ≤ β.1 → LiesOver (fam γ).1 (fam β).1 := by
    intro β γ hγβ
    obtain ⟨n, hn⟩ := (period_spec β).2.2.2 (period γ)
      (hγβ (period_spec γ).2.2.1)
    have hnpos : 0 < n := by
      by_contra hc
      have hnzero : n = 0 := Nat.eq_zero_of_not_pos hc
      simp [hnzero] at hn
      have hγpos := (period_spec γ).1
      omega
    refine ⟨τ ^ period γ, ⟨1, γ.1.one_mem, by simp [conjClassIn]⟩,
      τ ^ period β, ⟨1, β.1.one_mem, by simp [conjClassIn]⟩, n, hnpos, ?_⟩
    rw [hn, pow_mul]
  have hediv : period α ∣ m := (period_spec α).2.2.2 m (hσpow ▸ hσ.1.1)
  obtain ⟨q, hq⟩ := hediv
  have hqpos : 0 < q := by
    by_contra hc
    have : q = 0 := Nat.eq_zero_of_not_pos hc
    simp [this] at hq
    omega
  have hσeq : σ = (τ ^ period α) ^ q := by
    rw [hσpow, hq, pow_mul]
  have hqone := primitive_power_exponent_eq_one d α.1 hσ
    (primitive α).1 hqpos hσeq
  have hperiod : period α = m := by
    simpa [hqone] using hq.symm
  refine ⟨⟨fam, compatible⟩, ?_⟩
  apply Subtype.ext
  change conjClassIn α.1 (τ ^ period α) = P.1
  rw [hperiod, ← hσpow]
  exact hP.symm

/-- The two descriptions of microprimes over the algebraic closure. -/
theorem statement
    (d : G →* Multiplicative ZHat) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (hproc : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsProcyclic H)
    (G_K : Subgroup G) (hGK : IsOpen (G_K : Set G)) :
    (∀ P : Set G, P ∉ spec d (⊥ : Subgroup G)) ∧
    (∀ α : FiniteSubext (⊥ : Subgroup G) G_K,
      Function.Surjective (fun x : specInfinite d ⊥ G_K => x.1 α)) := by
  exact ⟨statement_a d hd_cont hd_surj hproc,
    statement_b d hd_cont hd_surj hproc G_K hGK⟩

end IV_4_ex3

end

end Sec4

end Neukirch_ANT_IV_4_Ex3
