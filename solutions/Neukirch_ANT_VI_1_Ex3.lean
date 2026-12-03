/- @problem
id:          NT-0353
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 1.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_1_Ex3.lean
status:      in-review
targets:     exercise_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/362
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_1_Ex3


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

instance instFactPrimeCoe (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- The profinite completion `Ẑ = ∏_p ℤ_p` of the integers (a genuine model: the
product of the `p`-adic integers over all primes `p`). Used for the
`Ẑ`-exponentiation appearing in §1 Exercises 3–10. -/
abbrev ZHat : Type := (p : Nat.Primes) → ℤ_[(p : ℕ)]

/-- The canonical ring map `ℤ → Ẑ` (diagonal into each `ℤ_p`). -/
noncomputable def intToZHat : ℤ →+* ZHat :=
  Pi.ringHom (fun p => Int.castRingHom ℤ_[(p : ℕ)])

open scoped Topology
open Filter
open CategoryTheory
open CategoryTheory.Limits

universe u

private theorem toZModPow_continuous (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ k)), tendsto_pure]
  apply Metric.mem_nhds_iff.mpr
  refine ⟨(p : ℝ) ^ (-k : ℤ), zpow_pos (by exact_mod_cast
    (Fact.out : p.Prime).pos) _, ?_⟩
  intro z hz
  have hnorm : ‖z - a‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  have hker : PadicInt.toZModPow k (z - a) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hnorm
  rwa [map_sub, sub_eq_zero] at hker


private theorem diagonal_dense : DenseRange intToZHat := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x, hx⟩
  obtain ⟨J, O, hO, hsub⟩ := isOpen_pi_iff.mp hU x hx
  have happrox (p : J) : ∃ k : ℕ, ∀ y : ℤ_[(p : Nat.Primes).1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k (x p) → y ∈ O p := by
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp (hO p p.property).1 (x p)
      (hO p p.property).2
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt (p : Nat.Primes).1 hε
    refine ⟨k, fun y hy => he ?_⟩
    have hz : PadicInt.toZModPow k (y - x p) = 0 := by rw [map_sub, hy, sub_self]
    have hn : ‖y - x p‖ ≤ ((p : Nat.Primes).1 : ℝ) ^ (-k : ℤ) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact hz
    exact (show dist y (x p) < ε from lt_of_le_of_lt (by simpa [dist_eq_norm] using hn) hk)
  choose k hk using happrox
  let a (p : J) : ℕ := PadicInt.appr (x p) (k p)
  let m (p : J) : ℕ := (p : Nat.Primes).1 ^ k p
  have hcop : Pairwise (fun p q : J => (m p).Coprime (m q)) := by
    intro p q hpq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (p : Nat.Primes).property (q : Nat.Primes).property).mpr
    intro h
    apply hpq
    exact Subtype.ext (Subtype.ext h)
  letI : NeZero (∏ p : J, m p) := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (p : Nat.Primes).property.ne_zero)⟩
  let E := ZMod.prodEquivPi m hcop
  let z := E.symm (fun p => (a p : ZMod (m p)))
  have hz (p : J) : (z.val : ZMod (m p)) = (a p : ZMod (m p)) := by
    have hz := congrFun (E.apply_symm_apply (fun p => (a p : ZMod (m p)))) p
    have he : E (z.val : ZMod (∏ p : J, m p)) p = (z.val : ZMod (m p)) := by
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
    (PadicInt.toZModPow (n.factorization p)).comp (Pi.evalRingHom (fun q : Nat.Primes => ℤ_[q.1]) pp)))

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

private theorem t2_of_totallyDisconnected (I : Type*) [CommGroup I]
    [TopologicalSpace I] [IsTopologicalGroup I] [TotallyDisconnectedSpace I] :
    T2Space I := by
  apply IsTopologicalGroup.t2Space_iff_one_closed.mpr
  have hsub : (closure ({1} : Set I)).Subsingleton :=
    (isPreconnected_singleton.closure).subsingleton
  have h : closure ({1} : Set I) = {1} := by
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_singleton_iff.mpr (hsub hx (subset_closure (Set.mem_singleton 1)))
    · exact subset_closure
  rw [← h]
  exact isClosed_closure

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
  letI : DiscreteTopology (P ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  letI : DiscreteTopology (P ⧸ M.toSubgroup) := QuotientGroup.discreteTopology M.isOpen'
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

/-- §1 Exercise 3: Write `I_K^1 = I_K^0 × I_∞^1` (norm-one idèles split into the
finite part `I_f^1 = ∏_{𝔭∤∞} U_𝔭` and the infinite part `I_∞^1 = ∏_{𝔭|∞} U_𝔭`).
Then `ℤ`-exponentiation on `I_f^1` extends by continuity to an exponentiation
`α^x` with exponents `x` in the profinite completion `Ẑ`.

We model the claim functionally: there is a continuous map
`Ẑ × I → I` extending the integer-power action `(n, α) ↦ α^n` on the
compact group `I = I_f^1` of finite units.

DEVIATION: `I_f^1 = ∏_{𝔭∤∞} U_𝔭` (a compact, totally disconnected — i.e.
profinite — abelian group) is taken as an abstract `CompactSpace`
`TotallyDisconnectedSpace` `CommGroup` `I`; the claim is that the integer powering
`ℤ → (I →* I)` extends continuously to `Ẑ`. -/
theorem exercise_1_3 (I : Type*) [CommGroup I] [TopologicalSpace I]
    [IsTopologicalGroup I] [CompactSpace I] [TotallyDisconnectedSpace I] :
    ∃ pow : (ZHat) → I → I,
      (Continuous fun p : (ZHat) × I => pow p.1 p.2) ∧
      (∀ (n : ℤ) (α : I), pow (intToZHat n) α = α ^ n) := by
  letI : T2Space I := t2_of_totallyDisconnected I
  let P : ProfiniteGrp := ProfiniteGrp.of I
  let e := P.continuousMulEquivLimittoFiniteQuotientFunctor
  refine ⟨fun z α => e.symm (limitPower P (z, α)), ?_, ?_⟩
  · exact e.symm.continuous.comp (limitPower_continuous P)
  · intro z α
    have h := limitPower_int P z α
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex3
