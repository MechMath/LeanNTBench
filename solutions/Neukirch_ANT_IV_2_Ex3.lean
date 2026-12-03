/- @problem
id:          NT-0279
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/289
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Neukirch_ANT_IV_2_Ex3




namespace Sec2

open Filter Topology CategoryTheory

namespace IV_2_ex3

/-- **Neukirch IV.§2, Exercise 3** (definition). "A *pro-`p`-group* is a profinite group `G`
whose quotients `G/N`, modulo all open normal subgroups `N`, are finite `p`-groups."
(For the ambient profinite `G` the finiteness of `G/N` is automatic; we state it verbatim.) -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal],
    IsOpen (N : Set G) → Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N)

section Helpers
variable {p : ℕ} [Fact p.Prime]

private lemma continuous_reduction (n : ℕ) : Continuous (@PadicInt.toZModPow p _ n) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  refine ⟨Metric.ball a ((p : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball,
    Metric.mem_ball_self (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _), ?_⟩
  intro b hb
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  apply (PadicInt.norm_le_pow_iff_mem_span_pow (b - a) n).mp
  exact (show ‖b - a‖ < (p : ℝ) ^ (-(n : ℤ)) by
    simpa only [Metric.mem_ball, dist_eq_norm] using hb).le

variable (Q : Type*) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]

private lemma finite_powers (hq : IsPGroup p Q) :
    ∃ F : Q × ℤ_[p] → Q, Continuous F ∧ ∀ (g : Q) (z : ℤ), F (g, z) = g ^ z := by
  classical
  obtain ⟨n, hn⟩ := hq.exists_card_eq
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let F : Q × ℤ_[p] → Q := fun x => x.1 ^ (PadicInt.toZModPow n x.2).val
  refine ⟨F, ?_, ?_⟩
  · exact (continuous_of_discreteTopology (f := fun x : Q × ZMod (p ^ n) =>
      x.1 ^ x.2.val)).comp (continuous_fst.prodMk ((continuous_reduction n).comp continuous_snd))
  · intro g z
    change g ^ (PadicInt.toZModPow n (z : ℤ_[p])).val = g ^ z
    rw [map_intCast]
    rw [← zpow_natCast]
    apply zpow_eq_zpow_iff_modEq.mpr
    apply Int.ModEq.of_dvd (n := (p ^ n : ℕ)) ?_ ?_
    · exact_mod_cast (hn ▸ orderOf_dvd_natCard g)
    · apply (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).mp
      simp

end Helpers

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 3.** "A pro-`p`-group is a profinite group `G` whose
quotients `G/N`, modulo all open normal subgroups `N`, are finite `p`-groups. Imitating
exercise 1, make sense of the powers `σᵃ`, for all `σ ∈ G` and `a ∈ ℤ_p`."

As in Exercise 1, "making sense of `σᵃ`" is rendered as the existence and uniqueness of a
continuous extension `G × ℤ_p → G` of the power map `G × ℤ → G`. -/
theorem statement (p : ℕ) [Fact p.Prime] (hG : IsProPGroup p G) :
    ∃! f : G × ℤ_[p] → G,
      Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ℤ_[p])) = σ ^ n := by
  classical
  let P := ProfiniteGrp.of G
  have hpow (N : OpenNormalSubgroup P) :
      ∃ F : ((ProfiniteGrp.diagram P).obj N) × ℤ_[p] → (ProfiniteGrp.diagram P).obj N,
        Continuous F ∧ ∀ (g : (ProfiniteGrp.diagram P).obj N) (z : ℤ), F (g, z) = g ^ z := by
    haveI : Finite ((ProfiniteGrp.diagram P).obj N) := (hG N.toSubgroup N.isOpen).1
    haveI : DiscreteTopology ((ProfiniteGrp.diagram P).obj N) := inferInstance
    apply finite_powers
    exact (hG N.toSubgroup N.isOpen).2
  let F (N : OpenNormalSubgroup P) := (hpow N).choose
  have hF (N : OpenNormalSubgroup P) : Continuous (F N) := (hpow N).choose_spec.1
  have hFint (N : OpenNormalSubgroup P) (g : (ProfiniteGrp.diagram P).obj N) (z : ℤ) :
      F N (g, z) = g ^ z := (hpow N).choose_spec.2 g z
  let R (N : OpenNormalSubgroup P) : G × ℤ_[p] → (ProfiniteGrp.diagram P).obj N :=
    fun x => F N (ProfiniteGrp.proj N x.1, x.2)
  have hR (N : OpenNormalSubgroup P) : Continuous (R N) :=
    (hF N).comp (((ProfiniteGrp.proj N).hom.continuous.comp continuous_fst).prodMk continuous_snd)
  have hRint (N : OpenNormalSubgroup P) (g : G) (z : ℤ) :
      R N (g, z) = ProfiniteGrp.proj N (g ^ z) := by
    dsimp [R]
    rw [hFint]
    exact ((ProfiniteGrp.proj N).hom.map_zpow g z).symm
  have hcompat (N M : OpenNormalSubgroup P) (u : N ⟶ M) (x : G × ℤ_[p]) :
      (ProfiniteGrp.diagram P).map u (R N x) = R M x := by
    have hcont₁ : Continuous (fun a : ℤ_[p] =>
        (ProfiniteGrp.diagram P).map u (R N (x.1, a))) :=
      ((ProfiniteGrp.diagram P).map u).hom.continuous.comp
        ((hR N).comp (continuous_const.prodMk continuous_id))
    have hcont₂ : Continuous (fun a : ℤ_[p] => R M (x.1, a)) :=
      (hR M).comp (continuous_const.prodMk continuous_id)
    apply congrFun (PadicInt.denseRange_intCast.equalizer hcont₁ hcont₂ ?_) x.2
    funext z
    simp only [Function.comp_apply, hRint]
    rfl
  let T : G × ℤ_[p] → ProfiniteGrp.limit (ProfiniteGrp.diagram P) :=
    fun x => ⟨fun N => R N x, fun N M u => hcompat N M u x⟩
  have hT : Continuous T := continuous_induced_rng.mpr (continuous_pi hR)
  let e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P
  let f : G × ℤ_[p] → G := fun x => e.symm (T x)
  have hf : Continuous f := e.symm.continuous.comp hT
  have hfint (g : G) (z : ℤ) : f (g, z) = g ^ z := by
    apply e.injective
    change e (e.symm (T (g, z))) = e (g ^ z)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    funext N
    exact hRint N g z
  refine ⟨f, ⟨hf, hfint⟩, ?_⟩
  intro f' hf'
  funext x
  have hcont₁ : Continuous (fun a : ℤ_[p] => f' (x.1, a)) :=
    hf'.1.comp (continuous_const.prodMk continuous_id)
  have hcont₂ : Continuous (fun a : ℤ_[p] => f (x.1, a)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  apply congrFun (PadicInt.denseRange_intCast.equalizer hcont₁ hcont₂ ?_) x.2
  funext z
  exact (hf'.2 x.1 z).trans (hfint x.1 z).symm

end IV_2_ex3

end Sec2

end Neukirch_ANT_IV_2_Ex3
