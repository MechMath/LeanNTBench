/- @problem
id:          NT-0277
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex1.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/287
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Neukirch_ANT_IV_2_Ex1




namespace Sec2

open Filter Topology CategoryTheory

/- ═══════════════ Preliminary: Ẑ = lim ℤ/nℤ (book p. 273–274) ═══════════════ -/

namespace IV_2_ZHat

/-- The projective limit `lim ℤ/nℤ` (over `n ∈ ℕ+`, ordered by divisibility), realized
concretely as the subring of `Π n : ℕ+, ZMod n` consisting of the families that are
compatible under the canonical projections `ℤ/nℤ → ℤ/dℤ` for `d ∣ n`. -/
def compatibleSubring : Subring (Π n : ℕ+, ZMod n) where
  carrier := {f | ∀ (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod d) (f n) = f d}
  zero_mem' := by intro d n h; simp
  one_mem' := by intro d n h; simp only [Pi.one_apply, map_one]
  add_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.add_apply, map_add, ha d n h, hb d n h]
  neg_mem' := fun {a} ha => by
    intro d n h
    simp only [Pi.neg_apply, map_neg, ha d n h]
  mul_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.mul_apply, map_mul, ha d n h, hb d n h]

/-- `Ẑ = lim ℤ/nℤ`, the profinite completion of `ℤ` (Neukirch IV.§2, Example 9).
As a type it carries the commutative ring structure of the subring `compatibleSubring`
and the subspace topology of the product topology (each `ZMod n` discrete); the canonical
map `ℤ → Ẑ` is the integer cast (diagonal embedding `n ↦ (n mod m)ₘ`). -/
abbrev ZHat : Type := compatibleSubring

end IV_2_ZHat

namespace IV_2_ex1

open IV_2_ZHat

private lemma dense_int : DenseRange (Int.cast : ℤ → ZHat) := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hs, rfl⟩ ⟨a, ha⟩
  obtain ⟨J, V, hV, hVU⟩ := (isOpen_pi_iff.mp hs) a.1 ha
  let N : ℕ+ := ∏ j ∈ J, j
  let z : ℤ := (a.1 N).val
  refine ⟨(z : ZHat), hVU ?_, z, rfl⟩
  intro j hj
  have hjN : (j : ℕ) ∣ (N : ℕ) := by
    exact PNat.dvd_iff.mp (Finset.dvd_prod_of_mem (fun j : ℕ+ => j) hj)
  have hval : (z : ZMod N) = a.1 N := by simp [z]
  have heq : (z : ZMod j) = a.1 j := by
    rw [← a.2 j N hjN, ← hval, map_intCast]
  change (z : ZMod j) ∈ V j
  rw [heq]
  exact (hV j hj).2

private lemma finite_powers (Q : Type*) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] :
    ∃ F : Q × ZHat → Q, Continuous F ∧ ∀ (g : Q) (z : ℤ), F (g, z) = g ^ z := by
  classical
  let N : ℕ+ := ⟨Nat.card Q, Nat.card_pos⟩
  let F : Q × ZHat → Q := fun x => x.1 ^ (x.2.1 N).val
  refine ⟨F, ?_, ?_⟩
  · have hcoord : Continuous (fun a : ZHat => a.1 N) :=
      (continuous_apply N).comp continuous_subtype_val
    exact (continuous_of_discreteTopology (f := fun x : Q × ZMod N => x.1 ^ x.2.val)).comp
      (continuous_fst.prodMk (hcoord.comp continuous_snd))
  · intro g z
    change g ^ (z : ZMod N).val = g ^ z
    rw [← zpow_natCast]
    apply zpow_eq_zpow_iff_modEq.mpr
    apply Int.ModEq.of_dvd (n := (N : ℕ)) ?_ ?_
    · exact_mod_cast orderOf_dvd_natCard g
    · apply (ZMod.intCast_eq_intCast_iff _ _ (N : ℕ)).mp
      simp


variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 1** (extension part). "Show that, for a profinite group `G`,
the power map `G × ℤ → G`, `(σ, n) ↦ σⁿ`, extends to a continuous map
`G × Ẑ → G`, `(σ, a) ↦ σᵃ`."

The extension is moreover unique (`ℤ` is dense in `Ẑ` and `G` is Hausdorff), which is what
makes the notation `σᵃ` well defined; we state existence and uniqueness together. -/
theorem statement_a :
    ∃! f : G × ZHat → G,
      Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n := by
  classical
  let P := ProfiniteGrp.of G
  have hpow (N : OpenNormalSubgroup P) :
      ∃ F : ((ProfiniteGrp.diagram P).obj N) × ZHat → (ProfiniteGrp.diagram P).obj N,
        Continuous F ∧ ∀ (g : (ProfiniteGrp.diagram P).obj N) (z : ℤ), F (g, z) = g ^ z := by
    haveI : Finite ((ProfiniteGrp.diagram P).obj N) :=
      inferInstanceAs (Finite (P ⧸ N.toSubgroup))
    apply finite_powers
  let F (N : OpenNormalSubgroup P) := (hpow N).choose
  have hF (N : OpenNormalSubgroup P) : Continuous (F N) := (hpow N).choose_spec.1
  have hFint (N : OpenNormalSubgroup P) (g : (ProfiniteGrp.diagram P).obj N) (z : ℤ) :
      F N (g, z) = g ^ z := (hpow N).choose_spec.2 g z
  let R (N : OpenNormalSubgroup P) : G × ZHat → (ProfiniteGrp.diagram P).obj N :=
    fun x => F N (ProfiniteGrp.proj N x.1, x.2)
  have hR (N : OpenNormalSubgroup P) : Continuous (R N) :=
    (hF N).comp (((ProfiniteGrp.proj N).hom.continuous.comp continuous_fst).prodMk continuous_snd)
  have hRint (N : OpenNormalSubgroup P) (g : G) (z : ℤ) :
      R N (g, z) = ProfiniteGrp.proj N (g ^ z) := by
    dsimp [R]
    rw [hFint]
    exact ((ProfiniteGrp.proj N).hom.map_zpow g z).symm
  have hcompat (N M : OpenNormalSubgroup P) (u : N ⟶ M) (x : G × ZHat) :
      (ProfiniteGrp.diagram P).map u (R N x) = R M x := by
    have hcont₁ : Continuous (fun a : ZHat =>
        (ProfiniteGrp.diagram P).map u (R N (x.1, a))) :=
      ((ProfiniteGrp.diagram P).map u).hom.continuous.comp
        ((hR N).comp (continuous_const.prodMk continuous_id))
    have hcont₂ : Continuous (fun a : ZHat => R M (x.1, a)) :=
      (hR M).comp (continuous_const.prodMk continuous_id)
    apply congrFun (dense_int.equalizer hcont₁ hcont₂ ?_) x.2
    funext z
    simp only [Function.comp_apply, hRint]
    rfl
  let T : G × ZHat → ProfiniteGrp.limit (ProfiniteGrp.diagram P) :=
    fun x => ⟨fun N => R N x, fun N M u => hcompat N M u x⟩
  have hT : Continuous T := continuous_induced_rng.mpr (continuous_pi hR)
  let e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P
  let f : G × ZHat → G := fun x => e.symm (T x)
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
  have hcont₁ : Continuous (fun a : ZHat => f' (x.1, a)) :=
    hf'.1.comp (continuous_const.prodMk continuous_id)
  have hcont₂ : Continuous (fun a : ZHat => f (x.1, a)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  apply congrFun (dense_int.equalizer hcont₁ hcont₂ ?_) x.2
  funext z
  exact (hf'.2 x.1 z).trans (hfint x.1 z).symm

/-- **Neukirch IV.§2, Exercise 1** (first power rule). "… and that one has
`(σᵃ)ᵇ = σᵃᵇ` …" — stated for any continuous extension `f` of the power map
(by `statement_a` there is exactly one). -/
theorem statement_b (f : G × ZHat → G) (hf : Continuous f)
    (hext : ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n)
    (σ : G) (a b : ZHat) :
    f (f (σ, a), b) = f (σ, a * b) := by
  have h₁ : Continuous (fun x : ZHat × ZHat => f (f (σ, x.1), x.2)) :=
    hf.comp ((hf.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have h₂ : Continuous (fun x : ZHat × ZHat => f (σ, x.1 * x.2)) :=
    hf.comp (continuous_const.prodMk (continuous_fst.mul continuous_snd))
  apply congrFun ((dense_int.prodMap dense_int).equalizer h₁ h₂ ?_) (a, b)
  funext z
  change f (f (σ, (z.1 : ZHat)), (z.2 : ZHat)) = f (σ, (z.1 : ZHat) * (z.2 : ZHat))
  rw [← Int.cast_mul, hext, hext, hext, zpow_mul]

/-- **Neukirch IV.§2, Exercise 1** (second power rule). "… and `σᵃ⁺ᵇ = σᵃ σᵇ` if `G` is
abelian." — stated for any continuous extension `f` of the power map. -/
theorem statement_c (hab : ∀ x y : G, x * y = y * x)
    (f : G × ZHat → G) (hf : Continuous f)
    (hext : ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n)
    (σ : G) (a b : ZHat) :
    f (σ, a + b) = f (σ, a) * f (σ, b) := by
  have h₁ : Continuous (fun x : ZHat × ZHat => f (σ, x.1 + x.2)) :=
    hf.comp (continuous_const.prodMk (continuous_fst.add continuous_snd))
  have h₂ : Continuous (fun x : ZHat × ZHat => f (σ, x.1) * f (σ, x.2)) :=
    (hf.comp (continuous_const.prodMk continuous_fst)).mul
      (hf.comp (continuous_const.prodMk continuous_snd))
  apply congrFun ((dense_int.prodMap dense_int).equalizer h₁ h₂ ?_) (a, b)
  funext z
  change f (σ, (z.1 : ZHat) + (z.2 : ZHat)) = f (σ, (z.1 : ZHat)) * f (σ, (z.2 : ZHat))
  rw [← Int.cast_add, hext, hext, hext, zpow_add]

/-- **Neukirch IV.§2, Exercise 1** (all parts). "Show that, for a profinite group `G`, the
power map `G × ℤ → G`, `(σ, n) ↦ σⁿ`, extends to a continuous map `G × Ẑ → G`,
`(σ, a) ↦ σᵃ`, and that one has `(σᵃ)ᵇ = σᵃᵇ` and `σᵃ⁺ᵇ = σᵃ σᵇ` if `G` is abelian." -/
theorem statement :
    ∃ f : G × ZHat → G,
      (Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n) ∧
      (∀ g : G × ZHat → G,
        (Continuous g ∧ ∀ (σ : G) (n : ℤ), g (σ, (n : ZHat)) = σ ^ n) → g = f) ∧
      (∀ (σ : G) (a b : ZHat), f (f (σ, a), b) = f (σ, a * b)) ∧
      ((∀ x y : G, x * y = y * x) →
        ∀ (σ : G) (a b : ZHat), f (σ, a + b) = f (σ, a) * f (σ, b)) := by
  obtain ⟨f, hf, hu⟩ := statement_a G
  exact ⟨f, hf, hu, statement_b G f hf.1 hf.2,
    fun hab => statement_c G hab f hf.1 hf.2⟩

end IV_2_ex1

end Sec2

end Neukirch_ANT_IV_2_Ex1
