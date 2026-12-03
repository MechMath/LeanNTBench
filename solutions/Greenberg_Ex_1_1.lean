/- @problem
id:          NT-0204
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_1.lean
status:      in-review
targets:     ex_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/214
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_1


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

open Filter Topology

private lemma continuous_reduction (p n : ℕ) [Fact p.Prime] :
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

private noncomputable def action (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) (z : ℤ_[p]) (a : A) : A :=
  ZMod.lift (p ^ (hA a).choose)
    ⟨zmultiplesHom A a, by simpa only [zmultiplesHom_apply, natCast_zsmul] using (hA a).choose_spec⟩
    (PadicInt.toZModPow (hA a).choose z)

private lemma action_int (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) (z : ℤ) (a : A) :
    action p A hA (z : ℤ_[p]) a = z • a := by
  unfold action
  rw [map_intCast, ZMod.lift_coe]
  rfl

private lemma continuous_action (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    Continuous (fun q : ℤ_[p] × A => action p A hA q.1 q.2) := by
  rw [continuous_prod_of_discrete_right]
  intro a
  unfold action
  exact (continuous_of_discreteTopology (f :=
    ZMod.lift (p ^ (hA a).choose)
      ⟨zmultiplesHom A a, by simpa only [zmultiplesHom_apply, natCast_zsmul] using (hA a).choose_spec⟩)).comp
    (continuous_reduction p (hA a).choose)
@[implicit_reducible] private noncomputable def moduleOfAction (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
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
    exact hd2.induction_on (p := fun q : ℤ_[p] × ℤ_[p] => act (q.1 + q.2) a = act q.1 a + act q.2 a) (z,w)
      (isClosed_eq ((ha a).comp (continuous_fst.add continuous_snd))
        (((ha a).comp continuous_fst).add ((ha a).comp continuous_snd)))
      (by rintro ⟨m,l⟩; change act ((m : ℤ_[p]) + l) a = act m a + act l a
          rw [← Int.cast_add]; simp only [hi, add_smul])
  have hm (z w : ℤ_[p]) (a : A) : act (z * w) a = act z (act w a) := by
    exact hd2.induction_on (p := fun q : ℤ_[p] × ℤ_[p] => act (q.1 * q.2) a = act q.1 (act q.2 a)) (z,w)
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

section Greenberg_1_1

/-- **Exercise 1.1.** Suppose `A` is any `p`-primary abelian group.  Let
`z ∈ ℤ_p`, `z = limₙ zₙ` for a sequence `{zₙ}` of integers.  Show: for `a ∈ A`
there is `n₀` with `a^{zₙ} = a^{z_{n₀}}` for `n ≥ n₀`; defining `a^z = a^{z_{n₀}}`
makes `A` a `ℤ_p`-module; and (with `A` discrete) the action `ℤ_p × A → A` is
continuous.

`A` `p`-primary is `IsPGroup p A` (every element has `p`-power order); `zₙ → z` in
`ℤ_[p]`.  We assert: there is a `ℤ_[p]`-module structure on `A` compatible with
the original `ℤ`-action, whose scalar action is the stated stabilizing limit, and
which is continuous for the discrete topology on `A`. -/
theorem ex_1_1 (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (hA : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0)
    (z : ℤ_[p]) (zn : ℕ → ℤ) (hzn : Filter.Tendsto (fun n => (zn n : ℤ_[p])) Filter.atTop (nhds z)) :
    (∀ a : A, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (zn n) • a = (zn n₀) • a) ∧
    ∃ inst : Module ℤ_[p] A, haveI := inst;
      (∀ a : A, ∃ n₀ : ℕ, (z : ℤ_[p]) • a = (zn n₀ : ℤ) • a) ∧
      Continuous (fun q : ℤ_[p] × A => q.1 • q.2) := by
  -- NOTE: `A` carries the discrete topology (`DiscreteTopology A`); the product
  -- `ℤ_[p] × A` gets the product topology, and continuity of the scalar action is
  -- the substantive claim.
  have hc := continuous_action p A hA
  have hi := action_int p A hA
  have he (a : A) : ∀ᶠ n in atTop, (zn n) • a = action p A hA z a := by
    have horbit : Continuous (fun t : ℤ_[p] => action p A hA t a) :=
      continuous_prod_of_discrete_right.mp hc a
    have ht := (horbit.tendsto z).comp hzn
    have hnh : ∀ᶠ b in nhds (action p A hA z a), b = action p A hA z a := by
      rw [nhds_discrete]
      simp
    simpa only [Function.comp_apply, hi] using ht.eventually hnh
  constructor
  · intro a
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he a)
    exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
  · refine ⟨moduleOfAction p A (action p A hA) hc hi, ?_, ?_⟩
    · intro a
      obtain ⟨N,hN⟩ := (he a).exists
      exact ⟨N,hN.symm⟩
    · exact hc

end Greenberg_1_1

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_1
