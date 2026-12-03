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
  sorry

end Greenberg_1_1

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_1
