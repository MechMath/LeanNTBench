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

namespace Greenberg_Ex_2_1


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- The actual quotient Q_p/Z_p, with its discrete quotient topology. -/
abbrev QpZp (p : ℕ) [Fact p.Prime] := LeanNTBench.Iwasawa.QpZp p

open LeanNTBench.Iwasawa (PPrimaryDual IsProPAddGroup)

section Greenberg_2_1

/-- **Exercise 2.1(a).** The compact-open p-primary dual of a discrete
p-primary abelian group is pro-p, and in particular compact. -/
theorem ex_2_1_a {p : ℕ} [Fact p.Prime] (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)  -- `A` is `p`-primary
    : IsProPAddGroup p (PPrimaryDual p A) ∧
      CompactSpace (PPrimaryDual p A) := by
  sorry

/-- **Exercise 2.1(b).** The actual compact-open dual of a pro-p abelian
 group is discrete and p-primary. Its topology is not an arbitrary input. -/
theorem ex_2_1_b {p : ℕ} [Fact p.Prime] (X : Type) [AddCommGroup X]
    [TopologicalSpace X] (hX : IsProPAddGroup p X) :
    DiscreteTopology (PPrimaryDual p X) ∧
      (∀ x : PPrimaryDual p X, ∃ n : ℕ, (p ^ n : ℤ) • x = 0) := by
  sorry

/-- **Exercise 2.1(c).** The dual of Z_p is topologically isomorphic to Q_p/Z_p. -/
theorem ex_2_1_c {p : ℕ} [Fact p.Prime] :
    Nonempty (PPrimaryDual p ℤ_[p] ≃ₜ+ QpZp p) := by
  sorry

/-- **Exercise 2.1(d).** The dual of Q_p/Z_p is topologically isomorphic to Z_p. -/
theorem ex_2_1_d {p : ℕ} [Fact p.Prime] :
    Nonempty (PPrimaryDual p (QpZp p) ≃ₜ+ ℤ_[p]) := by
  sorry

end Greenberg_2_1

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_2_1
