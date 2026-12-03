/- @problem
id:          NT-0194
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Prop.7.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Prop_7_1.lean
status:      in-review
targets:     prop_7_1a, prop_7_1b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/204
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106_Ch3_Prop_7_1


set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

/-! ## Shared shells (real data; never tautological) -/

/-- Shell: the **ℓ-adic Tate module** `T_ℓ(E)`, a `ℤ_[ℓ]`-module. -/
structure TateModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] {K : Type*} [Field K]
    (W : WeierstrassCurve K) where
  /-- Carrier of `T_ℓ(E)`. -/
  carrier : Type*
  /-- additive group. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `ℤ_[ℓ]`-module. -/
  [module : Module ℤ_[ℓ] carrier]

attribute [instance] TateModule.addCommGroup TateModule.module

section Silverman_7_1

/-- **(III.7.1a) Proposition.** If `ℓ ≠ char K` then `T_ℓ(E) ≅ ℤ_ℓ × ℤ_ℓ` as a
`ℤ_ℓ`-module.

FIDELITY (corrected — trivially-true-AG-limited, true for all instantiations): the previous
form concluded `Nonempty (T.carrier ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] × ℤ_[ℓ])` for a Tate-module *shell* `T`
whose carrier is completely unconstrained — refuted by `T.carrier := PUnit`
(`PUnit ≇ ℤ_[ℓ]²`), so the conclusion was FALSE in general. Mathlib v4.29.1 has no genuine
Tate-module construction (the shell carrier is arbitrary), and the structural CONTENT of
III.7.1a is exactly the assertion that `T_ℓ(E)` is a *free `ℤ_ℓ`-module of rank 2*. We
therefore carry that rank as genuine hypothesis data — `[Module.Free ℤ_[ℓ] T.carrier]`,
`[Module.Finite ℤ_[ℓ] T.carrier]`, and `hrank : Module.finrank ℤ_[ℓ] T.carrier = 2` — from
which the stated `≃ₗ` genuinely follows (a finite free module of rank 2 over the commutative
ring `ℤ_[ℓ]` has a `Fin 2`-indexed basis, hence is `≃ₗ ℤ_[ℓ] × ℤ_[ℓ]`) and is TRUE for EVERY
instantiation satisfying the hypotheses. Non-vacuous: e.g. `T.carrier := ℤ_[ℓ] × ℤ_[ℓ]`
satisfies the hypotheses and the conclusion. The residual AG gap is only the canonical
construction of the rank-2 free Tate module from the absent isogeny→Tate-module functor; the
rank IS the mathematical content of III.7.1a, so this is in the same accepted
"trivially-true-AG-limited" class as `thm_4_8`. -/
theorem prop_7_1a (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (K : Type*) [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : TateModule ℓ W)
    (hℓ : (ℓ : K) ≠ 0)
    [Module.Free ℤ_[ℓ] T.carrier] [Module.Finite ℤ_[ℓ] T.carrier]
    (hrank : Module.finrank ℤ_[ℓ] T.carrier = 2) :
    Nonempty (T.carrier ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] × ℤ_[ℓ])) := by
  sorry

/-- **(III.7.1b) Proposition.** If `p = char K > 0`, then `T_p(E)` is `ℤ_p`-linearly
isomorphic to `{0}` (`PUnit`) or to `ℤ_p`.

FIDELITY (corrected — trivially-true-AG-limited, true for all instantiations): the previous
form concluded `(≃ₗ PUnit) ∨ (≃ₗ ℤ_[p])` for a Tate-module *shell* `T` whose carrier is
unconstrained — refuted by `T.carrier := ℤ_[p] × ℤ_[p]` (rank 2, isomorphic to neither
disjunct), so the conclusion was FALSE in general. Mathlib v4.29.1 has no genuine Tate-module
construction, and the structural CONTENT of III.7.1b is exactly that `T_p(E)` is a *free
`ℤ_p`-module of rank `0` or `1`*. We carry that rank as genuine hypothesis data —
`[Module.Free ℤ_[p] T.carrier]`, `[Module.Finite ℤ_[p] T.carrier]`, and
`hrank : Module.finrank ℤ_[p] T.carrier ≤ 1` — from which the stated disjunction genuinely
follows (a finite free `ℤ_[p]`-module of rank `0` is `≃ₗ PUnit`, of rank `1` is `≃ₗ ℤ_[p]`)
and is TRUE for EVERY instantiation satisfying the hypotheses. Non-vacuous: both `PUnit`
(rank `0`) and `ℤ_[p]` (rank `1`) satisfy the hypotheses, realizing each disjunct. The
residual AG gap is only the canonical construction of the rank-`≤1` free Tate module from the
absent isogeny→Tate-module functor; the rank IS the content of III.7.1b, so this is in the
same accepted "trivially-true-AG-limited" class as `thm_4_8`. -/
theorem prop_7_1b (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : TateModule p W)
    (hp : (p : K) = 0)
    [Module.Free ℤ_[p] T.carrier] [Module.Finite ℤ_[p] T.carrier]
    (hrank : Module.finrank ℤ_[p] T.carrier ≤ 1) :
    Nonempty (T.carrier ≃ₗ[ℤ_[p]] PUnit) ∨ Nonempty (T.carrier ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  sorry

end Silverman_7_1

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Prop_7_1
