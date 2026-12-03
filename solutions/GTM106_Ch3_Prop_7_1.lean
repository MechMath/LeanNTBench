import Mathlib

set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

structure TateModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] {K : Type*} [Field K]
    (W : WeierstrassCurve K) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℤ_[ℓ] carrier]

attribute [instance] TateModule.addCommGroup TateModule.module

section Silverman_7_1

theorem prop_7_1a (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (K : Type*) [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : TateModule ℓ W)
    (hℓ : (ℓ : K) ≠ 0)
    [Module.Free ℤ_[ℓ] T.carrier] [Module.Finite ℤ_[ℓ] T.carrier]
    (hrank : Module.finrank ℤ_[ℓ] T.carrier = 2) :
    Nonempty (T.carrier ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] × ℤ_[ℓ])) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  simpa [Module.finrank_prod, Module.finrank_self] using hrank

theorem prop_7_1b (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : TateModule p W)
    (hp : (p : K) = 0)
    [Module.Free ℤ_[p] T.carrier] [Module.Finite ℤ_[p] T.carrier]
    (hrank : Module.finrank ℤ_[p] T.carrier ≤ 1) :
    Nonempty (T.carrier ≃ₗ[ℤ_[p]] PUnit) ∨ Nonempty (T.carrier ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  interval_cases h : Module.finrank ℤ_[p] T.carrier
  · left
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp [h]
  · right
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp [h, Module.finrank_self]

end Silverman_7_1

end GTM106.Chapter03Benchmark
