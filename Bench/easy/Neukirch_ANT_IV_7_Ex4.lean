/- @problem
id:          NT-0292
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/302
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex4




namespace Sec7

namespace IV_7_ex4

open NumberField NumberField.InfinitePlace

section HerbrandMachinery

variable (n : ℕ) {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B)

/-- The norm `N_G = 1 + τ + ⋯ + τ^{n−1}` (duplicated locally from exercise 3). -/
noncomputable def norm : AddMonoid.End B := ∑ i ∈ Finset.range n, τ ^ i

/-- The fixed module `B^G = ker(τ − 1)` (duplicated locally). -/
noncomputable abbrev fixedSubgroup : AddSubgroup B := AddMonoidHom.ker (τ - 1)

/-- `{}_{N_G}B = ker N_G` (duplicated locally). -/
noncomputable abbrev normKernel : AddSubgroup B := AddMonoidHom.ker (norm n τ)

/-- `H⁰(G,B) = B^G / N_G B` (duplicated locally). -/
noncomputable abbrev H0 : Type _ :=
  ↥(fixedSubgroup τ) ⧸ ((AddMonoidHom.range (norm n τ)).addSubgroupOf (fixedSubgroup τ))

/-- `H⁻¹(G,B) = ker N_G / (τ − 1)B` (duplicated locally). -/
noncomputable abbrev Hneg1 : Type _ :=
  ↥(normKernel n τ) ⧸ ((AddMonoidHom.range (τ - 1)).addSubgroupOf (normKernel n τ))

/-- Both orders `#H⁰`, `#H⁻¹` are finite (duplicated locally). -/
def HerbrandDefined : Prop := Finite (H0 n τ) ∧ Finite (Hneg1 n τ)

/-- The Herbrand quotient `h(G,B) = #H⁰(G,B)/#H⁻¹(G,B)` (duplicated locally). -/
noncomputable def herbrand : ℚ :=
  (Nat.card (H0 n τ) : ℚ) / (Nat.card (Hneg1 n τ) : ℚ)

end HerbrandMachinery

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The action of `σ ∈ G(L|K)` on the unit group `𝒪_L^*`, written additively:
`σ` restricts to an automorphism of the ring of integers `𝒪_L` (`galRestrict`),
hence induces an automorphism of the unit group `(𝓞 L)ˣ`, viewed as an additive
endomorphism of `Additive (𝓞 L)ˣ`. This makes `𝒪_L^*` a `G(L|K)`-module. -/
noncomputable def unitsEnd [FiniteDimensional K L] (σ : L ≃ₐ[K] L) :
    AddMonoid.End (Additive (𝓞 L)ˣ) :=
  MonoidHom.toAdditive
    (Units.mapEquiv (galRestrict (𝓞 K) K L (𝓞 L) σ).toRingEquiv.toMulEquiv).toMonoidHom

/-- **IV.§7, Exercise 4** (p. 315). "Let `L|K` be a cyclic extension of prime
degree. Using exercise 3, compute the Herbrand quotient of the group of units
`𝒪_L^*` of `L`, viewed as a `G(L|K)`-module."

`L|K` is a Galois extension of number fields of prime degree `p` (hence cyclic),
with `σ` a generator of `G(L|K)`; the module is `𝒪_L^* = (𝓞 L)ˣ` with the
`galRestrict` action. The computation of exercise 3 gives, with Dirichlet's unit
theorem (`q_{0,p}` of a finitely generated abelian group is `p^rank`, and
`(𝒪_L^*)^G = 𝒪_K^*`):

  `h(G, 𝒪_L^*)^{p−1} = q_{0,p}(𝒪_K^*)^p / q_{0,p}(𝒪_L^*)
                      = p^{p·(r_K + s_K − 1) − (r_L + s_L − 1)}`,

where `r, s` denote the numbers of real and complex places. (Equivalently
`h(G, 𝒪_L^*) = p^{d−1}` where `d` is the number of infinite places of `K` that
do not split completely in `L`; the exponent `p·(r_K+s_K−1) − (r_L+s_L−1) =
(p−1)(d−1)` may be negative, e.g. for a totally real cyclic cubic field over
`ℚ`, whence the `ℤ`-exponent.) The statement also asserts that the Herbrand
quotient is defined. -/
theorem statement [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) (hp : p.Prime) (hdeg : Module.finrank K L = p)
    (σ : L ≃ₐ[K] L) (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    HerbrandDefined p (unitsEnd K L σ) ∧
    herbrand p (unitsEnd K L σ) ^ (p - 1) =
      (p : ℚ) ^ ((p : ℤ) * ((nrRealPlaces K : ℤ) + (nrComplexPlaces K : ℤ) - 1)
        - ((nrRealPlaces L : ℤ) + (nrComplexPlaces L : ℤ) - 1)) := by
  sorry

end IV_7_ex4

end Sec7

end Neukirch_ANT_IV_7_Ex4
