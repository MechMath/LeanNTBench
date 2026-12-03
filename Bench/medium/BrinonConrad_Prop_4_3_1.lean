/- @problem
id:          NT-0130
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.3.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_4_3_1.lean
status:      in-review
targets:     prop_4_3_1, prop_4_3_1'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/140
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_4_3_1


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-- The tilt / inverse-perfection `R(A) = lim_{x ↦ xᵖ} A` of an `F_p`-algebra `A`:
sequences `(x₀, x₁, …)` with `x_{i+1}^p = x_i`. This is a perfect `F_p`-algebra,
final among perfect `F_p`-algebras mapping to `A`. (4.2.1 in the source.)

This is exactly Mathlib's `Perfection A p` (`Mathlib.RingTheory.Perfection`,
`{ f : ℕ → A // ∀ n, f (n + 1) ^ p = f n }` with its canonical `CommRing` structure);
we keep the book name `Tilt` as a (reducible) alias. -/
abbrev Tilt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] : Type _ :=
  Perfection A p

/-- The canonical projection `R(A) → A`, `(xᵢ) ↦ x₀`. -/
def Tilt.proj (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] :
    Tilt p A → A := fun f => f.1 0

/-! ## §4.3 Properties of R -/

section BrinonConrad_4_3_1

/-- [prop:4.3.1] Let `𝒪` be `p`-adically separated and complete, and `𝔞 ⊇ p𝒪` an
ideal with `𝔞^N ⊆ p𝒪` for some `N` (so the `𝔞`-adic and `p`-adic topologies agree).
The multiplicative map `lim_{x ↦ xᵖ} 𝒪 → R(𝒪/𝔞)`, `(x^{(n)}) ↦ (x^{(n)} mod 𝔞)`, is
bijective, with explicit inverse via the limits `ℓ_n(x) = lim_m x̂_{n+m}^{p^m}`. In
particular `R(𝒪/p𝒪) → R(𝒪/𝔞)` is an isomorphism, a domain if `𝒪` is. -/
theorem prop_4_3_1 (p : ℕ) [Fact p.Prime] (𝒪 : Type*) [CommRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (𝔞 : Ideal 𝒪) (hpa : Ideal.span {(p : 𝒪)} ≤ 𝔞)
    (N : ℕ) (haN : 𝔞 ^ N ≤ Ideal.span {(p : 𝒪)})
    [CharP (𝒪 ⧸ 𝔞) p]
    -- the multiplicative limit-map `lim_{x↦xᵖ} 𝒪 → R(𝒪/𝔞)`.
    (Φ : {f : ℕ → 𝒪 // ∀ i, f (i + 1) ^ p = f i} → (Tilt p (𝒪 ⧸ 𝔞)))
    (hΦ : ∀ x n, (Φ x).1 n = Ideal.Quotient.mk 𝔞 (x.1 n)) :
    Function.Bijective Φ := by
  sorry

/-- [prop:4.3.1'] The induced map `Ψ : R(𝒪/p𝒪) → R(𝒪/𝔞)` is a ring isomorphism, and
the common ring is a domain if `𝒪` is. `Ψ` is *pinned* as the natural componentwise
reduction map (each component reduces along `p𝒪 ≤ 𝔞`), rather than asserting a bare
`Nonempty` of ring isomorphisms as in the earlier formalization. -/
theorem prop_4_3_1' (p : ℕ) [Fact p.Prime] (𝒪 : Type*) [CommRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (𝔞 : Ideal 𝒪) (hpa : Ideal.span {(p : 𝒪)} ≤ 𝔞)
    (N : ℕ) (haN : 𝔞 ^ N ≤ Ideal.span {(p : 𝒪)})
    [CharP (𝒪 ⧸ Ideal.span {(p : 𝒪)}) p] [CharP (𝒪 ⧸ 𝔞) p]
    -- `Ψ` is the natural componentwise map: on each component it is the canonical
    -- factor map `𝒪/p𝒪 → 𝒪/𝔞` (pinned on representatives).
    (Ψ : Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)}) → Tilt p (𝒪 ⧸ 𝔞))
    (hΨ : ∀ (x : Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) (n : ℕ) (y : 𝒪),
      x.1 n = Ideal.Quotient.mk (Ideal.span {(p : 𝒪)}) y →
      (Ψ x).1 n = Ideal.Quotient.mk 𝔞 y) :
    Function.Bijective Ψ ∧ (IsDomain 𝒪 → IsDomain (Tilt p (𝒪 ⧸ 𝔞))) := by
  sorry

end BrinonConrad_4_3_1

end PAdicHodge.Section04

end BrinonConrad_Prop_4_3_1
