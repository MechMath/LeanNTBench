/- @problem
id:          NT-0129
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.2.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_4_2_3.lean
status:      in-review
targets:     prop_4_2_3, prop_4_2_3'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/139
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_4_2_3


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-! ## §4.2 Witt vectors and universal Witt constructions -/

/-- [def:4.2.1] A *`p`-ring* is a ring `B` separated and complete for the topology
given by a decreasing family of ideals `𝔟₁ ⊇ 𝔟₂ ⊇ …` with `𝔟ₙ 𝔟ₘ ⊆ 𝔟_{n+m}` and
`B/𝔟₁` a perfect `F_p`-algebra (so `p ∈ 𝔟₁`). -/
structure PRing (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] where
  b : ℕ → Ideal B
  antitone : ∀ n : ℕ, b (n + 1) ≤ b n
  mul_mem : ∀ n m : ℕ, ∀ x ∈ b n, ∀ y ∈ b m, x * y ∈ b (n + m)
  /-- `B/𝔟₁` has characteristic `p`. -/
  charP_quot : CharP (B ⧸ b 1) p
  /-- `B/𝔟₁` is perfect: the `p`-power Frobenius is bijective. -/
  perfect : Function.Bijective (fun x : B ⧸ b 1 => x ^ p)
  /-- `B` is separated and complete for the `𝔟`-adic topology. -/
  separated : (⨅ n : ℕ, (b n : Submodule B B)) = ⊥
  complete : ∀ f : ℕ → B, (∀ n, f (n + 1) - f n ∈ b n) → ∃ L : B, ∀ n, L - f n ∈ b n

/-- [def:4.2.1] A *strict `p`-ring* is a `p`-ring with `𝔟ᵢ = pⁱ B` for all `i ≥ 1`
(equivalently `B` is `p`-adically separated and complete with `B/pB` a perfect
`F_p`-algebra) and `p : B → B` injective. -/
structure StrictPRing (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B]
    extends PRing p B where
  b_eq_pow : ∀ i : ℕ, 1 ≤ i → b i = Ideal.span {(p : B)} ^ i
  p_injective : Function.Injective (fun x : B => (p : B) * x)

section BrinonConrad_4_2_3
/-- [prop:4.2.3] For a perfect `F_p`-algebra `A` and a `p`-ring `B`, the natural
reduction map `Hom(W(A), B) → Hom(A, B/𝔟₁)` is bijective. -/
theorem prop_4_2_3 (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p]
    (hA : Function.Bijective (fun x : A => x ^ p))
    (B : Type*) [CommRing B] (P : PRing p B) :
    Function.Bijective
      (fun φ : WittVector p A →+* B =>
        -- compose with `B → B/𝔟₁` and identify `A ≃ W(A)/p`.
        (Ideal.Quotient.mk (P.b 1)).comp φ) := by
  sorry

/-- [prop:4.2.3'] (General strict-`p`-ring form.) For any strict `p`-ring `𝓑` and any
`p`-ring `B`, the natural reduction map `Hom(𝓑, B) → Hom(𝓑/(p), B/𝔟₁)` is bijective.
Since `p ∈ 𝔟₁`, every ring map `𝓑 → B/𝔟₁` automatically kills `p`, so
`Hom(𝓑/(p), B/𝔟₁)` is in canonical bijection with `Hom(𝓑, B/𝔟₁)`; we therefore state
bijectivity of `φ ↦ (mod 𝔟₁) ∘ φ` from `Hom(𝓑, B)` to `Hom(𝓑, B/𝔟₁)`, avoiding the
ill-posed `Ideal.Quotient.lift` side condition of the earlier formalization. -/
theorem prop_4_2_3' (p : ℕ) [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb)
    (B : Type*) [CommRing B] (P : PRing p B) :
    Function.Bijective
      (fun φ : Bb →+* B => (Ideal.Quotient.mk (P.b 1)).comp φ) := by
  sorry

end BrinonConrad_4_2_3

end PAdicHodge.Section04

end BrinonConrad_Prop_4_2_3
