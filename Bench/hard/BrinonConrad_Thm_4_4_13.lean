/- @problem
id:          NT-0156
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.4.4.13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Thm_4_4_13.lean
status:      in-review
targets:     thm_4_4_13
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/166
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_4_4_13


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_4_13

/-- [thm:4.4.13] (Tate–Sen.) The inclusion `K ⊆ B_dR^{G_K}` is an equality. Here
`B_dR = Frac(B_dR^+)` is *pinned*: `B_dR^+` is a complete discrete valuation ring with
`G`-action fixing `K`, `θ : B_dR^+ → C_K` is the `G`-equivariant residue map with
`ker θ = 𝔪`, `t` is a uniformizer on which `G` acts through the character `χ`, and the
Tate–Sen theorem for `C_K` is recorded as hypotheses (`hCK0`: `G`-invariants of `C_K`
come from `K`; `hCKq`: `χ^q`-eigenvectors vanish for `q ≠ 0`). (The earlier
formalization let `B_dR` be an arbitrary field with `G`-action, which is false.) -/
theorem thm_4_4_13
    (G : Type*) [Group G]
    (K : Type*) [Field K]
    (BdRplus : Type*) [CommRing BdRplus] [IsDomain BdRplus] [IsLocalRing BdRplus]
    [IsDiscreteValuationRing BdRplus]
    [IsAdicComplete (IsLocalRing.maximalIdeal BdRplus) BdRplus]
    [Algebra K BdRplus] [MulSemiringAction G BdRplus]
    (hKfix : ∀ (g : G) (x : K), g • algebraMap K BdRplus x = algebraMap K BdRplus x)
    (CK : Type*) [Field CK] [MulSemiringAction G CK]
    (θ : BdRplus →+* CK) (hθsurj : Function.Surjective θ)
    (hθequiv : ∀ (g : G) (x : BdRplus), θ (g • x) = g • θ x)
    (hθker : RingHom.ker θ = IsLocalRing.maximalIdeal BdRplus)
    (t : BdRplus) (htm : Ideal.span {t} = IsLocalRing.maximalIdeal BdRplus)
    (χ : G →* Kˣ)
    (htAct : ∀ g : G, g • t = algebraMap K BdRplus (χ g : K) * t)
    -- Tate–Sen inputs on `C_K`:
    (hCK0 : ∀ c : CK, (∀ g : G, g • c = c) → ∃ x : K, θ (algebraMap K BdRplus x) = c)
    (hCKq : ∀ q : ℤ, q ≠ 0 → ∀ c : CK,
      (∀ g : G, g • c = θ (algebraMap K BdRplus ((χ g ^ q : Kˣ) : K)) * c) → c = 0)
    -- `B_dR = Frac(B_dR^+)` with the induced `G`-action.
    (BdR : Type*) [Field BdR] [Algebra BdRplus BdR] [IsFractionRing BdRplus BdR]
    [Algebra K BdR] [IsScalarTower K BdRplus BdR] [MulSemiringAction G BdR]
    (hBdRact : ∀ (g : G) (x : BdRplus),
      g • algebraMap BdRplus BdR x = algebraMap BdRplus BdR (g • x)) :
    ∀ b : BdR, (∀ g : G, g • b = b) → ∃ x : K, algebraMap K BdR x = b := by
  sorry

end BrinonConrad_4_4_13

end PAdicHodge.Section04

end BrinonConrad_Thm_4_4_13
