/- @problem
id:          NT-0149
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.4.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_4_4_8.lean
status:      in-review
targets:     prop_4_4_8, prop_4_4_8'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/159
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_4_4_8


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_4_8

/-- [prop:4.4.8] The element `t = log([ε]) = ∑_{n≥1} (-1)^{n+1} ([ε]-1)^n / n ∈ B_dR^+`
is a uniformizer of `B_dR^+`. The topology of `B_dR^+` is *pinned* as the (Hausdorff)
`𝔪`-adic topology, so the log series genuinely converges to `t`, and the genuine input
`[ε] - 1 ∉ 𝔪²` (i.e. `v_R(ε-1) = p/(p-1) < 2`) is recorded. (In the earlier
formalization the topology was arbitrary, so `ht` pinned nothing; that statement was
false.) -/
theorem prop_4_4_8
    (BdRplus : Type*) [CommRing BdRplus] [IsDomain BdRplus] [IsLocalRing BdRplus]
    [IsDiscreteValuationRing BdRplus] [Algebra ℚ BdRplus]
    [TopologicalSpace BdRplus] [IsTopologicalRing BdRplus] [T2Space BdRplus]
    (hmadic : IsAdic (IsLocalRing.maximalIdeal BdRplus))
    (epsW : BdRplus) (heps : epsW - 1 ∈ IsLocalRing.maximalIdeal BdRplus)
    (heps2 : epsW - 1 ∉ IsLocalRing.maximalIdeal BdRplus ^ 2)
    (t : BdRplus)
    (ht : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsW - 1) ^ n)
      Filter.atTop (nhds t)) :
    Ideal.span {t} = IsLocalRing.maximalIdeal BdRplus := by
  sorry

/-- [prop:4.4.8'] Cyclotomic `G`-action on `t`: `g(t) = χ(g)·t`, exhibiting `ℤ_p·t`
as a canonical copy of `ℤ_p(1)` in `B_dR^+`. Compared with the earlier (false)
formalization, the topology is required to be a Hausdorff ring topology and the
`G`-action to be continuous, so that the limit hypotheses `ht`, `htAct` pin `t` and
`g • t` uniquely. -/
theorem prop_4_4_8'
    (G : Type*) [Group G]
    (BdRplus : Type*) [CommRing BdRplus] [MulSemiringAction G BdRplus]
    [Module ℤ_[p] BdRplus] [TopologicalSpace BdRplus] [IsTopologicalRing BdRplus]
    [T2Space BdRplus] [Algebra ℚ BdRplus]
    (hGcont : ∀ g : G, Continuous (fun x : BdRplus => g • x))
    -- `χ : G → ℤ_p^×` is the cyclotomic character, pinned through the Teichmüller
    -- `1`-unit `[ε] = epsW`: `g • [ε] = [ε]^{χ(g)} = epsPow g`.
    (χ : G →* ℤ_[p]ˣ)
    (epsW : BdRplus) (heps : epsW - 1 ∈ nonZeroDivisors BdRplus)
    (epsPow : G → BdRplus)
    (hepsAct : ∀ g : G, g • epsW = epsPow g)
    (t : BdRplus)
    (ht : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsW - 1) ^ n)
      Filter.atTop (nhds t))
    -- log of `[ε]^{χ(g)}` is `χ(g) · log[ε]` (the defining cyclotomic compatibility).
    (htAct : ∀ g : G, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsPow g - 1) ^ n)
      Filter.atTop (nhds ((χ g : ℤ_[p]) • t))) :
    ∀ g : G, g • t = (χ g : ℤ_[p]) • t := by
  sorry

end BrinonConrad_4_4_8

end PAdicHodge.Section04

end BrinonConrad_Prop_4_4_8
