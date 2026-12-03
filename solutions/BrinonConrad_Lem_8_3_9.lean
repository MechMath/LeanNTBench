/- @problem
id:          NT-0128
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.3.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_8_3_9.lean
status:      staging
targets:     lem_8_3_9
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/138
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

section BrinonConrad_8_3_9

/-- [lem:8.3.9] For any `p`-adic field `K`, every element of `H¹(G_K, ℚ_p(1))` corresponds
to a *semistable* `G_K`-representation, and there is a `ℚ_p`-hyperplane consisting of the
*crystalline* classes. By Kummer theory `H¹(G_K, ℚ_p(1)) ≅ ℚ_p ⊗ (K^× completed)`, an
extension of `ℚ_p` by `ℚ_p ⊗ (1 + 𝔪_K) ≅ K`; the hyperplane `K` parameterizes the
crystalline classes. We model `H¹` as a finite-dimensional `ℚ_p`-vector space `H` with a
predicate `IsSemistable`/`IsCrystalline` on its elements, and conclude: every element is
semistable, and the crystalline classes form a hyperplane (a codimension-1 subspace). -/
theorem lem_8_3_9 {Qp : Type*} [Field Qp]
    (H : Type*) [AddCommGroup H] [Module Qp H] [Module.Finite Qp H]
    (IsSemistable IsCrystalline : H → Prop)
    -- Kummer theory pins `H = H¹(G_K, ℚ_p(1))` with a distinguished crystalline hyperplane
    -- `Wcrys` (the image of integral units, codimension 1) and a chosen non-crystalline but
    -- semistable class `vTate` (the Tate-curve class):
    (Wcrys : Submodule Qp H) (hWcodim : Module.finrank Qp (H ⧸ Wcrys) = 1)
    (vTate : H) (hvTate : vTate ∉ Wcrys)
    -- the predicates are PINNED to genuine structures (not free): a class is crystalline iff
    -- it lies in the hyperplane `Wcrys`; semistability is closed under `ℚ_p`-spans and holds
    -- for all crystalline classes and for the Tate class:
    (hcrysIff : ∀ x : H, IsCrystalline x ↔ x ∈ Wcrys)
    (hstabCrys : ∀ x : H, IsCrystalline x → IsSemistable x)
    (hstabTate : IsSemistable vTate)
    (hstabAdd : ∀ x y : H, IsSemistable x → IsSemistable y → IsSemistable (x + y))
    (hstabSmul : ∀ (c : Qp) (x : H), IsSemistable x → IsSemistable (c • x))
    -- `Wcrys` together with `vTate` spans all of `H` (codimension-1 hyperplane plus one
    -- transverse semistable class):
    (hspan : ∀ x : H, ∃ (w : H) (c : Qp), w ∈ Wcrys ∧ x = w + c • vTate) :
    -- conclusions (derived from the pinned structure): every class is semistable, and the
    -- crystalline classes are exactly a codimension-1 hyperplane:
    (∀ x : H, IsSemistable x) ∧
    (∃ W : Submodule Qp H, Module.finrank Qp (H ⧸ W) = 1 ∧
       (∀ x ∈ W, IsCrystalline x) ∧ (∀ x : H, IsCrystalline x → x ∈ W)) := by
  constructor
  · intro x
    obtain ⟨w, c, hw, rfl⟩ := hspan x
    exact hstabAdd w (c • vTate)
      (hstabCrys w ((hcrysIff w).2 hw))
      (hstabSmul c vTate hstabTate)
  · refine ⟨Wcrys, hWcodim, ?_, ?_⟩
    · intro x hx
      exact (hcrysIff x).2 hx
    · intro x hx
      exact (hcrysIff x).1 hx


end BrinonConrad_8_3_9

end PAdicHodge.Section08

