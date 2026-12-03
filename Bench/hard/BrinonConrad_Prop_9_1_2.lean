/- @problem
id:          NT-0154
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.9.1.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_9_1_2.lean
status:      in-review
targets:     prop_9_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/164
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_9_1_2


namespace PAdicHodge.Section09

/-!
Repaired statement skeletons for Brinon–Conrad, "CMI Summer School Notes on
p-adic Hodge Theory", Section 9 (`chapters_md/section_09.md`), Propositions
9.1.1 and 9.1.2. Both statements were rewritten after a formalization review
machine-refuted the previous versions: the old `prop_9_1_1` hypothesized its
own factorization conclusion and asserted a refutable surjectivity, and the
old `prop_9_1_2` left the quotient action unconstrained and the topology
unpinned. The repaired versions below carry the construction data as
hypotheses pinned by explicit equations and conclude exactly the book's
claims.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Bcris

section BrinonConrad_9_1_2

/-- [prop:9.1.2] (Brinon–Conrad, Prop 9.1.2) The `G_K`-action on `A_cris` is continuous
for the `p`-adic topology; *equivalently*, for every `r ≥ 1` the `G_K`-action on
`A_cris/(p^r)` has open stabilizers.

Abstraction: this declaration formalizes the stated equivalence (the book's
"equivalently"); the absolute claim that the action *is* continuous needs the full
construction of `A_cris` (Fontaine's completed-tensor-product description) and is not
formalized here. The topology on `A_cris` is pinned to the `p`-adic one by `htop`
(a set is open iff around each of its points it contains a coset of `(p^r)` for some
`r ≥ 1`), with `p` the natural-number cast of the fixed prime. The induced actions
`actQuot r` on `A_cris ⧸ (p^r)` are pinned to `act` by the compatibility equation
`hcompat` on residue classes. -/
theorem prop_9_1_2 {p : ℕ} [Fact p.Prime]
    (Acris : Type*) [CommRing Acris]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (act : G →* (Acris ≃+* Acris))
    [TopologicalSpace Acris]
    -- the topology on `A_cris` is the `p`-adic topology:
    (htop : ∀ s : Set Acris, IsOpen s ↔
      ∀ x ∈ s, ∃ r : ℕ, 1 ≤ r ∧ {y : Acris | y - x ∈ Ideal.span {(p : Acris) ^ r}} ⊆ s)
    -- the induced action on each quotient `A_cris/(p^r)` ...
    (actQuot : ∀ r : ℕ, G →* ((Acris ⧸ Ideal.span {(p : Acris) ^ r}) ≃+*
        (Acris ⧸ Ideal.span {(p : Acris) ^ r})))
    -- ... pinned to `act` on residue classes:
    (hcompat : ∀ (r : ℕ) (g : G) (a : Acris),
      actQuot r g (Ideal.Quotient.mk (Ideal.span {(p : Acris) ^ r}) a) =
        Ideal.Quotient.mk (Ideal.span {(p : Acris) ^ r}) (act g a)) :
    Continuous (fun gx : G × Acris => act gx.1 gx.2) ↔
      (∀ r : ℕ, 1 ≤ r → ∀ x : Acris ⧸ Ideal.span {(p : Acris) ^ r},
        IsOpen {g : G | actQuot r g x = x}) := by
  sorry

end BrinonConrad_9_1_2

end Bcris

end PAdicHodge.Section09

end BrinonConrad_Prop_9_1_2
