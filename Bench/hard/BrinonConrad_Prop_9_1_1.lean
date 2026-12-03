/- @problem
id:          NT-0153
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.9.1.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_9_1_1.lean
status:      in-review
targets:     prop_9_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/163
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_9_1_1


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

section BrinonConrad_9_1_1

/-- [prop:9.1.1] (Brinon–Conrad, Prop 9.1.1) `A_cris` is a `ℤ_p`-flat domain, and the
composite `A_cris ↪ B_dR^+ ↠ C_K` of `W(R)`-algebras lands in `𝒪_{C_K}`; the induced
map `A_cris → 𝒪_{C_K}` is then surjective because `θ : W(R) ↠ 𝒪_{C_K}` is.

Abstraction: we carry the construction data as hypotheses — the `W(R)`-algebra
structure `f : W(R) → A_cris`, the injection `j : A_cris ↪ B_dR^+` into a domain, the
quotient map `q : B_dR^+ → C_K`, the surjection `θ : W(R) ↠ 𝒪_{C_K}`, the inclusion
`ι : 𝒪_{C_K} ↪ C_K`, and `p`-torsion-freeness of `A_cris` (the residue of the book's
`p`-adic-completion construction). The "lands in `𝒪_{C_K}`" factorization is carried as
the hypothesis `hfactor` (it cannot be derived in this abstract setting), pinned to the
`W(R)`-structure by `hcomm`. The conclusion is the derivable content of the
proposition: `A_cris` is `ℤ_p`-flat (from `p`-torsion-freeness over the DVR `ℤ_p`), is
a domain (from `hj` and `IsDomain BdRp`; note `A_cris` carries *no* ambient domain
instance), and `thetaCris : A_cris → 𝒪_{C_K}` is surjective (from `hθ` and `hcomm`). -/
theorem prop_9_1_1 {p : ℕ} [Fact p.Prime]
    (WR : Type*) [CommRing WR]
    (Acris : Type*) [CommRing Acris] [Algebra (PadicInt p) Acris]
    (BdRp : Type*) [CommRing BdRp] [IsDomain BdRp]
    (CK : Type*) [Field CK]
    (OCK : Type*) [CommRing OCK]
    -- `A_cris` is `p`-torsion-free (residue of its construction as a `p`-adic completion
    -- of the `ℤ`-flat domain `A⁰_cris`):
    (hptf : ∀ a : Acris, (p : Acris) * a = 0 → a = 0)
    -- the `W(R)`-algebra structure map:
    (f : WR →+* Acris)
    -- the embedding `j : A_cris ↪ B_dR^+`:
    (j : Acris →+* BdRp) (hj : Function.Injective j)
    -- the quotient map `q : B_dR^+ ↠ C_K`:
    (q : BdRp →+* CK)
    -- `θ : W(R) ↠ 𝒪_{C_K}`:
    (θ : WR →+* OCK) (hθ : Function.Surjective θ)
    -- the inclusion `ι : 𝒪_{C_K} ↪ C_K`:
    (ι : OCK →+* CK) (hι : Function.Injective ι)
    -- the composite `q ∘ j` lands in `𝒪_{C_K}`, i.e. factors as `ι ∘ thetaCris`:
    (thetaCris : Acris →+* OCK)
    (hfactor : q.comp j = ι.comp thetaCris)
    -- the factorization is one of `W(R)`-algebras: over `W(R)` it restricts to `θ`:
    (hcomm : thetaCris.comp f = θ) :
    Module.Flat (PadicInt p) Acris ∧ IsDomain Acris ∧ Function.Surjective thetaCris := by
  sorry

end BrinonConrad_9_1_1

end Bcris

end PAdicHodge.Section09

end BrinonConrad_Prop_9_1_1
