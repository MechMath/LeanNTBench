/- @problem
id:          NT-0135
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.1.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_8_1_2.lean
status:      in-review
targets:     prop_8_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/145
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_8_1_2


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-! ## §8.1 Newton and Hodge polygons -/

/-! ### Filtered vector spaces `Fil_F` and the Hodge number -/

/-- A `Fil_F`-object: a finite-dimensional `F`-vector space `D` with a decreasing,
exhaustive, separated `ℤ`-indexed filtration by `F`-subspaces. (`Fil^i ⊇ Fil^{i+1}`;
`Fil^i = ⊤` for `i ≪ 0`; `Fil^i = ⊥` for `i ≫ 0`.) -/
structure FilVS (F : Type*) [Field F] where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : Module.Finite F carrier]
  /-- the filtration `Fil^i` -/
  Fil : ℤ → Submodule F carrier
  /-- decreasing -/
  antitone : Antitone Fil
  /-- exhaustive: `Fil^i = ⊤` for small `i` -/
  exhaustive : ∃ a : ℤ, Fil a = ⊤
  /-- separated: `Fil^i = ⊥` for large `i` -/
  separated : ∃ b : ℤ, Fil b = ⊥

attribute [instance] FilVS.addCommGroup FilVS.module FilVS.finite

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D) / Fil^{i+1}(D)`. -/
abbrev FilVS.gr {F : Type*} [Field F] (D : FilVS F) (i : ℤ) : Type _ :=
  (D.Fil i) ⧸ (Submodule.comap (D.Fil i).subtype (D.Fil (i + 1)))

/-- [def:8.1.1] The **Hodge number** of a `Fil_F`-object `D`:
`t_H(D) = Σ_{i ∈ ℤ} i · dim_F gr^i(D)`. (The Hodge polygon `P_H(D)` has leftmost
endpoint `(0,0)`, `dim gr^i` segments of slope `i`; its right endpoint is
`(dim D, t_H(D))`. `t_H` is exactly the `y`-coordinate of that right endpoint.) The sum
is finite since only finitely many `gr^i` are nonzero. -/
noncomputable def t_H {F : Type*} [Field F] (D : FilVS F) : ℤ :=
  ∑ᶠ i : ℤ, i * (Module.finrank F (D.gr i) : ℤ)

section BrinonConrad_8_1_2

/-- [prop:8.1.2] Behaviour of the Hodge number under duality, tensor, and short exact
sequences. We carry the dual `Dv`, tensor `Dtp`, and the three terms `D', D''` of a short
exact sequence as `Fil_F`-objects that are *pinned* to the correct constructions by their
defining numerical data: the dual has reversed filtration jumps, the tensor product has the
convolved filtration, and the SES has additive dimensions. The conclusions are the three
`t_H` identities. -/
theorem prop_8_1_2 {F : Type*} [Field F] (D D' : FilVS F)
    -- `Dv = D^∨`: pinned by the negated graded dimensions (t_H-free), NOT by `t_H` itself:
    (Dv : FilVS F)
    -- `Dtp = D ⊗ D'`: pinned by the convolved graded dimensions (t_H-free), NOT by `t_H`:
    (Dtp : FilVS F)
    -- a short exact sequence `0 → Dse' → Dse → Dse'' → 0` in `Fil_F`:
    (Dse Dse' Dse'' : FilVS F)
    (i : Dse'.carrier →ₗ[F] Dse.carrier) (q : Dse.carrier →ₗ[F] Dse''.carrier)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    -- strictness: `i, q` are filtered maps inducing subspace/quotient filtrations:
    (histrict : ∀ n : ℤ, Submodule.map i (Dse'.Fil n) = Dse.Fil n ⊓ LinearMap.range i)
    (hqstrict : ∀ n : ℤ, Submodule.map q (Dse.Fil n) = Dse''.Fil n)
    -- `Dv = D^∨`: filtration jumps negated, pinned at the graded-dimension level
    -- (`dim gr^i(D^∨) = dim gr^{-i}(D)`); t_H-free, so `t_H Dv = -t_H D` is DERIVED below:
    (hdualgr : ∀ i : ℤ,
      Module.finrank F (Dv.gr i) = Module.finrank F (D.gr (-i)))
    -- `Dtp = D ⊗ D'`: convolved filtration, pinned at the graded-dimension level
    -- (`dim gr^k(D⊗D') = Σ_{i+j=k} dim gr^i(D)·dim gr^j(D')`); t_H-free, the tensor `t_H`
    -- identity is DERIVED below:
    (htensgr : ∀ k : ℤ,
      (Module.finrank F (Dtp.gr k) : ℤ)
        = ∑ᶠ ij : ℤ × ℤ, if ij.1 + ij.2 = k
            then (Module.finrank F (D.gr ij.1) : ℤ) * (Module.finrank F (D'.gr ij.2) : ℤ)
            else 0) :
    t_H Dv = - t_H D ∧
    t_H Dtp = (Module.finrank F D.carrier : ℤ) * t_H D'
                + (Module.finrank F D'.carrier : ℤ) * t_H D ∧
    t_H Dse = t_H Dse' + t_H Dse'' := by
  sorry

end BrinonConrad_8_1_2

end PAdicHodge.Section08

end BrinonConrad_Prop_8_1_2
