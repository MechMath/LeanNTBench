/- @problem
id:          NT-0157
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.8.3.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Thm_8_3_6.lean
status:      in-review
targets:     thm_8_3_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/167
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_8_3_6


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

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

/-- An **isocrystal** over `K₀ = W(k)[1/p]` (object of `Mod^φ_{K₀}`): a finite-dimensional
`K₀`-vector space `D` with a *bijective* `σ`-semilinear Frobenius `φ`. By Exercise 7.4.10
injectivity already forces bijectivity, but we record the bijectivity hypothesis. -/
structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  /-- the `σ`-semilinear Frobenius -/
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  /-- `φ` is bijective -/
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

/-- [def:8.2.5] A **`(φ, N)`-module** over `K₀`: an isocrystal `D` over `K₀` together with a
`K₀`-*linear* endomorphism `N : D → D` (the monodromy operator) satisfying the literal
commutation `N ∘ φ = p · (φ ∘ N)`, i.e. `N (φ d) = p • φ (N d)` for all `d`. (Here `p` is
the residue characteristic, supplied as a scalar `p : K₀`.) Nilpotence of `N` is *not*
assumed; it is deduced in Lemma 8.2.8. -/
structure PhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0) where
  /-- underlying isocrystal -/
  iso : Isocrystal.{u, _} K0 σ
  /-- the `K₀`-linear monodromy operator -/
  N : iso.carrier →ₗ[K0] iso.carrier
  /-- the commutation `N φ = p φ N` -/
  comm : ∀ d : iso.carrier, N (iso.φ d) = p • iso.φ (N d)

/-- [def:8.2.5] A **filtered `(φ, N)`-module** over `K`: a `(φ, N)`-module `D` over `K₀`
whose scalar extension `D_K` carries a `Fil_K`-structure. -/
structure FilPhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (K : Type*) [Field K] [Algebra K0 K] where
  /-- underlying `(φ, N)`-module -/
  phiN : PhiNModule.{u, _} K0 σ p
  /-- `Fil_K` structure on `D_K` -/
  filt : FilVS.{u, _} K
  /-- the filtered carrier *is* `D_K = K ⊗_{K₀} D` -/
  scalarExt : filt.carrier ≃ₗ[K] (K ⊗[K0] phiN.iso.carrier)

section TwoDim

variable {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
variable {K : Type*} [Field K] [Algebra K0 K]

section BrinonConrad_8_3_6

/-- [thm:8.3.6] **Classification of 2-dimensional crystalline representations of
`G_{ℚ_p}`** with Hodge–Tate weights `{0, r}` (`r > 0`), not a direct sum of two
characters. Setting: `K = K₀ = ℚ_p` (`hQp`, `hσid`), `N = 0` (crystalline), valuation
`ordp` pinned by multiplicativity and `ordp p = 1`, characteristic polynomial
`f(X) = X² + aX + b` pinned to `φ` by Cayley–Hamilton (`hcp`), with `a` integral and
`ordp b = r` (the weak-admissibility endpoint equality `t_N = t_H = r`). The filtration is
pinned to jump exactly at `{0, r}` with `Fil¹ = ⋯ = Fil^r` a line; weak admissibility over
the full family of φ-stable lines is carried as `hwa_int`/`hwa_fil`; non-decomposability
says the filtration line is not (the `K`-extension of) a φ-eigenline. Conclusions: the
three matrix normal forms (irreducible/companion, distinct roots/eigenbasis with
`Fil`-line `span(e₁+e₂)`, repeated root/Jordan), `φ` non-scalar, and: the associated
Galois representation is reducible — i.e. `D` has a weakly admissible φ-stable line,
which by `t_H = 0 < r` means a unit-eigenvalue eigenline — iff `f` has a unit root.
(Repaired: removed the duplicate `ordp` binder, the unconditional irreducible-case matrix
hypotheses, and the free predicates; `a, b` are now pinned to `φ`.) -/
theorem thm_8_3_6
    (D : FilPhiNModule K0 σ p K)
    (hdim : Module.finrank K0 D.phiN.iso.carrier = 2)
    (hQp : Function.Bijective (algebraMap K0 K))           -- `K = K₀ = ℚ_p`
    (hσid : ∀ x : K0, σ x = x)                              -- Frobenius of `ℚ_p` is `id`
    (ordp : K0 → ℤ)
    (hord_mul : ∀ x y : K0, x ≠ 0 → y ≠ 0 → ordp (x * y) = ordp x + ordp y)
    (hord_p : ordp p = 1) (hp : p ≠ 0)
    (r : ℤ) (hr : 0 < r)
    (a b : K0) (hb0 : b ≠ 0) (hb : ordp b = r) (ha : a ≠ 0 → 0 ≤ ordp a)
    -- Cayley–Hamilton: `f(φ) = 0` for `f(X) = X² + aX + b`:
    (hcp : ∀ x : D.phiN.iso.carrier,
        D.phiN.iso.φ (D.phiN.iso.φ x) + a • D.phiN.iso.φ x + b • x = 0)
    -- crystalline:
    (hN : D.phiN.N = 0)
    -- filtration pinned: jumps exactly `{0, r}` with `Fil¹` a proper nonzero line:
    (hFil0 : D.filt.Fil 0 = ⊤) (hFilr : D.filt.Fil (r + 1) = ⊥)
    (hFilLine : ∀ j : ℤ, 1 ≤ j → j ≤ r → D.filt.Fil j = D.filt.Fil 1)
    (hFilbot : D.filt.Fil 1 ≠ ⊥) (hFiltop : D.filt.Fil 1 ≠ ⊤)
    -- weak admissibility over the φ-stable lines (the full subobject family):
    -- every φ-eigenvalue is integral (`t_H ≥ 0` on lines), and an eigenline carrying the
    -- filtration line has `t_N ≥ t_H = r`:
    (hwa_int : ∀ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        0 ≤ ordp μ)
    (hwa_fil : ∀ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v)} →
        r ≤ ordp μ)
    -- `V` is not a direct sum of two characters: the filtration line is not the
    -- `K`-extension of a φ-stable line:
    (hnotsplit : ¬ ∃ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 ∧
        D.phiN.iso.φ v = μ • v ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v)}) :
    -- (1) irreducible case: companion basis adapted to the filtration line
    ((¬ ∃ μ : K0, μ * μ + a * μ + b = 0) →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = e2 ∧ D.phiN.iso.φ e2 = (-b) • e1 + (-a) • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] e1)}) ∧
    -- (2) distinct roots: eigenbasis, filtration line spanned by `e₁ + e₂`
    (∀ μ1 μ2 : K0, μ1 * μ1 + a * μ1 + b = 0 → μ2 * μ2 + a * μ2 + b = 0 → μ1 ≠ μ2 →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = μ1 • e1 ∧ D.phiN.iso.φ e2 = μ2 • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (e1 + e2))}) ∧
    -- (3) repeated root: Jordan block, filtration line spanned by `e₁ + e₂`
    (∀ μ : K0, μ * μ + a * μ + b = 0 → (∀ x : K0, x * x + a * x + b = 0 → x = μ) →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = μ • e1 ∧ D.phiN.iso.φ e2 = e1 + μ • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (e1 + e2))}) ∧
    -- (4) `φ` is not scalar on `D`:
    (¬ ∃ c : K0, ∀ x : D.phiN.iso.carrier, D.phiN.iso.φ x = c • x) ∧
    -- (5) `V*_cris(D)` reducible (a weakly admissible φ-stable line exists, i.e. a
    --     unit-eigenvalue eigenline) ⇔ `f` has a unit root:
    ((∃ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 ∧ D.phiN.iso.φ v = μ • v ∧ ordp μ = 0)
      ↔ (∃ μ : K0, μ * μ + a * μ + b = 0 ∧ ordp μ = 0)) := by
  sorry

end BrinonConrad_8_3_6

end TwoDim

end PAdicHodge.Section08

end BrinonConrad_Thm_8_3_6
