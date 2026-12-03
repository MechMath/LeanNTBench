/- @problem
id:          NT-0143
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.8.4.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_8_4_3.lean
status:      in-review
targets:     exer_8_4_3_1, exer_8_4_3_2, exer_8_4_3_3, exer_8_4_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/153
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_8_4_3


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

/-- [def:8.1.1] The **Hodge number** of a `Fil_F`-object `D`:
`t_H(D) = Σ_{i ∈ ℤ} i · dim_F gr^i(D)`. (The Hodge polygon `P_H(D)` has leftmost
endpoint `(0,0)`, `dim gr^i` segments of slope `i`; its right endpoint is
`(dim D, t_H(D))`. `t_H` is exactly the `y`-coordinate of that right endpoint.) The sum
is finite since only finitely many `gr^i` are nonzero. -/
noncomputable def t_H {F : Type*} [Field F] (D : FilVS F) : ℤ :=
  ∑ᶠ i : ℤ, i * (Module.finrank F (D.gr i) : ℤ)

/-! ### Isocrystals and the Newton number -/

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

/-- [def:8.1.5] Abstract **slope data** for an isocrystal `D` over `K₀`: the Dieudonné–Manin
isoclinic decomposition `D̂ = ⊕_α D̂(α)` over `K̂₀^un` is encoded by a finitely-supported
multiplicity function `mult : ℚ → ℕ` (`mult α = dim_{K̂₀^un} D̂(α)`), with total
`Σ mult α = dim_{K₀} D`. The *slopes* of `D` are the `α` with `mult α ≠ 0`; `mult α` is the
*multiplicity* of the slope `α`. -/
structure SlopeData {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} (D : Isocrystal K0 σ) where
  /-- multiplicity of each rational slope -/
  mult : ℚ → ℕ
  /-- only finitely many nonzero slopes -/
  finiteSupport : (Function.support mult).Finite
  /-- the multiplicities sum to `dim_{K₀} D` -/
  total : ∑ᶠ α : ℚ, mult α = Module.finrank K0 D.carrier

/-- The set of slopes of `D` relative to chosen slope data. -/
def SlopeData.slopes {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : Set ℚ := Function.support s.mult

/-- [def:8.1.5] `D` is **isoclinic** with slope `α₀` if `D ≠ 0` and its only slope is `α₀`
(i.e. `mult` is supported on `{α₀}` and `mult α₀ ≥ 1`). -/
def SlopeData.IsIsoclinic {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) (α0 : ℚ) : Prop :=
  1 ≤ s.mult α0 ∧ ∀ α : ℚ, α ≠ α0 → s.mult α = 0

/-- [def:8.1.7] The **Newton number** of a nonzero isocrystal `D` (with slope data `s`):
`t_N(D) = Σ_α α · mult(α)`, the `y`-coordinate of the right endpoint of the Newton polygon
`P_N(D)`. All corners of `P_N(D)` lie in `ℤ²` since `α · mult(α) ∈ ℤ`; we record `t_N` as a
rational and assert integrality separately when needed. -/
noncomputable def t_N {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : ℚ :=
  ∑ᶠ α : ℚ, α * (s.mult α : ℚ)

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

/-! ## §8.4 Exercises -/

/-- Realizing data pinning a slope datum `s` to the Frobenius of an isocrystal `Δ`: an
internal decomposition `Dec` (Lemma 8.1.11) into independent spanning φ-stable pieces of
the prescribed multiplicities, where the slope-`α` piece (`α = num/den` in lowest terms)
contains a spanning finitely generated `R`-lattice `latt α` carried by `φ^[den]` onto the
same `R`-span as `p^{num} · latt α` — the Dieudonné–Manin "`φ^{den} ∼ p^{num}`"
characterization of slope `α` (`R` = ring of integers of `K₀`, supplied as a DVR with
fraction field `K₀` at use sites). This is the data that ties an abstract `SlopeData` to
`φ`. -/
structure SlopeRealization {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    (Δ : Isocrystal K0 σ) (s : SlopeData Δ)
    (R : Type*) [CommRing R] [Algebra R K0] [Module R Δ.carrier]
    [IsScalarTower R K0 Δ.carrier] (p : K0) where
  /-- the isoclinic pieces -/
  Dec : ℚ → Submodule K0 Δ.carrier
  /-- piece dimensions realize the multiplicities -/
  rank_eq : ∀ α : ℚ, Module.finrank K0 (Dec α) = s.mult α
  /-- the pieces span -/
  spanning : (⨆ α : ℚ, Dec α) = ⊤
  /-- the pieces are independent -/
  indep : iSupIndep Dec
  /-- each piece is φ-stable -/
  phi_stable : ∀ (α : ℚ) (x : Δ.carrier), x ∈ Dec α → Δ.φ x ∈ Dec α
  /-- a lattice in each piece -/
  latt : ℚ → Submodule R Δ.carrier
  latt_fg : ∀ α : ℚ, (latt α).FG
  latt_le : ∀ α : ℚ, (latt α : Set Δ.carrier) ⊆ (Dec α : Set Δ.carrier)
  latt_span : ∀ α : ℚ, Submodule.span K0 (latt α : Set Δ.carrier) = Dec α
  /-- `φ^{den}` carries the lattice exactly onto `p^{num} · latt α` -/
  phi_pow_eq : ∀ α : ℚ,
    Submodule.span R ((⇑Δ.φ)^[α.den] '' (latt α : Set Δ.carrier))
      = Submodule.span R ((p ^ α.num • ·) '' (latt α : Set Δ.carrier))

open scoped Classical

section BrinonConrad_8_4_3

/-- [exer:8.4.3(1)] **Coefficients in `F`.** For `F/ℚ_p` finite and linearly disjoint
from `K`, the objects `D ∈ ^{w.a.}MF^{φ,N}_K` corresponding to semistable characters
`ρ : G_K → F^×` satisfy: `N_D = 0` (so `D` is crystalline), `t_H(D) = r·[F:ℚ_p]` for the
unique filtration jump `r`, and `D` is isoclinic of slope
`[F₀:ℚ_p]·ord_{FK₀}(λ)/[F:ℚ_p]` where `φ(e) = λe` for an `FK₀`-basis vector `e`. The
`FK₀ = F ⊗ K₀`-line structure, Frobenius semilinearity over `FK₀`, the Frobenius
eigenvalue `lam`, the valuation `ordFK0`
(multiplicative, `ord(p) = e(F)`, and tied to a genuine DVR of integers `RFK` with
uniformizer `πFK`: nonnegativity = integrality and adic determination, ruling out exotic
multiplicative homs), nilpotence of `N` (Lemma 8.2.8), and a
`SlopeRealization` pinning `sD` to `φ` are all carried, with an inclusion of the source valuation ring into the coefficient valuation ring and valuation-preserving Frobenius; the slope value is pinned by the
book's normalized formula. (Repaired: previously the isoclinicity conclusion just restated
the carried support hypotheses and the slope was a free parameter unlinked to `φ`.) -/
theorem exer_8_4_3_1 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]   -- `F/ℚ_p` finite (ℚ stand-in)
    (D : FilPhiNModule K0 σ p K)
    -- `FK₀ = F ⊗_{ℚ_p} K₀` modelled as a field (linear disjointness), `D` a line over it:
    (FK0 : Type*) [Field FK0] [Algebra K0 FK0] [Algebra F FK0]
    [Module FK0 D.phiN.iso.carrier]
    [Module.Finite FK0 D.phiN.iso.carrier]
    [IsScalarTower K0 FK0 D.phiN.iso.carrier]
    (hFK0dim : Module.finrank FK0 D.phiN.iso.carrier = 1)
    -- The coefficient-field Frobenius extends `σ` and acts semilinearly on `D`.
    (σFK0 : FK0 ≃+* FK0)
    (hσFK0 : ∀ c : K0,
        σFK0 (algebraMap K0 FK0 c) = algebraMap K0 FK0 (σ c))
    (hσF : ∀ c : F, σFK0 (algebraMap F FK0 c) = algebraMap F FK0 c)
    (hφsemilin : ∀ (a : FK0) (x : D.phiN.iso.carrier),
        D.phiN.iso.φ (a • x) = σFK0 a • D.phiN.iso.φ x)
    (degF eF f0deg : ℕ) (hdegF : 0 < degF) (heF : 0 < eF) (hf0 : 0 < f0deg)
    (hdegfac : degF = eF * f0deg)                       -- `[F:ℚ_p] = e(F)·[F₀:ℚ_p]`
    (hFK0deg : Module.finrank K0 FK0 = degF)            -- `[FK₀ : K₀] = [F:ℚ_p]`
    (r : ℤ) (slope : ℚ) (sD : SlopeData D.phiN.iso)
    -- `F`-linear functoriality: `N` is `FK₀`-linear:
    (hNlin : ∀ (a : FK0) (x : D.phiN.iso.carrier), D.phiN.N (a • x) = a • D.phiN.N x)
    -- `N` is nilpotent (Lemma 8.2.8):
    (hNnilp : IsNilpotent D.phiN.N)
    -- the unique nonzero graded piece sits in degree `r`, of `K`-dimension `[F:ℚ_p]`:
    (hgrUniq : ∀ j : ℤ, j ≠ r → Module.finrank K (D.filt.gr j) = 0)
    (hgrAt : Module.finrank K (D.filt.gr r) = degF)
    -- Frobenius eigenvalue over `FK₀` (the 1-dimensional `FK₀`-structure):
    (lam : FK0) (hlam : lam ≠ 0)
    (e : D.phiN.iso.carrier) (he : e ≠ 0)
    (hφe : D.phiN.iso.φ e = lam • e)
    -- pinned valuation on `FK₀`, normalized with `ord(p) = e(F)`:
    (ordFK0 : FK0 → ℤ)
    (hord_mul : ∀ x y : FK0, x ≠ 0 → y ≠ 0 → ordFK0 (x * y) = ordFK0 x + ordFK0 y)
    (hord_add : ∀ x y : FK0, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (ordFK0 x) (ordFK0 y) ≤ ordFK0 (x + y))
    (hord_p : ordFK0 (algebraMap K0 FK0 p) = eF)
    -- `ordFK0` is pinned to a genuine discrete valuation: `RFK` is the ring of integers
    -- of `FK₀` (a DVR with fraction field `FK₀`), nonnegativity = integrality, and
    -- `ordFK0` is determined adically by a uniformizer `πFK`:
    (RFK : Type*) [CommRing RFK] [IsDomain RFK] [IsDiscreteValuationRing RFK]
    [Algebra RFK FK0] [IsFractionRing RFK FK0]
    (hordFK_int : ∀ x : FK0, x ≠ 0 → (0 ≤ ordFK0 x ↔ ∃ y : RFK, algebraMap RFK FK0 y = x))
    (πFK : RFK) (hπFK : Irreducible πFK)
    (hordFK_unif : ∀ x : FK0, x ≠ 0 → ∃ (n : ℤ) (u : RFK), IsUnit u ∧
        x = (algebraMap RFK FK0 πFK) ^ n * algebraMap RFK FK0 u ∧
        ordFK0 x = n * ordFK0 (algebraMap RFK FK0 πFK))
    -- the slope value, pinned by `[F₀:ℚ_p]·ord_{FK₀}(λ)/[F:ℚ_p]`:
    (hslopeval : slope = (f0deg : ℚ) * (ordFK0 lam : ℚ) / (degF : ℚ))
    -- slope data pinned to `φ` by a realizing decomposition over the integers of `K₀`:
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R D.phiN.iso.carrier] [IsScalarTower R K0 D.phiN.iso.carrier]
    -- The coefficient valuation extends the source valuation ring.  The commuting
    -- square identifies the two embeddings of `R` in `FK₀`.
    (sourceToCoeff : R →+* RFK)
    (hsource_comm : ∀ x : R,
      algebraMap RFK FK0 (sourceToCoeff x) =
        algebraMap K0 FK0 (algebraMap R K0 x))
    (hpR : ∃ π : R, Irreducible π ∧ algebraMap R K0 π = p)
    (real : SlopeRealization D.phiN.iso sD R p)
    -- Frobenius preserves the extended valuation, as it does on the unramified
    -- source field in the book.
    (hord_sigma : ∀ x : FK0, x ≠ 0 → ordFK0 (σFK0 x) = ordFK0 x) :
    -- conclusions: `N = 0`, the `t_H` formula, and isoclinicity of the pinned slope:
    D.phiN.N = 0 ∧ t_H D.filt = r * degF ∧ sD.IsIsoclinic slope := by
  sorry

/-- [exer:8.4.3(2)] If `V ∈ Rep_F(G_K)` is semistable then the multiplicity of each
Hodge–Tate weight is a multiple of `[F:ℚ_p]`: if `D ∈ MF^{φ,N}_K` carries an `F`-action
then every `gr^r(D_K)` has `K`-dimension a multiple of `[F:ℚ_p]`. The `F`-structure on
`D_K` is pinned: `degF` is `[F:ℚ_p]` (`hdegF'`), and `F` acts on `D_K` through the
compositum field `FK = F ⊗_{ℚ_p} K` (a field by the book's linear-disjointness
hypothesis) acting `K`-linearly with `[FK:K] = [F:ℚ_p]`, preserving the filtration.
(Repaired: previously `degF` was an arbitrary positive integer unlinked to `F`, and the
`F`-action neither acted on the filtration steps nor interacted with `K`, making the
divisibility false. Deviation: linear disjointness is modeled by carrying the compositum
`FK` as a field through which the `F`-action factors.) -/
theorem exer_8_4_3_2 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    (degF : ℕ) (hdegF : 0 < degF)
    (hdegF' : degF = Module.finrank ℚ F)                 -- `degF = [F:ℚ_p]` (ℚ stand-in)
    -- the compositum `FK = F ⊗_{ℚ_p} K`, a field acting `K`-linearly on `D_K`:
    (FK : Type*) [Field FK] [Algebra K FK] [Algebra F FK]
    [Module FK D.filt.carrier] [IsScalarTower K FK D.filt.carrier]
    (hFKdeg : Module.finrank K FK = degF)                -- `[FK : K] = [F:ℚ_p]`
    -- the filtration steps are `FK`-stable (in particular `F`-stable):
    (hFilStable : ∀ (i : ℤ) (c : FK), ∀ x ∈ D.filt.Fil i, c • x ∈ D.filt.Fil i) :
    ∀ r : ℤ, (degF : ℤ) ∣ (Module.finrank K (D.filt.gr r) : ℤ) := by
  sorry

/-- [exer:8.4.3(3)] **`t_H`/`t_N` formulas for `F`-linear `2`-dim objects over `ℚ_p`.** For
`K = ℚ_p` and `V ∈ Rep_F(G_{ℚ_p})` `2`-dimensional semistable with Hodge–Tate weights
`{0, r}` (`r > 0`), the object `D = D_st(V)` over `F` has `F`-linear `φ` with characteristic
polynomial `f(X) = X² + aX + b ∈ F[X]` (`b ≠ 0`), and one has `t_H(D) = r·[F:ℚ_p]`,
`t_N(D) = [F₀:ℚ_p]·ord_F(b)`, whence `r = ord_F(b)/e(F)` and **`b ∈ p^r 𝒪_F^×`**
(`ord_F(b) = e(F)·r`). We carry the valuation `ordF`, ramification `eF`, residue degree
`f0deg`, the coefficients `a, b`, slope data `sD`, the genuine pinning `t_H(D)=r[F:ℚ_p]` and
`t_N(sD)=[F₀:ℚ_p]·ord_F(b)`, and conclude `r = ord_F b / e(F)` and the integrality
`ord_F b = e(F)·r` (i.e. `b ∈ p^r 𝒪_F^×`). -/
theorem exer_8_4_3_3 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    (hdim2 : Module.finrank K0 D.phiN.iso.carrier = 2)
    (degF eF f0deg : ℕ) (hdegF : 0 < degF) (heF : 0 < eF)
    (hdegfac : degF = eF * f0deg)                       -- `[F:ℚ_p] = e(F)·[F₀:ℚ_p]`
    (ordF : F → ℤ) (a b : F) (hb : b ≠ 0)
    (r : ℤ) (hr : 0 < r) (sD : SlopeData D.phiN.iso)
    -- genuine pinning of the two invariants (NOT the conclusion):
    (hH : t_H D.filt = r * degF)
    (hN : t_N sD = (f0deg : ℚ) * (ordF b : ℚ))
    -- weak admissibility forces `t_H = t_N` (right endpoints agree):
    (hwa : (t_H D.filt : ℚ) = t_N sD) :
    -- conclusions: the slope formula and `b ∈ p^r 𝒪_F^×`:
    (ordF b = (eF : ℤ) * r) := by
  sorry

/-- [exer:8.4.3(4)] **`F`-linear analogue of Theorem 8.3.6.** For `K = ℚ_p` and `F/ℚ_p`
finite, the 2-dimensional `F`-linear crystalline representations of `G_{ℚ_p}` with
Hodge–Tate weights `{0, r}` (`r > 0`), not a direct sum of two `F^×`-valued characters,
are parameterized by `f(X) = X² + aX + b ∈ F[X]` with `ord_F(b) = e(F)·r`; reducibility
over `F` is equivalent to `f` having a unit root in `𝒪_F^×`. Mirroring the repaired
Theorem 8.3.6: `(a, b)` is pinned to the `F`-linear `φ` by Cayley–Hamilton; `ordF` is
pinned by multiplicativity and `ordF(p_F) = e(F)` where `p_F ∈ F` realizes the action of
`p`; the filtration jumps exactly at `{0, r}` and the filtration step is pinned to be
the `K`-span of an `F`-line `F·v` (NOT a `K`-line: for `[F:ℚ_p] > 1` the latter is
impossible and would make the hypotheses vacuous); weak admissibility over φ-stable
`F`-lines is carried; non-splitness `hnotsplit` (the filtration step is not the span of
a φ-stable `F`-line, mirroring Theorem 8.3.6) excludes direct sums of two characters;
and `N = 0` (crystalline) is a hypothesis. Conclusions: `φ` is non-scalar,
and reducibility (a weakly admissible φ-stable `F`-line, i.e. a unit-eigenvalue
eigenline) ⇔ `f` has a unit root. (Repaired round 3: the filtration-step conditions now
quantify over `F`-lines and `hnotsplit` was added — previously `hwa_fil` was vacuous for
`[F:ℚ_p] > 1` and scalar `φ` gave a countermodel. Deviation: `N = 0` is hypothesized rather than
concluded — from nilpotence alone the conclusion `N = 0` would be falsified by the
2-dimensional semistable non-crystalline objects of Proposition 8.3.8, which satisfy all
the other pinning hypotheses; the exercise classifies *crystalline* objects, where
`N = 0` is part of the setting. The 2-dimensionality is over `F`, correcting the
original's `dim_{K₀} = 2`.) -/
theorem exer_8_4_3_4 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    [Module F D.phiN.iso.carrier]
    (hdimF : Module.finrank F D.phiN.iso.carrier = 2)
    (hQp : Function.Bijective (algebraMap K0 K))            -- `K = K₀ = ℚ_p`
    (hσid : ∀ x : K0, σ x = x)
    -- `φ` is `F`-linear:
    (hφFlin : ∀ (c : F) (x : D.phiN.iso.carrier),
        D.phiN.iso.φ (c • x) = c • D.phiN.iso.φ x)
    (eF : ℕ) (heF : 0 < eF)
    -- pinned valuation on `F`:
    (ordF : F → ℤ)
    (hord_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → ordF (x * y) = ordF x + ordF y)
    -- `p` acts on `D` through `p_F ∈ F` with `ord_F(p_F) = e(F)`:
    (pF : F) (hpF : pF ≠ 0) (hordpF : ordF pF = (eF : ℤ))
    (hpact : ∀ x : D.phiN.iso.carrier, p • x = pF • x)
    (a b : F) (hb : b ≠ 0)
    (r : ℤ) (hr : 0 < r) (hordb : ordF b = (eF : ℤ) * r)
    (ha : a ≠ 0 → 0 ≤ ordF a)
    -- Cayley–Hamilton pinning of `(a, b)` to the `F`-linear `φ`:
    (hcp : ∀ x : D.phiN.iso.carrier,
        D.phiN.iso.φ (D.phiN.iso.φ x) + a • D.phiN.iso.φ x + b • x = 0)
    -- crystalline:
    (hN : D.phiN.N = 0)
    -- filtration pinned: jumps exactly `{0, r}` with `Fil¹` a proper nonzero line:
    (hFil0 : D.filt.Fil 0 = ⊤) (hFilr : D.filt.Fil (r + 1) = ⊥)
    (hFilLine : ∀ j : ℤ, 1 ≤ j → j ≤ r → D.filt.Fil j = D.filt.Fil 1)
    (hFilbot : D.filt.Fil 1 ≠ ⊥) (hFiltop : D.filt.Fil 1 ≠ ⊤)
    -- the filtration step is the `K`-span of an `F`-line `F·v` (the genuine shape for an
    -- `F`-linear object with Hodge–Tate weights `{0, r}` of `F`-multiplicity one):
    (hFilFline : ∃ v : D.phiN.iso.carrier, v ≠ 0 ∧
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))})
    -- weak admissibility over φ-stable `F`-lines (the genuine subobject family):
    (hwa_int : ∀ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        0 ≤ ordF μ)
    (hwa_fil : ∀ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))} →
        (eF : ℤ) * r ≤ ordF μ)
    -- not a direct sum of two `F^×`-valued characters: the filtration step is not the
    -- `K`-span of a φ-stable `F`-line (mirroring `hnotsplit` of Theorem 8.3.6):
    (hnotsplit : ¬ ∃ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 ∧
        D.phiN.iso.φ v = μ • v ∧
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))}) :
    -- conclusions: `φ` non-scalar; reducible over `F` ⇔ unit root:
    (¬ ∃ c : F, ∀ x : D.phiN.iso.carrier, D.phiN.iso.φ x = c • x) ∧
    ((∃ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 ∧ D.phiN.iso.φ v = μ • v ∧ ordF μ = 0)
      ↔ (∃ μ : F, μ * μ + a * μ + b = 0 ∧ ordF μ = 0)) := by
  sorry

end BrinonConrad_8_4_3

end PAdicHodge.Section08

end BrinonConrad_Exer_8_4_3
