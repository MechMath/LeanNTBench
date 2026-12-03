/- @problem
id:          NT-0142
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.8.4.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_8_4_1.lean
status:      in-review
targets:     exer_8_4_1, exer_8_4_1_pb
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/152
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_8_4_1


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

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

section BrinonConrad_8_4_1

/-- [exer:8.4.1] For a linear automorphism `T : D → D` of a finite-dimensional
`ℚ_p`-vector space, the Frobenius-semilinear scalar extension `φ(c ⊗ d) = σ(c) ⊗ T(d)` to
`K₀ = W(k)[1/p]` is an isocrystal whose **slopes are exactly the `ord_p(λ)`'s** as `λ`
runs over the eigenvalues of `T` in `ℚ̄_p` (with multiplicity). The eigenvalue data is
pinned to `T` by carrying a splitting field `L` with a pinned valuation `ordL`
(multiplicative, `ordL p = 1`, and tied to a genuine DVR of integers `RL` with
uniformizer `πL`: nonnegativity = integrality and `ordL` is adically determined, ruling
out exotic multiplicative `ℚ`-valued homs) and the multiset `evs` of roots of the characteristic
polynomial of `T` over `L` (`hsplit`); `eigMult α` is *defined* from `evs` and `ordL`.
The slope datum `s` is pinned to `φ` by a `SlopeRealization` (Dieudonné–Manin lattice
characterization over the ring of integers `R` of `K₀`). (Repaired: previously both
`eigMult` and `s` were unconstrained apart from total mass, making the equality false.) -/
/- Source correction: both displayed DVRs extend one common valued overfield;
Frobenius preserves its valuation ring and a positive iterate fixes the splitting field.
The positive iterate permits a common finite unramified intersection. These are
structural scalar-extension data, not the conclusion about slopes. The base Frobenius
also fixes Qp. See metadata/NT-0142-source-audit.md. -/
theorem exer_8_4_1
    {Qp : Type*} [Field Qp]
    {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) [Algebra Qp K0]
    {D : Type*} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
    (T : D ≃ₗ[Qp] D)
    (pQ : Qp) (hpQ : pQ ≠ 0)
    (hsigmaQp : ∀ x : Qp,
      σ (algebraMap Qp K0 x) = algebraMap Qp K0 x)
    (Diso : Isocrystal K0 σ)
    (hcarrier : Diso.carrier ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφact : ∀ (c : K0) (d : D),
      hcarrier (Diso.φ (hcarrier.symm (c ⊗ₜ d))) = (σ c) ⊗ₜ (T d))
    (s : SlopeData Diso)
    (L : Type*) [Field L] [Algebra Qp L]
    (ordL : L → ℚ)
    (hordL_mul : ∀ x y : L, x ≠ 0 → y ≠ 0 → ordL (x * y) = ordL x + ordL y)
    (hordL_p : ordL (algebraMap Qp L pQ) = 1)
    (RL : Type*) [CommRing RL] [IsDomain RL] [IsDiscreteValuationRing RL]
    [Algebra RL L] [IsFractionRing RL L]
    (hordL_int : ∀ x : L, x ≠ 0 →
      (0 ≤ ordL x ↔ ∃ y : RL, algebraMap RL L y = x))
    (πL : RL) (hπL : Irreducible πL)
    (hordL_unif : ∀ x : L, x ≠ 0 → ∃ (n : ℤ) (u : RL), IsUnit u ∧
      x = (algebraMap RL L πL) ^ n * algebraMap RL L u ∧
      ordL x = n * ordL (algebraMap RL L πL))
    (evs : Multiset L)
    (heig_card : Multiset.card evs = Module.finrank Qp D)
    (hsplit : (LinearMap.charpoly (T : D →ₗ[Qp] D)).map (algebraMap Qp L) =
      (evs.map fun μ : L => Polynomial.X - Polynomial.C μ).prod)
    (eigMult : ℚ → ℕ)
    (heigMult : ∀ α : ℚ,
      eigMult α = Multiset.card (evs.filter fun μ : L => ordL μ = α))
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R Diso.carrier] [IsScalarTower R K0 Diso.carrier]
    -- The source DVR carries the actual integral Frobenius automorphism.
    (σR : R ≃+* R)
    (hσR : ∀ r : R,
      σ (algebraMap R K0 r) = algebraMap R K0 (σR r))
    (hpR : ∃ π : R, Irreducible π ∧
      algebraMap R K0 π = algebraMap Qp K0 pQ)
    (real : SlopeRealization Diso s R (algebraMap Qp K0 pQ))
    -- A single common valued field containing both coefficient fields.
    (C : Type*) [Field C]
    [Algebra Qp C] [Algebra K0 C] [Algebra L C]
    [IsScalarTower Qp K0 C] [IsScalarTower Qp L C]
    (OC : Type*) [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
    [Algebra OC C] [IsFractionRing OC C]
    (sourceToCommon : R →+* OC) (splitToCommon : RL →+* OC)
    [IsLocalHom sourceToCommon] [IsLocalHom splitToCommon]
    (hsource_common : ∀ x : R,
      algebraMap OC C (sourceToCommon x) =
        algebraMap K0 C (algebraMap R K0 x))
    (hsplit_common : ∀ x : RL,
      algebraMap OC C (splitToCommon x) =
        algebraMap L C (algebraMap RL L x))
    -- Frobenius on the common field, preserving its valuation ring in both directions.
    (m : ℕ) (hm : 0 < m)
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (hτ_K0 : ∀ x : K0,
      τ (algebraMap K0 C x) = algebraMap K0 C ((⇑σ)^[m] x))
    (hτ_L : ∀ x : L,
      τ (algebraMap L C x) = algebraMap L C x) :
    ∀ α : ℚ, s.mult α = eigMult α := by
  sorry

/-- [exer:8.4.1(4)] An isocrystal `(Δ, φ)` is **power-bounded** if there is a `W(k)`-lattice
`Λ ⊆ Δ` such that all `φⁿ(Λ)` (`n ≥ 0`) are contained in a common `W(k)`-lattice. We model a
`W(k)`-lattice abstractly as a finitely-generated `R`-submodule (`R` = ring of integers,
`[Algebra R K0]`) that spans `Δ` over `K₀`, and "bounded" as containment in a common
finitely-generated `R`-submodule. The claim is this property is independent of the chosen
`φ`-stable lattice, equivalently it holds for all lattices once it holds for one. -/
def IsPowerBounded {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} (Δ : Isocrystal K0 σ)
    {R : Type*} [CommRing R] [Algebra R K0] [Module R Δ.carrier]
    [IsScalarTower R K0 Δ.carrier] : Prop :=
  ∃ Λ : Submodule R Δ.carrier, Λ.FG ∧ (Submodule.span K0 (Λ : Set Δ.carrier) = ⊤) ∧
    ∃ M : Submodule R Δ.carrier, M.FG ∧
      -- all iterates `φⁿ(Λ)` are contained in the common lattice `M`:
      ∀ n : ℕ, (⇑(Δ.φ))^[n] '' (Λ : Set Δ.carrier) ⊆ (M : Set Δ.carrier)

/-- [exer:8.4.1(4)] Power-boundedness is well-defined and a nonzero isocrystal is
power-bounded iff all its slopes are `≥ 0`. The coefficient ring `R` is pinned to be the
ring of integers of `K₀` (a DVR with fraction field `K₀`, with `p` the image of a
uniformizer), `σ` is required to restrict to `R` and fix `p` (a genuine Frobenius, so
`φ` carries `R`-lattices to `R`-lattices), and the slope datum `s` is pinned to `φ` by a
`SlopeRealization`.
(Repaired: previously `R` was an arbitrary commutative ring — e.g. `R = K₀` trivializes
all lattice conditions — and `s` was unlinked to `φ`, making the `↔` false. Deviation:
the lattice-independence clause of the exercise is subsumed in the pinned `↔` and not
stated separately.) -/
theorem exer_8_4_1_pb {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (Δ : Isocrystal K0 σ)
    (hΔ : Nontrivial Δ.carrier) (s : SlopeData Δ)
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R Δ.carrier] [IsScalarTower R K0 Δ.carrier]
    (p : K0) (hpR : ∃ π : R, Irreducible π ∧ algebraMap R K0 π = p)
    -- `σ` is a genuine Frobenius: it restricts to the ring of integers `R` and fixes
    -- (the image of) the uniformizer `p`:
    (hσR : ∀ r : R, ∃ r' : R, σ (algebraMap R K0 r) = algebraMap R K0 r')
    (hσp : σ p = p)
    (real : SlopeRealization Δ s R p) :
    IsPowerBounded Δ (R := R) ↔ (∀ α ∈ s.slopes, 0 ≤ α) := by
  sorry

end BrinonConrad_8_4_1

end PAdicHodge.Section08

end BrinonConrad_Exer_8_4_1
