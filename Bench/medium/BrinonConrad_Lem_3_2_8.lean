/- @problem
id:          NT-0124
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.3.2.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_3_2_8.lean
status:      in-review
targets:     lem_3_2_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/133
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_3_2_8


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-! ## §3.0 Semilinear algebra preliminaries. -/

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

/-! ## §3.1 p-torsion representations

Throughout: `E` a field of characteristic `p > 0` with separable closure `E_s`,
`G_E = Gal(E_s/E)`, Frobenius `φ_E : x ↦ x^p`. -/

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

variable (Es : Type*) [Field Es] [Algebra E Es] [CharP Es p] [Algebra (ZMod p) Es]
variable (G : Type*) [Group G] [MulSemiringAction G Es] [SMulCommClass G E Es]
/-- The `p`-power Frobenius `φ_{E_s} : E_s → E_s`. -/
noncomputable def frobEs : Es →+* Es := frobenius Es p

end pTorsion

/-! ## §3.2 Torsion and lattice representations

We now lift coefficients from `F_p` to `Z_p`. We fix a Cohen ring `𝒪` (= `𝒪_ℰ`): a
complete DVR of characteristic `0` with uniformizer `p` and residue field `E`, with a
Frobenius lift `φ : 𝒪 → 𝒪` of `φ_E`. We carry `𝒪` as a `variable` with its instances,
and the extra structural data (`φ`, residue iso, uniformizer) as hypotheses. -/

section Cohen

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
-- the Frobenius lift `φ : 𝒪_ℰ → 𝒪_ℰ`
variable (φ : 𝒪 →+* 𝒪)

/-! ### The maximal unramified extension `𝒪_ℰ^un` and its completion `Ô = 𝒪_ℰ^un^`
as period rings: carried abstractly as `𝒪_ℰ`-algebras with `G_E`-action and pinned
Frobenius lifts. -/

variable (G : Type*) [Group G]

section BrinonConrad_3_2_8

/-- [lem:3.2.8] The natural Frobenius-compatible map
`ℰ/𝒪_ℰ → (ℰ^un/𝒪_ℰ^un)^{G_E}` is an isomorphism; equivalently (the book's reduction
in the proof, via the `p^n`-torsion levels of `ℰ^un/𝒪_ℰ^un`), for every `n ≥ 1` the
natural map `𝒪_ℰ/(p^n) → (𝒪_ℰ^un/(p^n))^{G_E}` is bijective. We carry `𝒪_ℰ^un` as
an `𝒪`-algebra `Oun` with `G`-action and pinned Frobenius lift `φun`, residue maps
`π𝒪 : 𝒪 → E` and `π : Oun → E_s` with kernel `(p)` compatible with all structure
(the Lemma-3.2.4-type input `E_s^{G_E} = E` is `hEsfix`), and `p`-torsion-freeness
of `Oun`. The conclusion is stated at each torsion level `n ≥ 1` with the induced
map unfolded on residue classes: injectivity, and surjectivity onto the classes
fixed by `G` modulo `p^n`. -/
theorem lem_3_2_8
    (Es : Type*) [Field Es] [CharP Es p] [Algebra E Es] [MulSemiringAction G Es]
    (hEsfix : ∀ x : Es, (∀ g : G, g • x = x) → ∃ e : E, algebraMap E Es e = x)
    (Oun : Type*) [CommRing Oun] [Algebra 𝒪 Oun] [MulSemiringAction G Oun]
    [SMulCommClass G 𝒪 Oun]
    (φun : Oun →+* Oun)
    (hφun_lift : ∀ x : 𝒪, φun (algebraMap 𝒪 Oun x) = algebraMap 𝒪 Oun (φ x))
    (hφun_comm : ∀ (g : G) (x : Oun), g • φun x = φun (g • x))
    (π𝒪 : 𝒪 →+* E) (hπ𝒪_surj : Function.Surjective π𝒪)
    (hπ𝒪_ker : RingHom.ker π𝒪 = Ideal.span {(p : 𝒪)})
    (π : Oun →+* Es) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {(p : Oun)})
    (hπ_alg : ∀ x : 𝒪, π (algebraMap 𝒪 Oun x) = algebraMap E Es (π𝒪 x))
    (hπ_equiv : ∀ (g : G) (x : Oun), π (g • x) = g • π x)
    (hπ_frob : ∀ x : Oun, π (φun x) = frobEs p Es (π x))
    (hpreg : ∀ x : Oun, (p : Oun) * x = 0 → x = 0) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ x : 𝒪, algebraMap 𝒪 Oun x ∈ Ideal.span {(p : Oun) ^ n} →
        x ∈ Ideal.span {(p : 𝒪) ^ n}) ∧
      (∀ y : Oun, (∀ g : G, g • y - y ∈ Ideal.span {(p : Oun) ^ n}) →
        ∃ x : 𝒪, algebraMap 𝒪 Oun x - y ∈ Ideal.span {(p : Oun) ^ n}) := by
  sorry

end BrinonConrad_3_2_8

end Cohen

end PAdicHodge.Section03

end BrinonConrad_Lem_3_2_8
