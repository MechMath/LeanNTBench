/- @problem
id:          NT-0121
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.4.5.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Exer_4_5_1.lean
status:      in-review
targets:     exer_4_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/130
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_4_5_1


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-! For §4.3 onward we fix the abstract data of a `p`-adic field `K`: its absolute
Galois group `G`, the tilt `R = R(O_{C_K}/p)` as a perfect valuation ring of an
algebraically closed field of characteristic `p`, with `G`-action, valuation `v_R`,
residue field `k̄`. -/

variable (p : ℕ) [Fact p.Prime]

/-! ## §4.5 Exercises -/

section BrinonConrad_4_5_1

/-- [exer:4.5.1] For a `p`-adic field `K` with maximal unramified subfield `K₀`, the
natural multiplication map `K̂₀^un ⊗_{K₀} K → K̂^un` is an isomorphism.

The base is mixed characteristic with perfect residue field k of characteristic p.
`wittBase` identifies A₀ with the actual Witt ring W(k), and `hwittBase` pins
its inclusion into A to the residue identity. Thus K₀ is W(k)[1/p], as in
the discussion preceding Remark 4.2.4 on p.50. The four fields are modeled
via complete discrete valuation rings: `K₀ = Frac A₀`;
`K = Frac A` is finite over `K₀` and *totally ramified* (the residue extension of
`A₀ → A` is trivial, so `e = [K : K₀]`); `K̂₀^un = Frac A₀un` with `A₀un` complete,
*unramified* over `A₀` (`𝔪₀·A₀un = 𝔪₀un`) and with residue field an algebraic closure
of that of `A₀`; `K̂^un = Frac Aun` with `Aun` complete, unramified over `A`, and with
residue field identified with that of `A₀un` (this encodes that `K̂^un` is the
completed compositum `K · K̂₀^un`). Modeling: "maximal unramified extension" and
"compositum" are expressed through these residue-field and ramification pinnings
together with completeness, which determine the fields up to isomorphism; the earlier
formalization used bare abstract field extensions, which is false. -/
theorem exer_4_5_1
    (p : ℕ) [Fact p.Prime]
    (A0 : Type*) [CommRing A0] [IsDomain A0] [IsDiscreteValuationRing A0]
    [IsAdicComplete (IsLocalRing.maximalIdeal A0) A0]
    (K0 : Type*) [Field K0] [Algebra A0 K0] [IsFractionRing A0 K0]
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [CharP (IsLocalRing.ResidueField A) p]
    [PerfectRing (IsLocalRing.ResidueField A) p]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [Algebra A0 A] [IsLocalHom (algebraMap A0 A)]
    -- K₀ is W(k)[1/p], with the coefficient inclusion lifting the residue identity.
    (wittBase : A0 ≃+* WittVector p (IsLocalRing.ResidueField A))
    (hwittBase : (IsLocalRing.residue A).comp (algebraMap A0 A) =
      (WittVector.constantCoeff : WittVector p (IsLocalRing.ResidueField A) →+*
        IsLocalRing.ResidueField A).comp wittBase.toRingHom)
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K0 K] [FiniteDimensional K0 K]
    [Algebra A0 K] [IsScalarTower A0 A K] [IsScalarTower A0 K0 K]
    -- `K/K₀` is totally ramified: trivial residue extension.
    (htot : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0 A)))
    (A0un : Type*) [CommRing A0un] [IsDomain A0un] [IsDiscreteValuationRing A0un]
    [IsAdicComplete (IsLocalRing.maximalIdeal A0un) A0un]
    [Algebra A0 A0un] [IsLocalHom (algebraMap A0 A0un)]
    -- `A₀un/A₀` is unramified with residue field an algebraic closure of that of `A₀`.
    (hunr0 : (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A0un) =
      IsLocalRing.maximalIdeal A0un)
    [IsAlgClosed (IsLocalRing.ResidueField A0un)]
    (halg : ∀ x : IsLocalRing.ResidueField A0un,
      ∃ q : Polynomial (IsLocalRing.ResidueField A0), q.Monic ∧
        Polynomial.eval₂ (IsLocalRing.ResidueField.map (algebraMap A0 A0un)) x q = 0)
    (K0unhat : Type*) [Field K0unhat] [Algebra A0un K0unhat] [IsFractionRing A0un K0unhat]
    [Algebra K0 K0unhat] [Algebra A0 K0unhat]
    [IsScalarTower A0 A0un K0unhat] [IsScalarTower A0 K0 K0unhat]
    (Aun : Type*) [CommRing Aun] [IsDomain Aun] [IsDiscreteValuationRing Aun]
    [IsAdicComplete (IsLocalRing.maximalIdeal Aun) Aun]
    [Algebra A Aun] [IsLocalHom (algebraMap A Aun)]
    [Algebra A0un Aun] [IsLocalHom (algebraMap A0un Aun)]
    [Algebra A0 Aun] [IsScalarTower A0 A Aun] [IsScalarTower A0 A0un Aun]
    -- `Aun/A` is unramified, and its residue field is that of `A₀un` (compositum).
    (hunr : (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) =
      IsLocalRing.maximalIdeal Aun)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0un Aun)))
    (Kunhat : Type*) [Field Kunhat] [Algebra Aun Kunhat] [IsFractionRing Aun Kunhat]
    [Algebra K0 Kunhat] [Algebra K Kunhat] [Algebra K0unhat Kunhat]
    [IsScalarTower K0 K Kunhat] [IsScalarTower K0 K0unhat Kunhat]
    -- the field-level inclusions are tied to the ring-level data:
    (hcomp0 : ∀ a : A0un, algebraMap K0unhat Kunhat (algebraMap A0un K0unhat a) =
      algebraMap Aun Kunhat (algebraMap A0un Aun a))
    (hcompA : ∀ a : A, algebraMap K Kunhat (algebraMap A K a) =
      algebraMap Aun Kunhat (algebraMap A Aun a))
    -- `φ` is the natural multiplication map `a ⊗ b ↦ a · b`.
    (φ : TensorProduct K0 K0unhat K →ₐ[K0] Kunhat)
    (hφ : ∀ (a : K0unhat) (b : K),
      φ (TensorProduct.tmul K0 a b) =
        algebraMap K0unhat Kunhat a * algebraMap K Kunhat b) :
    Function.Bijective φ := by
  sorry

end BrinonConrad_4_5_1

end PAdicHodge.Section04

end BrinonConrad_Exer_4_5_1
