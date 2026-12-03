import Common.LocalField.LaurentDifferential
import Common.LocalField.LaurentSeries
import Common.LocalField.ScalarArtinSchreierCharacter
import Common.LocalField.WittNormResidueSymbol

/-!
The length-one norm-residue symbol over a Laurent-series field.

The symbol is the displacement character evaluated on the concrete local
Artin hom of the Artin--Schreier root field.
-/

namespace LeanNTBench.LocalField

noncomputable section

variable (p : ℕ) (κ : Type) [Field κ] [Fact p.Prime] [CharP κ p]
  [Algebra (ZMod p) κ] [FiniteDimensional (ZMod p) κ]

instance instCharP : CharP (LaurentSeries κ) p :=
  charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective κ (LaurentSeries κ)) p

/-- Local reciprocity for the length-one Artin--Schreier extension,
**arithmetically normalized** (uniformizer ↦ arithmetic Frobenius).

The shared length-n `wittLocalArtinHom` is geometrically normalized
(Common's `concreteValuationMap` sends the Laurent parameter to −1, i.e.
minus the Laurent order), so the flip to the arithmetic convention is made
here, at the length-one layer only, by precomposing with unit inversion.
(Repair of the NT-0345 statement defect, 2026-10-22: under the old
geometrically-normalized convention `scalarArtinSchreierSymbol p κ x a`
evaluated to `-traceResidue κ p x a`, e.g. at `κ = 𝔽₃, x = 1, a = T` it gave
`-1` where Neukirch's formula gives `+1`; the length-n Witt symbol used by
NT-0349 is untouched and its six properties are inversion-closed.) -/
def scalarLocalArtinHom (x : LaurentSeries κ) :
    (LaurentSeries κ)ˣ →* (
      scalarArtinSchreierRootField p (LaurentSeries κ) x ≃ₐ[LaurentSeries κ]
        scalarArtinSchreierRootField p (LaurentSeries κ) x) := by
  letI : Finite κ := Module.finite_of_finite (ZMod p)
  exact (wittLocalArtinHom p (LaurentSeries κ) 1
    ((wittLengthOneEquiv p (LaurentSeries κ)).symm x)).comp
    (MulEquiv.inv ((LaurentSeries κ)ˣ)).toMonoidHom

/-- The length-one symbol induced by a local Artin map. -/
def scalarArtinSchreierSymbol (x : LaurentSeries κ)
    (a : (LaurentSeries κ)ˣ) : ZMod p :=
  scalarArtinSchreierCharacter p (LaurentSeries κ) x
    (scalarLocalArtinHom p κ x a)


end

end LeanNTBench.LocalField
