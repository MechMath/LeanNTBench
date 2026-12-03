import Common.LocalField.ArtinSchreierWittNorm
import Common.LocalField.ArtinSchreierWittCharacterHom
import Common.LocalClassField.ConcreteLocalArtin
import Mathlib.NumberTheory.LocalField.Basic

/-! The Witt norm-residue symbol on the actual Artin--Schreier--Witt root field. -/
namespace LeanNTBench.LocalField

noncomputable section

variable (p : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]

def artinSchreierWittRootEmbedding (n : ℕ)
    (x : TruncatedWittVector p n K) :
    artinSchreierWittRootField p K n x →ₐ[K] SeparableClosure K :=
  IntermediateField.inclusion
    (le_separableClosure K (AlgebraicClosure K)
      (artinSchreierWittRootField p K n x))

/-- Local reciprocity on the concrete Witt-root extension. -/
def wittLocalArtinHom [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ)
    (x : TruncatedWittVector p n K) :
    Kˣ →* (artinSchreierWittRootField p K n x ≃ₐ[K]
      artinSchreierWittRootField p K n x) := by
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  exact LocalClassFieldTheory.concreteLocalAbelianArtinHom K
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootEmbedding p K n x)

/-- The symbol induced by the displacement character of the actual root field. -/
def wittNormResidueSymbol [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ)
    (x : TruncatedWittVector p n K) (a : Kˣ) :
    primeFieldTruncatedWitt p n :=
  artinSchreierWittCharacter p K n x (wittLocalArtinHom p K n x a)

/-- The image of the concrete `p^n`-power map on units. -/
def IsPpowUnit (p n : ℕ) (a : Kˣ) : Prop :=
  ∃ b : Kˣ, b ^ p ^ n = a

end
end LeanNTBench.LocalField
