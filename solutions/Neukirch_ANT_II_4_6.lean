import NT0338Hensel

namespace Neukirch_ANT_II_4_6

namespace II_4_6

open Polynomial IsLocalRing LeanNTBench.LocalField

theorem statement
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (f : Polynomial (normedIntegers K))
    (hf_prim : f.map (IsLocalRing.residue (normedIntegers K)) ≠ 0)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (h_factor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (h_coprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      f = g * h ∧
      g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  exact ProofSupport.lift_coprime_factorization K f hf_prim gBar hBar h_factor h_coprime


end II_4_6

end Neukirch_ANT_II_4_6
