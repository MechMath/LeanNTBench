/- @problem
id:          NT-0347
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 1.Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_1_Ex3.lean
status:      in-review
targets:     exercise_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/356
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.AbsoluteLocalTatePairing

namespace Neukirch_ANT_V_1_Ex3


namespace Neukirch.Chapter5.Exercises

open scoped Classical
open LeanNTBench.LocalField

noncomputable section

/-- §1 Exercise 3: If `L|K` is a finite extension of p-adic number fields, then the
local-duality pairing is compatible with corestriction/restriction: there is a
commutative diagram
```
H¹(L, ℤ/nℤ) × H¹(L, μ_n) → ℤ/nℤ
     ↑(res)      ↓(N=cores)    ‖
H¹(K, ℤ/nℤ) × H¹(K, μ_n) → ℤ/nℤ
```
i.e. `pairing_K (χ, N b) = pairing_L (res χ, b)` for `χ ∈ H¹(K,ℤ/n)`, `b ∈ H¹(L,μ_n)`. -/
theorem exercise_1_3
    (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
    (n : ℕ) (hn : 1 ≤ n) (χ : H1CyclicCharacters K n) (b : H1Kummer L n) :
    absoluteLocalTatePairing K n χ (kummerNorm K L n b) =
      absoluteLocalTatePairingOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ) b := by
  sorry

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_1_Ex3
