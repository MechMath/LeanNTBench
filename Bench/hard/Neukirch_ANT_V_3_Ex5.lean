/- @problem
id:          NT-0349
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_3_Ex5.lean
status:      in-review
targets:     exercise_3_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/358
upstream:
reviewed_by:
defects:
-/
import Common.LocalField.WittNormResidueSymbol

namespace Neukirch_ANT_V_3_Ex5


namespace Neukirch.Chapter5.Exercises

open LeanNTBench.LocalField

noncomputable section

/-- §3 Exercise 5: Define, for `x ∈ W_n(K)` and `a ∈ K*`, the symbol
`[x, a] ∈ W_n(𝔽_p)` by `[x, a] = χ((a, L|K))`, where `( · , L|K)` is the norm residue
symbol and `L = K(ξ)` with `℘ξ = x`. Show:
(i) `[x, a] = (a, K(ξ)|K)ξ - ξ`;
(ii) `[x + y, a] = [x, a] + [y, a]`;
(iii) `[x, ab] = [x, a] + [x, b]`;
(iv) `[x, a] = 0 ⟺ a ∈ N_{K(ξ)|K} K(ξ)*`;
(v) `[x, a] = 0` for all `a ∈ K* ⟺ x ∈ ℘ W_n(K)`;
(vi) `[x, a] = 0` for all `x ∈ W_n(K) ⟺ a ∈ K*^{pⁿ}`. -/
theorem exercise_3_5
    {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : ℕ) :
    (∀ x a,
      primeFieldTruncatedWittMap p n
          (artinSchreierWittRootField p K n x)
          (wittNormResidueSymbol p K n x a) =
        artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a)) ∧
    (∀ x y a, wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n y a) ∧
    (∀ x a b, wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b) ∧
    (∀ x a, wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a) ∧
    (∀ x, (∀ a, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K) ∧
    (∀ a, (∀ x, wittNormResidueSymbol p K n x a = 0) ↔
      IsPpowUnit K p n a) := by
  sorry

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex5
