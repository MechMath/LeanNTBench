/- @problem
id:          NT-0077
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch4_Ex4.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/86
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch4_Ex4




/- ═══════════════ [AM 4.4] in ℤ[t]: (2,t) maximal, (4,t) primary, not a power ═══════════════ -/

namespace AM_4_ex4

/-- The ideal `𝔪 = (2, t)` of `ℤ[t]`. -/
noncomputable def 𝔪 : Ideal (Polynomial ℤ) := Ideal.span {2, Polynomial.X}

/-- The ideal `𝔮 = (4, t)` of `ℤ[t]`. -/
noncomputable def 𝔮 : Ideal (Polynomial ℤ) := Ideal.span {4, Polynomial.X}

/-- **A&M Ch 4, Ex 4 (first claim).** "In the polynomial ring `ℤ[t]`, the ideal
`𝔪 = (2, t)` is maximal." -/
theorem statement_a : 𝔪.IsMaximal := by
  sorry

/-- **A&M Ch 4, Ex 4 (second claim).** "… and the ideal `𝔮 = (4, t)` is `𝔪`-primary"
(i.e. `𝔮` is primary with radical `𝔪`, A&M p. 51). -/
theorem statement_b : 𝔮.IsPrimary ∧ 𝔮.radical = 𝔪 := by
  sorry

/-- **A&M Ch 4, Ex 4 (third claim).** "… but is not a power of `𝔪`." -/
theorem statement_c : ∀ k : ℕ, 𝔮 ≠ 𝔪 ^ k := by
  sorry

end AM_4_ex4

end AtiyahMacdonald_Ch4_Ex4
