/- @problem
id:          NT-0066
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch7_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/75
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics

namespace Apostol_Ch7_Ex6

/-- `∑_{p ≤ x, p ≡ h (mod k)} 1/p`, the sum of reciprocals of the primes `p ≤ x`
that are congruent to `h` modulo `k`. -/
noncomputable def sumReciprPrimeCongr (k h x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % k = h % k),
    (1 : ℝ) / p

/-- **Apostol Ch. 7, Ex. 6.**
If `(h, k) = 1` and `k > 0`, there is a constant `A` (depending on `h` and `k`)
such that, for `x ≥ 2`,
`∑_{p ≤ x, p ≡ h (mod k)} 1/p = (1/φ(k)) · log log x + A + O(1/log x)`.

Formalized: there exists `A : ℝ` such that the function
`x ↦ (∑_{p ≤ x, p ≡ h} 1/p) − (1/φ(k)) · log log x − A` is `O(1/log x)` as
`x → ∞`. -/
theorem statement (h k : ℕ) (hk : 0 < k) (hhk : Nat.Coprime h k) :
    ∃ A : ℝ,
      (fun x : ℕ =>
          sumReciprPrimeCongr k h x
            - (1 / (Nat.totient k : ℝ)) * Real.log (Real.log x)
            - A)
        =O[atTop] (fun x : ℕ => 1 / Real.log x) := by
  sorry

end Apostol_Ch7_Ex6
