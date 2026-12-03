/- @problem
id:          NT-0353
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 1.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_1_Ex3.lean
status:      in-review
targets:     exercise_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/362
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_1_Ex3


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

instance instFactPrimeCoe (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- The profinite completion `Ẑ = ∏_p ℤ_p` of the integers (a genuine model: the
product of the `p`-adic integers over all primes `p`). Used for the
`Ẑ`-exponentiation appearing in §1 Exercises 3–10. -/
abbrev ZHat : Type := (p : Nat.Primes) → ℤ_[(p : ℕ)]

/-- The canonical ring map `ℤ → Ẑ` (diagonal into each `ℤ_p`). -/
noncomputable def intToZHat : ℤ →+* ZHat :=
  Pi.ringHom (fun p => Int.castRingHom ℤ_[(p : ℕ)])

/-- §1 Exercise 3: Write `I_K^1 = I_K^0 × I_∞^1` (norm-one idèles split into the
finite part `I_f^1 = ∏_{𝔭∤∞} U_𝔭` and the infinite part `I_∞^1 = ∏_{𝔭|∞} U_𝔭`).
Then `ℤ`-exponentiation on `I_f^1` extends by continuity to an exponentiation
`α^x` with exponents `x` in the profinite completion `Ẑ`.

We model the claim functionally: there is a continuous map
`Ẑ × I → I` extending the integer-power action `(n, α) ↦ α^n` on the
compact group `I = I_f^1` of finite units.

DEVIATION: `I_f^1 = ∏_{𝔭∤∞} U_𝔭` (a compact, totally disconnected — i.e.
profinite — abelian group) is taken as an abstract `CompactSpace`
`TotallyDisconnectedSpace` `CommGroup` `I`; the claim is that the integer powering
`ℤ → (I →* I)` extends continuously to `Ẑ`. -/
theorem exercise_1_3 (I : Type*) [CommGroup I] [TopologicalSpace I]
    [IsTopologicalGroup I] [CompactSpace I] [TotallyDisconnectedSpace I] :
    ∃ pow : (ZHat) → I → I,
      (Continuous fun p : (ZHat) × I => pow p.1 p.2) ∧
      (∀ (n : ℤ) (α : I), pow (intToZHat n) α = α ^ n) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex3
