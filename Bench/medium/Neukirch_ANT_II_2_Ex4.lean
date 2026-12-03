/- @problem
id:          NT-0328
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 2.Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_2_Ex4.lean
status:      in-review
targets:     statement_i, statement_ii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/338
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_2_Ex4


/- ═══════════════ II.§2 Exercise 4 — ε^{s_n}→ε^α makes 1+pℤ_p a (multiplicative) ℤ_p-module ═══════════════ -/

namespace II_2_ex4

open Filter Topology

variable (p : ℕ) [Fact p.Prime]

/-- Membership in the principal-unit set `1 + pℤ_p`: those `x : ℤ_[p]` with
`x - 1 ∈ pℤ_p`, i.e. `x ≡ 1 mod p`. -/
def IsPrincipalUnit (x : ℤ_[p]) : Prop := (p : ℤ_[p]) ∣ (x - 1)

/-- The set `1 + pℤ_p` as a subtype of `ℤ_[p]`. -/
abbrev U : Type := {x : ℤ_[p] // IsPrincipalUnit p x}

/-- `s_n = appr α n` is exactly the `n`-th partial sum `a₀ + a₁p + ⋯ + a_{n-1}p^{n-1}`
of the `p`-adic expansion of `α`, as an ordinary natural number; it satisfies
`α ≡ s_n mod p^n`, so `(s_n : ℤ_[p]) → α`. -/
noncomputable def partialSum (α : ℤ_[p]) (n : ℕ) : ℕ := PadicInt.appr α n

/-- The integer-exponent power sequence `n ↦ ε ^ s_n` from the book (`εˢⁿ`). -/
noncomputable def powSeq (ε : ℤ_[p]) (α : ℤ_[p]) (n : ℕ) : ℤ_[p] :=
    ε ^ (partialSum p α n)

/-- **Part (i).** For `ε ∈ 1 + pℤ_p` and any `α : ℤ_[p]` with partial sums
`s_n`, the sequence `εˢⁿ = ε ^ s_n` converges to a number `εᵅ` which again lies
in `1 + pℤ_p`. -/
theorem statement_i (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) (α : ℤ_[p]) :
    ∃ L : ℤ_[p], IsPrincipalUnit p L ∧
      Tendsto (powSeq p ε α) atTop (𝓝 L) := by
  sorry

/-- **Part (ii).** The exponentiation `(ε, α) ↦ εᵅ` makes `1 + pℤ_p` into a
multiplicative `ℤ_[p]`-module: there is an additive-commutative-group structure
on `U = 1 + pℤ_p` together with a `ℤ_[p]`-module structure such that

* the additive group operation is the multiplication of `ℤ_[p]` (`+ ↔ ·`,
  `0 ↔ 1`), so the underlying group is the multiplicative group `1 + pℤ_p`;
* the scalar action by a `p`-adic integer `α` is the exponentiation `ε ↦ εᵅ`,
  i.e. `α • ε` is the limit of `ε ^ s_n` from Part (i).

We package the second clause via continuity/compatibility: for every `α` the
action `α • x` is the limit of the integer-power actions `(s_n) • x = x ^ s_n`. -/
theorem statement_ii :
    ∃ (_ : AddCommGroup (U p)) (_ : Module ℤ_[p] (U p)),
      -- the additive group is the multiplicative group `1 + pℤ_p`:
      (∀ x y : U p, ((x + y : U p) : ℤ_[p]) = (x : ℤ_[p]) * (y : ℤ_[p])) ∧
      ((0 : U p) : ℤ_[p]) = 1 ∧
      (∀ x : U p, ((-x : U p) : ℤ_[p]) * (x : ℤ_[p]) = 1) ∧
      -- the scalar action by `α : ℤ_[p]` is exponentiation `ε ↦ εᵅ`, characterized
      -- as the limit of the partial integer powers `ε ^ s_n`:
      (∀ (α : ℤ_[p]) (x : U p),
        Tendsto (fun n => ((x : ℤ_[p]) ^ (partialSum p α n)))
          atTop (𝓝 ((α • x : U p) : ℤ_[p]))) := by
  sorry

end II_2_ex4

end Neukirch_ANT_II_2_Ex4
