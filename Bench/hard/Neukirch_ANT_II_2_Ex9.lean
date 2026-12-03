/- @problem
id:          NT-0336
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 2.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_2_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/345
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_2_Ex9


/- ═══════════════ II.§2 Exercise 9 — p-adic Weierstrass Preparation: f = p^μ·P·U uniquely (P distinguished, U unit) ═══════════════ -/

namespace II_2_ex9

open Polynomial PowerSeries

/-- §2 Exercise 9 (p-adic Weierstrass Preparation Theorem).

Every nonzero power series `f = Σ aᵥ Xᵛ ∈ ℤ_[p]⟦X⟧` admits a *unique* representation
`f = pᵐ · P(X) · U(X)`, where `U` is a unit of `ℤ_[p]⟦X⟧` and `P ∈ ℤ_[p][X]` is a
monic polynomial with `P ≡ Xⁿ mod p` (`n = deg P`).

The condition `P ≡ Xⁿ mod p` for a monic `P` of degree `n` is encoded exactly as
"`P` is *distinguished* at the maximal ideal `(p)` of `ℤ_[p]`", i.e.
`P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])`.  The Mathlib predicate
`Polynomial.IsDistinguishedAt I` bundles `P` monic together with
`∀ i < P.natDegree, P.coeff i ∈ I`; for `I = maximalIdeal ℤ_[p]` this is exactly
"`P` is monic and every lower coefficient is divisible by `p`" (so `P` reduces to
`Xⁿ` modulo `pℤ_[p][X]`), since `PadicInt.maximalIdeal_eq_span_p` together with
`Ideal.mem_span_singleton` give `x ∈ maximalIdeal ℤ_[p] ↔ (p : ℤ_[p]) ∣ x`.

The unique datum is the triple `(m, P, U) : ℕ × ℤ_[p][X] × (ℤ_[p]⟦X⟧)ˣ`. -/
theorem statement (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) (hf : f ≠ 0) :
    ∃! data : ℕ × Polynomial ℤ_[p] × (PowerSeries ℤ_[p])ˣ,
      data.2.1.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      f = (p : PowerSeries ℤ_[p]) ^ data.1 *
            (data.2.1 : PowerSeries ℤ_[p]) * (data.2.2 : PowerSeries ℤ_[p]) := by
  sorry

end II_2_ex9

end Neukirch_ANT_II_2_Ex9
