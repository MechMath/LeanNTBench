/- @problem
id:          NT-0283
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/293
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex1




namespace Sec3

namespace IV_3_ex1

/-- **Neukirch IV.§3, Exercise 1** (p. 283).
"Show that Hilbert 90 in Noether's formulation also holds for the additive group `L`
of a Galois extension `L|K`.  Hint: use the normal basis theorem."

Noether's formulation is proposition (3.8) (p. 283): for a *finite* Galois field
extension `L|K` one has `H¹(G(L|K), L*) = 1`; accordingly `L|K` is taken finite
Galois here (the infinite multiplicative case is Exercise 7).  For the additive
group of `L` the claim reads `H¹(G(L|K), L) = 0`, i.e.: every 1-cocycle
`f : G(L|K) → L` (satisfying, in left notation, `f(στ) = f(σ) + σ(f(τ))`) is a
1-coboundary `f(σ) = σ(a) - a` for some `a ∈ L`.  `G(L|K)` is finite, so no
continuity condition intervenes.  (The hint — the normal basis theorem — is a proof
device and is not formalized.) -/
theorem statement (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → L)
    (hf : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = f σ + σ (f τ)) :
    ∃ a : L, ∀ σ : L ≃ₐ[K] L, f σ = σ a - a := by
  sorry

end IV_3_ex1

end Sec3

end Neukirch_ANT_IV_3_Ex1
