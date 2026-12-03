/- @problem
id:          NT-0287
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex7
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/297
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex7




namespace Sec3

namespace IV_3_ex7

/-- **Neukirch IV.§3, Exercise 7** (p. 284).
"Even for infinite Galois extensions `L|K`, one has Hilbert's theorem 90:
`H¹(G(L|K), L*) = 1`."

Here `H¹` is the continuous cohomology of Exercise 4: `G(L|K)` carries the Krull
topology (Mathlib's `krullTopology` instance on `L ≃ₐ[K] L`) and `L*` the discrete
topology, so the claim is: every *continuous* (= locally constant) 1-cocycle
`f : G(L|K) → L*` — left convention `f(στ) = f(σ) · σ(f(τ))` — is a 1-coboundary
`f(σ) = σ(b)/b` for some `b ∈ L*`.  No finiteness of `L|K` is assumed. -/
theorem statement (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → Lˣ)
    (hf_cont : IsLocallyConstant f)
    (hf_cocycle : ∀ σ τ : L ≃ₐ[K] L, (f (σ * τ) : L) = f σ * σ (f τ)) :
    ∃ b : Lˣ, ∀ σ : L ≃ₐ[K] L, (f σ : L) = σ (b : L) / (b : L) := by
  sorry

end IV_3_ex7

end Sec3

end Neukirch_ANT_IV_3_Ex7
