/- @problem
id:          NT-0325
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/335
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_Ex3


/- ═══════════════ I.§9 Exercise 3 — F.K. Schmidt: solvable prime-degree ext, unramified p with two deg-1 factors ⇒ totally split ═══════════════ -/

namespace I_9_ex3

open NumberField Ideal

/-- §9 Exercise 3 (theorem of F. K. Schmidt).

Let `L|K` be an extension of number fields of prime degree `p` (NOT assumed
Galois). Assume it is *solvable*: the Galois group of its Galois closure is a
solvable group. Here we realize the Galois closure as the normal closure of `L`
over `K` inside an algebraic closure of `K`, and require its automorphism group
to be `IsSolvable`.

If the prime ideal `𝔭` of `O_K` is *unramified* in `L` (every prime of `O_L`
above `𝔭` has ramification index `1`) and has two *distinct* prime factors
`P` and `P'` in `O_L` *of degree `1`* (inertia/residue degree `1`), then `𝔭` is
*totally split* in `L`: it has exactly `p = [L:K]` prime factors in `O_L`, each
with ramification index `1` and inertia degree `1`. -/
theorem statement
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L]
    -- `p` is the (prime) degree of the extension `L|K`
    (p : ℕ) (hp : p.Prime) (hdeg : Module.finrank K L = p)
    -- solvability: the normal (Galois) closure of `L|K` has a solvable Galois group
    [IsSolvable
      (IntermediateField.normalClosure K L (AlgebraicClosure K) ≃ₐ[K]
       IntermediateField.normalClosure K L (AlgebraicClosure K))]
    -- a prime `𝔭` of `O_K`
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    -- `𝔭` is unramified in `L`: every prime above it has ramification index `1`
    (hunram : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 →
      Ideal.ramificationIdx 𝔭 Q = 1)
    -- two distinct degree-1 primes `P`, `P'` above `𝔭`
    (P P' : Ideal (𝓞 L)) (hPne : P ≠ P')
    (hP : P.IsPrime) (hPlies : P.LiesOver 𝔭) (hPdeg : Ideal.inertiaDeg 𝔭 P = 1)
    (hP' : P'.IsPrime) (hP'lies : P'.LiesOver 𝔭) (hP'deg : Ideal.inertiaDeg 𝔭 P' = 1) :
    -- conclusion: `𝔭` is totally split — exactly `p` primes above it, all with
    -- ramification index `1` and inertia degree `1`
    (𝔭.primesOver (𝓞 L)).ncard = p ∧
      (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 →
        Ideal.ramificationIdx 𝔭 Q = 1 ∧ Ideal.inertiaDeg 𝔭 Q = 1) := by
  sorry

end I_9_ex3

end Neukirch_ANT_I_9_Ex3
