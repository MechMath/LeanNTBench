/- @problem
id:          NT-0365
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 6.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_6_Ex2.lean
status:      in-review
targets:     exercise_6_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/374
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_6_Ex2




namespace Neukirch.Chapter7.Section6

open scoped Classical Real Complex nonZeroDivisors
open NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

/-- **(6.5) data — Möbius function.** For an integral ideal
`a = p₁^{ν₁} ⋯ p_r^{ν_r}` (`ν_i ≥ 1`), the **Möbius function**
`μ(a) = 1` if `a = (1)` (`r = 0`), `(-1)^r` if `ν₁ = ⋯ = ν_r = 1`
(`a` squarefree), and `0` otherwise (Neukirch p. 474).

Faithful encoding: `μ(a) = (-1)^{#factors}` when `a` is squarefree
(`Squarefree a`, equivalently every prime appears to exponent `1`), `1` for
`a = ⊤ = (1)`, and `0` when `a` is not squarefree.  We use the number of distinct
prime factors `a.factors.toFinset.card`. -/
noncomputable def def_6_5_moebius (a : Ideal R) : ℤ :=
  if a = ⊤ then 1
  else if Squarefree a then (-1) ^ (UniqueFactorizationMonoid.factors a).toFinset.card
  else 0

/-- **(Exercise 2) — Möbius inversion formula.** Let `f(a)` be any function of
integral ideals `a` with values in an additive abelian group, and let
`g(a) = ∑_{b | a} f(b)`.  Then `f(a) = ∑_{b | a} μ(a/b) g(b)` (Neukirch p. 484).

Faithful encoding.  For `f g : Ideal R → G` (`G` an additive commutative group)
with `g(a) = ∑_{b|a} f(b)` for all `a` (over the divisor set `div a`), the Möbius
inversion `f(a) = ∑_{b|a} μ(a/b) g(b)` holds.  The divisor sets are supplied via
`div : Ideal R → Finset (Ideal R)` with `b ∈ div a ↔ b ∣ a`. -/
theorem exercise_6_2 {G : Type*} [AddCommGroup G]
    (div : Ideal R → Finset (Ideal R)) (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (f g : Ideal R → G)
    (hg : ∀ a, a ≠ ⊥ → g a = ∑ b ∈ div a, f b) (a : Ideal R) (ha : a ≠ ⊥) :
    f a = ∑ b ∈ div a, def_6_5_moebius R (a / b) • g b := by sorry

end Neukirch.Chapter7.Section6

end Neukirch_ANT_VII_6_Ex2
