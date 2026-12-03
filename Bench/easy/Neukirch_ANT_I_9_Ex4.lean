/- @problem
id:          NT-0326
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/336
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_Ex4


/- ═══════════════ I.§9 Exercise 4 — p totally split in L ⟺ totally split in the normal closure N ═══════════════ -/

namespace I_9_ex4

open NumberField

/-- A nonzero prime ideal `p` of `𝓞 K` is **totally split** in the extension whose
ring of integers is `𝓞 M` when every prime ideal `P` of `𝓞 M` lying over `p` is
unramified (ramification index `1`) with residue/inertia degree `1`.  Via the
fundamental identity `Σ eᵢ fᵢ = [M : K]`, this is equivalent to: `p` decomposes
into exactly `[M : K]` distinct prime factors, each of inertia degree `1`. -/
def IsTotallySplit (K M : Type*) [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (p : Ideal (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 M), P.IsPrime → P.LiesOver p →
    Ideal.ramificationIdx p P = 1 ∧ Ideal.inertiaDeg p P = 1

/-- §9 Exercise 4 (Neukirch, p. 58).  Let `L | K` be a finite (not necessarily
Galois) extension of algebraic number fields and `N | K` the normal closure of
`L | K`.  Then a (nonzero) prime ideal `p` of `K` is totally split in `L` if and
only if it is totally split in `N`. -/
theorem statement
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    -- `N` is the normal closure of `L | K`
    [IsNormalClosure K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    IsTotallySplit K L p ↔ IsTotallySplit K N p := by
  sorry

end I_9_ex4

end Neukirch_ANT_I_9_Ex4
