/- @problem
id:          NT-0327
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.Ex4.Hint
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_Ex4_Hint.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/337
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_Ex4_Hint


/- ═══════════════ I.§9 Exercise 4 (Hint) — double-coset H\G/G_𝔓 parametrizes the primes of L above p ═══════════════ -/

namespace I_9_ex4_hint

open scoped Pointwise

/-
Setting (Neukirch I.§9, hint for Exercise 4).

`A → C → B` is a tower of commutative rings modelling `O_K → O_L → O_N`, where
`N | K` is the (Galois) normal closure of `L | K`.  `G` is a finite group acting on
`B` by ring automorphisms (over `A`), with `IsGaloisGroup G A B` saying that `G`
is the Galois group `G(N|K)`.

* `p` is a prime ideal of `A` (`= O_K`).
* `𝔓` is a prime ideal of `B` (`= O_N`) lying over `p`.
* `G_𝔓 = MulAction.stabilizer G 𝔓` is the decomposition group of `𝔓` over `K`.
* `H = fixingSubgroup G (Set.range (algebraMap C B))` is the subgroup of `G`
  fixing `L` (equivalently `C = O_L`) pointwise, i.e. `H = G(N|L)`.

`DoubleCoset.Quotient (H : Set G) G_𝔓` is the double coset set `H \ G / G_𝔓`.

The hint refers to the bijection (p.55 of Neukirch)
  `H \ G / G_𝔓  →  { prime ideals of L above p }`,   `H σ G_𝔓 ↦ σ𝔓 ∩ L`,
where `σ𝔓 ∩ L` is the contraction of `σ • 𝔓` to `C`, i.e. `(σ • 𝔓).under C`
(`= Ideal.comap (algebraMap C B) (σ • 𝔓)`).

`statement` asserts the existence of such a bijection that is *given by this
formula on representatives*: this simultaneously encodes that the formula
`σ ↦ (σ • 𝔓).under C` is constant on double cosets (well-defined on
`H \ G / G_𝔓`) and that the induced map onto the set `primesOver p C` of primes
of `C` above `p` is a bijection.
-/

/-- The subgroup `H = G(N|L)` of `G = G(N|K)` fixing the intermediate ring `C = O_L`
pointwise (equivalently, fixing `L` pointwise). -/
def intermediateFixingSubgroup (C B : Type*) [CommRing C] [CommRing B] [Algebra C B]
    (G : Type*) [Group G] [MulSemiringAction G B] : Subgroup G :=
  fixingSubgroup G (Set.range (algebraMap C B))

/-- The decomposition group `G_𝔓 = { σ ∈ G | σ𝔓 = 𝔓 }` of `𝔓` over `K`. -/
def decompositionGroup {B : Type*} [CommRing B] (G : Type*) [Group G]
    [MulSemiringAction G B] (𝔓 : Ideal B) : Subgroup G :=
  MulAction.stabilizer G 𝔓

variable {A C B : Type*}
  [CommRing A] [CommRing C] [CommRing B]
  [Algebra A C] [Algebra C B] [Algebra A B]
  [IsScalarTower A C B]
  (G : Type*) [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsGaloisGroup G A B]
  (p : Ideal A)
  (𝔓 : Ideal B) [𝔓.IsPrime] [𝔓.LiesOver p]

/-- Neukirch I.§9, hint for Exercise 4.

There is a bijection between the double coset set `H \ G / G_𝔓` and the set of
prime ideals of `C` (`= O_L`) lying over `p`, which is given on representatives
by the rule `H σ G_𝔓 ↦ σ𝔓 ∩ L = (σ • 𝔓).under C`. The fixed-ring hypothesis
identifies `C` with `O_L`, rather than an arbitrary intermediate order. -/
theorem statement
    (hCB : Function.Injective (algebraMap C B))
    (hfixed : ∀ b : B,
      (∀ σ ∈ intermediateFixingSubgroup C B G, σ • b = b) →
        ∃ c : C, algebraMap C B c = b) :
    ∃ e : DoubleCoset.Quotient ((intermediateFixingSubgroup C B G : Subgroup G) : Set G)
            (decompositionGroup G 𝔓) ≃ Ideal.primesOver p C,
      ∀ σ : G,
        (e (DoubleCoset.mk (intermediateFixingSubgroup C B G) (decompositionGroup G 𝔓) σ) : Ideal C)
          = (σ • 𝔓).under C := by
  sorry

end I_9_ex4_hint

end Neukirch_ANT_I_9_Ex4_Hint
