/- @problem
id:          NT-0324
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_3.lean
status:      in-review
targets:     statement_i, statement_ii, statement_iii, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/334
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_3

-- Each target retains the source tower even when a particular proof uses less of it.
set_option linter.unusedSectionVars false

/- ═══════════════ I.(9.3) Proposition — decomposition field 𝔓_Z=𝔓∩Z: nonsplit, e/f over 𝔓_Z, and 𝔓_Z/p trivial ═══════════════ -/

namespace I_9_3

open Ideal MulAction Pointwise

/-
Setup for Neukirch I.(9.3).

We model the Galois extension `L | K` of fraction fields of Dedekind domains, with rings of
integers `A = O_K` and `B = O_L`. We adjoin the decomposition field `Z = Z_𝔓` of a prime `P = 𝔓`
of `B` above `p` (with ring of integers `C = O_Z`), giving the tower of Dedekind domains
`A ⊆ C ⊆ B` with fraction fields `K ⊆ Z ⊆ L`.

`Z` is the decomposition field of `P` in the sense of `Ideal.IsDecompositionField`, i.e. the fixed
field of the decomposition group `G_𝔓 = stabilizer Gal(L/K) P`.

`𝔓_Z = 𝔓 ∩ Z` is the prime of `C = O_Z` below `P`, i.e. `P.under C`.

The ramification index `e` and inertia degree `f` of `𝔓` over `p` are
`e = Ideal.ramificationIdx p P` and `f = Ideal.inertiaDeg p P`
(both with respect to the algebra map `A → B`).
-/

variable
  (A B C K L Z : Type*)
  [CommRing A] [IsDedekindDomain A] [hFiniteQuotients : Ring.HasFiniteQuotients A]
  [CommRing B] [IsDedekindDomain B]
  [CommRing C] [IsDedekindDomain C]
  [Field K] [Field L] [Field Z]
  -- ring tower  A ⊆ C ⊆ B
  [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  -- field tower  K ⊆ Z ⊆ L
  [Algebra K L] [Algebra K Z] [Algebra Z L] [IsScalarTower K Z L]
  -- rings inside their fraction fields
  [Algebra A K] [hFracA : IsFractionRing A K]
  [Algebra B L] [hFracB : IsFractionRing B L]
  [Algebra C Z] [hFracC : IsFractionRing C Z]
  -- compatibility of the ring and field towers
  [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
  [Algebra A Z] [IsScalarTower A C Z] [IsScalarTower A K Z]
  [Algebra C L] [IsScalarTower C B L] [IsScalarTower C Z L]
  -- `B`, `C`, `B` are the integral closures (rings of integers) in `L`, `Z`, `L` respectively
  [hIntB : IsIntegralClosure B A L] [hIntC : IsIntegralClosure C A Z]
  [hIntBC : IsIntegralClosure B C L]
  [hFinite : FiniteDimensional K L] [hGalois : IsGalois K L]
  [Module.Finite A B] [Module.Finite A C] [Module.Finite C B]
  [hTorsionAB : Module.IsTorsionFree A B]
  [hTorsionAC : Module.IsTorsionFree A C]
  [hTorsionCB : Module.IsTorsionFree C B]
  -- the prime `p` of `O_K` and a prime `P = 𝔓` of `O_L` above it
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
  (P : Ideal B) [P.IsPrime] [P.LiesOver p]
  -- the Galois group `Gal(L/K)` acts on the ring of integers `B` as the genuine arithmetic
  -- Galois action (faithful, `A`-invariant), so that `stabilizer Gal(L/K) P` is the decomposition
  -- group of `𝔓 = P`
  [MulSemiringAction Gal(L/K) B] [hAction : SMulDistribClass Gal(L/K) B L]
  [hGalB : IsGaloisGroup Gal(L/K) A B]
  -- `Z` is the decomposition field of `P`, i.e. the fixed field of `stabilizer Gal(L/K) P`
  [hDecomp : IsDecompositionField K L P Z]

include hFiniteQuotients hFracA hFracB hFracC hIntB hIntC hIntBC hFinite hGalois
  hTorsionAB hTorsionAC hTorsionCB hAction hGalB hDecomp hp

/-- The prime `𝔓_Z = 𝔓 ∩ Z` of `O_Z = C` lying below `𝔓 = P`. -/
noncomputable abbrev primeZ : Ideal C := P.under C

/-- (i) `𝔓_Z` is nonsplit in `L`: `𝔓` is the only prime ideal of `O_L = B` above `𝔓_Z`. -/
theorem statement_i :
    ∀ Q : Ideal B, Q.IsPrime → Q.LiesOver (primeZ B C P) → Q = P := by
  sorry

/-- (ii) `𝔓` over `𝔓_Z` has ramification index `e` and inertia degree `f`, where `e` and `f`
are the ramification index and inertia degree of `𝔓` over `p`. -/
theorem statement_ii :
    Ideal.ramificationIdx (primeZ B C P) P = Ideal.ramificationIdx p P ∧
      Ideal.inertiaDeg (primeZ B C P) P = Ideal.inertiaDeg p P := by
  sorry

/-- (iii) The ramification index and the inertia degree of `𝔓_Z` over `K` (i.e. over `p`)
both equal `1`. -/
theorem statement_iii :
    Ideal.ramificationIdx p (primeZ B C P) = 1 ∧
      Ideal.inertiaDeg p (primeZ B C P) = 1 := by
  sorry

/-- Neukirch I.(9.3): the three statements together. -/
theorem statement :
    (∀ Q : Ideal B, Q.IsPrime → Q.LiesOver (primeZ B C P) → Q = P) ∧
    (Ideal.ramificationIdx (primeZ B C P) P = Ideal.ramificationIdx p P ∧
      Ideal.inertiaDeg (primeZ B C P) P = Ideal.inertiaDeg p P) ∧
    (Ideal.ramificationIdx p (primeZ B C P) = 1 ∧
      Ideal.inertiaDeg p (primeZ B C P) = 1) := by
  sorry

end I_9_3

end Neukirch_ANT_I_9_3
