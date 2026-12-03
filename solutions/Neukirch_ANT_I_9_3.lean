import Mathlib

namespace Neukirch_ANT_I_9_3

-- The full source tower is retained in each statement, including part (i).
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
  intro Q hQ hQover
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver (primeZ B C P) := hQover
  haveI : IsGaloisGroup (stabilizer Gal(L/K) P) C B :=
    IsGaloisGroup.of_isFractionRing _ C B Z L
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (primeZ B C P) P Q
      (stabilizer Gal(L/K) P)
  have hfix : (σ : Gal(L/K)) • P = P :=
    MulAction.mem_stabilizer_iff.mp σ.property
  change (σ : Gal(L/K)) • P = Q at hσ
  exact hσ.symm.trans hfix

/-- (iii) The ramification index and the inertia degree of `𝔓_Z` over `K` (i.e. over `p`)
both equal `1`. -/
theorem statement_iii :
    Ideal.ramificationIdx p (primeZ B C P) = 1 ∧
      Ideal.inertiaDeg p (primeZ B C P) = 1 := by
  let q : Ideal C := primeZ B C P
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  haveI : q.IsMaximal := by
    exact Ideal.IsMaximal.under C P
  haveI : Ring.HasFiniteQuotients C :=
    Ring.HasFiniteQuotients.of_module_finite A C
  haveI : IsGaloisGroup (stabilizer Gal(L/K) P) C B :=
    IsGaloisGroup.of_isFractionRing _ C B Z L
  have hleft : Module.finrank Z L =
      Ideal.ramificationIdx p P * Ideal.inertiaDeg p P := by
    simpa [Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(L/K)] using
      IsDecompositionField.rank_left A K L P Z hp
  have hprimes : q.primesOver B = {P} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact ⟨inferInstance, inferInstance⟩
    · intro Q hQ
      exact statement_i A B C K L Z p hp P Q hQ.1 hQ.2
  have hncard : (q.primesOver B).ncard = 1 := by
    rw [hprimes]
    simp
  have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hright : Module.finrank Z L =
      Ideal.ramificationIdx q P * Ideal.inertiaDeg q P := by
    have hcard := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p := q) hq0 B (stabilizer Gal(L/K) P)
    have hcard' : Ideal.ramificationIdx q P * Ideal.inertiaDeg q P =
        Nat.card (stabilizer Gal(L/K) P) := by
      simpa [hncard,
        Ideal.ramificationIdxIn_eq_ramificationIdx q P (stabilizer Gal(L/K) P),
        Ideal.inertiaDegIn_eq_inertiaDeg q P (stabilizer Gal(L/K) P)] using hcard
    exact (IsGaloisGroup.card_eq_finrank (stabilizer Gal(L/K) P) Z L).symm.trans
      hcard'.symm
  haveI : q.LiesOver p := inferInstance
  haveI : P.LiesOver q := inferInstance
  have he := Ideal.ramificationIdx_algebra_tower' p q P
  have hf := Ideal.inertiaDeg_algebra_tower p q P
  have hnonzeroE : Ideal.ramificationIdx q P ≠ 0 :=
    IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hq0
  have hnonzeroF : Ideal.inertiaDeg q P ≠ 0 := Ideal.inertiaDeg_ne_zero q P
  have hnonzero : Ideal.ramificationIdx q P * Ideal.inertiaDeg q P ≠ 0 :=
    mul_ne_zero hnonzeroE hnonzeroF
  have hprod : (Ideal.ramificationIdx p q * Ideal.inertiaDeg p q) *
      (Ideal.ramificationIdx q P * Ideal.inertiaDeg q P) =
      Ideal.ramificationIdx q P * Ideal.inertiaDeg q P := by
    calc
      _ = Ideal.ramificationIdx p P * Ideal.inertiaDeg p P := by
        rw [he, hf]
        ring
      _ = _ := hleft.symm.trans hright
  have hones : Ideal.ramificationIdx p q * Ideal.inertiaDeg p q = 1 := by
    apply mul_right_cancel₀ hnonzero
    simpa using hprod
  constructor
  · apply Nat.dvd_one.mp
    exact ⟨Ideal.inertiaDeg p q, hones.symm⟩
  · apply Nat.dvd_one.mp
    exact ⟨Ideal.ramificationIdx p q, by simpa [mul_comm] using hones.symm⟩

/-- (ii) `𝔓` over `𝔓_Z` has ramification index `e` and inertia degree `f`, where `e` and `f`
are the ramification index and inertia degree of `𝔓` over `p`. -/
theorem statement_ii :
    Ideal.ramificationIdx (primeZ B C P) P = Ideal.ramificationIdx p P ∧
      Ideal.inertiaDeg (primeZ B C P) P = Ideal.inertiaDeg p P := by
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  haveI : (primeZ B C P).IsMaximal := Ideal.IsMaximal.under C P
  haveI : (primeZ B C P).LiesOver p := inferInstance
  haveI : P.LiesOver (primeZ B C P) := inferInstance
  obtain ⟨he, hf⟩ := statement_iii A B C K L Z p hp P
  constructor
  · rw [Ideal.ramificationIdx_algebra_tower' p (primeZ B C P) P, he, one_mul]
  · rw [Ideal.inertiaDeg_algebra_tower p (primeZ B C P) P, hf, one_mul]

/-- Neukirch I.(9.3): the three statements together. -/
theorem statement :
    (∀ Q : Ideal B, Q.IsPrime → Q.LiesOver (primeZ B C P) → Q = P) ∧
    (Ideal.ramificationIdx (primeZ B C P) P = Ideal.ramificationIdx p P ∧
      Ideal.inertiaDeg (primeZ B C P) P = Ideal.inertiaDeg p P) ∧
    (Ideal.ramificationIdx p (primeZ B C P) = 1 ∧
      Ideal.inertiaDeg p (primeZ B C P) = 1) := by
  exact ⟨statement_i A B C K L Z p hp P,
    statement_ii A B C K L Z p hp P,
    statement_iii A B C K L Z p hp P⟩

end I_9_3

end Neukirch_ANT_I_9_3
