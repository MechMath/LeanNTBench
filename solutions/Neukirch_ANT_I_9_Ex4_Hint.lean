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

set_option maxHeartbeats 1000000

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
  let H := intermediateFixingSubgroup C B G
  let D := decompositionGroup G 𝔓
  letI : FaithfulSMul G B := IsGaloisGroup.faithful (G := G) A
  letI : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr hCB
  letI : SMulCommClass H C B := ⟨by
    intro h c b
    have hh : (h : G) • algebraMap C B c = algebraMap C B c :=
      (mem_fixingSubgroup_iff G).mp h.property _ ⟨c, rfl⟩
    simp only [Algebra.smul_def]
    change (h : G) • (algebraMap C B c * b) = algebraMap C B c * ((h : G) • b)
    rw [smul_mul', hh]⟩
  letI : IsGaloisGroup H C B := {
    faithful := inferInstance
    commutes := inferInstance
    isInvariant := ⟨by
      intro b hb
      apply hfixed b
      intro σ hσ
      exact hb ⟨σ, hσ⟩⟩ }
  haveI : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B H
  haveI : Finite H := inferInstance
  let F : G → Ideal.primesOver p C := fun σ =>
    ⟨(σ • 𝔓).under C, inferInstance, inferInstance⟩
  have hF (σ : G) : (F σ : Ideal C) = (σ • 𝔓).under C := rfl
  have hrel (σ τ : G) (hστ : DoubleCoset.setoid (H : Set G) D σ τ) : F σ = F τ := by
    obtain ⟨h, hh, d, hd, rfl⟩ := DoubleCoset.rel_iff.mp hστ
    apply Subtype.ext
    change ((σ • 𝔓 : Ideal B).under C) = (((h * σ * d) • 𝔓 : Ideal B).under C)
    have hd' : d • 𝔓 = 𝔓 := hd
    rw [mul_smul, mul_smul, hd', ← mul_smul]
    have heq : (((⟨h, hh⟩ : H) • (σ • 𝔓 : Ideal B)).under C) =
        (σ • 𝔓 : Ideal B).under C := Ideal.under_smul C (σ • 𝔓) (⟨h, hh⟩ : H)
    change (((h : G) • (σ • 𝔓 : Ideal B)).under C) =
      (σ • 𝔓 : Ideal B).under C at heq
    simpa only [mul_smul] using heq.symm
  let f : DoubleCoset.Quotient (H : Set G) D → Ideal.primesOver p C :=
    Quotient.lift F hrel
  have hf (σ : G) : f (DoubleCoset.mk H D σ) = F σ := rfl
  have hsurj : Function.Surjective f := by
    intro q
    haveI : (q : Ideal C).IsPrime := q.property.1
    obtain ⟨R, _, hRprime, hRq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (q : Ideal C) (⊥ : Ideal B) (by
        rw [Ideal.comap_bot_of_injective _ hCB]
        exact bot_le)
    haveI : R.IsPrime := hRprime
    have hRp : R.under A = 𝔓.under A := by
      have hq : (q : Ideal C).LiesOver p := q.property.2
      calc
        R.under A = (R.under C).under A := (Ideal.under_under (A := A) (B := C) R).symm
        _ = (q : Ideal C).under A := congrArg (Ideal.under A) hRq
        _ = p := hq.over.symm
        _ = 𝔓.under A := (Ideal.LiesOver.over (p := p) (P := 𝔓))
    obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G 𝔓 R
      hRp.symm
    refine ⟨DoubleCoset.mk H D σ, ?_⟩
    apply Subtype.ext
    change (σ • 𝔓 : Ideal B).under C = (q : Ideal C)
    rw [← hσ, ← hRq]
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨σ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨τ, rfl⟩ := Quotient.mk_surjective y
    simp only [hf] at hxy
    have hC : (σ • 𝔓 : Ideal B).under C = (τ • 𝔓 : Ideal B).under C :=
      congrArg Subtype.val hxy
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B H
      (σ • 𝔓 : Ideal B) (τ • 𝔓 : Ideal B) hC
    apply (DoubleCoset.eq H D σ τ).mpr
    refine ⟨h, h.property, σ⁻¹ * (h : G)⁻¹ * τ, ?_, ?_⟩
    · change (σ⁻¹ * (h : G)⁻¹ * τ) • 𝔓 = 𝔓
      have hh' : (τ • 𝔓 : Ideal B) = (h : G) • (σ • 𝔓 : Ideal B) := hh
      calc
        (σ⁻¹ * (h : G)⁻¹ * τ) • 𝔓 = σ⁻¹ • ((h : G)⁻¹ • (τ • 𝔓)) := by simp only [mul_smul]
        _ = σ⁻¹ • (σ • 𝔓) := by rw [hh', inv_smul_smul]
        _ = 𝔓 := inv_smul_smul σ 𝔓
    · group
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun σ => hF σ⟩

end I_9_ex4_hint

end Neukirch_ANT_I_9_Ex4_Hint
