/- @problem
id:          NT-0306
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex4.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/316
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.ClassField.InfiniteNormModule
import Common.ClassField.ConcreteInducedCFT

namespace Neukirch_ANT_IV_6_Ex4



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex4

open LeanNTBench.ClassField.InfiniteNormModule
open LeanNTBench.ClassField
open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel NNReal

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- **Neukirch IV.§6, Exercise 4(a)** (book p. 306).

"(Generalization to infinite extensions.)  Let `(d, v)` be a class field
theory.  We assume that the kernel `U_K` of `v_K : A_K → Ẑ` is compact for
every finite extension `K|k`.  For an infinite extension `K|k`, put
`Â_K = varprojlim A_{K_α}` (over the finite subextensions `K_α|k` of `K|k`,
with respect to the norm maps).  (a) For every (finite or infinite) extension
`L|K`, one has a norm map `N_{L|K} : Â_L → Â_K`, and if `L|K` is finite,
there is an injection `i_{L|K} : Â_K → Â_L`.  If furthermore `L|K` is Galois,
then one has `Â_K ≅ Â_L^{G(L|K)}`."

Encoding/deviations.
* `Â_K` is realized concretely as the subgroup `AHatSub H_K` of norm-compatible
  families (this *is* `varprojlim A_{K_α}`); it applies uniformly to finite
  and infinite `K|k`.
* The norm map is constructed (`hatNorm`, restriction of families); clause 1
  asserts that it is computed by the level norms `N_{K_V|K_U}`.
* The injection `i_{L|K}` (for `[L:K] = (H_L.subgroupOf H_K).index ≠ 0`) is
  asserted existentially with its finite-level inclusions specified by
  `IsCompletedInclusion`, and satisfies `N_{L|K} ∘ i_{L|K} = (·)^{[L:K]}`.
* For `L|K` Galois the isomorphism `Â_K ≅ Â_L^{G(L|K)}` is asserted as:
  the range of `i_{L|K}` is exactly the set of `G(L|K)`-invariant families,
  where `σ ∈ H_K` acts by `(σ • s)_V = σ • s_{σ⁻¹Vσ}` (expressed without
  constructing the conjugate subgroup: `W` with `g ∈ W ↔ σgσ⁻¹ ∈ V` is
  `σ⁻¹Vσ`).
* The compactness hypothesis `hUcomp` (with the induced valuation `v_U`
  pinned by `f_U · v_U = v ∘ N_{K_U|k}` — torsion-freeness of `Ẑ` makes the
  pinning unique) is carried verbatim; it requires a topology on `A`. -/
theorem statement_a
    [TotallyDisconnectedSpace G] [T2Space G]
    [TopologicalSpace A] [IsTopologicalGroup A]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (d : G → ZHatModel) (hd_hom : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : A → ZHatModel)
    (hv_hom : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b)
    (hhens : IsHenselian G A d v) (hax : ClassFieldAxiom G A)
    (hUcomp : ∀ (U : Subgroup G), IsOpen (U : Set G) → ∀ vU : A → ZHatModel,
      (∀ a : A, dIndex G d U • vU a = v (transNorm G A ⊤ U a)) →
      IsCompact {a : A | a ∈ fixedSub G A U ∧ vU a = 0})
    -- the extension L|K: closed subgroups H_L ≤ H_K
    (HL HK : Subgroup G) (hLK : HL ≤ HK)
    (hLclosed : IsClosed (HL : Set G)) (hKclosed : IsClosed (HK : Set G)) :
    -- (a1) the constructed norm map is computed by the level norms
    (∀ s : ↥(AHatSub G A HL), ∀ (U : Lev G HK) (V : Lev G HL), V.1 ≤ U.1 →
      transNorm G A U.1 V.1 (s.1 V) = (hatNorm G A HL HK hLK s).1 U) ∧
    -- (a2) if L|K is finite, an injection i_{L|K} : Â_K → Â_L with N ∘ i = (·)^[L:K]
    ((HL.subgroupOf HK).index ≠ 0 →
      ∃ i : ↥(AHatSub G A HK) →* ↥(AHatSub G A HL),
        Function.Injective i ∧
        IsCompletedInclusion G A HK HL i ∧
        (∀ t : ↥(AHatSub G A HK),
          hatNorm G A HL HK hLK (i t) = t ^ (HL.subgroupOf HK).index) ∧
        -- (a3) if L|K is moreover Galois, Â_K ≅ Â_L^{G(L|K)} via i
        ((∀ σ ∈ HK, ∀ τ ∈ HL, σ * τ * σ⁻¹ ∈ HL) →
          ∀ s : ↥(AHatSub G A HL),
            (∃ t : ↥(AHatSub G A HK), i t = s) ↔
            (∀ σ ∈ HK, ∀ (V W : Lev G HL), (∀ g : G, g ∈ W.1 ↔ σ * g * σ⁻¹ ∈ V.1) →
              σ • s.1 W = s.1 V))) := by
  sorry

/-- **Neukirch IV.§6, Exercise 4(b)** (book p. 306) — REPAIRED 2026-10-22.

"(b) For every extension `K|k` with finite inertia degree
`f_K = [K ∩ k̃ : k]`, `(d, v)` induces a class field theory
`(d_K : G_K → Ẑ, v_K : Â_K → Ẑ)`."

Repaired encoding (the pre-repair abstract version was FALSE — the
indiscrete-topology counterexample is archived in
metadata/NT-0306-counterexample.lean; audit: metadata/NT-0306-source-audit.md):
the base is a genuine p-adic field `k` (any finite extension of ℚ_p), whose
norm and topology are CONSTRUCTED from the spectral norm — no topology
parameter, so the vacuous-compactness trick is unavailable. The acting group
is `Gal(SeparableClosure k / k)` with the Krull topology; the coefficient
group is `(SeparableClosure k)ˣ` with the canonical action; degree and
valuation are the concrete arithmetic-Frobenius degree and the normalized
field valuation. Every closed subgroup `HK` is an arbitrary (possibly
infinite) algebraic extension `K/k`; the nonzero-`dIndex` premise is exactly
finiteness of the inertia degree `f_K`. The conclusion `InducedTheory` gives
the book's pinned induced pair `(d_K, v_K)` with both henselian conditions
and the full completed cyclic class-field axiom; continuity of `v_K` records
the natural inverse-limit topology explicitly. -/
theorem statement_b (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] :
    letI : NontriviallyNormedField k := spectralNorm.nontriviallyNormedField ℚ_[p] k
    letI : NormedSpace ℚ_[p] k := spectralNorm.normedSpace ℚ_[p] k
    letI : CompleteSpace k := spectralNorm.completeSpace ℚ_[p] k
    letI : LocallyCompactSpace k :=
      LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[p] k
    letI : IsUltrametricDist k := ConcretePadic.spectral_ultrametric p k
    letI : Valued k ℝ≥0 := NormedField.toValued
    letI : ValuativeRel k := ValuativeRel.ofValuation (NormedField.valuation (K := k))
    letI : IsNonarchimedeanLocalField k := ConcretePadic.normLocalField k
    ∀ (HK : Subgroup (ConcretePadic.G k)), IsClosed (HK : Set (ConcretePadic.G k)) →
      dIndex (ConcretePadic.G k) (ConcretePadic.degree k) HK ≠ 0 →
        ConcretePadic.InducedTheory k HK := by
  sorry

/-- **Neukirch IV.§6, Exercise 4(c)** (book p. 306) — REPAIRED 2026-10-22
(second repair round; the first repair round replaced the false abstract
statement_b and accidentally dropped this statement's docstring — its content
is preserved in git history and superseded here).

"(c) If `K ⊆ K'` are extensions of `k` with `f_K, f_{K'} < ∞`, and `L|K` and
`L'|K'` are (finite or infinite) Galois extensions with `L ⊆ L'`, then one has
a commutative diagram
`Â_{K'} → G(L'|K')^{ab}`, `Â_{K'} → Â_K` (norm), `Â_K → G(L|K)^{ab}`,
`G(L'|K')^{ab} → G(L|K)^{ab}`."

Repaired encoding (the pre-repair abstract version was FALSE — same
indiscrete-topology defect class as pre-repair statement_b; gate-verified
falsity reduction in .workspace/tmp/NT0306CLPartC.lean): same concrete p-adic
setting as the repaired `statement_b` (genuine finite `k/ℚ_p`, spectral-norm
topology, no topology parameters); `d := ConcretePadic.degree k`,
`v := ConcretePadic.topValuation k` (base-fixed extension of the concrete
valuation — inert by `topValuation_eq_baseValuation` where
`IsCompletedReciprocity` reads it). The conclusion is the book's (5.8)/(5.9)
norm–transfer square passed to completions, with the clause structure of the
pre-repair statement verbatim in content. -/
theorem statement_c (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] :
    letI : NontriviallyNormedField k := spectralNorm.nontriviallyNormedField ℚ_[p] k
    letI : NormedSpace ℚ_[p] k := spectralNorm.normedSpace ℚ_[p] k
    letI : CompleteSpace k := spectralNorm.completeSpace ℚ_[p] k
    letI : LocallyCompactSpace k :=
      LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[p] k
    letI : IsUltrametricDist k := ConcretePadic.spectral_ultrametric p k
    letI : Valued k ℝ≥0 := NormedField.toValued
    letI : ValuativeRel k := ValuativeRel.ofValuation (NormedField.valuation (K := k))
    letI : IsNonarchimedeanLocalField k := ConcretePadic.normLocalField k
    ∀ (HK HK' HL HL' : Subgroup (ConcretePadic.G k)),
      (hKclosed : IsClosed (HK : Set (ConcretePadic.G k))) →
      (hK'closed : IsClosed (HK' : Set (ConcretePadic.G k))) →
      (hLclosed : IsClosed (HL : Set (ConcretePadic.G k))) →
      (hL'closed : IsClosed (HL' : Set (ConcretePadic.G k))) →
      (hK'K : HK' ≤ HK) → (hL'L : HL' ≤ HL) →
      (hLK : HL ≤ HK) → (hL'K' : HL' ≤ HK') →
      (hfK : dIndex (ConcretePadic.G k) (ConcretePadic.degree k) HK ≠ 0) →
      (hfK' : dIndex (ConcretePadic.G k) (ConcretePadic.degree k) HK' ≠ 0) →
      (hGalLK : ∀ σ ∈ HK, ∀ τ ∈ HL, σ * τ * σ⁻¹ ∈ HL) →
      (hGalL'K' : ∀ σ ∈ HK', ∀ τ ∈ HL', σ * τ * σ⁻¹ ∈ HL') →
      ∃ (ρ : ↥(AHatSub (ConcretePadic.G k) (ConcretePadic.A k) HK) → ConcretePadic.G k)
        (ρ' : ↥(AHatSub (ConcretePadic.G k) (ConcretePadic.A k) HK') → ConcretePadic.G k),
        IsCompletedReciprocity (ConcretePadic.G k) (ConcretePadic.A k)
          (ConcretePadic.degree k) (ConcretePadic.topValuation k) HK HL ρ ∧
        IsCompletedReciprocity (ConcretePadic.G k) (ConcretePadic.A k)
          (ConcretePadic.degree k) (ConcretePadic.topValuation k) HK' HL' ρ' ∧
        -- ρ, ρ' represent homomorphisms Â_K → G(L|K)^ab, Â_K' → G(L'|K')^ab
        (∀ s, ρ s ∈ HK) ∧ (∀ s, ρ' s ∈ HK') ∧
        (∀ s t, (ρ (s * t))⁻¹ * (ρ s * ρ t) ∈ DKer (ConcretePadic.G k) HK HL) ∧
        (∀ s t, (ρ' (s * t))⁻¹ * (ρ' s * ρ' t) ∈ DKer (ConcretePadic.G k) HK' HL') ∧
        -- the norm residue symbols kill norms
        (∀ s : ↥(AHatSub (ConcretePadic.G k) (ConcretePadic.A k) HL),
          ρ (hatNorm (ConcretePadic.G k) (ConcretePadic.A k) HL HK hLK s) ∈
            DKer (ConcretePadic.G k) HK HL) ∧
        (∀ s : ↥(AHatSub (ConcretePadic.G k) (ConcretePadic.A k) HL'),
          ρ' (hatNorm (ConcretePadic.G k) (ConcretePadic.A k) HL' HK' hL'K' s) ∈
            DKer (ConcretePadic.G k) HK' HL') ∧
        -- nontriviality: ρ, ρ' have dense image in G(L|K)^ab, G(L'|K')^ab
        (∀ σ ∈ HK,
          σ ∈ (Subgroup.closure (Set.range ρ) ⊔
            DKer (ConcretePadic.G k) HK HL).topologicalClosure) ∧
        (∀ σ ∈ HK',
          σ ∈ (Subgroup.closure (Set.range ρ') ⊔
            DKer (ConcretePadic.G k) HK' HL').topologicalClosure) ∧
        -- commutativity of the square
        (∀ s : ↥(AHatSub (ConcretePadic.G k) (ConcretePadic.A k) HK'),
          (ρ' s)⁻¹ * ρ (hatNorm (ConcretePadic.G k) (ConcretePadic.A k) HK' HK hK'K s) ∈
            DKer (ConcretePadic.G k) HK HL) := by
  sorry

end IV_6_ex4

end Sec6A

end Neukirch_ANT_IV_6_Ex4
